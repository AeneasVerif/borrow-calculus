/-
  LLBCα typing judgements are preserved by conditional simplification
  (`Value.expandFn`) when every conditional on the guard selects the
  simplified branch (doc/Proofs/llbca.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.BC.Proofs.SigWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Value.GuardsAgree.child {s : SymbolId} {c : Bool} {v w : Value} {e : PathElem}
    (h : v.GuardsAgree s c) (hc : v.childAt e = some w) : w.GuardsAgree s c :=
  fun hr => h (Read.cons_iff.mpr ⟨w, hc, hr⟩)

theorem latestFuture_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormedL D Δ) (hs : ∀ τ ∈ τs, τ.WellFormedL D Δ) :
    (latestFuture τ_f τs).WellFormedL D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

theorem latestFuture_compat {D : BC.DeclCtx} {τ τ_f : BC.Value} {τs : List BC.Value}
    (hf : BC.Compat D τ τ_f) (hs : ∀ τ' ∈ τs, BC.Compat D τ_f τ') :
    BC.Compat D τ (latestFuture τ_f τs) := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hf.trans (hs _ hm)

private theorem wf_lcv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : τ.LCv [] :=
  BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ h)

private theorem latestFuture_wellFormed' {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

private theorem lc_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (BC.LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some _ => trivial

private theorem lc_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- Local closure of a lifetime of an LLBCα value, whichever way it is
    converted to a BC lifetime. -/
local macro "lc_opt" : tactic =>
  `(tactic| first | exact lc_bind _ _ | exact lc_ofOpt _ _ | trivial)

private theorem latestFuture_lcv {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.LCv []) (hs : ∀ τ ∈ τs, τ.LCv []) : (latestFuture τ_f τs).LCv [] := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

private theorem toBC_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    (hw : v.WeakWellFormed D Δ) (hv : v.AllValidLifetimes Γ) : v.toBC.LCv [] :=
  (toBC_allLive hw hv rfl).toLCv

/-- **Simplification preserves LLBCα forgettability.** -/
theorem Forgettable.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hf : Forgettable D Δ Γ Α inside v) (hw : v.WeakWellFormed D Δ)
    {Γv : LftCtx} (hv : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    Forgettable D Δ Γ Α inside (v.expandFn s c) := by
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value},
      sizeOf v < n → Forgettable D Δ Γ Α inside v → v.WeakWellFormed D Δ →
      v.AllValidLifetimes Γv → v.GuardsAgree s c → Forgettable D Δ Γ Α inside (v.expandFn s c) := by
    intro m
    induction m with
    | zero => intro Γ Α inside v hsz; omega
    | succ m ih =>
      intro Γ Α inside v hsz hf hw hv hg
      cases hf with
      | fnPtr he =>
          subst he
          simp only [Value.expandFn]
          exact .fnPtr rfl
      | var he hforget =>
          subst he
          simp only [Value.expandFn]
          exact .var rfl hforget
      | lit he =>
          subst he
          simp only [Value.expandFn]
          exact .lit rfl
      | deadMutBorrow he hbc =>
          subst he
          rename_i β p₀ p q₀ q
          have hwf : (BC.Value.mutBorrow β p q).WellFormedL D Δ.toBC := by
            simp only [Value.WeakWellFormed] at hw
            exact BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.1.toL, hw.2.2.1.toL⟩
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutBorrow β p q).LCv [] := by
            exact ⟨(by lc_opt), hv.2.2.1.toLCv, hv.2.2.2.2.toLCv⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          simp only [Value.expandFn]
          exact .deadMutBorrow rfl hbc'
      | mutLoan he hbc =>
          subst he
          rename_i vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1.toL (fun τ hτ => ((hw.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan (some β) (latestFuture f ts)).LCv [] := by
            exact ⟨(by lc_opt), latestFuture_lcv hv.2.2.1.toLCv (fun τ hτ => (hv.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .mutLoan rfl hbc'
      | cyclicMutLoan he hbc =>
          subst he
          rename_i vis ℓ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan β (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1.toL (fun τ hτ => ((hw.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan β (latestFuture f ts)).LCv [] := by
            exact ⟨(by lc_opt), latestFuture_lcv hv.2.2.1.toLCv (fun τ hτ => (hv.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicMutLoan rfl hbc'
      | cyclicMutBorrow he hsub hbc =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          exact .cyclicMutBorrow rfl
            (hsub.expandRec hD s c hw.2.2.2.2.1.toL hv.2.2.2.2.2.1.toLCv hv.2.2.2.1.toLCv)
            (hbc.expandRec hD s c hw.2.2.2.2.1.toL hv.2.2.2.2.2.1.toLCv)
      | virtualMutLoan he hbc hin =>
          subst he
          rename_i w β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.1.toL (fun τ hτ => ((hw.2.2.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan (some β) (latestFuture f ts)).LCv [] := by
            exact ⟨(by lc_opt),
              latestFuture_lcv hv.2.2.2.1.toLCv (fun τ hτ => (hv.2.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .virtualMutLoan rfl hbc'
            (ih (by simp at hsz; omega) hin hw.1 hv.2.2.1 (hg.child (e := .loan) rfl))
      | fakeMutLoan he hdead hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          simp only [Value.AllValidLifetimes] at hv
          exact .fakeMutLoan rfl hdead
            (ih (by simp at hsz; omega) hin hw hv.2 (hg.child (e := .loan) rfl))
      | shrLoan he hvis hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          simp only [Value.AllValidLifetimes] at hv
          exact .shrLoan rfl hvis
            (ih (by simp at hsz; omega) hin hw hv.2 (hg.child (e := .loan) rfl))
      | shrBorrow he =>
          subst he
          simp only [Value.expandFn]
          exact .shrBorrow rfl
      | deadShrBorrow he =>
          subst he
          rename_i β τ ow
          simp only [Value.expandFn]
          exact .deadShrBorrow rfl
      | resBorrow he hbc =>
          subst he
          rename_i res ℓ α₀ α β₀ β p f₀ f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1.symm (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2),
                hw.2.2.1.toL, latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL)⟩
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutBorrow β f (latestFuture p ts)).LCv [] := by
            exact ⟨(by lc_opt), hv.2.2.2.2.2.2.1.toLCv,
              latestFuture_lcv hv.2.2.2.2.1.toLCv (fun τ hτ => (hv.2.2.2.2.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .resBorrow rfl hbc'
      | activatedResBorrow he hbc hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          have hbc' := hbc.expandRec hD s c hw.1.toL
            ⟨(by lc_opt), hv.2.2.2.1.toLCv, (by lc_opt), hv.2.2.2.2.toLCv⟩
          simp only [BC.Value.expandFn] at hbc'
          simp only [Value.expandFn]
          exact .activatedResBorrow rfl hbc'
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.1 (hg.child (e := .loan) rfl))
      | cyclicResBorrow he hbc =>
          subst he
          rename_i Α_c ℓ β₀ β f₀ f p ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2),
                hw.2.1.toL, latestFuture_wellFormed hw.2.2.2.2.1.toL
                  (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL)⟩
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutBorrow β f (latestFuture p ts)).LCv [] := by
            exact ⟨(by lc_opt), hv.2.2.2.2.1.toLCv,
              latestFuture_lcv hv.2.2.2.2.2.1.toLCv (fun τ hτ => (hv.2.2.2.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicResBorrow rfl hbc'
      | resLoan he hsub hin hbc =>
          subst he
          rename_i w res vis ℓ α₀ β₀ α β p f ts
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hsub' := hsub.expandRec hD s c hw.1.toBC (toBC_lcv hw.1 hv.2.2.2.2.1)
            hv.2.2.2.2.2.1.toLCv
          rw [← Value.toBC_expand s c w hgw] at hsub'
          have hwf : (BC.Value.mutLoan β (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.2.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL))
          have hlc : (BC.Value.mutLoan β (latestFuture f ts)).LCv [] := by
            exact ⟨(by lc_opt), latestFuture_lcv hv.2.2.2.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .resLoan rfl hsub' (ih (by simp at hsz; omega) hin hw.1 hv.2.2.2.2.1 hgw) hbc'
      | activatedResLoan he hbc hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          have hbc' := hbc.expandRec hD s c hw.1.toL
            ⟨(by lc_opt), hv.2.2.2.1.toLCv, hv.2.2.2.2.1.toLCv, (by lc_opt),
              hv.2.2.2.2.2.toLCv⟩
          simp only [BC.Value.expandFn] at hbc'
          simp only [Value.expandFn]
          exact .activatedResLoan rfl hbc'
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.1 (hg.child (e := .loan) rfl))
      | cyclicResLoan he hbc =>
          subst he
          rename_i w vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan (some β) (latestFuture f ts)).LCv [] := by
            exact ⟨(by lc_opt), latestFuture_lcv hv.2.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2.2 τ hτ).toLCv)⟩
          have hbc' := hbc.expandRec hD s c hwf hlc
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicResLoan rfl hbc'
      | box he hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          simp only [Value.AllValidLifetimes] at hv
          exact .box rfl (ih (by simp at hsz; omega) hin hw hv (hg.child (e := .deref) rfl))
      | bot he =>
          subst he
          rename_i ow τ
          cases ow with
          | none =>
              simp only [Value.expandFn]
              exact .bot rfl
          | some w =>
              simp only [Value.expandFn]
              exact .bot rfl
      | tuple he hin =>
          subst he
          rename_i vs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          refine .tuple rfl ?_
          intro i hi
          simp only [List.length_map] at hi
          have hwi : vs[i].WeakWellFormed D Δ := hw.mem (List.getElem_mem hi)
          simp only [Value.AllValidLifetimes] at hv
          have hvi : vs[i].AllValidLifetimes Γv := hv.get i hi
          have hlt : sizeOf vs[i] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simpa only [List.getElem_map] using
            ih (by simp only [Value.tuple.sizeOf_spec] at hsz; omega) (hin i hi) hwi hvi
              (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
      | mutBorrow he hsub hin =>
          subst he
          rename_i w ℓ β₀ β p₀ p
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hsub' := hsub.expandRec hD s c hw.2.1.toBC (toBC_lcv hw.2.1 hv.2.2.2.2)
            hv.2.2.2.1.toLCv
          rw [← Value.toBC_expand s c w hgw] at hsub'
          simp only [Value.expandFn]
          exact .mutBorrow rfl hsub' (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.2.2 hgw)
      | adt he hd hshape hlenτ hn hlenvs hfold hin =>
          subst he
          rename_i T T_d n cons αs ts vs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          refine .adt rfl hd hshape ?_ hn (by simpa only [List.length_map] using hlenvs) ?_ ?_
          · cases cons with
            | true => simpa only [↓reduceIte] using hlenτ
            | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hlenτ
          · intro hcons
            subst hcons
            obtain ⟨αs', hαs, hlen, hbc⟩ := hfold rfl
            subst hαs
            have hwf : (BC.Value.adt T αs' ts).WellFormedL D Δ.toBC :=
              BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hlen, hlenτ⟩, (fun _x _hx => (hw.2.2 _x _hx).toL)⟩
            simp only [Value.AllValidLifetimes] at hv
            have hlc : (BC.Value.adt T αs' ts).LCv [] := by
              simp only [BC.Value.LCv, BC.Values.LCv_iff]
              refine ⟨fun α hα => ?_, fun τ hτ => (hv.2.1 τ hτ).toLCv⟩
              simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_pure] at hα
              obtain ⟨a, -, rfl⟩ := hα
              exact lc_ofOpt a []
            rw [coeLft_eq_map] at hwf hlc
            have hbc' := hbc.expandRec hD s c hwf hlc
            simp only [BC.Value.expandFn] at hbc'
            exact ⟨αs', rfl, hlen, by simpa only [Bool.false_eq_true, ↓reduceIte] using hbc'⟩
          · intro k hk
            simp only [List.length_map] at hk
            have hwk : vs[k].WeakWellFormed D Δ := hw.2.1.mem (List.getElem_mem hk)
            have hvk : vs[k].AllValidLifetimes Γv := by
              cases αs with
              | none =>
                  simp only [Value.AllValidLifetimes] at hv
                  exact hv.get k hk
              | some αs₀ =>
                  simp only [Value.AllValidLifetimes] at hv
                  exact hv.2.2.get k hk
            have hlt : sizeOf vs[k] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hk)
            simpa only [List.getElem_map] using
              ih (by simp only [Value.adt.sizeOf_spec] at hsz; omega) (hin k hk) hwk hvk
                (hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
      | ifThenElse he hin hbc =>
          subst he
          rename_i w s' b τ_i_0 τ
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          simp only [Value.AllValidLifetimes] at hv
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expandFn, ↓reduceIte] using
              ih (by simp at hsz; omega) hin hw.1 hv.1 hgw
          · simp only [Value.expandFn, hs, ↓reduceIte]
            exact .ifThenElse rfl (ih (by simp at hsz; omega) hin hw.1 hv.1 hgw)
              (hbc.expandRec hD s c hw.2.1.toL hv.2.2.toLCv)
  exact key _ (Nat.lt_succ_self _) hf hw hv hg

theorem subtypeSequence.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} :
    ∀ {τ : BC.Value} {τs : List BC.Value}, τ.WellFormedL D Δ.toBC →
      (∀ τ' ∈ τs, τ'.WellFormedL D Δ.toBC) → τ.LCv [] → (∀ τ' ∈ τs, τ'.LCv []) →
      subtypeSequence D Δ Γ Α τ τs →
      subtypeSequence D Δ Γ Α (τ.expandFn s c) (τs.map (BC.Value.expandFn s c))
  | _, [], _, _, _, _, _ => trivial
  | τ, τ' :: τs, hw, hws, hc, hcs, h => by
      simp only [subtypeSequence, List.map_cons] at h ⊢
      exact ⟨h.1.expandRec hD s c hw hc (hcs τ' (List.mem_cons_self ..)),
        subtypeSequence.expandFn hD s c (hws τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hws τ'' (List.mem_cons_of_mem _ h''))
          (hcs τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hcs τ'' (List.mem_cons_of_mem _ h'')) h.2⟩

theorem HasType.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) {Γv : LftCtx} (hv : v.AllValidLifetimes Γv) (hτ : τ.LCv [])
    (hg : v.GuardsAgree s c) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α (v.expandFn s c) (τ.expandFn s c) := by
  unfold HasType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact h.expandRec hD s c hw.toBC (toBC_lcv hw hv) hτ

theorem CompatType.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hτ : τ.WellFormedL D Δ.toBC) (hlc : τ.LCv [])
    (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expandFn s c) (τ.expandFn s c) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Value.compat_expandRec s c _ hw.toBC (BC.Value.ClosedIn.toLCv hw.toBC_closed)).trans
    (h.trans (BC.Value.compat_expandRec s c τ hτ hlc).symm)

theorem CompatType.expand_left {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expandFn s c) τ := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Value.compat_expandRec s c _ hw.toBC (BC.Value.ClosedIn.toLCv hw.toBC_closed)).trans h

/-- Simplifying the conditional types preserves closedness. -/
theorem closedIn_expand (s : SymbolId) (c : Bool) (τ : BC.Value) :
    ∀ {A : List Nat}, τ.ClosedIn A → (τ.expandFn s c).ClosedIn A := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => intro A h; simpa only [BC.Value.expandFn] using h
  | tuple τs ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α p q ihp ihq =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan α p q β f ihp ihq ihf =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihq h.2.2.1, h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun υ hυ => ihυ υ hυ (h.2 υ hυ)⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun τ' hτ' => ihs τ' hτ' (h.2.1 τ' hτ'), ih h.2.2⟩
  | ifThenElse s' τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BC.Value.ClosedIn] at h
      simp only [BC.Value.expandFn]
      by_cases hs : s = s'
      · cases c with
        | true => simpa only [hs, if_true] using ih₀ h.1
        | false => simpa only [hs, if_true, Bool.false_eq_true, if_false] using ih₁ h.2
      · simp only [hs, if_false, BC.Value.ClosedIn]
        exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Simplification preserves the (closed) well-formedness of a BC type. -/
theorem wellFormed_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {τ : BC.Value} (h : τ.WellFormed D Δ) :
    (τ.expandFn s c).WellFormed D Δ :=
  BC.Value.WellFormed.iff_closed_L.mpr
    ⟨closedIn_expand s c τ (BC.Value.WellFormed.closed _ h),
      ((BC.Value.compat_expand s c τ h).wellFormedL_iff hD).mpr h.toL⟩

private theorem forall_wf_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (s : SymbolId) (c : Bool)
    (hD : D.WellFormed) {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ τ ∈ τs.map (BC.Value.expandFn s c), τ.WellFormed D Δ := by
  intro τ hτ
  obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
  exact BC.Value.WellFormed.iff_closed_L.mpr
    ⟨closedIn_expand s c τ₀ (BC.Value.WellFormed.closed _ (h τ₀ h₀)),
      ((BC.Value.compat_expand s c τ₀ (h τ₀ h₀)).wellFormedL_iff hD).mpr (h τ₀ h₀).toL⟩

/-- **Simplification preserves local well-formedness** of values whose conditionals
    on the guard select the simplified branch. Type-variable concretizations are
    symbol free, hence unchanged. -/
theorem Value.WellFormed.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) {Γv : LftCtx} (hv : v.AllValidLifetimes Γv)
    (hg : v.GuardsAgree s c) :
    (v.expandFn s c).WellFormed D Δ Γ Α allowDead := by
  have hτL := fun {τ : BC.Value} (h : τ.WellFormedL D Δ.toBC) (hlc : τ.LCv []) =>
    ((BC.Value.compat_expandRec s c τ h hlc).wellFormedL_iff hD).mpr h
  have hτ := fun {τ : BC.Value} (h : τ.WellFormed D Δ.toBC) => wellFormed_expand hD s c h
  have key : ∀ m : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      sizeOf v < m → v.WellFormed D Δ Γ Α allowDead → v.AllValidLifetimes Γv →
      v.GuardsAgree s c → (v.expandFn s c).WellFormed D Δ Γ Α allowDead := by
    intro m
    induction m with
    | zero => intro Γ Α allowDead v hsz; omega
    | succ m ih =>
      intro Γ Α allowDead v hsz hw hv hg
      have hlist : ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value},
          (∀ w ∈ vs, sizeOf w < m) → (∀ w ∈ vs, w.GuardsAgree s c) →
          Values.AllValidLifetimes Γv vs → Values.WellFormed D Δ Γ Α vs allowDead →
          Values.WellFormed D Δ Γ Α (vs.map (Value.expandFn s c)) allowDead := by
        intro Γ Α allowDead vs hsz' hg' hvs hws
        induction vs with
        | nil => trivial
        | cons w ws ihs =>
            simp only [Values.WellFormed, Values.AllValidLifetimes, List.map_cons] at hws hvs ⊢
            exact ⟨ih (hsz' w (List.mem_cons_self ..)) hws.1 hvs.1
                (hg' w (List.mem_cons_self ..)),
              ihs (fun u hu => hsz' u (List.mem_cons_of_mem _ hu))
                (fun u hu => hg' u (List.mem_cons_of_mem _ hu)) hvs.2 hws.2⟩
      cases v with
      | fnPtr f τs τ_fn τ_fn_0 =>
          obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, ⟨βs, κs, hfr, hκ, hsub, hcall⟩, hwτ,
            hwfs, hsym', hvalid, hmove, hforget, hcallc, hfresh, hpin, hw₀, hshape⟩ := hw
          have hsigsym : (f_d.sig βs κs τs).symbols = ∅ :=
            BC.FunDecl.sig_symbols_empty (hD.2 _ _ hf) hsym'
          have hsigwf : (f_d.sig βs κs τs).WellFormed D Δ.toBC :=
            BC.FunDecl.sig_wellFormed hD hf βs κs hlτ hwfs
          have hsub' := hsub.expandRec hD s c hsigwf.toL (BC.Value.ClosedIn.toLCv hsigwf.closed)
            (BC.Value.ClosedIn.toLCv hw₀.closed)
          rw [BC.Value.expand_eq_self s c _ (by rw [hsigsym]; exact Finset.notMem_empty s)]
            at hsub'
          have hpin' := hpin.expandRec hD s c hw₀.toL (BC.Value.ClosedIn.toLCv hw₀.closed)
            (BC.Value.ClosedIn.toLCv hwτ.closed)
          have hX : Γ.lifetimes ∪ (τ_fn_0.expandFn s c).allLifetimes ∪ BC.Values.allLifetimes τs ⊆
              Γ.lifetimes ∪ τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs :=
            Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
              (fun x hx => BC.Value.allLifetimes_expand s c τ_fn_0 x hx)) (Finset.Subset.refl _)
          simp only [Value.expandFn]
          refine ⟨f_d, hf, hlτ, n, C₀, τs_fn.map (BC.Value.expandFn s c), τ'.expandFn s c,
            by subst heq; simp only [BC.Value.expandFn], ⟨βs, κs, hfr, hκ, hsub', hcall⟩, hτ hwτ, hwfs, hsym', hvalid,
            hmove, fun j τ_j hj hc => ?_, hcallc, fun γ hγ j τ_j hj => ?_, hpin', hτ hw₀, ?_⟩
          · obtain ⟨βs', hfr', hF⟩ := hforget j τ_j hj hc
            exact ⟨βs', hfr'.mono hX, hF⟩
          · obtain ⟨τ'_j, hinst, hw', hm, hfg⟩ := hfresh γ hγ j τ_j hj
            refine ⟨τ'_j, hinst, hw', hm, fun hc => ?_⟩
            obtain ⟨βs', hfr', hF⟩ := hfg hc
            refine ⟨βs', hfr'.mono (Finset.union_subset_union (Finset.union_subset_union
              (Finset.Subset.refl _) (fun x hx => BC.Value.allLifetimes_expand s c τ_fn_0 x hx))
              (Finset.Subset.refl _)), hF⟩
          · obtain ⟨n', C', τs'', τ''', rfl⟩ := hshape
            exact ⟨n', C', τs''.map (BC.Value.expandFn s c), τ'''.expandFn s c,
              by simp only [BC.Value.expandFn]⟩
      | lit q lv =>
          simp only [Value.expandFn]
          exact hw
      | var name w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨τ, hty, hww, hht, hfz, hτw, hforget⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .var) rfl
          have hweak := hww.weak hD
          have hfix : τ.expandFn s c = τ :=
            BC.Value.expand_eq_self s c τ (by rw [hsym hty]; exact Finset.notMem_empty s)
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          refine ⟨τ, hty, ih (by simp at hsz; omega) hww hv hgw, ?_,
            Value.Frozen.expandFn s c w hfz, hτw, ?_⟩
          · simpa only [hfix] using HasType.expandFn hD s c hweak hv (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hτw)) hgw hht
          · intro hforg
            exact (hforget hforg).expandFn hD s c hweak hv hgw
      | tuple vs =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          refine hlist ?_ ?_ hv hw
          · intro w hm
            have := List.sizeOf_lt_of_mem hm
            simp at hsz
            omega
          · intro w hm
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
            exact hg.child (e := .field i) (by simp only [Value.childAt, hi])
      | mutLoan vis ℓ α₀ α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandFn hD s c hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL)
              hv.2.2.1.toLCv (fun τ hτ => (hv.2.2.2 τ hτ).toLCv) hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | mutBorrow ℓ α₀ α p₀ p w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hcompat, hpin, hww, hwp⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hle, hcompat.expandFn s c (hww.weak hD) hwp.toL (wf_lcv hwp) hgw,
            hpin.expandRec hD s c hwp.toL hv.2.2.2.1.toLCv hv.2.2.1.toLCv,
            ih (by simp at hsz; omega) hww hv.2.2.2.2 hgw, hτ hwp⟩
      | deadMutBorrow α τ_p_0 p τ_c_0 q =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          obtain ⟨hcp, hdead, hpw, hqw, hsub, hshr, hc₀w⟩ := hw
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead, hτ hpw, hτ hqw,
            hsub.expandRec hD s c hpw.toL hv.2.2.1.toLCv hv.2.1.toLCv,
            hshr.expandRec hD s c hc₀w.toL hv.2.2.2.1.toLCv hv.2.2.2.2.toLCv, hτ hc₀w⟩
      | cyclicMutLoan vis ℓ Α_c α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandFn hD s c hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL)
              hv.2.2.1.toLCv (fun τ hτ => (hv.2.2.2 τ hτ).toLCv) hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 q w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hcp, hdead, hht, hww, hpw, hqw, hsub, hshr, hc₀w⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .cycle) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead,
            HasType.expandFn hD s c (hww.weak hD) hv.2.2.2.2.2.2 hv.2.2.2.2.2.1.toLCv hgw hht,
            ih (by simp at hsz; omega) hww hv.2.2.2.2.2.2 hgw, hτ hpw, hτ hqw,
            hsub.expandRec hD s c hpw.toL hv.2.2.2.1.toLCv hv.2.2.1.toLCv,
            hshr.expandRec hD s c hc₀w.toL hv.2.2.2.2.1.toLCv hv.2.2.2.2.2.1.toLCv, hτ hc₀w⟩
      | virtualMutLoan α₀ α w f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, hle, hht, hseq, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hle,
            HasType.expandFn hD s c hweak hv.2.2.1 hv.2.2.2.1.toLCv hgw hht,
            subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hv.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2 τ hτ).toLCv) hseq,
            hforg.expandFn hD s c hweak hv.2.2.1 hgw, hτ hfw, forall_wf_map s c hD htw⟩
      | fakeMutLoan α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ih (by simp at hsz; omega) hw hv.2 (hg.child (e := .loan) rfl)
      | shrLoan vis ℓ α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hw.1, ih (by simp at hsz; omega) hw.2 hv.2 (hg.child (e := .loan) rfl)⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hw.1, hw.2.1.expandRec hD s c hw.2.2.1.toL hv.2.1.toLCv hv.2.2.2.toLCv,
            hτ hw.2.2.1, hτ hw.2.2.2⟩
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hw.1, hτ hw.2.1, hw.2.2.1.expandRec hD s c hw.2.2.2.toL hv.2.1.toLCv hv.2.2.toLCv,
            hτ hw.2.2.2⟩
      | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, h₄, hseq, hcl, hpin, hpw, hfw, htw⟩ := hw
          have hlw := latestFuture_wellFormed' hpw htw
          have hcl' := BC.Compat.expandFn s c hlw hfw hcl
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hcl'
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨h₁, h₂, h₃, h₄, subtypeSequence.expandFn hD s c hpw.toL (fun _x _hx => (htw _x _hx).toL) hv.2.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2.2.2.2 τ hτ).toLCv) hseq, hcl',
            hpin.expandRec hD s c hfw.toL hv.2.2.2.2.2.2.1.toLCv hv.2.2.2.2.2.1.toLCv,
            hτ hpw, hτ hfw, forall_wf_map s c hD htw⟩
      | activatedResBorrow α p β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hrb, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hht' := HasType.expandFn (τ := BC.Value.mutBorrow β f p) hD s c (hww.weak hD)
            hv.2.2.1 ⟨(by lc_opt), hv.2.2.2.2.toLCv, hv.2.2.2.1.toLCv⟩ hgw hht
          have hrb' := hτ hrb
          simp only [BC.Value.expandFn] at hht' hrb'
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hrb', ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hht'⟩
      | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, hcov, hcl, hpin, hseq, hfw, hpw, htw⟩ := hw
          have hlw := latestFuture_wellFormed' hpw htw
          have hcl' := BC.Compat.expandFn s c hfw hlw hcl
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hcl'
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨h₁, hcov, hcl', hpin.expandRec hD s c hfw.toL hv.2.2.2.2.1.toLCv hv.2.2.2.1.toLCv,
            subtypeSequence.expandFn hD s c hpw.toL (fun _x _hx => (htw _x _hx).toL) hv.2.2.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2.2.2 τ hτ).toLCv) hseq,
            hτ hfw, hτ hpw, forall_wf_map s c hD htw⟩
      | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, hww, hct, hpf, hseq, hres, hvis, hpw, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          refine ⟨h₁, h₂, h₃, ih (by simp at hsz; omega) hww hv.2.2.2.2.1 hgw,
            hct.expandFn s c hweak hpw.toL (wf_lcv hpw) hgw, BC.Compat.expandFn s c hpw hfw hpf,
            subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hv.2.2.2.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2.2.2.2 τ hτ).toLCv) hseq, ?_, hvis, hτ hpw, hτ hfw,
            forall_wf_map s c hD htw⟩
          intro hr
          obtain ⟨hd, hht, hforg⟩ := hres hr
          exact ⟨hd, HasType.expandFn hD s c hweak hv.2.2.2.2.1 hv.2.2.2.2.2.1.toLCv hgw hht,
            hforg.expandFn hD s c hweak hv.2.2.2.2.1 hgw⟩
      | activatedResLoan α p q β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hdead, hrl, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hht' := HasType.expandFn (τ := BC.Value.mutLoan β f) hD s c (hww.weak hD)
            hv.2.2.1 ⟨(by lc_opt), hv.2.2.2.2.2.toLCv⟩ hgw hht
          have hrl' := hτ hrl
          simp only [BC.Value.expandFn] at hht' hrl'
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hdead, hrl', ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hht'⟩
      | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hvis, hseq, hww, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hle, hvis, subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hv.2.2.2.2.1.toLCv
              (fun τ hτ => (hv.2.2.2.2.2 τ hτ).toLCv) hseq,
            ih (by simp at hsz; omega) hww hv.2.2.2.1 hgw,
            hforg.expandFn hD s c (hww.weak hD) hv.2.2.2.1 hgw,
            hτ hfw, forall_wf_map s c hD htw⟩
      | box w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ih (by simp at hsz; omega) hw hv (hg.child (e := .deref) rfl)
      | adt T n cons αs ts vs =>
          simp only [Value.WellFormed] at hw
          obtain ⟨⟨T_d, hd, hshape, hαs, hlen, hn, hfields⟩, hvs, htw⟩ := hw
          have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
            hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
          have hvv : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => simpa only [Value.AllValidLifetimes] using hv
            | some as =>
                simp only [Value.AllValidLifetimes] at hv
                exact hv.2.2
          have hvs' : Values.WellFormed D Δ Γ Α (vs.map (Value.expandFn s c)) allowDead := by
            refine hlist ?_ ?_ hvv hvs
            · intro w hm
              have := List.sizeOf_lt_of_mem hm
              simp at hsz
              omega
            · intro w hm
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
              exact hgv k hk
          have hweak : ∀ k (hk : k < vs.length), vs[k].WeakWellFormed D Δ :=
            fun k hk => (hvs.get k hk).weak hD
          simp only [Value.expandFn, Value.WellFormed]
          cases cons with
          | true =>
              simp only [↓reduceIte]
              refine ⟨⟨T_d, hd, by simpa using hshape, hαs, hlen, hn, ?_⟩, hvs', htw⟩
              intro τf hτf
              obtain ⟨hl, hc, -⟩ := hfields τf hτf
              refine ⟨by simpa only [List.length_map] using hl, ?_, ?_⟩
              · intro k hk hk'
                simp only [List.length_map] at hk
                simpa only [List.getElem_map] using
                  (hc k hk hk').expand_left s c (hweak k hk) (hgv k hk)
              · intro hf
                cases hf
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨as, rfl⟩ : ∃ as, αs = some as := by
                cases αs with
                | none => exact absurd (hshape.mpr rfl) (by simp)
                | some as => exact ⟨as, rfl⟩
              have hadt : (BC.Value.adt T (as.map BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
                BC.Value.WellFormedL.adt_iff.mpr
                  ⟨⟨T_d, hd, by simpa using (hαs as rfl).symm, hlen.symm⟩, (fun _x _hx => (htw _x _hx).toL)⟩
              have htsC : ∀ τ ∈ ts, τ.Closed := fun τ hτ => BC.Value.WellFormed.closed _ (htw τ hτ)
              have hts : BC.Values.LCv [] ts := by
                simp only [Value.AllValidLifetimes] at hv
                exact BC.Values.LCv_iff.mpr (fun τ hτ => (hv.2.1 τ hτ).toLCv)
              refine ⟨⟨T_d, hd, by simp, hαs,
                by simpa only [List.length_map] using hlen, hn, ?_⟩,
                hvs', forall_wf_map s c hD htw⟩
              intro τf hτf
              simp only [Option.getD_some] at hτf ⊢
              subst hτf
              obtain ⟨hl, hc, hh⟩ := hfields _ rfl
              simp only [Option.getD_some] at hl hc hh
              have hlf : (T_d.fieldTypes n as (ts.map (BC.Value.expandFn s c))).length =
                  (T_d.fieldTypes n as ts).length := by
                simp only [BC.TypeDecl.fieldTypes, List.length_map]
              refine ⟨by simpa only [List.length_map, hlf] using hl, ?_, ?_⟩
              · intro k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypes n as ts).length := by omega
                have hfw := BC.TypeDecl.fieldTypes_wellFormedL hD hd hadt k hk₀
                have hsub := BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hadt htsC hn k
                  hk₀ Γ Α
                have hcomp := hsub.toCompatRec hD (hτL hfw (BC.TypeDecl.fieldTypes_LCv hD hd hts k hk₀))
                have hct := (hc k hk hk₀).expandFn s c (hweak k hk) hfw
                  (BC.TypeDecl.fieldTypes_LCv hD hd hts k hk₀) (hgv k hk)
                unfold CompatType at hct ⊢
                simpa only [List.getElem_map] using hct.trans hcomp
              · intro _ k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypes n as ts).length := by omega
                have hsub := BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hadt htsC hn k
                  hk₀ Γ Α
                have hht := HasType.expandFn hD s c (hweak k hk) (hvv.get k hk)
                  (BC.TypeDecl.fieldTypes_LCv hD hd hts k hk₀) (hgv k hk)
                  (hh trivial k hk hk₀)
                unfold HasType at hht ⊢
                simpa only [List.getElem_map] using BC.Subtype.transRule hht hsub
      | bot ow τ =>
          cases ow with
          | none =>
              simp only [Value.expandFn]
              exact hw
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hforg, hct, hww, htw⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              simp only [Value.expandFn, Value.WellFormed]
              simp only [Value.AllValidLifetimes] at hv
              exact ⟨hforg.expandFn hD s c hweak hv hgw, hct.expand_left s c hweak hgw,
                ih (by simp at hsz; omega) hww hv hgw, htw⟩
      | ifThenElse s' b w τ'_i_0 τ =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, htw, hct, hshr, hiw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          simp only [Value.AllValidLifetimes] at hv
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expandFn, ↓reduceIte] using
              ih (by simp at hsz; omega) hww hv.1 hgw
          · simp only [Value.expandFn, hs, ↓reduceIte, Value.WellFormed]
            exact ⟨ih (by simp at hsz; omega) hww hv.1 hgw, hτ htw,
              hct.expandFn s c (hww.weak hD) htw.toL (wf_lcv htw) hgw,
              hshr.expandRec hD s c hiw.toL hv.2.1.toLCv hv.2.2.toLCv, hτ hiw⟩
  exact key _ (Nat.lt_succ_self _) hw hv hg

private theorem wf_of_mem_cons {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f τ : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormedL D Δ) (hs : ∀ τ' ∈ τs, τ'.WellFormedL D Δ)
    (hm : τ ∈ τ_f :: τs) : τ.WellFormedL D Δ := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf
  · exact hs τ hm

private theorem mem_cons_expand {τ_f τ : BC.Value} {τs : List BC.Value}
    (s : SymbolId) (c : Bool) (hm : τ ∈ τ_f :: τs) :
    τ.expandFn s c ∈ τ_f.expandFn s c :: τs.map (BC.Value.expandFn s c) := by
  simpa only [List.map_cons] using List.mem_map_of_mem (f := BC.Value.expandFn s c) hm

section SanitizedTargets

variable {D : BC.DeclCtx} {Δb : BC.TyVarCtx}

/-- A type closed outside its layout annotations and its sanitized form are
    shared subtypes of each other. -/
private theorem shr_bridge (hD : D.WellFormed) (Γ : LftCtx) {a : BC.Value}
    (hw : a.WellFormedL D Δb) (hc : a.LCv []) :
    BC.SharedSubtype D Δb Γ a (a.sanitize []) ∧ BC.SharedSubtype D Δb Γ (a.sanitize []) a := by
  have hws := BC.Value.WellFormedL.sanitize hD a hw
  have h := (BC.Value.layoutEquivalent_sanitize hD a [] hc hw).subtypeRecV hD Δb Γ ∅ hc hw hws
  exact ⟨h.1.toSharedRec hD hw, h.2.toSharedRec hD hws⟩

/-- Simplification of a shared subtyping whose source is closed outside its
    layout annotations, towards the sanitized target. -/
private theorem shr_left (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {a b : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hca : a.LCv []) :
    BC.SharedSubtype D Δb Γ (a.expandFn s c) ((b.sanitize []).expandFn s c) := by
  have hb := (h.wellFormedL_iff hD).mp ha
  have hs := (BC.subtypeBlock_sanitize hD).1 h ha hb
  exact (BC.SharedSubtype.transRule (shr_bridge hD Γ ha hca).1 hs).expandRec hD s c ha hca
    (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize b []))

/-- Simplification of a shared subtyping whose target is closed outside its
    layout annotations, from the sanitized source. -/
private theorem shr_right (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {a b : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hcb : b.LCv []) :
    BC.SharedSubtype D Δb Γ ((a.sanitize []).expandFn s c) (b.expandFn s c) := by
  have hb := (h.wellFormedL_iff hD).mp ha
  have has := BC.Value.WellFormedL.sanitize hD a ha
  have hs := (BC.subtypeBlock_sanitize hD).1 h ha hb
  exact (BC.SharedSubtype.transRule hs (shr_bridge hD Γ hb hcb).2).expandRec hD s c has
    (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize a [])) hcb

private theorem compat_se (hD : D.WellFormed) (s : SymbolId) (c : Bool) {a b : BC.Value}
    (h : BC.Compat D a b) (ha : a.WellFormedL D Δb) (hca : a.LCv []) :
    BC.Compat D (a.expandFn s c) ((b.sanitize []).expandFn s c) := by
  have hb := (BC.Compat.wellFormedL_iff hD h).mp ha
  have hbs := BC.Value.WellFormedL.sanitize hD b hb
  exact (BC.Value.compat_expandRec s c a ha hca).trans
    (h.trans ((BC.Value.compat_sanitize hD hb []).trans
      (BC.Value.compat_expandRec s c _ hbs
        (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize b []))).symm))

private theorem compat_ss (hD : D.WellFormed) (s : SymbolId) (c : Bool) {a b : BC.Value}
    (h : BC.Compat D a b) (ha : a.WellFormedL D Δb) :
    BC.Compat D ((a.sanitize []).expandFn s c) ((b.sanitize []).expandFn s c) := by
  have hb := (BC.Compat.wellFormedL_iff hD h).mp ha
  have has := BC.Value.WellFormedL.sanitize hD a ha
  have hbs := BC.Value.WellFormedL.sanitize hD b hb
  exact (BC.Value.compat_expandRec s c _ has
      (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize a []))).trans
    ((BC.Value.compat_sanitize hD ha []).symm.trans
      (h.trans ((BC.Value.compat_sanitize hD hb []).trans
        (BC.Value.compat_expandRec s c _ hbs
          (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize b []))).symm)))

private theorem san_lift (β : Option BC.LftVar) :
    ∃ a : Option Lifetime, BC.LftVar.sanitize [] β = (a >>= fun x => pure (BC.LftVar.free x)) :=
  ⟨BC.LftVar.toFree? (BC.LftVar.sanitize [] β), by
    rw [BC.LftVar.monadLift_eq_ofOpt,
      BC.LftVar.ofOpt_toFree?_of_closed (BC.LftVar.closedIn_sanitize [] β)]⟩

/-- The view of a mutable loan, against a sanitized target. -/
private theorem mutLoan_view (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {β : Option BC.LftVar} {x τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.mutLoan β x) τ) (hx : x.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ (.mutLoan (BC.LftVar.sanitize [] β) (x.expandFn s c))
      ((τ.sanitize []).expandFn s c) := by
  have hw : (BC.Value.mutLoan β x).WellFormedL D Δb := BC.Value.WellFormedL.mutLoan_iff.mpr hx
  have hτ := (h.wellFormedL_iff hD).mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  have hbr : BC.SharedSubtype D Δb Γ (.mutLoan (BC.LftVar.sanitize [] β) x)
      (.mutLoan (BC.LftVar.sanitize [] β) (x.sanitize [])) := by
    obtain ⟨b, hb⟩ := san_lift β
    rw [hb]
    exact .mutLoan rfl rfl (BC.LftLe.refl rfl) (shr_bridge hD Γ hx hcx).1
  have hw' : (BC.Value.mutLoan (BC.LftVar.sanitize [] β) x).WellFormedL D Δb :=
    BC.Value.WellFormedL.mutLoan_iff.mpr hx
  have hres := (BC.SharedSubtype.transRule hbr hs).expandRec hD s c hw'
    ⟨BC.LftVar.closedIn_sanitize [] β, hcx⟩ (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize τ []))
  simpa only [BC.Value.expandFn] using hres

/-- The view of a reserved borrow, against a sanitized target. -/
private theorem resBorrow_view (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {α β : Option BC.LftVar} {x f τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resBorrow α x β f) τ) (hτ : τ.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resBorrow (BC.LftVar.sanitize [] α) (x.expandFn s c) (BC.LftVar.sanitize [] β)
        ((f.sanitize []).expandFn s c))
      ((τ.sanitize []).expandFn s c) := by
  have hw := (h.wellFormedL_iff hD).mpr hτ
  obtain ⟨hxf, hx, hf⟩ := BC.Value.WellFormedL.resBorrow_iff.mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  have hbr : BC.SharedSubtype D Δb Γ
      (.resBorrow (BC.LftVar.sanitize [] α) x (BC.LftVar.sanitize [] β) (f.sanitize []))
      (.resBorrow (BC.LftVar.sanitize [] α) (x.sanitize []) (BC.LftVar.sanitize [] β)
        (f.sanitize [])) := by
    obtain ⟨a, ha⟩ := san_lift α
    obtain ⟨b, hb⟩ := san_lift β
    rw [ha, hb]
    exact .resBorrow rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (shr_bridge hD Γ hx hcx).1
      (.refl rfl)
  have hw' : (BC.Value.resBorrow (BC.LftVar.sanitize [] α) x (BC.LftVar.sanitize [] β)
      (f.sanitize [])).WellFormedL D Δb :=
    BC.Value.WellFormedL.resBorrow_iff.mpr ⟨hxf.trans (BC.Value.compat_sanitize hD hf []),
      hx, BC.Value.WellFormedL.sanitize hD f hf⟩
  have hres := (BC.SharedSubtype.transRule hbr hs).expandRec hD s c hw'
    ⟨BC.LftVar.closedIn_sanitize [] α, hcx, BC.LftVar.closedIn_sanitize [] β,
      (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize f []))⟩ (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize τ []))
  simpa only [BC.Value.expandFn] using hres

/-- The view of a reserved loan, against a sanitized target. -/
private theorem resLoan_view (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {α β : Option BC.LftVar} {p q x τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resLoan α p q β x) τ) (hτ : τ.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resLoan (BC.LftVar.sanitize [] α) ((p.sanitize []).expandFn s c)
        ((q.sanitize []).expandFn s c) (BC.LftVar.sanitize [] β) (x.expandFn s c))
      ((τ.sanitize []).expandFn s c) := by
  have hw := (h.wellFormedL_iff hD).mpr hτ
  obtain ⟨hpq, hpx, hp, hq, hx⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  have hbr : BC.SharedSubtype D Δb Γ
      (.resLoan (BC.LftVar.sanitize [] α) (p.sanitize []) (q.sanitize []) (BC.LftVar.sanitize [] β) x)
      (.resLoan (BC.LftVar.sanitize [] α) (p.sanitize []) (q.sanitize []) (BC.LftVar.sanitize [] β)
        (x.sanitize [])) := by
    obtain ⟨a, ha⟩ := san_lift α
    obtain ⟨b, hb⟩ := san_lift β
    rw [ha, hb]
    exact .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl) (.refl rfl)
      (shr_bridge hD Γ hx hcx).1
  have hw' : (BC.Value.resLoan (BC.LftVar.sanitize [] α) (p.sanitize []) (q.sanitize [])
      (BC.LftVar.sanitize [] β) x).WellFormedL D Δb :=
    BC.Value.WellFormedL.resLoan_iff.mpr ⟨BC.Compat.sanitize hD hpq hp,
      (BC.Value.compat_sanitize hD hp []).symm.trans hpx,
      BC.Value.WellFormedL.sanitize hD p hp,
      BC.Value.WellFormedL.sanitize hD q hq, hx⟩
  have hres := (BC.SharedSubtype.transRule hbr hs).expandRec hD s c hw'
    ⟨BC.LftVar.closedIn_sanitize [] α, (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize p [])),
      (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize q [])), BC.LftVar.closedIn_sanitize [] β, hcx⟩
    (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize τ []))
  simpa only [BC.Value.expandFn] using hres

private theorem shr_left0 (hD : D.WellFormed) {Γ : LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb) (hca : a.LCv []) :
    BC.SharedSubtype D Δb Γ a (b.sanitize []) :=
  BC.SharedSubtype.transRule (shr_bridge hD Γ ha hca).1
    ((BC.subtypeBlock_sanitize hD).1 h ha ((h.wellFormedL_iff hD).mp ha))

private theorem compat_s0 (hD : D.WellFormed) {a b : BC.Value} (h : BC.Compat D a b)
    (ha : a.WellFormedL D Δb) : BC.Compat D a (b.sanitize []) :=
  h.trans (BC.Value.compat_sanitize hD ((BC.Compat.wellFormedL_iff hD h).mp ha) [])

private theorem mutLoan_view0 (hD : D.WellFormed) {Γ : LftCtx}
    {β : Option BC.LftVar} {x τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.mutLoan β x) τ) (hx : x.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ (.mutLoan (BC.LftVar.sanitize [] β) x) (τ.sanitize []) := by
  have hw : (BC.Value.mutLoan β x).WellFormedL D Δb := BC.Value.WellFormedL.mutLoan_iff.mpr hx
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw ((h.wellFormedL_iff hD).mp hw)
  simp only [BC.Value.sanitize] at hs
  obtain ⟨b, hb⟩ := san_lift β
  rw [hb] at hs ⊢
  exact BC.SharedSubtype.transRule
    (.mutLoan rfl rfl (BC.LftLe.refl rfl) (shr_bridge hD Γ hx hcx).1) hs

private theorem resBorrow_view0 (hD : D.WellFormed) {Γ : LftCtx}
    {α β : Option BC.LftVar} {x f τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resBorrow α x β f) τ) (hτ : τ.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resBorrow (BC.LftVar.sanitize [] α) x (BC.LftVar.sanitize [] β) (f.sanitize []))
      (τ.sanitize []) := by
  have hw := (h.wellFormedL_iff hD).mpr hτ
  obtain ⟨-, hx, -⟩ := BC.Value.WellFormedL.resBorrow_iff.mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  obtain ⟨a, ha⟩ := san_lift α
  obtain ⟨b, hb⟩ := san_lift β
  rw [ha, hb] at hs ⊢
  exact BC.SharedSubtype.transRule
    (.resBorrow rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (shr_bridge hD Γ hx hcx).1
      (.refl rfl)) hs

private theorem resLoan_view0 (hD : D.WellFormed) {Γ : LftCtx}
    {α β : Option BC.LftVar} {p q x τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resLoan α p q β x) τ) (hτ : τ.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resLoan (BC.LftVar.sanitize [] α) (p.sanitize []) (q.sanitize [])
        (BC.LftVar.sanitize [] β) x)
      (τ.sanitize []) := by
  have hw := (h.wellFormedL_iff hD).mpr hτ
  obtain ⟨-, -, -, -, hx⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  obtain ⟨a, ha⟩ := san_lift α
  obtain ⟨b, hb⟩ := san_lift β
  rw [ha, hb] at hs ⊢
  exact BC.SharedSubtype.transRule
    (.resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl) (.refl rfl)
      (shr_bridge hD Γ hx hcx).1) hs

end SanitizedTargets

private theorem lcv_of_mem_cons {Γ : LftCtx} {τ_f τ : BC.Value} {τs : List BC.Value}
    (hf : τ_f.AllValidLifetimes Γ) (hs : ∀ τ' ∈ τs, τ'.AllValidLifetimes Γ)
    (hm : τ ∈ τ_f :: τs) : τ.LCv [] := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf.toLCv
  · exact (hs τ hm).toLCv

/-- Simplification of LLBCα-to-BC shared subtyping, towards the sanitized
    target: the BC types the rules existentially choose (lifetimes of the
    views, promises and currents of reserved loans) are replaced by their
    sanitized forms, so that every BC simplification step relates types closed
    outside their layout annotations. -/
private theorem SharedSubtypeVT.expand_sanitized {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool} {Γv : LftCtx},
      v.WellFormed D Δ Γwf Αwf allowDead → τ.WellFormedL D Δ.toBC →
      v.AllValidLifetimes Γv → v.GuardsAgree s c →
      SharedSubtypeVT D Δ Γ (v.expandFn s c) ((τ.sanitize []).expandFn s c) := by
  have hτe := fun {τ : BC.Value} (h : τ.WellFormedL D Δ.toBC) (hlc : τ.LCv []) =>
    ((BC.Value.compat_expandRec s c τ h hlc).wellFormedL_iff hD).mpr h
  induction h with
  | lit hv ht hs =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      exact .lit rfl rfl hs
  | var hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      exact .var rfl rfl hc
  | fnPtr hv hτ' hs =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      subst hτ'
      simp only [Value.AllValidLifetimes] at hav
      have hwfn := (hs.wellFormedL_iff hD).mpr hτ
      have hres := shr_left hD s c hs hwfn hav.2.2.toLCv
      simp only [BC.Value.sanitize, BC.Value.expandFn] at hres ⊢
      simp only [Value.expandFn]
      exact .fnPtr rfl rfl hres
  | mutBorrow hv ht hge hc hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .mutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 hav.2.2.1.toLCv)
        (ih hw.2.2.2.1 hτ.2.2 hav.2.2.2.2 (hg.child (e := .deref) rfl))
  | cyclicMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .cyclicMutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 hav.2.2.1.toLCv)
        (shr_left hD s c hss hw.2.2.2.2.2.2.2.2.toL hav.2.2.2.2.1.toLCv)
  | deadMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .deadMutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 hav.2.1.toLCv)
        (shr_left hD s c hss hw.2.2.2.2.2.2.toL hav.2.2.2.1.toLCv)
  | shrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .shrBorrow rfl rfl hge
        (shr_left hD s c hss hw.2.2.1.toL hav.2.1.toLCv)
  | deadShrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .deadShrBorrow rfl rfl hge
        (shr_left hD s c hss hw.2.2.2.toL hav.2.1.toLCv)
  | mutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .mutLoan rfl hle (mem_cons_expand s c hmem)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view hD s c hss hvw (lcv_of_mem_cons hav.2.2.1 hav.2.2.2 hmem)))
  | virtualMutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .virtualMutLoan rfl hle (mem_cons_expand s c hmem)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view hD s c hss hvw (lcv_of_mem_cons hav.2.2.2.1 hav.2.2.2.2 hmem)))
  | cyclicMutLoan hv hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .cyclicMutLoan rfl (mem_cons_expand s c hmem)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view hD s c hss hvw (lcv_of_mem_cons hav.2.2.1 hav.2.2.2 hmem)))
  | fakeMutLoan hv ht hle hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .fakeMutLoan rfl rfl hle
        (ih hw hτ hav.2 (hg.child (e := .loan) rfl))
  | virtualMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .virtualMutLoanSkip rfl (ih hw.1 hτ hav.2.2.1 (hg.child (e := .loan) rfl))
  | fakeMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .fakeMutLoanSkip rfl (ih hw hτ hav.2 (hg.child (e := .loan) rfl))
  | shrLoan hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .shrLoan rfl rfl (ih hw.2 hτ hav.2 (hg.child (e := .loan) rfl))
  | resBorrow hv hle hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hsrc
      simp only [Value.expandFn]
      exact .resBorrow rfl hle hge
        (mem_cons_expand s c hmem) (shr_right hD s c hc hsrc.2.2 hav.2.2.2.2.2.1.toLCv)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (resBorrow_view hD s c hss hτ
          (lcv_of_mem_cons hav.2.2.2.2.1 hav.2.2.2.2.2.2.2 hmem)))
  | cyclicResBorrow hv ht hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .cyclicResBorrow rfl rfl hge (mem_cons_expand s c hmem)
        (shr_right hD s c hc hτ.2.1 hav.2.2.2.1.toLCv)
        (shr_left hD s c hss hvw (lcv_of_mem_cons hav.2.2.2.2.2.1 hav.2.2.2.2.2.2 hmem))
  | activatedResBorrow hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw.2.1
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hav.2.2.1
        (hg.child (e := .loan) rfl)
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free] at hih
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .activatedResBorrow rfl rfl hih
  | activatedResBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .activatedResBorrowSkip rfl (ih hw.2.1 hτ hav.2.2.1 (hg.child (e := .loan) rfl))
  | resBorrowRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hav hg
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free] at hih
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .resBorrowRight rfl hih
  | resLoan hv hge hle hc hin hmem hss ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Value.WellFormedL.resLoan_iff] at hsrc
      simp only [Value.expandFn]
      exact .resLoan rfl hge hle
        (compat_se hD s c hc hw.2.2.2.2.2.2.2.2.2.1.toL (wf_lcv hw.2.2.2.2.2.2.2.2.2.1))
        (ih hw.2.2.2.1 hsrc.2.2.2.1 hav.2.2.2.2.1 (hg.child (e := .loan) rfl))
        (mem_cons_expand s c hmem)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (resLoan_view hD s c hss hτ (lcv_of_mem_cons hav.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.2 hmem)))
  | cyclicResLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .cyclicResLoan rfl hle (mem_cons_expand s c hmem)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view hD s c hss hvw (lcv_of_mem_cons hav.2.2.2.2.1 hav.2.2.2.2.2 hmem)))
  | activatedResLoan hv ht hdead hc hss hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hrl := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
      have hih := ih hw.2.2.1 (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) hav.2.2.1
        (hg.child (e := .loan) rfl)
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free] at hih
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .activatedResLoan rfl rfl hdead (compat_se hD s c hc hrl.2.2.1
        (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hw.2.1).2.1))
        (shr_left hD s c hss hrl.2.2.2.1 hav.2.2.2.2.1.toLCv) hih
  | activatedResLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .activatedResLoanSkip rfl (ih hw.2.2.1 hτ hav.2.2.1 (hg.child (e := .loan) rfl))
  | resLoanDeadRight ht hdead hpc hcf hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hih := ih hw (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) hav hg
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free] at hih
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .resLoanDeadRight rfl hdead (compat_ss hD s c hpc hτ.2.2.1)
        (compat_ss hD s c hcf hτ.2.2.2.1) hih
  | box hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.box_iff] at hτ
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      exact .box rfl rfl (ih hw hτ hav (hg.child (e := .deref) rfl))
  | tuple hv ht hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      rename_i vs τs
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.tuple_iff] at hτ
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ih i hi (hw.get i hi) (hτ _ (List.getElem_mem (by omega))) (hav.get i hi)
          (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
  | botBot hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      rename_i ow τ₀ τ_b
      simp only [BC.Value.WellFormedL.bot_iff] at hτ
      have hc' := hc.trans (BC.Value.compat_sanitize hD hτ [])
      cases ow with
      | none =>
          simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
          exact .botBot rfl rfl hc'
      | some w =>
          simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
          exact .botBot rfl rfl hc'
  | botEnter hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .botEnter rfl (ih hw.2.2.1 hτ hav (hg.child (e := .bot) rfl))
  | bot ht hct =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.bot_iff] at hτ
      simp only [BC.Value.sanitize, BC.Value.expandFn]
      have hct' := hct.expand_left s c (hw.weak hD) hg
      unfold CompatType at hct'
      exact .bot rfl (hct'.trans (BC.Value.compat_sanitize hD hτ []))
  | shrLoanLeft hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .shrLoanLeft rfl (ih hw.2 hτ hav.2 (hg.child (e := .loan) rfl))
  | mutLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      refine .mutLoanRight rfl ?_
      exact ih hw hτ hav hg
  | shrLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.sanitize_bind_free]
      exact .shrLoanRight rfl (ih hw hτ hav hg)
  | adt hv ht hd hlenα hlenτ hc hn hf hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht; subst hf
      rename_i T T_d n cons αs ts αs' ts' vs
      have hwv := hw
      simp only [Value.WellFormed] at hw
      obtain ⟨⟨T_d₀, hd₀, hshape, hαs, hlen₀, hn₀, hfields⟩, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hav
        | some as =>
            simp only [Value.AllValidLifetimes] at hav
            exact hav.2.2
      have htw' := (BC.Value.WellFormedL.adt_iff.mp hτ).2
      have hτs := BC.Value.WellFormedL.sanitize hD _ hτ
      simp only [BC.Value.sanitize, BC.LftVar.map_sanitize_ofOpt] at hτs
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Value.expandFn s c)).length =
            ((ts'.map (BC.Value.sanitize [])).map (BC.Value.expandFn s c)).length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Value.expandFn s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Value.expandFn s c))[j]
              ((ts'.map (BC.Value.sanitize [])).map (BC.Value.expandFn s c))[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            have hwj := htw _ (List.getElem_mem hj)
            exact (BC.Value.compat_expandRec s c _ hwj.toL (wf_lcv hwj)).symm.trans
              (compat_se hD s c (hc j hj) hwj.toL (wf_lcv hwj))
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            exact compat_se hD s c (hc j hj) ((htw _ (List.getElem_mem hj))).toL
              (wf_lcv (htw _ (List.getElem_mem hj)))
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn, BC.LftVar.map_sanitize_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) hl hargs hn rfl ?_ ?_
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · intro k hk hk'
        simp only [List.length_map] at hk
        have hk₀ : k < (T_d.fieldTypes n αs' ts').length := by omega
        have hk₁ : k < (T_d.fieldTypes n αs'
            (ts'.map (BC.Value.sanitize []))).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk₀
        have hfw := BC.TypeDecl.fieldTypes_wellFormedL hD hd hτ k hk₀
        have hih := ih k hk hk₀ (hvs.get k hk) hfw (hvv.get k hk) (hgv k hk)
        have hfs : ((T_d.fieldTypes n αs' ts')[k].sanitize []) =
            (T_d.fieldTypes n αs'
              (ts'.map (BC.Value.sanitize [])))[k] := by
          have h := BC.TypeDecl.sanitize_fieldTypes hD hd n αs' ts'
          simp only [← h, List.getElem_map]
        rw [hfs] at hih
        have hwk := Value.WellFormed.expandFn hD hsym s c (hvs.get k hk) (hvv.get k hk) (hgv k hk)
        have hτsC : ∀ τ ∈ ts'.map (BC.Value.sanitize []), τ.Closed := by
          intro τ hτ'
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hτ'
          exact BC.Value.closedIn_sanitize a []
        have hτsLC : BC.Values.LCv [] (ts'.map (BC.Value.sanitize [])) :=
          BC.Values.LCv_iff.mpr (fun τ hτ' => by
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hτ'
            exact (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize a [])))
        have hfsub := fun Γ₀ => BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hτs hτsC
          hn k hk₁ Γ₀ ∅
        have hfw' := BC.TypeDecl.fieldTypes_wellFormedL hD hd hτs k hk₁
        simpa only [List.getElem_map] using SharedSubtypeVT.trans hD hwk hih
          ((hfsub _).toSharedRec hD (hτe hfw' (BC.TypeDecl.fieldTypes_LCv hD hd hτsLC k hk₁)))
  | cons hv ht hlenτ hc hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      rename_i T n cons αs ts ts' vs μs
      simp only [Value.WellFormed] at hw
      obtain ⟨-, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hav
        | some as =>
            simp only [Value.AllValidLifetimes] at hav
            exact hav.2.2
      have hμw := (BC.Value.WellFormedL.cons_iff.mp hτ).2.2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Value.expandFn s c)).length =
            (ts'.map (BC.Value.sanitize [])).length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Value.expandFn s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Value.expandFn s c))[j]
              (ts'.map (BC.Value.sanitize []))[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            exact (hc j hj).trans (BC.Value.compat_sanitize hD
              ((BC.Compat.wellFormedL_iff hD (hc j hj)).mp ((htw _ (List.getElem_mem hj))).toL) [])
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            have hwj := htw _ (List.getElem_mem hj)
            exact (BC.Value.compat_expandRec s c _ hwj.toL (wf_lcv hwj)).trans ((hc j hj).trans
              (BC.Value.compat_sanitize hD ((BC.Compat.wellFormedL_iff hD (hc j hj)).mp hwj.toL) []))
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      refine .cons rfl rfl hl hargs (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (hvs.get k hk) (hμw _ (List.getElem_mem (by omega))) (hvv.get k hk) (hgv k hk)
  | symbolicElim hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      exact .symbolicElim rfl rfl hin
  | symbolicSubtype hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Value.sanitize, BC.Value.expandFn]
      exact .symbolicSubtype rfl rfl hin
  | ifThenElseTrue hv ht hin hss ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      rename_i w τ_i_0 τ₀ τ'₀ τ'₁ s'
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hτ
      have hih := ih hw.1 hτ.2.1 hav.1 (hg.child (e := .ifThenElse) rfl)
      simp only [BC.Value.sanitize]
      by_cases hs : s = s'
      · subst s'
        have hb : true = c := hg (.base rfl rfl)
        subst hb
        simpa only [Value.expandFn, BC.Value.expandFn, ↓reduceIte] using hih
      · simp only [Value.expandFn, BC.Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElseTrue rfl rfl hih (shr_left hD s c hss hw.2.2.2.2.toL hav.2.1.toLCv)
  | ifThenElseFalse hv ht hss hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      rename_i w τ_i_0 τ₀ τ'₀ τ'₁ s'
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hτ
      have hih := ih hw.1 hτ.2.2 hav.1 (hg.child (e := .ifThenElse) rfl)
      simp only [BC.Value.sanitize]
      by_cases hs : s = s'
      · subst s'
        have hb : false = c := hg (.base rfl rfl)
        subst hb
        simpa only [Value.expandFn, BC.Value.expandFn, ↓reduceIte, Bool.false_eq_true]
          using hih
      · simp only [Value.expandFn, BC.Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElseFalse rfl rfl (shr_left hD s c hss hw.2.2.2.2.toL hav.2.1.toLCv) hih

private theorem shr_right0 {D : BC.DeclCtx} {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {a b : BC.Value} (h : BC.SharedSubtype D Δb Γ a b)
    (ha : a.WellFormedL D Δb) (hcb : b.LCv []) :
    BC.SharedSubtype D Δb Γ (a.sanitize []) b := by
  have hb := (h.wellFormedL_iff hD).mp ha
  exact BC.SharedSubtype.transRule ((BC.subtypeBlock_sanitize hD).1 h ha hb)
    (shr_bridge hD Γ hb hcb).2

/-- The existential witnesses of a reserved-loan view (lifetimes, promise,
    current) may be replaced by their sanitized forms, towards a target closed
    outside its layout annotations. -/
theorem SharedSubtype.resLoan_sanitizeWitnesses {D : BC.DeclCtx} {Δb : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : LftCtx} {α β : Option BC.LftVar} {p q x τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resLoan α p q β x) τ) (hτ : τ.WellFormedL D Δb)
    (hcx : x.LCv []) (hcτ : τ.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resLoan (BC.LftVar.sanitize [] α) (p.sanitize []) (q.sanitize [])
        (BC.LftVar.sanitize [] β) x) τ :=
  BC.SharedSubtype.transRule (by simpa only [BC.LftVar.sanitize_bind_free] using (resLoan_view0 hD h hτ hcx)) (shr_bridge hD Γ hτ hcτ).2

/-- **Closing the target of LLBCα-to-BC shared subtyping.** From a well-formed
    value with valid lifetimes, the shared views reach the sanitized target; the
    BC types the rules choose existentially (view lifetimes, the promise and
    current of reserved loans, the future of reserved borrows) are then locally
    closed. -/
theorem SharedSubtypeVT.sanitizeTarget {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool} {Γv : LftCtx},
      v.WellFormed D Δ Γwf Αwf allowDead → τ.WellFormedL D Δ.toBC →
      v.AllValidLifetimes Γv → SharedSubtypeVT D Δ Γ v (τ.sanitize []) := by
  induction h with
  | lit hv ht hs =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [BC.Value.sanitize]
      exact .lit rfl rfl hs
  | var hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [BC.Value.sanitize]
      exact .var rfl rfl hc
  | fnPtr hv hτ' hs =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      subst hτ'
      simp only [Value.AllValidLifetimes] at hav
      have hres := shr_left0 hD hs ((hs.wellFormedL_iff hD).mpr hτ) hav.2.2.toLCv
      simp only [BC.Value.sanitize] at hres ⊢
      exact .fnPtr rfl rfl hres
  | mutBorrow hv ht hge hc hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .mutBorrow rfl rfl hge (shr_right0 hD hc hτ.2.1 hav.2.2.1.toLCv)
        (ih hw.2.2.2.1 hτ.2.2 hav.2.2.2.2)
  | cyclicMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .cyclicMutBorrow rfl rfl hge (shr_right0 hD hc hτ.2.1 hav.2.2.1.toLCv)
        (shr_left0 hD hss hw.2.2.2.2.2.2.2.2.toL hav.2.2.2.2.1.toLCv)
  | deadMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .deadMutBorrow rfl rfl hge (shr_right0 hD hc hτ.2.1 hav.2.1.toLCv)
        (shr_left0 hD hss hw.2.2.2.2.2.2.toL hav.2.2.2.1.toLCv)
  | shrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .shrBorrow rfl rfl hge (shr_left0 hD hss hw.2.2.1.toL hav.2.1.toLCv)
  | deadShrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .deadShrBorrow rfl rfl hge (shr_left0 hD hss hw.2.2.2.toL hav.2.1.toLCv)
  | mutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .mutLoan rfl hle hmem
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view0 hD hss (wf_of_mem_cons hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL) hmem)
          (lcv_of_mem_cons hav.2.2.1 hav.2.2.2 hmem)))
  | virtualMutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .virtualMutLoan rfl hle hmem
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view0 hD hss (wf_of_mem_cons hw.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).toL) hmem)
          (lcv_of_mem_cons hav.2.2.2.1 hav.2.2.2.2 hmem)))
  | cyclicMutLoan hv hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .cyclicMutLoan rfl hmem
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view0 hD hss (wf_of_mem_cons hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL) hmem)
          (lcv_of_mem_cons hav.2.2.1 hav.2.2.2 hmem)))
  | fakeMutLoan hv ht hle hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .fakeMutLoan rfl rfl hle (ih hw hτ hav.2)
  | virtualMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .virtualMutLoanSkip rfl (ih hw.1 hτ hav.2.2.1)
  | fakeMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .fakeMutLoanSkip rfl (ih hw hτ hav.2)
  | shrLoan hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .shrLoan rfl rfl (ih hw.2 hτ hav.2)
  | resBorrow hv hle hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hsrc
      exact .resBorrow rfl hle hge hmem
        (shr_right0 hD hc hsrc.2.2 hav.2.2.2.2.2.1.toLCv)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (resBorrow_view0 hD hss hτ (lcv_of_mem_cons hav.2.2.2.2.1 hav.2.2.2.2.2.2.2 hmem)))
  | cyclicResBorrow hv ht hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .cyclicResBorrow rfl rfl hge hmem
        (shr_right0 hD hc hτ.2.1 hav.2.2.2.1.toLCv)
        (shr_left0 hD hss (wf_of_mem_cons hw.2.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2.2 _x _hx).toL) hmem)
          (lcv_of_mem_cons hav.2.2.2.2.2.1 hav.2.2.2.2.2.2 hmem))
  | activatedResBorrow hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw.2.1
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hav.2.2.1
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hih ⊢
      exact .activatedResBorrow rfl rfl hih
  | activatedResBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .activatedResBorrowSkip rfl (ih hw.2.1 hτ hav.2.2.1)
  | resBorrowRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst ht
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hav
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hih ⊢
      exact .resBorrowRight rfl hih
  | resLoan hv hge hle hc hin hmem hss ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Value.WellFormedL.resLoan_iff] at hsrc
      exact .resLoan rfl hge hle
        (compat_s0 hD hc hw.2.2.2.2.2.2.2.2.2.1.toL)
        (ih hw.2.2.2.1 hsrc.2.2.2.1 hav.2.2.2.2.1) hmem
        (by simpa only [BC.LftVar.sanitize_bind_free] using (resLoan_view0 hD hss hτ (lcv_of_mem_cons hav.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.2 hmem)))
  | cyclicResLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .cyclicResLoan rfl hle hmem
        (by simpa only [BC.LftVar.sanitize_bind_free] using (mutLoan_view0 hD hss (wf_of_mem_cons hw.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).toL) hmem)
          (lcv_of_mem_cons hav.2.2.2.2.1 hav.2.2.2.2.2 hmem)))
  | activatedResLoan hv ht hdead hc hss hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hrl := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
      have hih := ih hw.2.2.1 (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) hav.2.2.1
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hih ⊢
      exact .activatedResLoan rfl rfl hdead (compat_s0 hD hc hrl.2.2.1)
        (shr_left0 hD hss hrl.2.2.2.1 hav.2.2.2.2.1.toLCv) hih
  | activatedResLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .activatedResLoanSkip rfl (ih hw.2.2.1 hτ hav.2.2.1)
  | resLoanDeadRight ht hdead hpc hcf hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst ht
      simp only [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hih := ih hw (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) hav
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hih ⊢
      exact .resLoanDeadRight rfl hdead (BC.Compat.sanitize hD hpc hτ.2.2.1)
        (BC.Compat.sanitize hD hcf hτ.2.2.2.1) hih
  | box hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.box_iff] at hτ
      simp only [BC.Value.sanitize]
      exact .box rfl rfl (ih hw hτ hav)
  | tuple hv ht hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      rename_i vs τs
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.tuple_iff] at hτ
      simp only [BC.Value.sanitize]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using
        ih i hi (hw.get i hi) (hτ _ (List.getElem_mem (by omega))) (hav.get i hi)
  | botBot hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [BC.Value.WellFormedL.bot_iff] at hτ
      simp only [BC.Value.sanitize]
      exact .botBot rfl rfl (hc.trans (BC.Value.compat_sanitize hD hτ []))
  | botEnter hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .botEnter rfl (ih hw.2.2.1 hτ hav)
  | bot ht hct =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst ht
      simp only [BC.Value.WellFormedL.bot_iff] at hτ
      simp only [BC.Value.sanitize]
      unfold CompatType at hct
      exact .bot rfl (hct.trans (BC.Value.compat_sanitize hD hτ []))
  | shrLoanLeft hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      exact .shrLoanLeft rfl (ih hw.2 hτ hav.2)
  | mutLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst ht
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .mutLoanRight rfl (ih hw hτ hav)
  | shrLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst ht
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
      exact .shrLoanRight rfl (ih hw hτ hav)
  | adt hv ht hd hlenα hlenτ hc hn hf hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht; subst hf
      rename_i T T_d n cons αs ts αs' ts' vs
      simp only [Value.WellFormed] at hw
      obtain ⟨⟨T_d₀, hd₀, hshape, hαs, hlen₀, hn₀, hfields⟩, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hav
        | some as =>
            simp only [Value.AllValidLifetimes] at hav
            exact hav.2.2
      simp only [BC.Value.sanitize, BC.LftVar.map_sanitize_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) hn
        (BC.TypeDecl.sanitize_fieldTypes hD hd n αs' ts').symm
        (by simpa only [List.length_map] using hlen) (fun k hk hk' => ?_)
      · simp only [List.getElem_map]
        exact compat_s0 hD (hc j hj) ((htw _ (List.getElem_mem hj))).toL
      · have hk₀ : k < (T_d.fieldTypes n αs' ts').length := by
          simpa only [List.length_map] using hk'
        simpa only [List.getElem_map] using
          ih k hk hk₀ (hvs.get k hk) (BC.TypeDecl.fieldTypes_wellFormedL hD hd hτ k hk₀)
            (hvv.get k hk)
  | cons hv ht hlenτ hc hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      rename_i T n cons αs ts ts' vs μs
      simp only [Value.WellFormed] at hw
      obtain ⟨-, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hav
        | some as =>
            simp only [Value.AllValidLifetimes] at hav
            exact hav.2.2
      have hμw := (BC.Value.WellFormedL.cons_iff.mp hτ).2.2
      simp only [BC.Value.sanitize]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa only [List.length_map] using hlen) (fun k hk => ?_)
      · simp only [List.getElem_map]
        exact compat_s0 hD (hc j hj) ((htw _ (List.getElem_mem hj))).toL
      · simpa only [List.getElem_map] using
          ih k hk (hvs.get k hk) (hμw _ (List.getElem_mem (by omega))) (hvv.get k hk)
  | symbolicElim hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [BC.Value.sanitize]
      exact .symbolicElim rfl rfl hin
  | symbolicSubtype hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [BC.Value.sanitize]
      exact .symbolicSubtype rfl rfl hin
  | ifThenElseTrue hv ht hin hss ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hτ
      simp only [BC.Value.sanitize]
      exact .ifThenElseTrue rfl rfl (ih hw.1 hτ.2.1 hav.1)
        (shr_left0 hD hss hw.2.2.2.2.toL hav.2.1.toLCv)
  | ifThenElseFalse hv ht hss hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hτ
      simp only [BC.Value.sanitize]
      exact .ifThenElseFalse rfl rfl (shr_left0 hD hss hw.2.2.2.2.toL hav.2.1.toLCv)
        (ih hw.1 hτ.2.2 hav.1)

/-- **Simplification preserves LLBCα-to-BC shared subtyping** from well-formed
    values with valid lifetimes whose conditionals on the guard select the
    simplified branch, towards a target closed outside its layout annotations. -/
theorem SharedSubtypeVT.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {Γv : LftCtx} (hw : v.WellFormed D Δ Γwf Αwf allowDead) (hτ : τ.WellFormedL D Δ.toBC)
    (hτc : τ.LCv []) (hav : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    SharedSubtypeVT D Δ Γ (v.expandFn s c) (τ.expandFn s c) := by
  have hmain := SharedSubtypeVT.expand_sanitized hD hsym s c h hw hτ hav hg
  have hwk := Value.WellFormed.expandFn hD hsym s c hw hav hg
  have hwe := ((BC.Value.compat_expandRec s c τ hτ hτc).wellFormedL_iff hD).mpr hτ
  have hbr := (shr_bridge hD Γ hwe (hτc.expandFn s c)).2
  rw [← BC.Value.expand_sanitize] at hbr
  exact SharedSubtypeVT.trans hD hwk hmain hbr

end BorrowCheck.LLBCA

end
