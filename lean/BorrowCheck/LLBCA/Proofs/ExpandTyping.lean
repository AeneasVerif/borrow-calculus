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
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Value.GuardsAgree.child {s : SymbolicId} {c : Bool} {v w : Value} {e : PathElem}
    (h : v.GuardsAgree s c) (hc : v.childAt e = some w) : w.GuardsAgree s c :=
  fun hr => h (Read.cons_iff.mpr ⟨w, hc, hr⟩)

theorem latestFuture_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Ty}
    {τs : List BC.Ty} (hf : τ_f.WellFormedL D Δ) (hs : ∀ τ ∈ τs, τ.WellFormedL D Δ) :
    (latestFuture τ_f τs).WellFormedL D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

theorem latestFuture_compat {D : BC.DeclCtx} {τ τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : BC.Compat D τ τ_f) (hs : ∀ τ' ∈ τs, BC.Compat D τ_f τ') :
    BC.Compat D τ (latestFuture τ_f τs) := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hf.trans (hs _ hm)

private theorem wf_lcv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Ty}
    (h : τ.WellFormed D Δ) : τ.LCv [] :=
  BC.Ty.ClosedIn.toLCv (BC.Ty.WellFormed.closed _ h)

private theorem latestFuture_wellFormed' {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Ty}
    {τs : List BC.Ty} (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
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

/-- **Simplification preserves LLBCα forgettability.** -/
theorem Forgettable.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolicId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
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
      | deadMutBorrow he hsub =>
          subst he
          rename_i β p₀ p q₀ q ov
          obtain ⟨-, -, hw₃, -⟩ := hw.deadMutBorrow_base
          have hsub' := hsub.expandRec hD s c hw₃.toL (by lcv_close)
          cases ov with
          | none =>
              simp only [Value.expandFn]
              exact .deadMutBorrow rfl hsub'
          | some w =>
              simp only [Value.expandFn]
              exact .deadMutBorrow rfl hsub'
      | mutLoan he hbc =>
          subst he
          rename_i vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Ty.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1.toL (fun τ hτ => ((hw.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Ty.mutLoan (some β) (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.1.closed (fun τ hτ => ((hw.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .mutLoan rfl hbc'
      | cyclicMutLoan he hbc =>
          subst he
          rename_i vis ℓ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Ty.mutLoan β (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1.toL (fun τ hτ => ((hw.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Ty.mutLoan β (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.1.closed (fun τ hτ => ((hw.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicMutLoan rfl hbc'
      | cyclicMutBorrow he hsub hin =>
          subst he
          rename_i w ℓ Α_c α p₀ p q₀ q
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .cycle) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          exact .cyclicMutBorrow rfl
            (hsub.expandRec hD s c hw.2.2.2.2.1.toL (by lcv_close))
            (ih (by simp at hsz; omega) hin hw.2.2.1 hv.2.2.2.2.2.2 hgw)
      | pinnedMutBorrow he hsub hin =>
          subst he
          rename_i w ℓ α₀ β p₀ p q
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          exact .pinnedMutBorrow rfl
            (hsub.expandRec hD s c hw.2.2.2.2.1.toL (by lcv_close))
            (ih (by simp at hsz; omega) hin hw.2.2.1 hv.2.2.2.2.2 hgw)
      | virtualMutLoan he hbc hin =>
          subst he
          rename_i w β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Ty.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.1.toL (fun τ hτ => ((hw.2.2.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Ty.mutLoan (some β) (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.2.2.1.closed (fun τ hτ => ((hw.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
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
          rename_i β τ₀ τ ow
          cases ow with
          | none =>
              simp only [Value.expandFn]
              exact .deadShrBorrow rfl
          | some w =>
              simp only [Value.expandFn]
              exact .deadShrBorrow rfl
      | resBorrow he hbc =>
          subst he
          rename_i res ℓ α₀ α β₀ β p f₀ f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Ty.mutBorrow β f (latestFuture p ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1.symm (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2),
                hw.2.2.1.toL, latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL)⟩
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Ty.mutBorrow β f (latestFuture p ts)).Closed :=
            ⟨by lc_opt, hw.2.2.1.closed, latestFuture_closed hw.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .resBorrow rfl hbc'
      | activatedResBorrow he hbc hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          have hbc' := hbc.expandRec hD s c hw.1.toL (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          simp only [Value.expandFn]
          exact .activatedResBorrow rfl hbc'
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.1 (hg.child (e := .loan) rfl))
      | cyclicResBorrow he hbc =>
          subst he
          rename_i Α_c ℓ β₀ β f₀ f p ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Ty.mutBorrow β f (latestFuture p ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2),
                hw.2.1.toL, latestFuture_wellFormed hw.2.2.2.2.1.toL
                  (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL)⟩
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Ty.mutBorrow β f (latestFuture p ts)).Closed :=
            ⟨by lc_opt, hw.2.1.closed, latestFuture_closed hw.2.2.2.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicResBorrow rfl hbc'
      | resLoan he hsub hin hbc =>
          subst he
          rename_i w res vis ℓ α₀ β₀ α β p f ts
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hsub' := hsub.expandRec hD s c hw.1.toBC (by lcv_close)
          rw [← Value.toBC_expand s c w hgw] at hsub'
          have hwf : (BC.Ty.mutLoan β (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.2.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL))
          have hlc : (BC.Ty.mutLoan β (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.2.2.2.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .resLoan rfl hsub' (ih (by simp at hsz; omega) hin hw.1 hv.2.2.2.2.1 hgw) hbc'
      | activatedResLoan he hsub hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          exact .activatedResLoan rfl
            (hsub.expandRec hD s c (BC.Ty.WellFormedL.resLoan_iff.mp hw.1.toL).2.2.2.1
              (by lcv_close))
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.1 (hg.child (e := .loan) rfl))
      | cyclicResLoan he hbc =>
          subst he
          rename_i w vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Ty.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Ty.mutLoan (some β) (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.2.1.closed (fun τ hτ => ((hw.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
          simp only [BC.Ty.expandFn] at hbc'
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hbc'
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
          have hsub' := hsub.expandRec hD s c hw.2.1.toBC (by lcv_close)
          rw [← Value.toBC_expand s c w hgw] at hsub'
          simp only [Value.expandFn]
          exact .mutBorrow rfl hsub' (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.2.2 hgw)
      | adt he hd hshape hlenτ hn hlenvs hfold hΓh hin =>
          subst he
          rename_i T T_d n cons αs ts vs ηs ζ φ Γ_h
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          refine .adt rfl hd ?_ ?_ hn (by simpa only [List.length_map] using hlenvs) ?_ hΓh ?_
          · cases cons with
            | true => simpa only [↓reduceIte] using hshape
            | false => simpa only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] using hshape
          · cases cons with
            | true => simpa only [↓reduceIte] using hlenτ
            | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hlenτ
          · intro hcons
            obtain ⟨hcons, hφ⟩ := hcons
            subst hcons
            obtain ⟨αs', θ₀, hαs, hlen, hbc⟩ := hfold ⟨rfl, hφ⟩
            subst hαs
            have hwf : (BC.Ty.adt T αs' ts).WellFormedL D Δ.toBC :=
              BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hlen, hlenτ⟩, (fun _x _hx => (hw.2.2 _x _hx).toL)⟩
            simp only [Value.AllValidLifetimes] at hv
            have hlc : (BC.Ty.adt T αs' ts).Closed := by
              simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff]
              refine ⟨fun α hα => ?_, fun τ hτ => (hw.2.2 τ hτ).closed⟩
              simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_pure] at hα
              obtain ⟨a, -, rfl⟩ := hα
              exact lc_ofOpt a []
            rw [coeLft_eq_map] at hwf hlc
            have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            simp only [BC.Ty.expandFn] at hbc'
            exact ⟨αs', θ₀.expandFn s c, by simp, hlen,
              by simpa only [Bool.false_eq_true, ↓reduceIte] using hbc'⟩
          · intro k hk
            simp only [List.length_map] at hk
            have hwk : vs[k].WeakWellFormed D Δ := hw.2.1.mem (List.getElem_mem hk)
            have hvk : vs[k].AllValidLifetimes Γv := by
              cases αs with
              | none => exact hv.2.get k hk
              | some αs₀ => exact hv.2.2.2.2.get k hk
            have hlt : sizeOf vs[k] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hk)
            simpa only [List.getElem_map] using
              ih (by simp only [Value.adt.sizeOf_spec] at hsz; omega) (hin k hk) hwk hvk
                (hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
      | variants he hin hbc =>
          subst he
          rename_i T n τs vs V
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          refine .variants rfl ?_ ?_
          · intro k hk
            simp only [List.length_map] at hk
            have hwk : vs[k].WeakWellFormed D Δ := hw.2.2.mem (List.getElem_mem hk)
            have hlt : sizeOf vs[k] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hk)
            simpa only [List.getElem_map] using
              ih (by simp only [Value.variants.sizeOf_spec] at hsz; omega) (hin k hk) hwk
                (hv.1.get k hk)
                (hg.child (e := .field k) (by simp only [Value.childAt,
                    List.getElem?_eq_getElem hk]))
          · obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, -⟩ := hw
            have hV₀ := hV.variants_phantom hnone
            have hbc' := hbc.expandRec hD s c hV₀.toL hV₀.closed
            simpa only [BC.Ty.expandFn_variants] using hbc'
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
              (hbc.expandRec hD s c hw.2.1.toL (by lcv_close))
  exact key _ (Nat.lt_succ_self _) hf hw hv hg

theorem subtypeSequence.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolicId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} :
    ∀ {τ : BC.Ty} {τs : List BC.Ty}, τ.WellFormedL D Δ.toBC →
      (∀ τ' ∈ τs, τ'.WellFormedL D Δ.toBC) → τ.Closed → (∀ τ' ∈ τs, τ'.Closed) →
      subtypeSequence D Δ Γ Α τ τs →
      subtypeSequence D Δ Γ Α (τ.expandFn s c) (τs.map (BC.Ty.expandFn s c))
  | _, [], _, _, _, _, _ => trivial
  | τ, τ' :: τs, hw, hws, hc, hcs, h => by
      simp only [subtypeSequence, List.map_cons] at h ⊢
      exact ⟨h.1.expandRec hD s c hw hc,
        subtypeSequence.expandFn hD s c (hws τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hws τ'' (List.mem_cons_of_mem _ h''))
          (hcs τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hcs τ'' (List.mem_cons_of_mem _ h'')) h.2⟩

theorem HasType.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolicId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Ty}
    (hw : v.WeakWellFormed D Δ)
    (hg : v.GuardsAgree s c) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α (v.expandFn s c) (τ.expandFn s c) := by
  unfold HasType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact h.expandRec hD s c hw.toBC hw.toBC_closed

theorem CompatType.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolicId) (c : Bool) {v : Value} {τ : BC.Ty}
    (hw : v.WeakWellFormed D Δ) (hτ : τ.WellFormedL D Δ.toBC) (hlc : τ.LCv [])
    (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expandFn s c) (τ.expandFn s c) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Ty.compat_expandRec s c _ hw.toBC (BC.Ty.ClosedIn.toLCv hw.toBC_closed)).trans
    (h.trans (BC.Ty.compat_expandRec s c τ hτ hlc).symm)

theorem CompatType.expand_left {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolicId) (c : Bool) {v : Value} {τ : BC.Ty}
    (hw : v.WeakWellFormed D Δ) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expandFn s c) τ := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Ty.compat_expandRec s c _ hw.toBC (BC.Ty.ClosedIn.toLCv hw.toBC_closed)).trans h

/-- Simplifying the conditional types preserves closedness. -/
theorem closedIn_expand (s : SymbolicId) (c : Bool) (τ : BC.Ty) :
    ∀ {A : List Nat}, τ.ClosedIn A → (τ.expandFn s c).ClosedIn A := by
  induction τ using BC.Ty.induct with
  | lit | var | symbolic | bot => intro A h; simpa only [BC.Ty.expandFn] using h
  | tuple τs ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α p q ihp ihq =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan α p q β f ihp ihq ihf =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihq h.2.2.1, h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun υ hυ => ihυ υ hυ (h.2 υ hυ)⟩
  | variants T τs V _ ihV =>
      intro A h
      rw [BC.Ty.expandFn_variants]
      simp only [BC.Ty.ClosedIn, BC.Variants.LC_iff, BC.Variants.forall_mem_map_optMap] at h ⊢
      exact ⟨h.1, fun υs hm υ hυ => ihV υs hm υ hυ (h.2 υs hm υ hυ)⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [BC.Ty.expandFn, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun τ' hτ' => ihs τ' hτ' (h.2.1 τ' hτ'), ih h.2.2⟩
  | ifThenElse s' τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BC.Ty.ClosedIn] at h
      simp only [BC.Ty.expandFn]
      by_cases hs : s = s'
      · cases c with
        | true => simpa only [hs, if_true] using ih₀ h.1
        | false => simpa only [hs, if_true, Bool.false_eq_true, if_false] using ih₁ h.2
      · simp only [hs, if_false, BC.Ty.ClosedIn]
        exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Simplification preserves the (closed) well-formedness of a BC type. -/
theorem wellFormed_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (s : SymbolicId) (c : Bool) {τ : BC.Ty} (h : τ.WellFormed D Δ) :
    (τ.expandFn s c).WellFormed D Δ :=
  BC.Ty.WellFormed.iff_closed_L.mpr
    ⟨closedIn_expand s c τ (BC.Ty.WellFormed.closed _ h),
      ((BC.Ty.compat_expand s c τ h).wellFormedL_iff hD).mpr h.toL⟩

private theorem forall_wf_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (s : SymbolicId) (c : Bool)
    (hD : D.WellFormed) {τs : List BC.Ty} (h : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ τ ∈ τs.map (BC.Ty.expandFn s c), τ.WellFormed D Δ := by
  intro τ hτ
  obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
  exact BC.Ty.WellFormed.iff_closed_L.mpr
    ⟨closedIn_expand s c τ₀ (BC.Ty.WellFormed.closed _ (h τ₀ h₀)),
      ((BC.Ty.compat_expand s c τ₀ (h τ₀ h₀)).wellFormedL_iff hD).mpr (h τ₀ h₀).toL⟩

/-- **Simplification preserves local well-formedness** of values whose conditionals
    on the guard select the simplified branch. Type-variable concretizations are
    symbol free, hence unchanged. -/
theorem Value.WellFormed.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Ty}, Δ.types name = some τ → τ.symbolicIds = ∅)
    (s : SymbolicId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) {Γv : LftCtx} (hv : v.AllValidLifetimes Γv)
    (hg : v.GuardsAgree s c) :
    (v.expandFn s c).WellFormed D Δ Γ Α allowDead := by
  have hτL := fun {τ : BC.Ty} (h : τ.WellFormedL D Δ.toBC) (hlc : τ.Closed) =>
    ((BC.Ty.compat_expandRec s c τ h (BC.Ty.ClosedIn.toLCv hlc)).wellFormedL_iff hD
      (BC.Ty.ClosedIn.expandFn s c hlc)).mpr h
  have hτ := fun {τ : BC.Ty} (h : τ.WellFormed D Δ.toBC) => wellFormed_expand hD s c h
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
          obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, ⟨βs, κs, hfr, hκ, hsub, hsigv⟩, hwτ,
            hwfs, hsym', hvalid, hmove, hforget, hfresh, hpin, hw₀, hshape⟩ := hw
          have hsigsym : (f_d.sig βs κs τs).symbolicIds = ∅ :=
            BC.FunDecl.sig_symbolicIds_empty (hD.funDecl hf) hsym'
          have hsigwf : (f_d.sig βs κs τs).WellFormedLayout D Δ.toBC :=
            BC.FunDecl.sig_wellFormedLayout hD hf βs κs hlτ (fun τ hτ => (hwfs τ hτ).toLayout)
          have hsigc : (f_d.sig βs κs τs).Closed := hsigwf.closed _
          have hsub' := hsub.expandRec hD s c hsigwf.toL (by lcv_close)
          rw [BC.Ty.expand_eq_self s c _ (by rw [hsigsym]; exact Finset.notMem_empty s)]
            at hsub'
          have hpin' := hpin.expandRec hD s c hw₀.toL (by lcv_close)
          have hX : Γ.lifetimes ∪ (τ_fn_0.expandFn s c).lifetimes ∪ BC.Tys.lifetimes τs ⊆
              Γ.lifetimes ∪ τ_fn_0.lifetimes ∪ BC.Tys.lifetimes τs :=
            Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
              (fun x hx => BC.Ty.lifetimes_expand s c τ_fn_0 x hx)) (Finset.Subset.refl _)
          simp only [Value.expandFn]
          refine ⟨f_d, hf, hlτ, n, C₀, τs_fn.map (BC.Ty.expandFn s c), τ'.expandFn s c,
            by subst heq; simp only [BC.Ty.expandFn], ⟨βs, κs, hfr, hκ, hsub', hsigv⟩, hτ hwτ,
                hwfs, hsym', hvalid,
            hmove, fun j τ_j hj hc => ?_, fun γ hγ j τ_j hj => ?_, hpin', hτ hw₀, ?_⟩
          · obtain ⟨βs', hfr', hF⟩ := hforget j τ_j hj hc
            exact ⟨βs', hfr'.mono hX, hF⟩
          · obtain ⟨βs', τ'_j, hfr', hinst, hw', hm, hcp, hfg⟩ := hfresh γ hγ j τ_j hj
            exact ⟨βs', τ'_j, hfr'.mono (Finset.union_subset_union (Finset.union_subset_union
              (Finset.Subset.refl _) (fun x hx => BC.Ty.lifetimes_expand s c τ_fn_0 x hx))
              (Finset.Subset.refl _)), hinst, hw', hm, hcp, hfg⟩
          · obtain ⟨n', C', τs'', τ''', rfl⟩ := hshape
            exact ⟨n', C', τs''.map (BC.Ty.expandFn s c), τ'''.expandFn s c,
              by simp only [BC.Ty.expandFn]⟩
      | lit q lv =>
          simp only [Value.expandFn]
          exact hw
      | var name w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨τ, hty, hww, hht, hfz, hτw, hforget, hcopy⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .var) rfl
          have hweak := hww.weak hD
          have hfix : τ.expandFn s c = τ :=
            BC.Ty.expand_eq_self s c τ (by rw [hsym hty]; exact Finset.notMem_empty s)
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          refine ⟨τ, hty, ih (by simp at hsz; omega) hww hv hgw, ?_,
            Value.Frozen.expandFn s c w hfz, hτw, ?_, hcopy⟩
          · simpa only [hfix] using HasType.expandFn hD s c hweak hgw hht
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
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandFn hD s c hw.2.2.2.1.toL (fun _x _hx =>
              (hw.2.2.2.2 _x _hx).toL)
              hw.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2 _x _hx).closed) hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | mutBorrow ℓ α₀ α p₀ p w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hcompat, hpin, hww, hwp⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hle, hcompat.expandFn s c (hww.weak hD) hwp.toL (wf_lcv hwp) hgw,
            hpin.expandRec hD s c hwp.toL (by lcv_close),
            ih (by simp at hsz; omega) hww hv.2.2.2.2 hgw, hτ hwp⟩
      | deadMutBorrow α τ_p_0 p τ_c_0 q ow =>
          cases ow with
          | none =>
              simp only [Value.WellFormed] at hw
              simp only [Value.expandFn, Value.WellFormed]
              obtain ⟨hcp, hdead, hpw, hqw, hsub, hshr, hc₀w, -⟩ := hw
              simp only [Value.AllValidLifetimes] at hv
              exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead, hτ hpw, hτ hqw,
                hsub.expandRec hD s c hpw.toL (by lcv_close),
                hshr.expandRec hD s c hc₀w.toL (by lcv_close), hτ hc₀w, trivial⟩
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hcp, hdead, hpw, hqw, hsub, hshr, hc₀w, hforg, hct, hww⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              simp only [Value.AllValidLifetimes] at hv
              have hbw := BC.Compat.wf_fwd hct hD hweak.toBCWF
              have hct' := hct.expandFn s c hweak hbw.toL (wf_lcv hbw) hgw
              simp only [BC.Ty.expandFn] at hct'
              simp only [Value.expandFn, Value.WellFormed]
              exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead, hτ hpw, hτ hqw,
                hsub.expandRec hD s c hpw.toL (by lcv_close),
                hshr.expandRec hD s c hc₀w.toL (by lcv_close), hτ hc₀w,
                hforg.expandFn hD s c hweak hv.2.2.2.2.2 hgw, hct',
                ih (by simp at hsz; omega) hww hv.2.2.2.2.2 hgw⟩
      | cyclicMutLoan vis ℓ Α_c α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandFn hD s c hw.2.2.2.1.toL (fun _x _hx =>
              (hw.2.2.2.2 _x _hx).toL)
              hw.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2 _x _hx).closed) hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 q w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hcp, hdead, hht, hww, hpw, hqw, hsub, hshr, hc₀w⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .cycle) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead,
            HasType.expandFn hD s c (hww.weak hD) hgw hht,
            ih (by simp at hsz; omega) hww hv.2.2.2.2.2.2 hgw, hτ hpw, hτ hqw,
            hsub.expandRec hD s c hpw.toL (by lcv_close),
            hshr.expandRec hD s c hc₀w.toL (by lcv_close), hτ hc₀w⟩
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p q w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hsub, hcp, hht, hww, hpw, hqw, hdead⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hsub.expandRec hD s c hpw.toL (by lcv_close),
            BC.Compat.expandFn s c hpw hqw hcp,
            HasType.expandFn hD s c (hww.weak hD) hgw hht,
            ih (by simp at hsz; omega) hww hv.2.2.2.2.2 hgw, hτ hpw, hτ hqw, hdead⟩
      | virtualMutLoan α₀ α w f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, hle, hht, hseq, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hle,
            HasType.expandFn hD s c hweak hgw hht,
            subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hfw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq,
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
          exact ⟨hw.1, hw.2.1.expandRec hD s c hw.2.2.1.toL (by lcv_close),
            hτ hw.2.2.1, hτ hw.2.2.2⟩
      | deadShrBorrow α τ₀ τ ow =>
          cases ow with
          | none =>
              simp only [Value.WellFormed] at hw
              simp only [Value.expandFn, Value.WellFormed]
              simp only [Value.AllValidLifetimes] at hv
              exact ⟨hw.1, hτ hw.2.1, hw.2.2.1.expandRec hD s c hw.2.2.2.1.toL (by lcv_close),
                hτ hw.2.2.2.1, trivial⟩
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hdead, htw, hshr, h₀w, hforg, hct, hww⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              simp only [Value.AllValidLifetimes] at hv
              have hbw := BC.Compat.wf_fwd hct hD hweak.toBCWF
              have hct' := hct.expandFn s c hweak hbw.toL (wf_lcv hbw) hgw
              simp only [BC.Ty.expandFn] at hct'
              simp only [Value.expandFn, Value.WellFormed]
              exact ⟨hdead, hτ htw, hshr.expandRec hD s c h₀w.toL (by lcv_close), hτ h₀w,
                hforg.expandFn hD s c hweak hv.2.2.2 hgw, hct',
                ih (by simp at hsz; omega) hww hv.2.2.2 hgw⟩
      | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, h₄, hseq, hcl, hpin, hpw, hfw, htw⟩ := hw
          have hlw := latestFuture_wellFormed' hpw htw
          have hcl' := BC.Compat.expandFn s c hlw hfw hcl
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hcl'
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨h₁, h₂, h₃, h₄, subtypeSequence.expandFn hD s c hpw.toL (fun _x _hx => (htw _x
              _hx).toL) hpw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq, hcl',
            hpin.expandRec hD s c hfw.toL (by lcv_close),
            hτ hpw, hτ hfw, forall_wf_map s c hD htw⟩
      | activatedResBorrow α p β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hrb, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hht' := HasType.expandFn (τ := BC.Ty.mutBorrow β f p) hD s c (hww.weak hD) hgw hht
          have hrb' := hτ hrb
          simp only [BC.Ty.expandFn] at hht' hrb'
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hrb', ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hht'⟩
      | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, hcov, hcl, hpin, hseq, hfw, hpw, htw⟩ := hw
          have hlw := latestFuture_wellFormed' hpw htw
          have hcl' := BC.Compat.expandFn s c hfw hlw hcl
          rw [← latestFuture_map (BC.Ty.expandFn s c)] at hcl'
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨h₁, hcov, hcl', hpin.expandRec hD s c hfw.toL (by lcv_close),
            subtypeSequence.expandFn hD s c hpw.toL (fun _x _hx => (htw _x _hx).toL) hpw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq,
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
            subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hfw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq, ?_, hvis, hτ hpw, hτ hfw,
            forall_wf_map s c hD htw⟩
          intro hr
          obtain ⟨hd, hht, hforg⟩ := hres hr
          exact ⟨hd, HasType.expandFn hD s c hweak hgw hht,
            hforg.expandFn hD s c hweak hv.2.2.2.2.1 hgw⟩
      | activatedResLoan α p q β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hdead, hrl, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hht' := HasType.expandFn (τ := BC.Ty.mutLoan β f) hD s c (hww.weak hD) hgw hht
          have hrl' := hτ hrl
          simp only [BC.Ty.expandFn] at hht' hrl'
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hdead, hrl', ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hht'⟩
      | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hvis, hseq, hww, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hle, hvis, subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL)
              hfw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq,
            ih (by simp at hsz; omega) hww hv.2.2.2.1 hgw,
            hforg.expandFn hD s c (hww.weak hD) hv.2.2.2.1 hgw,
            hτ hfw, forall_wf_map s c hD htw⟩
      | box w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ih (by simp at hsz; omega) hw hv (hg.child (e := .deref) rfl)
      | adt T n cons αs ts vs ηs ζ φ =>
          obtain ⟨T_d, hd, hshape, hαs, hlen, hn, hcons, hnc, hlf, hcompat, hhas, hvs, htw⟩ := hw
          have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
            hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
          have hvv : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hv.2
            | some as => exact hv.2.2.2.2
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
          simp only [Value.expandFn]
          cases cons with
          | true =>
              simp only [↓reduceIte] at hlf hcompat ⊢
              refine ⟨T_d, hd, hshape, hαs, hlen, hn, hcons, (fun h => by cases h),
                (by simpa only [ite_true, if_false, ↓reduceIte, Bool.false_eq_true, Option.getD_some, List.length_map] using hlf), ?_, (fun h => by cases h), hvs', htw⟩
              intro k hk hk'
              simp only [List.length_map] at hk
              simpa only [ite_true, if_false, ↓reduceIte, Bool.false_eq_true, Option.getD_some, List.getElem_map] using
                (hcompat k hk (by omega)).expand_left s c (hweak k hk) (hgv k hk)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hlf hcompat hhas ⊢
              obtain ⟨⟨as, θ₀⟩, rfl⟩ : ∃ h, αs = some h := by
                cases αs with
                | none => exact absurd (hshape.mpr rfl) (by simp)
                | some as => exact ⟨as, rfl⟩
              simp only [Option.map_some, Option.getD_some] at hlf hcompat hhas ⊢
              have hadt : (BC.Ty.adt T (as.map BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
                BC.Ty.WellFormedL.adt_iff.mpr
                  ⟨⟨T_d, hd, by simpa using (hαs as θ₀ rfl).1.symm, hlen.symm⟩,
                    (fun _x _hx => (htw _x _hx).toL)⟩
              have htsC : ∀ τ ∈ ts, τ.Closed := fun τ hτ => BC.Ty.WellFormed.closed _ (htw τ hτ)
              have hts : BC.Tys.LCv [] ts := BC.Tys.LCv_iff.mpr (fun τ hτ => (htsC τ hτ).toLCv)
              have hlf' : (T_d.fieldTypesExists n as (ts.map (BC.Ty.expandFn s c)) (ηs.map some)).length =
                  (T_d.fieldTypesExists n as ts (ηs.map some)).length := by
                simp only [BC.TypeDecl.length_fieldTypesExists]
              -- the pinned initial header is expanded with the current one
              have hαs' : ∀ a t, some (as, θ₀.expandFn s c) = some (a, t) →
                  a.length = T_d.lifetimes.length ∧
                  (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
                    t = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
                    αs₀.length = T_d.lifetimes.length ∧ τs₀.length = T_d.typeVars.length) ∧
                  t.WellFormed D Δ.toBC ∧
                  BC.SharedSubtype D Δ.toBC Γ t
                    (.adt T (a.map BC.LftVar.ofOpt) (ts.map (BC.Ty.expandFn s c))) := by
                intro a t he
                simp only [Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                obtain ⟨hl, ⟨a₀, t₀, hθ, hla, hlt⟩, hwθ, hsub⟩ := hαs as θ₀ rfl
                subst hθ
                refine ⟨hl, ⟨a₀, t₀.map (BC.Ty.expandFn s c), by simp [BC.Ty.expandFn], hla,
                  by simpa using hlt⟩, hτ hwθ, ?_⟩
                simpa [BC.Ty.expandFn] using hsub.expandRec hD s c hwθ.toL (by lcv_close)
              refine ⟨T_d, hd, by simp, hαs', by simpa only [List.length_map] using hlen, hn, hcons,
                hnc, by simpa only [ite_true, if_false, ↓reduceIte, Bool.false_eq_true, Option.map_some, Option.getD_some, List.length_map, hlf'] using hlf, ?_, ?_, hvs',
                forall_wf_map s c hD htw⟩
              · intro k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypesExists n as ts (ηs.map some)).length := by omega
                have hfw := BC.TypeDecl.fieldTypesExists_wellFormedL hD hd hadt k hk₀
                have hsub := BC.TypeDecl.fieldTypesExists_expand_subtypesRec hD s c hd hadt htsC hn k
                  hk₀ Γ Α
                have hfc : (T_d.fieldTypesExists n as ts (ηs.map some))[k].Closed :=
                  (BC.TypeDecl.fieldTypesExists_wellFormedLayout_of_args hD hd hlen.symm
                    (fun v hv => (htw v hv).toLayout) k hk₀).closed _
                have hcomp := hsub.toCompatRec hD (hτL hfw hfc) (BC.Ty.ClosedIn.expandFn s c hfc)
                have hct := (hcompat k hk hk₀).expandFn s c (hweak k hk) hfw
                  (BC.TypeDecl.fieldTypesExists_LCv hD hd hts k hk₀) (hgv k hk)
                unfold CompatType at hct ⊢
                simpa only [ite_true, if_false, ↓reduceIte, Bool.false_eq_true, Option.map_some, Option.getD_some, List.getElem_map] using hct.trans hcomp
              · intro _ k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypesExists n as ts (ηs.map some)).length := by omega
                have hsub := BC.TypeDecl.fieldTypesExists_expand_subtypesRec hD s c hd hadt htsC hn k
                  hk₀ (Γ.killOpt ζ) Α
                have hht := HasType.expandFn hD s c (hweak k hk) (hgv k hk)
                  (hhas trivial k hk hk₀)
                unfold HasType at hht ⊢
                simpa only [ite_true, if_false, ↓reduceIte, Bool.false_eq_true, Option.map_some, Option.getD_some, List.getElem_map] using BC.SubtypeM.trans hht hsub
      | variants T n ts vs V =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hnone, ⟨T_d, hd, hn, hV, hfields⟩, hvs⟩ := hw
          have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
            hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
          simp only [Value.AllValidLifetimes] at hv
          have hvs' : Values.WellFormed D Δ Γ Α (vs.map (Value.expandFn s c)) allowDead := by
            refine hlist ?_ ?_ hv.1 hvs
            · intro w hm
              have := List.sizeOf_lt_of_mem hm
              simp at hsz
              omega
            · intro w hm
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
              exact hgv k hk
          have hweak : ∀ k (hk : k < vs.length), vs[k].WeakWellFormed D Δ :=
            fun k hk => (hvs.get k hk).weak hD
          have hV' := (show (BC.Ty.variants T ts
              ((V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs ts))).map
                (Option.map (List.map (BC.Ty.expandFn s c))))).WellFormed D Δ.toBC by
            simpa only [BC.Ty.expandFn_variants] using hτ hV).variants_set_decl hD hd hn
          rw [List.map_set, List.set_set] at hV'
          simp only [Value.expandFn, Value.WellFormed]
          refine ⟨?_, ⟨T_d, hd, hn, hV', ?_⟩, hvs'⟩
          · rw [BC.Variants.lookup_map_optMap, hnone]
            rfl
          · intro τf hτf
            obtain ⟨hl, hc⟩ := hfields τf hτf
            refine ⟨by simpa only [List.length_map] using hl, ?_⟩
            intro k hk hk'
            simp only [List.length_map] at hk
            simpa only [List.getElem_map] using
              (hc k hk hk').expand_left s c (hweak k hk) (hgv k hk)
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
              hshr.expandRec hD s c hiw.toL (by lcv_close), hτ hiw⟩
  exact key _ (Nat.lt_succ_self _) hw hv hg

private theorem wf_of_mem_cons {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f τ : BC.Ty}
    {τs : List BC.Ty} (hf : τ_f.WellFormedL D Δ) (hs : ∀ τ' ∈ τs, τ'.WellFormedL D Δ)
    (hm : τ ∈ τ_f :: τs) : τ.WellFormedL D Δ := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf
  · exact hs τ hm

private theorem mem_cons_expand {τ_f τ : BC.Ty} {τs : List BC.Ty}
    (s : SymbolicId) (c : Bool) (hm : τ ∈ τ_f :: τs) :
    τ.expandFn s c ∈ τ_f.expandFn s c :: τs.map (BC.Ty.expandFn s c) := by
  simpa only [List.map_cons] using List.mem_map_of_mem (f := BC.Ty.expandFn s c) hm

section ClosedTargets

variable {D : BC.DeclCtx} {Δb : BC.TyVarCtx}

/-- Simplification of a shared subtyping from a closed source. -/
private theorem shr_left (hD : D.WellFormed) (s : SymbolicId) (c : Bool) {Γ : LftCtx}
    {a b : BC.Ty} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hca : a.Closed) :
    BC.SharedSubtype D Δb Γ (a.expandFn s c) (b.expandFn s c) :=
  h.expandRec hD s c ha hca

/-- Simplification of a shared subtyping towards a closed target. -/
private theorem shr_right (hD : D.WellFormed) (s : SymbolicId) (c : Bool) {Γ : LftCtx}
    {a b : BC.Ty} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hcb : b.Closed) :
    BC.SharedSubtype D Δb Γ (a.expandFn s c) (b.expandFn s c) :=
  h.expandRec hD s c ha ((h.closed_iff hD).mpr hcb)

/-- Simplification of a compatibility from a closed source. -/
private theorem compat_se (hD : D.WellFormed) (s : SymbolicId) (c : Bool) {a b : BC.Ty}
    (h : BC.Compat D a b) (ha : a.WellFormedL D Δb) (hca : a.Closed) :
    BC.Compat D (a.expandFn s c) (b.expandFn s c) := by
  have hb := (BC.Compat.wellFormedL_iff hD h hca).mp ha
  exact (BC.Ty.compat_expandRec s c a ha hca.toLCv).trans
    (h.trans (BC.Ty.compat_expandRec s c b hb ((h.closed_iff hD).mp hca).toLCv).symm)

/-- The view of a mutable loan. -/
private theorem mutLoan_view (hD : D.WellFormed) (s : SymbolicId) (c : Bool) {Γ : LftCtx}
    {β : Option BC.LftVar} {x τ : BC.Ty}
    (h : BC.SharedSubtype D Δb Γ (.mutLoan β x) τ) (hx : x.WellFormedL D Δb)
    (hcx : x.Closed) (hβ : BC.LftVar.ClosedIn [] β := by lc_opt) :
    BC.SharedSubtype D Δb Γ (.mutLoan β (x.expandFn s c)) (τ.expandFn s c) := by
  have hres := h.expandRec hD s c (BC.Ty.WellFormedL.mutLoan_iff.mpr hx) ⟨hβ, hcx⟩
  simpa only [BC.Ty.expandFn] using hres

/-- The view of a reserved borrow. -/
private theorem resBorrow_view (hD : D.WellFormed) (s : SymbolicId) (c : Bool) {Γ : LftCtx}
    {α β : Option BC.LftVar} {x f τ : BC.Ty}
    (h : BC.SharedSubtype D Δb Γ (.resBorrow α x β f) τ) (hτ : τ.WellFormedL D Δb)
    (hc : (BC.Ty.resBorrow α x β f).Closed) :
    BC.SharedSubtype D Δb Γ (.resBorrow α (x.expandFn s c) β (f.expandFn s c))
      (τ.expandFn s c) := by
  have hres := h.expandRec hD s c ((h.wellFormedL_iff hD hc).mpr hτ) hc
  simpa only [BC.Ty.expandFn] using hres

/-- The view of a reserved loan. -/
private theorem resLoan_view (hD : D.WellFormed) (s : SymbolicId) (c : Bool) {Γ : LftCtx}
    {α β : Option BC.LftVar} {p q x τ : BC.Ty}
    (h : BC.SharedSubtype D Δb Γ (.resLoan α p q β x) τ) (hτ : τ.WellFormedL D Δb)
    (hc : (BC.Ty.resLoan α p q β x).Closed) :
    BC.SharedSubtype D Δb Γ
      (.resLoan α (p.expandFn s c) (q.expandFn s c) β (x.expandFn s c)) (τ.expandFn s c) := by
  have hres := h.expandRec hD s c ((h.wellFormedL_iff hD hc).mpr hτ) hc
  simpa only [BC.Ty.expandFn] using hres

end ClosedTargets

private theorem closed_of_mem_cons {τ_f τ : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.Closed) (hs : ∀ τ' ∈ τs, τ'.Closed) (hm : τ ∈ τ_f :: τs) : τ.Closed := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf
  · exact hs τ hm

private theorem expandFn_deadMutBorrow (s : SymbolicId) (c : Bool) (α : Option Lifetime)
    (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v? : Option Value) :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).expandFn s c =
      .deadMutBorrow α (τ_p_0.expandFn s c) (τ_p.expandFn s c) (τ_c_0.expandFn s c)
        (τ_c.expandFn s c) (v?.map (Value.expandFn s c)) := by
  cases v? with
  | none => simp only [Value.expandFn, Option.map_none]
  | some w => simp only [Value.expandFn, Option.map_some]

private theorem expandFn_deadShrBorrow (s : SymbolicId) (c : Bool) (α : Option Lifetime)
    (τ₀ τ : BC.Ty) (v? : Option Value) :
    (Value.deadShrBorrow α τ₀ τ v?).expandFn s c =
      .deadShrBorrow α (τ₀.expandFn s c) (τ.expandFn s c) (v?.map (Value.expandFn s c)) := by
  cases v? with
  | none => simp only [Value.expandFn, Option.map_none]
  | some w => simp only [Value.expandFn, Option.map_some]

/-- Simplification of LLBCα-to-BC shared subtyping: every BC simplification
    step relates closed types (the source value is well formed). -/
private theorem SharedSubtypeVT.expand_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Ty}, Δ.types name = some τ → τ.symbolicIds = ∅)
    (s : SymbolicId) (c : Bool) {Γ : LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool} {Γv : LftCtx},
      v.WellFormed D Δ Γwf Αwf allowDead → τ.WellFormedL D Δ.toBC → τ.Closed →
      v.AllValidLifetimes Γv → v.GuardsAgree s c →
      SharedSubtypeVT D Δ Γ (v.expandFn s c) (τ.expandFn s c) := by
  have hτe := fun {τ : BC.Ty} (h : τ.WellFormedL D Δ.toBC) (hlc : τ.Closed) =>
    ((BC.Ty.compat_expandRec s c τ h hlc.toLCv).wellFormedL_iff hD
      (BC.Ty.ClosedIn.expandFn s c hlc)).mpr h
  induction h with
  | lit hv ht hs =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .lit rfl rfl hs
  | var hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .var rfl rfl hc
  | fnPtr hv hτ' hs =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      subst hτ'
      simp only [Value.AllValidLifetimes] at hav
      have hc0 := (hs.closed_iff hD).mpr hτc
      have hwfn := (hs.wellFormedL_iff hD hc0).mpr hτ
      have hres := shr_left hD s c hs hwfn hc0
      simp only [BC.Ty.expandFn] at hres ⊢
      simp only [Value.expandFn]
      exact .fnPtr rfl rfl hres
  | mutBorrow hv ht hge hc hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .mutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 (by lcv_close))
        (ih hw.2.2.2.1 hτ.2.2 (by lcv_close) hav.2.2.2.2 (hg.child (e := .deref) rfl))
  | cyclicMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .cyclicMutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 (by lcv_close))
        (shr_left hD s c hss hw.2.2.2.2.2.2.2.2.toL hw.2.2.2.2.2.2.2.2.closed)
  | pinnedMutBorrow hv ht hge hc hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .pinnedMutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 (by lcv_close))
        (ih hw.2.2.2.1 hτ.2.2 (by lcv_close) hav.2.2.2.2.2 (hg.child (e := .deref) rfl))
  | deadMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [BC.Ty.WellFormedL.mutBorrow_iff] at hτ
      have hw' := Value.WellFormed.deadMutBorrow_iff.mp hw
      rw [expandFn_deadMutBorrow]
      simp only [BC.Ty.expandFn]
      exact .deadMutBorrow rfl rfl hge
        (shr_right hD s c hc hτ.2.1 (by lcv_close))
        (shr_left hD s c hss hw'.2.2.2.2.2.2.1.toL hw'.2.2.2.2.2.2.1.closed)
  | shrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .shrBorrow rfl rfl hge
        (shr_left hD s c hss hw.2.2.1.toL hw.2.2.1.closed)
  | deadShrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      have hw' := Value.WellFormed.deadShrBorrow_iff.mp hw
      rw [expandFn_deadShrBorrow]
      simp only [BC.Ty.expandFn]
      exact .deadShrBorrow rfl rfl hge
        (shr_left hD s c hss hw'.2.2.2.1.toL hw'.2.2.2.1.closed)
  | mutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .mutLoan rfl hle (mem_cons_expand s c hmem)
        (mutLoan_view hD s c hss hvw (closed_of_mem_cons hw.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2 _x _hx).closed) hmem))
  | virtualMutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .virtualMutLoan rfl hle (mem_cons_expand s c hmem)
        (mutLoan_view hD s c hss hvw (closed_of_mem_cons hw.2.2.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).closed) hmem))
  | cyclicMutLoan hv hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .cyclicMutLoan rfl (mem_cons_expand s c hmem)
        (mutLoan_view hD s c hss hvw (closed_of_mem_cons hw.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2 _x _hx).closed) hmem))
  | fakeMutLoan hv ht hle hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.mutLoan_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .fakeMutLoan rfl rfl hle
        (ih hw hτ (by lcv_close) hav.2 (hg.child (e := .loan) rfl))
  | virtualMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .virtualMutLoanSkip rfl (ih hw.1 hτ (by lcv_close) hav.2.2.1 (hg.child (e := .loan) rfl))
  | fakeMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .fakeMutLoanSkip rfl (ih hw hτ (by lcv_close) hav.2 (hg.child (e := .loan) rfl))
  | shrLoan hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.shrLoan_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .shrLoan rfl rfl (ih hw.2 hτ (by lcv_close) hav.2 (hg.child (e := .loan) rfl))
  | resBorrow hv hle hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Ty.WellFormedL.resBorrow_iff] at hsrc
      simp only [Value.expandFn]
      exact .resBorrow rfl hle hge
        (mem_cons_expand s c hmem) (shr_right hD s c hc hsrc.2.2 (by lcv_close))
        (by simpa only [BC.LftVar.sanitize_bind_free] using (resBorrow_view hD s c hss hτ
          (by lcv_close)))
  | cyclicResBorrow hv ht hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.mutBorrow_iff] at hτ
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .cyclicResBorrow rfl rfl hge (mem_cons_expand s c hmem)
        (shr_right hD s c hc hτ.2.1 (by lcv_close))
        (shr_left hD s c hss hvw (closed_of_mem_cons hw.2.2.2.2.2.2.1.closed (fun _x _hx =>
            (hw.2.2.2.2.2.2.2 _x _hx).closed) hmem))
  | activatedResBorrow hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw.2.1
        (BC.Ty.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) (by lcv_close) hav.2.2.1
        (hg.child (e := .loan) rfl)
      simp only [BC.Ty.expandFn] at hih
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .activatedResBorrow rfl rfl hih
  | activatedResBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .activatedResBorrowSkip rfl (ih hw.2.1 hτ (by lcv_close) hav.2.2.1 (hg.child (e := .loan) rfl))
  | resBorrowRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      simp only [BC.Ty.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw
        (BC.Ty.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) (by lcv_close) hav hg
      simp only [BC.Ty.expandFn] at hih
      simp only [BC.Ty.expandFn]
      exact .resBorrowRight rfl hih
  | resLoan hv hge hle hc hin hmem hss ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Ty.WellFormedL.resLoan_iff] at hsrc
      simp only [Value.expandFn]
      exact .resLoan rfl hge hle
        (compat_se hD s c hc hw.2.2.2.2.2.2.2.2.2.1.toL hw.2.2.2.2.2.2.2.2.2.1.closed)
        (ih hw.2.2.2.1 hsrc.2.2.2.1 (by lcv_close) hav.2.2.2.2.1 (hg.child (e := .loan) rfl))
        (mem_cons_expand s c hmem)
        (by simpa only [BC.LftVar.sanitize_bind_free] using (resLoan_view hD s c hss hτ (by lcv_close)))
  | cyclicResLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).toL) hmem
      simp only [Value.expandFn]
      exact .cyclicResLoan rfl hle (mem_cons_expand s c hmem)
        (mutLoan_view hD s c hss hvw (closed_of_mem_cons hw.2.2.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2.2.2 _x _hx).closed) hmem))
  | activatedResLoan hv ht hdead hc hss hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.resLoan_iff] at hτ
      have hrl := BC.Ty.WellFormedL.resLoan_iff.mp hw.2.1.toL
      have hih := ih hw.2.2.1 (BC.Ty.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) (by lcv_close) hav.2.2.1
        (hg.child (e := .loan) rfl)
      simp only [BC.Ty.expandFn] at hih
      simp only [Value.expandFn, BC.Ty.expandFn]
      have hcl := BC.Ty.WellFormed.closed _ hw.2.1
      exact .activatedResLoan rfl rfl hdead (compat_se hD s c hc hrl.2.2.1 hcl.2.1)
        (shr_left hD s c hss hrl.2.2.2.1 hcl.2.2.1) hih
  | activatedResLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .activatedResLoanSkip rfl (ih hw.2.2.1 hτ (by lcv_close) hav.2.2.1 (hg.child (e := .loan) rfl))
  | resLoanDeadRight ht hdead hpc hcf hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      simp only [BC.Ty.WellFormedL.resLoan_iff] at hτ
      have hih := ih hw (BC.Ty.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) (by lcv_close) hav hg
      simp only [BC.Ty.expandFn] at hih
      simp only [BC.Ty.expandFn]
      exact .resLoanDeadRight rfl hdead (compat_se hD s c hpc hτ.2.2.1 hτc.2.1)
        (compat_se hD s c hcf hτ.2.2.2.1 hτc.2.2.1) hih
  | box hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.box_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .box rfl rfl (ih hw hτ (by lcv_close) hav (hg.child (e := .deref) rfl))
  | tuple hv ht hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      rename_i vs τs
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.tuple_iff] at hτ
      simp only [Value.expandFn, BC.Ty.expandFn]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ih i hi (hw.get i hi) (hτ _ (List.getElem_mem (by omega))) (by lcv_close) (hav.get i hi)
          (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
  | botBot hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      rename_i ow τ₀ τ_b
      simp only [BC.Ty.WellFormedL.bot_iff] at hτ
      have hc' := hc
      cases ow with
      | none =>
          simp only [Value.expandFn, BC.Ty.expandFn]
          exact .botBot rfl rfl hc'
      | some w =>
          simp only [Value.expandFn, BC.Ty.expandFn]
          exact .botBot rfl rfl hc'
  | botEnter hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .botEnter rfl (ih hw.2.2.1 hτ (by lcv_close) hav (hg.child (e := .bot) rfl))
  | deadMutBorrowEnter hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .deadMutBorrowEnter rfl (ih hw.2.2.2.2.2.2.2.2.2 hτ (by lcv_close) hav.2.2.2.2.2
        (hg.child (e := .bot) rfl))
  | deadShrBorrowEnter hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .deadShrBorrowEnter rfl (ih hw.2.2.2.2.2.2 hτ (by lcv_close) hav.2.2.2
        (hg.child (e := .bot) rfl))
  | mutBorrowDeadRight ht hd hct =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      have hct' := hct.expandFn s c (hw.weak hD) hτ (BC.Ty.ClosedIn.toLCv hτc) hg
      simp only [BC.Ty.expandFn] at hct' ⊢
      exact .mutBorrowDeadRight rfl hd hct'
  | shrBorrowDeadRight ht hd hct =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      have hct' := hct.expandFn s c (hw.weak hD) hτ (BC.Ty.ClosedIn.toLCv hτc) hg
      simp only [BC.Ty.expandFn] at hct' ⊢
      exact .shrBorrowDeadRight rfl hd hct'
  | bot ht hct =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      simp only [BC.Ty.WellFormedL.bot_iff] at hτ
      simp only [BC.Ty.expandFn]
      have hct' := hct.expand_left s c (hw.weak hD) hg
      unfold CompatType at hct'
      exact .bot rfl hct'
  | shrLoanLeft hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expandFn]
      exact .shrLoanLeft rfl (ih hw.2 hτ (by lcv_close) hav.2 (hg.child (e := .loan) rfl))
  | mutLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      simp only [BC.Ty.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Ty.expandFn]
      refine .mutLoanRight rfl ?_
      exact ih hw hτ (by lcv_close) hav hg
  | shrLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst ht
      simp only [BC.Ty.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Ty.expandFn]
      exact .shrLoanRight rfl (ih hw hτ (by lcv_close) hav hg)
  | adt hv ht hd hlenα hlenτ hc hn hex hf hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht; subst hf
      rename_i T T_d n cons αs ts αs' ts' vs φ
      simp only [BC.TypeDecl.subst_field_getElem] at hin ih
      rw [← BC.TypeDecl.length_fieldTypes (αs := αs') (τs := ts')] at hlen
      have hwv := hw
      obtain ⟨T_d₀, hd₀, hshape, hαs, hlen₀, hn₀, -, -, -, -, -, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => exact hav.2
        | some as => exact hav.2.2.2.2
      have htw' := (BC.Ty.WellFormedL.adt_iff.mp hτ).2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Ty.expandFn s c)).length =
            (ts'.map (BC.Ty.expandFn s c)).length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Ty.expandFn s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Ty.expandFn s c))[j]
              (ts'.map (BC.Ty.expandFn s c))[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            have hwj := htw _ (List.getElem_mem hj)
            exact (BC.Ty.compat_expandRec s c _ hwj.toL (wf_lcv hwj)).symm.trans
              (compat_se hD s c (hc j hj) hwj.toL hwj.closed)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            exact compat_se hD s c (hc j hj) ((htw _ (List.getElem_mem hj))).toL
              (htw _ (List.getElem_mem hj)).closed
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandFn, BC.Ty.expandFn]
      refine .adtOld rfl rfl hd (by simpa using hlenα) hl hargs hn hex rfl ?_ ?_
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · intro k hk hk'
        simp only [List.length_map] at hk
        have hk₀ : k < (T_d.fieldTypes n αs' ts').length := by omega
        have hfw := BC.TypeDecl.fieldTypes_wellFormedL hD hd hτ k hk₀
        have hih := ih k hk (hvs.get k hk) hfw (by lcv_close) (hvv.get k hk) (hgv k hk)
        have hwk := Value.WellFormed.expandFn hD hsym s c (hvs.get k hk) (hvv.get k hk) (hgv k hk)
        have hts'C : ∀ τ ∈ ts', τ.Closed := BC.Tys.LC_iff.mp hτc.2
        have hfsub := fun Γ₀ => BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hτ hts'C
          hn k hk₀ Γ₀ ∅
        have hfC := BC.TypeDecl.fieldTypes_getElem_closed hD hd hτc.2 k hk₀
        simpa only [List.getElem_map] using SharedSubtypeVT.trans hD hwk hih
          ((hfsub _).toSharedRec)
  | folded hv hne hs =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv
      have hc0 := (hs.closed_iff hD).mpr hτc
      have hwfn := (hs.wellFormedL_iff hD hc0).mpr hτ
      have hres := shr_left hD s c hs hwfn hc0
      simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      exact .folded rfl hne hres
  | cons hv ht hlenτ hc hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      rename_i T n cons αs ts ts' vs μs φ
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => exact hav.2
        | some as => exact hav.2.2.2.2
      have hμw := (BC.Ty.WellFormedL.cons_iff.mp hτ).2.2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Ty.expandFn s c)).length =
            ts'.length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Ty.expandFn s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Ty.expandFn s c))[j]
              ts'[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte]
            exact ⟨hlenτ, fun j hj => hc j hj⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            have hwj := htw _ (List.getElem_mem hj)
            exact (BC.Ty.compat_expandRec s c _ hwj.toL (wf_lcv hwj)).trans (hc j hj)
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandFn, BC.Ty.expandFn]
      refine .cons rfl rfl hl hargs
        (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (hvs.get k hk) (hμw _ (List.getElem_mem (by omega))) (by lcv_close) (hvv.get k hk) (hgv k hk)
  | variants hv hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm ih =>
      intro Γwf Αwf allowDead Γv hw hτw hτc hav hg
      subst hv; subst hτ; subst hσ
      rename_i T T_d n τs τs' vs V V' μs
      simp only [Value.WellFormed] at hw
      obtain ⟨-, -, hvs⟩ := hw
      simp only [Value.AllValidLifetimes] at hav
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hVw := (BC.Ty.WellFormedL.variants_iff.mp hτw).2.2
      have hVc : ∀ υs, some υs ∈ V' → ∀ υ ∈ υs, υ.Closed := by
        simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hτc
        exact BC.Variants.LC_iff.mp hτc.2
      simp only [Value.expandFn]
      rw [BC.Ty.expandFn_variants]
      refine .variants rfl rfl hd hlenτ hcompat (by simpa using hV')
        (by rw [BC.Variants.lookup_map_optMap, hlk]; rfl) (by simpa using hlen) ?_ rfl ?_ ?_
      · intro k hk
        simp only [List.length_map] at hk
        have hmem := BC.Variants.lookup_mem hlk
        simpa only [List.getElem_map] using
          ih k hk (hvs.get k hk) (hVw μs hmem _ (List.getElem_mem (by omega)))
            (hVc μs hmem _ (List.getElem_mem (by omega))) (hav.1.get k hk) (hgv k hk)
      · intro m μs' h
        obtain ⟨μs₀, hμ₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simpa only [List.length_map] using hlenm m μs₀ ⟨h.1, hμ₀⟩
      · intro m μs' h l hl hl'
        obtain ⟨μs₀, hμ₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simp only [List.length_map] at hl
        have hmem := BC.Variants.lookup_mem hμ₀
        have hwl := hVw μs₀ hmem _ (List.getElem_mem hl)
        have hcl := hVc μs₀ hmem _ (List.getElem_mem hl)
        simpa only [List.getElem_map] using (hcm m μs₀ ⟨h.1, hμ₀⟩ l hl hl').trans
          (BC.Ty.compat_expandRec s c _ hwl (BC.Ty.ClosedIn.toLCv hcl)).symm
  | consVariants hv hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm ih =>
      intro Γwf Αwf allowDead Γv hw hτw hτc hav hg
      subst hv; subst hτ; subst hσ
      rename_i T T_d n cons αs τs τs' vs V' μs φ
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, htw⟩ := hw
      have hvv : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => exact hav.2
        | some as => exact hav.2.2.2.2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hVw := (BC.Ty.WellFormedL.variants_iff.mp hτw).2.2
      have hVc : ∀ υs, some υs ∈ V' → ∀ υ ∈ υs, υ.Closed := by
        simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hτc
        exact BC.Variants.LC_iff.mp hτc.2
      have hargs : ∃ (hl : (if cons then τs else τs.map (BC.Ty.expandFn s c)).length =
            τs'.length),
          ∀ j (hj : j < (if cons then τs else τs.map (BC.Ty.expandFn s c)).length),
            BC.Compat D (if cons then τs else τs.map (BC.Ty.expandFn s c))[j] τs'[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte]
            exact ⟨hlenτ, fun j hj => hcompat j hj⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            have hwj := htw _ (List.getElem_mem hj)
            exact (BC.Ty.compat_expandRec s c _ hwj.toL (wf_lcv hwj)).trans (hcompat j hj)
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandFn]
      rw [BC.Ty.expandFn_variants]
      refine .consVariants rfl rfl hd hl hargs (by simpa using hV')
        (by rw [BC.Variants.lookup_map_optMap, hlk]; rfl) (by simpa using hlen) ?_ rfl ?_ ?_
      · intro k hk
        simp only [List.length_map] at hk
        have hmem := BC.Variants.lookup_mem hlk
        simpa only [List.getElem_map] using
          ih k hk (hvs.get k hk) (hVw μs hmem _ (List.getElem_mem (by omega)))
            (hVc μs hmem _ (List.getElem_mem (by omega))) (hvv.get k hk) (hgv k hk)
      · intro m μs' h
        obtain ⟨μs₀, hμ₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simpa only [List.length_map] using hlenm m μs₀ ⟨h.1, hμ₀⟩
      · intro m μs' h l hl hl'
        obtain ⟨μs₀, hμ₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simp only [List.length_map] at hl
        have hmem := BC.Variants.lookup_mem hμ₀
        have hwl := hVw μs₀ hmem _ (List.getElem_mem hl)
        have hcl := hVc μs₀ hmem _ (List.getElem_mem hl)
        simpa only [List.getElem_map] using (hcm m μs₀ ⟨h.1, hμ₀⟩ l hl hl').trans
          (BC.Ty.compat_expandRec s c _ hwl (BC.Ty.ClosedIn.toLCv hcl)).symm
  | variantsAdt hv hτ hd hlenα hlenτ hcompat hn hex hσ hlen hfields ih =>
      intro Γwf Αwf allowDead Γv hw hτw hτc hav hg
      subst hv; subst hτ; subst hσ
      rename_i T T_d n τs V αs' τs' vs
      simp only [BC.TypeDecl.subst_field_getElem] at hfields ih
      rw [← BC.TypeDecl.length_fieldTypes (αs := αs') (τs := τs')] at hlen
      simp only [Value.WellFormed] at hw
      obtain ⟨-, ⟨T_d₀, -, -, hV, -⟩, hvs⟩ := hw
      simp only [Value.AllValidLifetimes] at hav
      have htw := (BC.Ty.WellFormed.variants_inv hV).1
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      simp only [Value.expandFn, BC.Ty.expandFn]
      refine SharedSubtypeVT.variantsAdtOld rfl rfl hd hlenα (by simpa using hlenτ) ?_ hn hex rfl
        ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        have hwj := htw _ (List.getElem_mem hj)
        exact (BC.Ty.compat_expandRec s c _ hwj.toL (wf_lcv hwj)).symm.trans
          (compat_se hD s c (hcompat j hj) hwj.toL hwj.closed)
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · intro k hk hk'
        simp only [List.length_map] at hk
        have hk₀ : k < (T_d.fieldTypes n αs' τs').length := by omega
        have hfw := BC.TypeDecl.fieldTypes_wellFormedL hD hd hτw k hk₀
        have hih := ih k hk (hvs.get k hk) hfw (by lcv_close) (hav.1.get k hk) (hgv k hk)
        have hwk := Value.WellFormed.expandFn hD hsym s c (hvs.get k hk) (hav.1.get k hk)
          (hgv k hk)
        have hts'C : ∀ τ ∈ τs', τ.Closed := BC.Tys.LC_iff.mp hτc.2
        have hfsub := fun Γ₀ => BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hτw hts'C
          hn k hk₀ Γ₀ ∅
        have hfC := BC.TypeDecl.fieldTypes_getElem_closed hD hd hτc.2 k hk₀
        simpa only [List.getElem_map] using SharedSubtypeVT.trans hD hwk hih
          ((hfsub _).toSharedRec)
  | variantsCons hv hτ hlenτ hcompat hlen hfields ih =>
      intro Γwf Αwf allowDead Γv hw hτw hτc hav hg
      subst hv; subst hτ
      rename_i T n τs τs' V vs μs
      simp only [Value.WellFormed] at hw
      obtain ⟨-, -, hvs⟩ := hw
      simp only [Value.AllValidLifetimes] at hav
      have hμw := (BC.Ty.WellFormedL.cons_iff.mp hτw).2.2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      simp only [Value.expandFn, BC.Ty.expandFn]
      refine .variantsCons rfl rfl hlenτ hcompat (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (hvs.get k hk) (hμw _ (List.getElem_mem (by omega))) (by lcv_close)
          (hav.1.get k hk) (hgv k hk)
  | symbolicElim hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .symbolicElim rfl rfl hin
  | symbolicSubtype hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .symbolicSubtype rfl rfl hin
  | ifThenElseTrue hv ht hin hss ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      rename_i w τ_i_0 τ₀ τ'₀ τ'₁ s'
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.ifThenElse_iff] at hτ
      have hih := ih hw.1 hτ.2.1 (by lcv_close) hav.1 (hg.child (e := .ifThenElse) rfl)
      by_cases hs : s = s'
      · subst s'
        have hb : true = c := hg (.base rfl rfl)
        subst hb
        simpa only [Value.expandFn, BC.Ty.expandFn, ↓reduceIte] using hih
      · simp only [Value.expandFn, BC.Ty.expandFn, hs, ↓reduceIte]
        exact .ifThenElseTrue rfl rfl hih (shr_left hD s c hss hw.2.2.2.2.toL hw.2.2.2.2.closed)
  | ifThenElseFalse hv ht hss hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hτc hav hg
      subst hv; subst ht
      rename_i w τ_i_0 τ₀ τ'₀ τ'₁ s'
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Ty.WellFormedL.ifThenElse_iff] at hτ
      have hih := ih hw.1 hτ.2.2 (by lcv_close) hav.1 (hg.child (e := .ifThenElse) rfl)
      by_cases hs : s = s'
      · subst s'
        have hb : false = c := hg (.base rfl rfl)
        subst hb
        simpa only [Value.expandFn, BC.Ty.expandFn, ↓reduceIte, Bool.false_eq_true]
          using hih
      · simp only [Value.expandFn, BC.Ty.expandFn, hs, ↓reduceIte]
        exact .ifThenElseFalse rfl rfl (shr_left hD s c hss hw.2.2.2.2.toL hw.2.2.2.2.closed) hih

/-- **Simplification preserves LLBCα-to-BC shared subtyping** from well-formed
    values with valid lifetimes whose conditionals on the guard select the
    simplified branch. -/
theorem SharedSubtypeVT.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Ty}, Δ.types name = some τ → τ.symbolicIds = ∅)
    (s : SymbolicId) (c : Bool) {Γ : LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {Γv : LftCtx} (hw : v.WellFormed D Δ Γwf Αwf allowDead) (hτ : τ.WellFormedL D Δ.toBC)
    (hav : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    SharedSubtypeVT D Δ Γ (v.expandFn s c) (τ.expandFn s c) :=
  SharedSubtypeVT.expand_closed hD hsym s c h hw hτ (h.closed hD hw) hav hg

end BorrowCheck.LLBCA

end
