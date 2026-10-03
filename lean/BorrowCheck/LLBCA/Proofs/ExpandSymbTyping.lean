/-
  LLBCα typing judgements are preserved by conditional expansion
  (`Value.expandSymb`) when every conditional on the guard selects the
  expanded branch (doc/Proofs/llbca.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.LLBCA.Proofs.ExpandSymb
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExpandSymbSubtyping
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Value.GuardsAgree.child {s : SymbolId} {c : Bool} {v w : Value} {e : PathElem}
    (h : v.GuardsAgree s c) (hc : v.childAt e = some w) : w.GuardsAgree s c :=
  fun hr => h (Read.cons_iff.mpr ⟨w, hc, hr⟩)

theorem latestFuture_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

theorem latestFuture_compat {D : BC.DeclCtx} {τ τ_f : BC.Value} {τs : List BC.Value}
    (hf : BC.Compat D τ τ_f) (hs : ∀ τ' ∈ τs, BC.Compat D τ_f τ') :
    BC.Compat D τ (latestFuture τ_f τs) := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hf.trans (hs _ hm)

/-- **Expansion preserves LLBCα forgettability.** -/
theorem Forgettable.expandSymb {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hf : Forgettable D Δ Γ Α inside v) (hw : v.WeakWellFormed D Δ)
    (hg : v.GuardsAgree s c) :
    Forgettable D Δ Γ Α inside (v.expandSymb s c) := by
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value},
      sizeOf v < n → Forgettable D Δ Γ Α inside v → v.WeakWellFormed D Δ →
      v.GuardsAgree s c → Forgettable D Δ Γ Α inside (v.expandSymb s c) := by
    intro m
    induction m with
    | zero => intro Γ Α inside v hsz; omega
    | succ m ih =>
      intro Γ Α inside v hsz hf hw hg
      cases hf with
      | var he hforget =>
          subst he
          simp only [Value.expandSymb]
          exact .var rfl hforget
      | lit he =>
          subst he
          simp only [Value.expandSymb]
          exact .lit rfl
      | deadMutBorrow he hbc =>
          subst he
          rename_i β p q ow
          have hwf : (BC.Value.mutBorrow β p q).WellFormed D Δ.toBC := by
            cases ow with
            | none =>
                simp only [Value.WeakWellFormed] at hw
                exact BC.Value.WellFormed.mutBorrow_iff.mpr hw
            | some w =>
                simp only [Value.WeakWellFormed] at hw
                exact BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.2.1, hw.2.2.2.2⟩
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          cases ow with
          | none =>
              simp only [Value.expandSymb]
              exact .deadMutBorrow rfl hbc'
          | some w =>
              simp only [Value.expandSymb]
              exact .deadMutBorrow rfl hbc'
      | mutLoan he hbc =>
          subst he
          rename_i vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1 (fun τ hτ => (hw.2 τ hτ).1))
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .mutLoan rfl hbc'
      | cyclicMutLoan he hbc =>
          subst he
          rename_i vis ℓ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan β (latestFuture f ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1 (fun τ hτ => (hw.2 τ hτ).1))
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .cyclicMutLoan rfl hbc'
      | cyclicMutBorrow he hsub hbc =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandSymb]
          exact .cyclicMutBorrow rfl (hsub.expandSymb hD s c hw.2.2.2.2)
            (hbc.expandSymb hD s c hw.2.2.2.2)
      | virtualMutLoan he hbc hin =>
          subst he
          rename_i w β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.1 (fun τ hτ => (hw.2.2.2 τ hτ).1))
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .virtualMutLoan rfl hbc'
            (ih (by simp at hsz; omega) hin hw.1 (hg.child (e := .loan) rfl))
      | fakeMutLoan he hdead hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandSymb]
          exact .fakeMutLoan rfl hdead (ih (by simp at hsz; omega) hin hw (hg.child (e := .loan) rfl))
      | shrLoan he hvis hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandSymb]
          exact .shrLoan rfl hvis (ih (by simp at hsz; omega) hin hw (hg.child (e := .loan) rfl))
      | shrBorrow he =>
          subst he
          simp only [Value.expandSymb]
          exact .shrBorrow rfl
      | deadShrBorrow he =>
          subst he
          rename_i β τ ow
          cases ow with
          | none =>
              simp only [Value.expandSymb]
              exact .deadShrBorrow rfl
          | some w =>
              simp only [Value.expandSymb]
              exact .deadShrBorrow rfl
      | resBorrow he hbc =>
          subst he
          rename_i res ℓ α₀ α β₀ β p f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1.symm (fun τ hτ => (hw.2.2.2 τ hτ).2),
                hw.2.2.1, latestFuture_wellFormed hw.2.1 (fun τ hτ => (hw.2.2.2 τ hτ).1)⟩
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .resBorrow rfl hbc'
      | activatedResBorrow he hbc hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          have hbc' := hbc.expandSymb hD s c hw.1
          simp only [BC.Value.expandSymb] at hbc'
          simp only [Value.expandSymb]
          exact .activatedResBorrow rfl hbc'
            (ih (by simp at hsz; omega) hin hw.2.1 (hg.child (e := .loan) rfl))
      | cyclicResBorrow he hbc =>
          subst he
          rename_i ℓ β₀ β f p ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1 (fun τ hτ => (hw.2.2.2 τ hτ).2),
                hw.2.1, latestFuture_wellFormed hw.2.2.1 (fun τ hτ => (hw.2.2.2 τ hτ).1)⟩
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .cyclicResBorrow rfl hbc'
      | resLoan he hsub hin hbc =>
          subst he
          rename_i w res vis ℓ α₀ β₀ α β p f ts
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hsub' := hsub.expandSymb hD s c hw.1.toBC
          rw [← Value.toBC_expandSymb s c w hgw] at hsub'
          have hwf : (BC.Value.mutLoan β (latestFuture f ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.2.2.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).1))
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .resLoan rfl hsub' (ih (by simp at hsz; omega) hin hw.1 hgw) hbc'
      | activatedResLoan he hbc hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          have hbc' := hbc.expandSymb hD s c hw.1
          simp only [BC.Value.expandSymb] at hbc'
          simp only [Value.expandSymb]
          exact .activatedResLoan rfl hbc'
            (ih (by simp at hsz; omega) hin hw.2.1 (hg.child (e := .loan) rfl))
      | cyclicResLoan he hbc =>
          subst he
          rename_i w vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.1 (fun τ hτ => (hw.2.2 τ hτ).1))
          have hbc' := hbc.expandSymb hD s c hwf
          simp only [BC.Value.expandSymb] at hbc'
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hbc'
          simp only [Value.expandSymb]
          exact .cyclicResLoan rfl hbc'
      | box he hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandSymb]
          exact .box rfl (ih (by simp at hsz; omega) hin hw (hg.child (e := .deref) rfl))
      | bot he =>
          subst he
          rename_i ow τ
          cases ow with
          | none =>
              simp only [Value.expandSymb]
              exact .bot rfl
          | some w =>
              simp only [Value.expandSymb]
              exact .bot rfl
      | tuple he hin =>
          subst he
          rename_i vs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandSymb]
          refine .tuple rfl ?_
          intro i hi
          simp only [List.length_map] at hi
          have hwi : vs[i].WeakWellFormed D Δ := hw.mem (List.getElem_mem hi)
          have hlt : sizeOf vs[i] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simpa only [List.getElem_map] using
            ih (by simp only [Value.tuple.sizeOf_spec] at hsz; omega) (hin i hi) hwi
              (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
      | mutBorrow he hsub hin =>
          subst he
          rename_i w ℓ β₀ β p
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          have hsub' := hsub.expandSymb hD s c hw.2.1.toBC
          rw [← Value.toBC_expandSymb s c w hgw] at hsub'
          simp only [Value.expandSymb]
          exact .mutBorrow rfl hsub' (ih (by simp at hsz; omega) hin hw.2.1 hgw)
      | adt he hd hshape hlenτ hn hlenvs hfold hin =>
          subst he
          rename_i T T_d n cons αs ts vs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandSymb]
          refine .adt rfl hd hshape ?_ hn (by simpa only [List.length_map] using hlenvs) ?_ ?_
          · cases cons with
            | true => simpa only [↓reduceIte] using hlenτ
            | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hlenτ
          · intro hcons
            subst hcons
            obtain ⟨αs', hαs, hlen, hbc⟩ := hfold rfl
            have hwf : (BC.Value.adt T αs' ts).WellFormed D Δ.toBC :=
              BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, hlen, hlenτ⟩, hw.2.2⟩
            have hbc' := hbc.expandSymb hD s c hwf
            simp only [BC.Value.expandSymb] at hbc'
            exact ⟨αs', hαs, hlen, by simpa only [Bool.false_eq_true, ↓reduceIte] using hbc'⟩
          · intro k hk
            simp only [List.length_map] at hk
            have hwk : vs[k].WeakWellFormed D Δ := hw.2.1.mem (List.getElem_mem hk)
            have hlt : sizeOf vs[k] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hk)
            simpa only [List.getElem_map] using
              ih (by simp only [Value.adt.sizeOf_spec] at hsz; omega) (hin k hk) hwk
                (hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
      | ifThenElse he hin hbc =>
          subst he
          rename_i w s' b τ
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expandSymb, ↓reduceIte] using ih (by simp at hsz; omega) hin hw.1 hgw
          · simp only [Value.expandSymb, hs, ↓reduceIte]
            exact .ifThenElse rfl (ih (by simp at hsz; omega) hin hw.1 hgw) (hbc.expandSymb hD s c hw.2.1)
  exact key _ (Nat.lt_succ_self _) hf hw hg

theorem subtypeSequence.expandSymb {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} :
    ∀ {τ : BC.Value} {τs : List BC.Value}, τ.WellFormed D Δ.toBC →
      (∀ τ' ∈ τs, τ'.WellFormed D Δ.toBC) → subtypeSequence D Δ Γ Α τ τs →
      subtypeSequence D Δ Γ Α (τ.expandSymb s c) (τs.map (BC.Value.expandSymb s c))
  | _, [], _, _, _ => trivial
  | τ, τ' :: τs, hw, hws, h => by
      simp only [subtypeSequence, List.map_cons] at h ⊢
      exact ⟨h.1.expandSymb hD s c hw,
        subtypeSequence.expandSymb hD s c (hws τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hws τ'' (List.mem_cons_of_mem _ h'')) h.2⟩

theorem HasType.expandSymb {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hg : v.GuardsAgree s c) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α (v.expandSymb s c) (τ.expandSymb s c) := by
  unfold HasType at h ⊢
  rw [Value.toBC_expandSymb s c v hg]
  exact h.expandSymb hD s c hw.toBC

theorem CompatType.expandSymb {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hτ : τ.WellFormed D Δ.toBC) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expandSymb s c) (τ.expandSymb s c) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expandSymb s c v hg]
  exact BC.Compat.expandSymb s c hw.toBC hτ h

theorem CompatType.expandSymb_left {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expandSymb s c) τ := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expandSymb s c v hg]
  exact (BC.Value.compat_expandSymb s c _ hw.toBC).trans h

private theorem forall_wf_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (s : SymbolId) (c : Bool)
    (hD : D.WellFormed) {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ τ ∈ τs.map (BC.Value.expandSymb s c), τ.WellFormed D Δ := by
  intro τ hτ
  obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
  exact (h τ₀ h₀).expandSymb hD s c

/-- **Expansion preserves local well-formedness** of values whose conditionals
    on the guard select the expanded branch. Type-variable concretizations are
    symbol free, hence unchanged. -/
theorem Value.WellFormed.expandSymb {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) (hg : v.GuardsAgree s c) :
    (v.expandSymb s c).WellFormed D Δ Γ Α allowDead := by
  have hτ := fun {τ : BC.Value} (h : τ.WellFormed D Δ.toBC) => h.expandSymb hD s c
  have key : ∀ m : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      sizeOf v < m → v.WellFormed D Δ Γ Α allowDead → v.GuardsAgree s c →
      (v.expandSymb s c).WellFormed D Δ Γ Α allowDead := by
    intro m
    induction m with
    | zero => intro Γ Α allowDead v hsz; omega
    | succ m ih =>
      intro Γ Α allowDead v hsz hw hg
      have hlist : ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value},
          (∀ w ∈ vs, sizeOf w < m) → (∀ w ∈ vs, w.GuardsAgree s c) →
          Values.WellFormed D Δ Γ Α vs allowDead →
          Values.WellFormed D Δ Γ Α (vs.map (Value.expandSymb s c)) allowDead := by
        intro Γ Α allowDead vs hsz' hg' hws
        induction vs with
        | nil => trivial
        | cons w ws ihs =>
            simp only [Values.WellFormed, List.map_cons] at hws ⊢
            exact ⟨ih (hsz' w (List.mem_cons_self ..)) hws.1 (hg' w (List.mem_cons_self ..)),
              ihs (fun u hu => hsz' u (List.mem_cons_of_mem _ hu))
                (fun u hu => hg' u (List.mem_cons_of_mem _ hu)) hws.2⟩
      cases v with
      | lit q lv =>
          simp only [Value.expandSymb]
          exact hw
      | var name w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨τ, hty, hww, hht, hfz, hτw, hforget⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .var) rfl
          have hweak := hww.weak hD
          have hfix : τ.expandSymb s c = τ :=
            BC.Value.expandSymb_eq_self s c τ (by rw [hsym hty]; exact Finset.notMem_empty s)
          simp only [Value.expandSymb, Value.WellFormed]
          refine ⟨τ, hty, ih (by simp at hsz; omega) hww hgw, ?_,
            Value.Frozen.expandSymb s c w hfz, hτw, ?_⟩
          · simpa only [hfix] using HasType.expandSymb hD s c hweak hgw hht
          · intro hforg
            exact (hforget hforg).expandSymb hD s c hweak hgw
      | tuple vs =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          refine hlist ?_ ?_ hw
          · intro w hm
            have := List.sizeOf_lt_of_mem hm
            simp at hsz
            omega
          · intro w hm
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
            exact hg.child (e := .field i) (by simp only [Value.childAt, hi])
      | mutLoan vis ℓ α₀ α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandSymb hD s c hw.2.2.2.1 hw.2.2.2.2 hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | mutBorrow ℓ α₀ α p w =>
          simp only [Value.WellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hw.1, hw.2.1.expandSymb s c (hw.2.2.1.weak hD) hw.2.2.2 hgw,
            ih (by simp at hsz; omega) hw.2.2.1 hgw, hτ hw.2.2.2⟩
      | deadMutBorrow α p q ow =>
          cases ow with
          | none =>
              simp only [Value.WellFormed] at hw
              simp only [Value.expandSymb, Value.WellFormed]
              exact ⟨BC.Compat.expandSymb s c hw.2.2.1 hw.2.2.2 hw.1, hw.2.1, hτ hw.2.2.1,
                hτ hw.2.2.2⟩
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hcp, hdead, hht, hforg, hww, hpw, hqw⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              have hht' := HasType.expandSymb hD s c hweak hgw hht
              simp only [BC.Value.expandSymb] at hht'
              simp only [Value.expandSymb, Value.WellFormed]
              exact ⟨BC.Compat.expandSymb s c hpw hqw hcp, hdead, hht',
                hforg.expandSymb hD s c hweak hgw, ih (by simp at hsz; omega) hww hgw,
                hτ hpw, hτ hqw⟩
      | cyclicMutLoan vis ℓ α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hw.1, subtypeSequence.expandSymb hD s c hw.2.2.1 hw.2.2.2 hw.2.1,
            hτ hw.2.2.1, forall_wf_map s c hD hw.2.2.2⟩
      | cyclicMutBorrow ℓ β p q w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hcp, hdead, hht, hww, hpw, hqw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .cycle) rfl
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨BC.Compat.expandSymb s c hpw hqw hcp, hdead,
            HasType.expandSymb hD s c (hww.weak hD) hgw hht,
            ih (by simp at hsz; omega) hww hgw, hτ hpw, hτ hqw⟩
      | virtualMutLoan α₀ α w f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, hle, hht, hseq, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨ih (by simp at hsz; omega) hww hgw, hle, HasType.expandSymb hD s c hweak hgw hht,
            subtypeSequence.expandSymb hD s c hfw htw hseq,
            hforg.expandSymb hD s c hweak hgw, hτ hfw, forall_wf_map s c hD htw⟩
      | fakeMutLoan α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          exact ih (by simp at hsz; omega) hw (hg.child (e := .loan) rfl)
      | shrLoan vis ℓ α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hw.1, ih (by simp at hsz; omega) hw.2 (hg.child (e := .loan) rfl)⟩
      | shrBorrow ℓ P α₀ τ₀ α τ =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hw.1, hw.2.1.expandSymb hD s c hw.2.2.1, hτ hw.2.2.1, hτ hw.2.2.2⟩
      | deadShrBorrow α τ ow =>
          cases ow with
          | none =>
              simp only [Value.WellFormed] at hw
              simp only [Value.expandSymb, Value.WellFormed]
              exact ⟨hw.1, hτ hw.2⟩
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hdead, hct, hforg, hww, htw⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              have hct' := hct.expandSymb s c hweak
                (BC.Value.WellFormed.shrBorrow_iff.mpr htw) hgw
              simp only [BC.Value.expandSymb] at hct'
              simp only [Value.expandSymb, Value.WellFormed]
              exact ⟨hdead, hct', hforg.expandSymb hD s c hweak hgw,
                ih (by simp at hsz; omega) hww hgw, hτ htw⟩
      | resBorrow res ℓ α₀ α p ts β₀ β f =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, h₄, hseq, hcl, hpw, hfw, htw⟩ := hw
          have hlw := latestFuture_wellFormed hpw htw
          have hcl' := BC.Compat.expandSymb s c hlw hfw hcl
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hcl'
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨h₁, h₂, h₃, h₄, subtypeSequence.expandSymb hD s c hpw htw hseq, hcl',
            hτ hpw, hτ hfw, forall_wf_map s c hD htw⟩
      | activatedResBorrow α p β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hrb, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hht' := HasType.expandSymb hD s c (hww.weak hD) hgw hht
          have hrb' := hτ hrb
          simp only [BC.Value.expandSymb] at hht' hrb'
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hrb', ih (by simp at hsz; omega) hww hgw, hht'⟩
      | cyclicResBorrow ℓ β₀ β f p ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, hcl, hseq, hfw, hpw, htw⟩ := hw
          have hlw := latestFuture_wellFormed hpw htw
          have hcl' := BC.Compat.expandSymb s c hfw hlw hcl
          rw [← latestFuture_map (BC.Value.expandSymb s c)] at hcl'
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨h₁, hcl', subtypeSequence.expandSymb hD s c hpw htw hseq,
            hτ hfw, hτ hpw, forall_wf_map s c hD htw⟩
      | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, hww, hct, hpf, hseq, hres, hvis, hpw, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.expandSymb, Value.WellFormed]
          refine ⟨h₁, h₂, h₃, ih (by simp at hsz; omega) hww hgw,
            hct.expandSymb s c hweak hpw hgw, BC.Compat.expandSymb s c hpw hfw hpf,
            subtypeSequence.expandSymb hD s c hfw htw hseq, ?_, hvis, hτ hpw, hτ hfw,
            forall_wf_map s c hD htw⟩
          intro hr
          obtain ⟨hd, hht, hforg⟩ := hres hr
          exact ⟨hd, HasType.expandSymb hD s c hweak hgw hht, hforg.expandSymb hD s c hweak hgw⟩
      | activatedResLoan α p q β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hdead, hrl, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hht' := HasType.expandSymb hD s c (hww.weak hD) hgw hht
          have hrl' := hτ hrl
          simp only [BC.Value.expandSymb] at hht' hrl'
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hdead, hrl', ih (by simp at hsz; omega) hww hgw, hht'⟩
      | cyclicResLoan vis ℓ β₀ β f ts w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hvis, hseq, hww, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.expandSymb, Value.WellFormed]
          exact ⟨hle, hvis, subtypeSequence.expandSymb hD s c hfw htw hseq,
            ih (by simp at hsz; omega) hww hgw, hforg.expandSymb hD s c (hww.weak hD) hgw,
            hτ hfw, forall_wf_map s c hD htw⟩
      | box w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, Value.WellFormed]
          exact ih (by simp at hsz; omega) hw (hg.child (e := .deref) rfl)
      | adt T n cons αs ts vs =>
          simp only [Value.WellFormed] at hw
          obtain ⟨⟨T_d, hd, hshape, hαs, hlen, hn, hfields⟩, hvs, htw⟩ := hw
          have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
            hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
          have hvs' : Values.WellFormed D Δ Γ Α (vs.map (Value.expandSymb s c)) allowDead := by
            refine hlist ?_ ?_ hvs
            · intro w hm
              have := List.sizeOf_lt_of_mem hm
              simp at hsz
              omega
            · intro w hm
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
              exact hgv k hk
          have hweak : ∀ k (hk : k < vs.length), vs[k].WeakWellFormed D Δ :=
            fun k hk => (hvs.get k hk).weak hD
          simp only [Value.expandSymb, Value.WellFormed]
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
                  (hc k hk hk').expandSymb_left s c (hweak k hk) (hgv k hk)
              · intro hf
                cases hf
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨as, rfl⟩ : ∃ as, αs = some as := by
                cases αs with
                | none => exact absurd (hshape.mpr rfl) (by simp)
                | some as => exact ⟨as, rfl⟩
              have hadt : (BC.Value.adt T as ts).WellFormed D Δ.toBC :=
                BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, (hαs as rfl).symm, hlen.symm⟩, htw⟩
              refine ⟨⟨T_d, hd, by simp, hαs,
                by simpa only [List.length_map] using hlen, hn, ?_⟩,
                hvs', forall_wf_map s c hD htw⟩
              intro τf hτf
              simp only [Option.getD_some] at hτf ⊢
              subst hτf
              obtain ⟨hl, hc, hh⟩ := hfields _ rfl
              simp only [Option.getD_some] at hl hc hh
              have hlf : (T_d.fieldTypes n as (ts.map (BC.Value.expandSymb s c))).length =
                  (T_d.fieldTypes n as ts).length := by
                simp only [BC.TypeDecl.fieldTypes, List.length_map]
              refine ⟨by simpa only [List.length_map, hlf] using hl, ?_, ?_⟩
              · intro k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypes n as ts).length := by omega
                have hfw := BC.TypeDecl.fieldTypes_wellFormed hD hd hadt k hk₀
                have hsub := (BC.TypeDecl.fieldTypes_expandSymb_subtypes hD s c hd hadt hn k hk₀
                  Γ Α).1
                have hcomp := hsub.toCompat hD (hfw.expandSymb hD s c)
                have hct := (hc k hk hk₀).expandSymb s c (hweak k hk) hfw (hgv k hk)
                unfold CompatType at hct ⊢
                simpa only [List.getElem_map] using hct.trans hcomp
              · intro _ k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypes n as ts).length := by omega
                have hsub := (BC.TypeDecl.fieldTypes_expandSymb_subtypes hD s c hd hadt hn k hk₀
                  Γ Α).1
                have hht := HasType.expandSymb hD s c (hweak k hk) (hgv k hk) (hh trivial k hk hk₀)
                unfold HasType at hht ⊢
                simpa only [List.getElem_map] using BC.Subtype.transRule hht hsub
      | bot ow τ =>
          cases ow with
          | none =>
              simp only [Value.expandSymb]
              exact hw
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hforg, hct, hww, htw⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              simp only [Value.expandSymb, Value.WellFormed]
              exact ⟨hforg.expandSymb hD s c hweak hgw, hct.expandSymb_left s c hweak hgw,
                ih (by simp at hsz; omega) hww hgw, htw⟩
      | ifThenElse s' b w τ =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, htw, hct⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expandSymb, ↓reduceIte] using
              ih (by simp at hsz; omega) hww hgw
          · simp only [Value.expandSymb, hs, ↓reduceIte, Value.WellFormed]
            exact ⟨ih (by simp at hsz; omega) hww hgw, hτ htw,
              hct.expandSymb s c (hww.weak hD) htw hgw⟩
  exact key _ (Nat.lt_succ_self _) hw hg

private theorem wf_of_mem_cons {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f τ : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormed D Δ) (hs : ∀ τ' ∈ τs, τ'.WellFormed D Δ)
    (hm : τ ∈ τ_f :: τs) : τ.WellFormed D Δ := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf
  · exact hs τ hm

private theorem mem_cons_expandSymb {τ_f τ : BC.Value} {τs : List BC.Value}
    (s : SymbolId) (c : Bool) (hm : τ ∈ τ_f :: τs) :
    τ.expandSymb s c ∈ τ_f.expandSymb s c :: τs.map (BC.Value.expandSymb s c) := by
  simpa only [List.map_cons] using List.mem_map_of_mem (f := BC.Value.expandSymb s c) hm

/-- **Expansion preserves LLBCα-to-BC shared subtyping** from well-formed
    values whose conditionals on the guard select the expanded branch. -/
theorem SharedSubtypeVT.expandSymb {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γwf Αwf allowDead → τ.WellFormed D Δ.toBC → v.GuardsAgree s c →
      SharedSubtypeVT D Δ Γ (v.expandSymb s c) (τ.expandSymb s c) := by
  have hτe := fun {τ : BC.Value} (h : τ.WellFormed D Δ.toBC) => h.expandSymb hD s c
  induction h with
  | lit hv ht hs =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .lit rfl rfl hs
  | var hv ht hc =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .var rfl rfl hc
  | mutBorrow hv ht hge hc hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.mutBorrow_iff] at hτ
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .mutBorrow rfl rfl hge (BC.Compat.expandSymb s c hw.2.2.2 hτ.2.1 hc)
        (ih hw.2.2.1 hτ.2.2 (hg.child (e := .deref) rfl))
  | cyclicMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.mutBorrow_iff] at hτ
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .cyclicMutBorrow rfl rfl hge (BC.Compat.expandSymb s c hw.2.2.2.2.1 hτ.2.1 hc)
        (hss.expandSymb hD s c hw.2.2.2.2.2)
  | deadMutBorrow hv ht hge hc hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i ow
      simp only [BC.Value.WellFormed.mutBorrow_iff] at hτ
      cases ow with
      | none =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, BC.Value.expandSymb]
          exact .deadMutBorrow rfl rfl hge (BC.Compat.expandSymb s c hw.2.2.1 hτ.2.1 hc)
            (hss.expandSymb hD s c hw.2.2.2)
      | some w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, BC.Value.expandSymb]
          exact .deadMutBorrow rfl rfl hge (BC.Compat.expandSymb s c hw.2.2.2.2.2.1 hτ.2.1 hc)
            (hss.expandSymb hD s c hw.2.2.2.2.2.2)
  | deadMutBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .deadMutBorrowSkip rfl (ih hw.2.2.2.2.1 hτ (hg.child (e := .bot) rfl))
  | shrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .shrBorrow rfl rfl hge (hss.expandSymb hD s c hw.2.2.1)
  | deadShrBorrow hv ht hge hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i ow
      cases ow with
      | none =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, BC.Value.expandSymb]
          exact .deadShrBorrow rfl rfl hge (hss.expandSymb hD s c hw.2)
      | some w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandSymb, BC.Value.expandSymb]
          exact .deadShrBorrow rfl rfl hge (hss.expandSymb hD s c hw.2.2.2.2)
  | deadShrBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .deadShrBorrowSkip rfl (ih hw.2.2.2.1 hτ (hg.child (e := .bot) rfl))
  | mutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      have hvw := wf_of_mem_cons hw.2.2.2.1 hw.2.2.2.2 hmem
      have hss' := hss.expandSymb hD s c (BC.Value.WellFormed.mutLoan_iff.mpr hvw)
      simp only [BC.Value.expandSymb] at hss'
      simp only [Value.expandSymb]
      exact .mutLoan rfl hle (mem_cons_expandSymb s c hmem) hss'
  | virtualMutLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.1 hw.2.2.2.2.2.2 hmem
      have hss' := hss.expandSymb hD s c (BC.Value.WellFormed.mutLoan_iff.mpr hvw)
      simp only [BC.Value.expandSymb] at hss'
      simp only [Value.expandSymb]
      exact .virtualMutLoan rfl hle (mem_cons_expandSymb s c hmem) hss'
  | cyclicMutLoan hv hmem hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      have hvw := wf_of_mem_cons hw.2.2.1 hw.2.2.2 hmem
      have hss' := hss.expandSymb hD s c (BC.Value.WellFormed.mutLoan_iff.mpr hvw)
      simp only [BC.Value.expandSymb] at hss'
      simp only [Value.expandSymb]
      exact .cyclicMutLoan rfl (mem_cons_expandSymb s c hmem) hss'
  | fakeMutLoan hv ht hle hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.mutLoan_iff] at hτ
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .fakeMutLoan rfl rfl hle (ih hw hτ (hg.child (e := .loan) rfl))
  | virtualMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .virtualMutLoanSkip rfl (ih hw.1 hτ (hg.child (e := .loan) rfl))
  | fakeMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .fakeMutLoanSkip rfl (ih hw hτ (hg.child (e := .loan) rfl))
  | shrLoan hv ht hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.shrLoan_iff] at hτ
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .shrLoan rfl rfl (ih hw.2 hτ (hg.child (e := .loan) rfl))
  | resBorrow hv hle hge hmem hc hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      have hsrc := (hss.wellFormed_iff hD).mpr hτ
      simp only [BC.Value.WellFormed.resBorrow_iff] at hsrc
      have hss' := hss.expandSymb hD s c ((hss.wellFormed_iff hD).mpr hτ)
      simp only [BC.Value.expandSymb] at hss'
      simp only [Value.expandSymb]
      exact .resBorrow rfl hle hge (mem_cons_expandSymb s c hmem)
        (BC.Compat.expandSymb s c hw.2.2.2.2.2.2.2.1 hsrc.2.2 hc) hss'
  | cyclicResBorrow hv ht hge hmem hc hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.mutBorrow_iff] at hτ
      have hvw := wf_of_mem_cons hw.2.2.2.2.1 hw.2.2.2.2.2 hmem
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .cyclicResBorrow rfl rfl hge (mem_cons_expandSymb s c hmem)
        (BC.Compat.expandSymb s c hw.2.2.2.1 hτ.2.1 hc) (hss.expandSymb hD s c hvw)
  | activatedResBorrow hv ht hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.resBorrow_iff] at hτ
      have hih := ih hw.2.1
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩)
        (hg.child (e := .loan) rfl)
      simp only [BC.Value.expandSymb] at hih
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .activatedResBorrow rfl rfl hih
  | activatedResBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .activatedResBorrowSkip rfl (ih hw.2.1 hτ (hg.child (e := .loan) rfl))
  | resBorrowDeadRight ht hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      simp only [BC.Value.WellFormed.resBorrow_iff] at hτ
      have hih := ih hw
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hg
      simp only [BC.Value.expandSymb] at hih
      simp only [BC.Value.expandSymb]
      exact .resBorrowDeadRight rfl hih
  | resLoan hv hge hle hc hin hmem hss ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      have hsrc := (hss.wellFormed_iff hD).mpr hτ
      simp only [BC.Value.WellFormed.resLoan_iff] at hsrc
      have hss' := hss.expandSymb hD s c ((hss.wellFormed_iff hD).mpr hτ)
      simp only [BC.Value.expandSymb] at hss'
      simp only [Value.expandSymb]
      exact .resLoan rfl hge hle
        (BC.Compat.expandSymb s c hw.2.2.2.2.2.2.2.2.2.1 hsrc.2.2.1 hc)
        (ih hw.2.2.2.1 hsrc.2.2.2.1 (hg.child (e := .loan) rfl))
        (mem_cons_expandSymb s c hmem) hss'
  | cyclicResLoan hv hle hmem hss =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      have hvw := wf_of_mem_cons hw.2.2.2.2.2.1 hw.2.2.2.2.2.2 hmem
      have hss' := hss.expandSymb hD s c (BC.Value.WellFormed.mutLoan_iff.mpr hvw)
      simp only [BC.Value.expandSymb] at hss'
      simp only [Value.expandSymb]
      exact .cyclicResLoan rfl hle (mem_cons_expandSymb s c hmem) hss'
  | activatedResLoan hv ht hdead hc hss hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.resLoan_iff] at hτ
      have hrl := hw.2.1
      simp only [BC.Value.WellFormed.resLoan_iff] at hrl
      have hih := ih hw.2.2.1 (BC.Value.WellFormed.mutLoan_iff.mpr hτ.2.2.2.2)
        (hg.child (e := .loan) rfl)
      simp only [BC.Value.expandSymb] at hih
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .activatedResLoan rfl rfl hdead (BC.Compat.expandSymb s c hrl.2.2.1 hτ.2.2.1 hc)
        (hss.expandSymb hD s c hrl.2.2.2.1) hih
  | activatedResLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .activatedResLoanSkip rfl (ih hw.2.2.1 hτ (hg.child (e := .loan) rfl))
  | resLoanDeadRight ht hdead hpc hcf hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      simp only [BC.Value.WellFormed.resLoan_iff] at hτ
      have hih := ih hw (BC.Value.WellFormed.mutLoan_iff.mpr hτ.2.2.2.2) hg
      simp only [BC.Value.expandSymb] at hih
      simp only [BC.Value.expandSymb]
      exact .resLoanDeadRight rfl hdead (BC.Compat.expandSymb s c hτ.2.2.1 hτ.2.2.2.1 hpc)
        (BC.Compat.expandSymb s c hτ.2.2.2.1 hτ.2.2.2.2 hcf) hih
  | box hv ht hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.box_iff] at hτ
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .box rfl rfl (ih hw hτ (hg.child (e := .deref) rfl))
  | tuple hv ht hlen hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i vs τs
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.tuple_iff] at hτ
      simp only [Value.expandSymb, BC.Value.expandSymb]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ih i hi (hw.get i hi) (hτ _ (List.getElem_mem (by omega)))
          (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
  | botBot hv ht hc =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i ow τ₀ τ_b
      cases ow with
      | none =>
          simp only [Value.expandSymb, BC.Value.expandSymb]
          exact .botBot rfl rfl hc
      | some w =>
          simp only [Value.expandSymb, BC.Value.expandSymb]
          exact .botBot rfl rfl hc
  | botEnter hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .botEnter rfl (ih hw.2.2.1 hτ (hg.child (e := .bot) rfl))
  | bot ht hct =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      simp only [BC.Value.expandSymb]
      exact .bot rfl (hct.expandSymb_left s c (hw.weak hD) hg)
  | shrLoanLeft hv hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.expandSymb]
      exact .shrLoanLeft rfl (ih hw.2 hτ (hg.child (e := .loan) rfl))
  | mutLoanRight ht hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      simp only [BC.Value.WellFormed.mutLoan_iff] at hτ
      simp only [BC.Value.expandSymb]
      exact .mutLoanRight rfl (ih hw hτ hg)
  | shrLoanRight ht hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      simp only [BC.Value.WellFormed.shrLoan_iff] at hτ
      simp only [BC.Value.expandSymb]
      exact .shrLoanRight rfl (ih hw hτ hg)
  | mutBorrowDeadRight ht hdead hct =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      have hct' := hct.expandSymb s c (hw.weak hD) hτ hg
      simp only [BC.Value.expandSymb] at hct' ⊢
      exact .mutBorrowDeadRight rfl hdead hct'
  | shrBorrowDeadRight ht hdead hct =>
      intro Γwf Αwf allowDead hw hτ hg
      subst ht
      have hct' := hct.expandSymb s c (hw.weak hD) hτ hg
      simp only [BC.Value.expandSymb] at hct' ⊢
      exact .shrBorrowDeadRight rfl hdead hct'
  | adt hv ht hd hlenα hlenτ hc hn hf hlen hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht; subst hf
      rename_i T T_d n cons αs ts αs' ts' vs
      simp only [Value.WellFormed] at hw
      obtain ⟨⟨T_d₀, hd₀, hshape, hαs, hlen₀, hn₀, hfields⟩, hvs, htw⟩ := hw
      have htw' := (BC.Value.WellFormed.adt_iff.mp hτ).2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Value.expandSymb s c)).length =
            (ts'.map (BC.Value.expandSymb s c)).length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Value.expandSymb s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Value.expandSymb s c))[j]
              (ts'.map (BC.Value.expandSymb s c))[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            exact (hc j hj).trans
              (BC.Value.compat_expandSymb s c _ (htw' _ (List.getElem_mem (by omega)))).symm
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            exact BC.Compat.expandSymb s c (htw _ (List.getElem_mem hj))
              (htw' _ (List.getElem_mem (by omega))) (hc j hj)
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandSymb, BC.Value.expandSymb]
      refine .adt rfl rfl hd hlenα hl hargs hn rfl ?_ ?_
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · intro k hk hk'
        simp only [List.length_map] at hk
        have hk₀ : k < (T_d.fieldTypes n αs' ts').length := by omega
        have hfw := BC.TypeDecl.fieldTypes_wellFormed hD hd hτ k hk₀
        have hih := ih k hk hk₀ (hvs.get k hk) hfw (hgv k hk)
        have hwk := Value.WellFormed.expandSymb hD hsym s c (hvs.get k hk) (hgv k hk)
        simpa only [List.getElem_map] using SharedSubtypeVT.trans hD hwk hih
          (((BC.TypeDecl.fieldTypes_expandSymb_subtypes hD s c hd hτ hn k hk₀ _ ∅).1).toShared
            hD (hfw.expandSymb hD s c))
  | cons hv ht hlenτ hc hlen hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i T n cons αs ts ts' vs μs
      simp only [Value.WellFormed] at hw
      obtain ⟨-, hvs, htw⟩ := hw
      have hμw := (BC.Value.WellFormed.cons_iff.mp hτ).2.2
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Value.expandSymb s c)).length =
            ts'.length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Value.expandSymb s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Value.expandSymb s c))[j] ts'[j] := by
        cases cons with
        | true =>
            simp only [↓reduceIte]
            exact ⟨hlenτ, hc⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.getElem_map]
            refine ⟨hlenτ, fun j hj => ?_⟩
            exact (BC.Value.compat_expandSymb s c _ (htw _ (List.getElem_mem hj))).trans (hc j hj)
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expandSymb, BC.Value.expandSymb]
      refine .cons rfl rfl hl hargs (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (hvs.get k hk) (hμw _ (List.getElem_mem (by omega))) (hgv k hk)
  | symbolicElim hv ht hin =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .symbolicElim rfl rfl hin
  | symbolicSubtype hv ht hin =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      simp only [Value.expandSymb, BC.Value.expandSymb]
      exact .symbolicSubtype rfl rfl hin
  | ifThenElseTrue hv ht hin hss ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i w τ₀ τ'₀ τ'₁ s'
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.ifThenElse_iff] at hτ
      have hih := ih hw.1 hτ.2.1 (hg.child (e := .ifThenElse) rfl)
      by_cases hs : s = s'
      · subst s'
        have hb : true = c := hg (.base rfl rfl)
        subst hb
        simpa only [Value.expandSymb, BC.Value.expandSymb, ↓reduceIte] using hih
      · simp only [Value.expandSymb, BC.Value.expandSymb, hs, ↓reduceIte]
        exact .ifThenElseTrue rfl rfl hih (hss.expandSymb hD s c hw.2.1)
  | ifThenElseFalse hv ht hss hin ih =>
      intro Γwf Αwf allowDead hw hτ hg
      subst hv; subst ht
      rename_i w τ₀ τ'₀ τ'₁ s'
      simp only [Value.WellFormed] at hw
      simp only [BC.Value.WellFormed.ifThenElse_iff] at hτ
      have hih := ih hw.1 hτ.2.2 (hg.child (e := .ifThenElse) rfl)
      by_cases hs : s = s'
      · subst s'
        have hb : false = c := hg (.base rfl rfl)
        subst hb
        simpa only [Value.expandSymb, BC.Value.expandSymb, ↓reduceIte, Bool.false_eq_true]
          using hih
      · simp only [Value.expandSymb, BC.Value.expandSymb, hs, ↓reduceIte]
        exact .ifThenElseFalse rfl rfl (hss.expandSymb hD s c hw.2.1) hih

end BorrowCheck.LLBCA

end
