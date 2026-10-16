/-
  LLBCα typing judgements are preserved by conditional simplification
  (`Value.expand`) when every conditional on the guard selects the
  simplified branch (doc/Proofs/llbca.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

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

private theorem compat_expand_rec {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (s : SymbolId) (c : Bool) (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ)
    (h : BC.Compat D v w) : BC.Compat D (v.expand s c) (w.expand s c) :=
  (BC.Value.compat_expandRec s c v hv).trans (h.trans (BC.Value.compat_expandRec s c w hw).symm)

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
theorem Forgettable.expand {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hf : Forgettable D Δ Γ Α inside v) (hw : v.WeakWellFormed D Δ)
    {Γv : LftCtx} (hv : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    Forgettable D Δ Γ Α inside (v.expand s c) := by
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value},
      sizeOf v < n → Forgettable D Δ Γ Α inside v → v.WeakWellFormed D Δ →
      v.AllValidLifetimes Γv → v.GuardsAgree s c → Forgettable D Δ Γ Α inside (v.expand s c) := by
    intro m
    induction m with
    | zero => intro Γ Α inside v hsz; omega
    | succ m ih =>
      intro Γ Α inside v hsz hf hw hv hg
      cases hf with
      | fnPtr he =>
          subst he
          simp only [Value.expand]
          exact .fnPtr rfl
      | var he hforget =>
          subst he
          simp only [Value.expand]
          exact .var rfl hforget
      | lit he =>
          subst he
          simp only [Value.expand]
          exact .lit rfl
      | deadMutBorrow he hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | mutLoan he hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicMutLoan he hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicMutBorrow he hsub hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | virtualMutLoan he hbc hin =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | fakeMutLoan he hdead hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expand]
          simp only [Value.AllValidLifetimes] at hv
          exact .fakeMutLoan rfl hdead
            (ih (by simp at hsz; omega) hin hw hv.2 (hg.child (e := .loan) rfl))
      | shrLoan he hvis hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expand]
          simp only [Value.AllValidLifetimes] at hv
          exact .shrLoan rfl hvis
            (ih (by simp at hsz; omega) hin hw hv.2 (hg.child (e := .loan) rfl))
      | shrBorrow he =>
          subst he
          simp only [Value.expand]
          exact .shrBorrow rfl
      | deadShrBorrow he =>
          subst he
          rename_i β τ ow
          simp only [Value.expand]
          exact .deadShrBorrow rfl
      | resBorrow he hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | activatedResBorrow he hbc hin =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicResBorrow he hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | resLoan he hsub hin hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | activatedResLoan he hbc hin =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicResLoan he hbc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | box he hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expand]
          simp only [Value.AllValidLifetimes] at hv
          exact .box rfl (ih (by simp at hsz; omega) hin hw hv (hg.child (e := .deref) rfl))
      | bot he =>
          subst he
          rename_i ow τ
          cases ow with
          | none =>
              simp only [Value.expand]
              exact .bot rfl
          | some w =>
              simp only [Value.expand]
              exact .bot rfl
      | tuple he hin =>
          subst he
          rename_i vs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expand]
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
          simp only [Value.expand]
          exact .mutBorrow rfl hsub' (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.2.2 hgw)
      | adt he hd hshape hlenτ hn hlenvs hfold hin =>
          subst he
          rename_i T T_d n cons αs ts vs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expand]
          refine .adt rfl hd hshape ?_ hn (by simpa only [List.length_map] using hlenvs) ?_ ?_
          · cases cons with
            | true => simpa only [↓reduceIte] using hlenτ
            | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hlenτ
          · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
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
            simpa only [Value.expand, ↓reduceIte] using
              ih (by simp at hsz; omega) hin hw.1 hv.1 hgw
          · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
  exact key _ (Nat.lt_succ_self _) hf hw hv hg

theorem subtypeSequence.expand {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} :
    ∀ {τ : BC.Value} {τs : List BC.Value}, τ.WellFormedL D Δ.toBC →
      (∀ τ' ∈ τs, τ'.WellFormedL D Δ.toBC) → τ.LCv [] → (∀ τ' ∈ τs, τ'.LCv []) →
      subtypeSequence D Δ Γ Α τ τs →
      subtypeSequence D Δ Γ Α (τ.expand s c) (τs.map (BC.Value.expand s c))
  | _, [], _, _, _, _, _ => trivial
  | τ, τ' :: τs, hw, hws, hc, hcs, h => by
      simp only [subtypeSequence, List.map_cons] at h ⊢
      exact ⟨h.1.expandRec hD s c hw hc (hcs τ' (List.mem_cons_self ..)),
        subtypeSequence.expand hD s c (hws τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hws τ'' (List.mem_cons_of_mem _ h''))
          (hcs τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hcs τ'' (List.mem_cons_of_mem _ h'')) h.2⟩

theorem HasType.expand {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) {Γv : LftCtx} (hv : v.AllValidLifetimes Γv) (hτ : τ.LCv [])
    (hg : v.GuardsAgree s c) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α (v.expand s c) (τ.expand s c) := by
  unfold HasType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact h.expandRec hD s c hw.toBC (toBC_lcv hw hv) hτ

theorem CompatType.expand {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hτ : τ.WellFormedL D Δ.toBC) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expand s c) (τ.expand s c) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Value.compat_expandRec s c _ hw.toBC).trans
    (h.trans (BC.Value.compat_expandRec s c τ hτ).symm)

theorem CompatType.expand_left {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) : CompatType D (v.expand s c) τ := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Value.compat_expandRec s c _ hw.toBC).trans h

private theorem forall_wf_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (s : SymbolId) (c : Bool)
    (hD : D.WellFormed) {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.WellFormedL D Δ) :
    ∀ τ ∈ τs.map (BC.Value.expand s c), τ.WellFormedL D Δ := by
  intro τ hτ
  obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
  exact ((BC.Value.compat_expandRec s c τ₀ (h τ₀ h₀)).wellFormedL_iff hD).mpr (h τ₀ h₀)


/-- **Simplification preserves local well-formedness** of values whose conditionals
    on the guard select the simplified branch. Type-variable concretizations are
    symbol free, hence unchanged. -/
theorem Value.WellFormed.expand {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) {Γv : LftCtx} (hv : v.AllValidLifetimes Γv)
    (hg : v.GuardsAgree s c) :
    (v.expand s c).WellFormed D Δ Γ Α allowDead := by
  have hτ := fun {τ : BC.Value} (h : τ.WellFormedL D Δ.toBC) =>
    ((BC.Value.compat_expandRec s c τ h).wellFormedL_iff hD).mpr h
  have key : ∀ m : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      sizeOf v < m → v.WellFormed D Δ Γ Α allowDead → v.AllValidLifetimes Γv →
      v.GuardsAgree s c → (v.expand s c).WellFormed D Δ Γ Α allowDead := by
    intro m
    induction m with
    | zero => intro Γ Α allowDead v hsz; omega
    | succ m ih =>
      intro Γ Α allowDead v hsz hw hv hg
      have hlist : ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value},
          (∀ w ∈ vs, sizeOf w < m) → (∀ w ∈ vs, w.GuardsAgree s c) →
          Values.AllValidLifetimes Γv vs → Values.WellFormed D Δ Γ Α vs allowDead →
          Values.WellFormed D Δ Γ Α (vs.map (Value.expand s c)) allowDead := by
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
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | lit q lv =>
          simp only [Value.expand]
          exact hw
      | var name w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨τ, hty, hww, hht, hfz, hτw, hforget⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .var) rfl
          have hweak := hww.weak hD
          have hfix : τ.expand s c = τ :=
            BC.Value.expand_eq_self s c τ (by rw [hsym hty]; exact Finset.notMem_empty s)
          simp only [Value.expand, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          refine ⟨τ, hty, ih (by simp at hsz; omega) hww hv hgw, ?_,
            Value.Frozen.expand s c w hfz, hτw, ?_⟩
          · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          · intro hforg
            exact (hforget hforg).expand hD s c hweak hv hgw
      | tuple vs =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expand, Value.WellFormed]
          refine hlist ?_ ?_ hv hw
          · intro w hm
            have := List.sizeOf_lt_of_mem hm
            simp at hsz
            omega
          · intro w hm
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
            exact hg.child (e := .field i) (by simp only [Value.childAt, hi])
      | mutLoan vis ℓ α₀ α f ts =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | mutBorrow ℓ α₀ α p₀ p w =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | deadMutBorrow α τ_p_0 p τ_c_0 q =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicMutLoan vis ℓ Α_c α f ts =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 q w =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | virtualMutLoan α₀ α w f ts =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | fakeMutLoan α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expand, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ih (by simp at hsz; omega) hw hv.2 (hg.child (e := .loan) rfl)
      | shrLoan vis ℓ α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expand, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hw.1, ih (by simp at hsz; omega) hw.2 hv.2 (hg.child (e := .loan) rfl)⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | deadShrBorrow α τ₀ τ =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | activatedResBorrow α p β f w =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | activatedResLoan α p q β f w =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | box w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expand, Value.WellFormed]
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
          have hvs' : Values.WellFormed D Δ Γ Α (vs.map (Value.expand s c)) allowDead := by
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
          simp only [Value.expand, Value.WellFormed]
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
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
      | bot ow τ =>
          cases ow with
          | none =>
              simp only [Value.expand]
              exact hw
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hforg, hct, hww, htw⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              simp only [Value.expand, Value.WellFormed]
              simp only [Value.AllValidLifetimes] at hv
              exact ⟨hforg.expand hD s c hweak hv hgw, hct.expand_left s c hweak hgw,
                ih (by simp at hsz; omega) hww hv hgw, htw⟩
      | ifThenElse s' b w τ'_i_0 τ =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, htw, hct, hshr, hiw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          simp only [Value.AllValidLifetimes] at hv
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expand, ↓reduceIte] using
              ih (by simp at hsz; omega) hww hv.1 hgw
          · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
  exact key _ (Nat.lt_succ_self _) hw hv hg

private theorem wf_of_mem_cons {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f τ : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormedL D Δ) (hs : ∀ τ' ∈ τs, τ'.WellFormedL D Δ)
    (hm : τ ∈ τ_f :: τs) : τ.WellFormedL D Δ := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf
  · exact hs τ hm

private theorem mem_cons_expand {τ_f τ : BC.Value} {τs : List BC.Value}
    (s : SymbolId) (c : Bool) (hm : τ ∈ τ_f :: τs) :
    τ.expand s c ∈ τ_f.expand s c :: τs.map (BC.Value.expand s c) := by
  simpa only [List.map_cons] using List.mem_map_of_mem (f := BC.Value.expand s c) hm

section SanitizedTargets

variable {D : BC.DeclCtx} {Δb : BC.TyVarCtx}

/-- A type closed outside its layout annotations and its sanitized form are
    shared subtypes of each other. -/
private theorem shr_bridge (hD : D.WellFormed) (Γ : LftCtx) {a : BC.Value}
    (hw : a.WellFormedL D Δb) (hc : a.LCv []) :
    BC.SharedSubtype D Δb Γ a (a.sanitize []) ∧ BC.SharedSubtype D Δb Γ (a.sanitize []) a := by
  have hws := (BC.Value.WellFormedL.sanitize_iff hD a []).mpr hw
  have h := (BC.Value.layoutEquivalent_sanitize hD a [] hc hw).subtypeRecV hD Δb Γ ∅ hc hw hws
  exact ⟨h.1.toSharedRec hD hw, h.2.toSharedRec hD hws⟩

/-- Simplification of a shared subtyping whose source is closed outside its
    layout annotations, towards the sanitized target. -/
private theorem shr_left (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {a b : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hca : a.LCv []) :
    BC.SharedSubtype D Δb Γ (a.expand s c) ((b.sanitize []).expand s c) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- Simplification of a shared subtyping whose target is closed outside its
    layout annotations, from the sanitized source. -/
private theorem shr_right (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {a b : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hcb : b.LCv []) :
    BC.SharedSubtype D Δb Γ ((a.sanitize []).expand s c) (b.expand s c) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

private theorem compat_se (hD : D.WellFormed) (s : SymbolId) (c : Bool) {a b : BC.Value}
    (h : BC.Compat D a b) (ha : a.WellFormedL D Δb) :
    BC.Compat D (a.expand s c) ((b.sanitize []).expand s c) := by
  have hb := (BC.Compat.wellFormedL_iff hD h).mp ha
  have hbs := (BC.Value.WellFormedL.sanitize_iff hD b []).mpr hb
  exact (BC.Value.compat_expandRec s c a ha).trans
    (h.trans ((BC.Value.compat_sanitize hD hb []).trans
      (BC.Value.compat_expandRec s c _ hbs).symm))

private theorem compat_ss (hD : D.WellFormed) (s : SymbolId) (c : Bool) {a b : BC.Value}
    (h : BC.Compat D a b) (ha : a.WellFormedL D Δb) :
    BC.Compat D ((a.sanitize []).expand s c) ((b.sanitize []).expand s c) := by
  have has := (BC.Value.WellFormedL.sanitize_iff hD a []).mpr ha
  exact (BC.Value.compat_expandRec s c _ has).trans
    ((BC.Value.compat_sanitize hD ha []).symm.trans
      ((BC.Value.compat_expandRec s c a ha).symm.trans (compat_se hD s c h ha)))


/-- The view of a reserved borrow, against a sanitized target. -/
private theorem resBorrow_view (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {α β : Option BC.LftVar} {x f τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resBorrow α x β f) τ) (hτ : τ.WellFormedL D Δb)
    (hcx : x.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resBorrow (BC.LftVar.sanitize [] α) (x.expand s c) (BC.LftVar.sanitize [] β)
        ((f.sanitize []).expand s c))
      ((τ.sanitize []).expand s c) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry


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
  exact BC.SharedSubtype.transRule
    (.resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl) (.refl rfl)
      (shr_bridge hD Γ hx hcx).1) hs

end SanitizedTargets

private theorem lftSan_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.sanitize A (do let x ← a; pure (BC.LftVar.free x)) =
      (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => rfl
  | some _ => rfl

private theorem lftSan_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.sanitize A (BC.LftVar.ofOpt a) = BC.LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some _ => rfl

/-- A lifetime comparison with sanitized sides, the lifetimes of the LLBCα value
    being left unchanged by sanitizing. -/
local macro "lft_san " h:ident : tactic =>
  `(tactic| simpa only [lftSan_ofOpt, lftSan_bind, BC.LftVar.sanitize_free] using
    ($h).sanitize_nil)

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
      SharedSubtypeVT D Δ Γ (v.expand s c) ((τ.sanitize []).expand s c) := by
  have hτe := fun {τ : BC.Value} (h : τ.WellFormedL D Δ.toBC) =>
    ((BC.Value.compat_expandRec s c τ h).wellFormedL_iff hD).mpr h
  induction h with
  | lit hv ht hs =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .lit rfl rfl hs
  | var hv ht hc =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .var rfl rfl hc
  | fnPtr hv hτ' hs =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      subst hτ'
      simp only [Value.AllValidLifetimes] at hav
      have hwfn := (hs.wellFormedL_iff hD).mpr hτ
      have hres := shr_left hD s c hs hwfn hav.2.2.toLCv
      simp only [BC.Value.sanitize, BC.Value.expand] at hres ⊢
      simp only [Value.expand]
      exact .fnPtr rfl rfl hres
  | mutBorrow hv ht hge hc hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .mutBorrow rfl rfl (by lft_san hge)
        (shr_right hD s c hc hτ.2.1 hav.2.2.1.toLCv)
        (ih hw.2.2.2.1 hτ.2.2 hav.2.2.2.2 (hg.child (e := .deref) rfl))
  | cyclicMutBorrow hv ht hge hc hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadMutBorrow hv ht hge hc hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrow hv ht hge hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadShrBorrow hv ht hge hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutLoan hv hle hmem hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | virtualMutLoan hv hle hmem hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicMutLoan hv hmem hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fakeMutLoan hv ht hle hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .fakeMutLoan rfl rfl (by lft_san hle)
        (ih hw hτ hav.2 (hg.child (e := .loan) rfl))
  | virtualMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expand]
      exact .virtualMutLoanSkip rfl (ih hw.1 hτ hav.2.2.1 (hg.child (e := .loan) rfl))
  | fakeMutLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expand]
      exact .fakeMutLoanSkip rfl (ih hw hτ hav.2 (hg.child (e := .loan) rfl))
  | shrLoan hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .shrLoan rfl rfl (ih hw.2 hτ hav.2 (hg.child (e := .loan) rfl))
  | resBorrow hv hle hge hmem hc hss =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      have hsrc := (hss.wellFormedL_iff hD).mpr hτ
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hsrc
      simp only [Value.expand]
      exact .resBorrow rfl (by lft_san hle) (by lft_san hge)
        (mem_cons_expand s c hmem) (shr_right hD s c hc hsrc.2.2 hav.2.2.2.2.2.1.toLCv)
        (resBorrow_view hD s c hss hτ
          (lcv_of_mem_cons hav.2.2.2.2.1 hav.2.2.2.2.2.2.2 hmem))
  | cyclicResBorrow hv ht hge hmem hc hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResBorrow hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw.2.1
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hav.2.2.1
        (hg.child (e := .loan) rfl)
      simp only [BC.Value.sanitize, BC.Value.expand] at hih
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .activatedResBorrow rfl rfl hih
  | activatedResBorrowSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expand]
      exact .activatedResBorrowSkip rfl (ih hw.2.1 hτ hav.2.2.1 (hg.child (e := .loan) rfl))
  | resBorrowRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hih := ih hw
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) hav hg
      simp only [BC.Value.sanitize, BC.Value.expand] at hih
      simp only [BC.Value.sanitize, BC.Value.expand]
      exact .resBorrowRight rfl hih
  | resLoan hv hge hle hc hin hmem hss ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResLoan hv hle hmem hss =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResLoan hv ht hdead hc hss hin ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResLoanSkip hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expand]
      exact .activatedResLoanSkip rfl (ih hw.2.2.1 hτ hav.2.2.1 (hg.child (e := .loan) rfl))
  | resLoanDeadRight ht hdead hpc hcf hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hih := ih hw (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) hav hg
      simp only [BC.Value.sanitize, BC.Value.expand] at hih
      simp only [BC.Value.sanitize, BC.Value.expand]
      exact .resLoanDeadRight rfl hdead.sanitize_nil (compat_ss hD s c hpc hτ.2.2.1)
        (compat_ss hD s c hcf hτ.2.2.2.1) hih
  | box hv ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.box_iff] at hτ
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .box rfl rfl (ih hw hτ hav (hg.child (e := .deref) rfl))
  | tuple hv ht hlen hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      rename_i vs τs
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [BC.Value.WellFormedL.tuple_iff] at hτ
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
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
          simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
          exact .botBot rfl rfl hc'
      | some w =>
          simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
          exact .botBot rfl rfl hc'
  | botEnter hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expand]
      exact .botEnter rfl (ih hw.2.2.1 hτ hav (hg.child (e := .bot) rfl))
  | bot ht hct =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.bot_iff] at hτ
      simp only [BC.Value.sanitize, BC.Value.expand]
      have hct' := hct.expand_left s c (hw.weak hD) hg
      unfold CompatType at hct'
      exact .bot rfl (hct'.trans (BC.Value.compat_sanitize hD hτ []))
  | shrLoanLeft hv hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hav
      simp only [Value.expand]
      exact .shrLoanLeft rfl (ih hw.2 hτ hav.2 (hg.child (e := .loan) rfl))
  | mutLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.Value.expand]
      refine .mutLoanRight rfl ?_
      rw [BC.LftCtx.kill_sanitize_nil]
      exact ih hw hτ hav hg
  | shrLoanRight ht hin ih =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst ht
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Value.sanitize, BC.Value.expand]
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
      have hτs := (BC.Value.WellFormedL.sanitize_iff hD _ []).mpr hτ
      simp only [BC.Value.sanitize] at hτs
      have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
        hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Value.expand s c)).length =
            ((ts'.map (BC.Value.sanitize [])).map (BC.Value.expand s c)).length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Value.expand s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Value.expand s c))[j]
              ((ts'.map (BC.Value.sanitize [])).map (BC.Value.expand s c))[j] := by
        cases cons with
        | true =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | false =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      refine .adt rfl rfl hd (by simpa using hlenα) hl hargs hn rfl ?_ ?_
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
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
      have hargs : ∃ (hl : (if cons then ts else ts.map (BC.Value.expand s c)).length =
            (ts'.map (BC.Value.sanitize [])).length),
          ∀ j (hj : j < (if cons then ts else ts.map (BC.Value.expand s c)).length),
            BC.Compat D (if cons then ts else ts.map (BC.Value.expand s c))[j]
              (ts'.map (BC.Value.sanitize []))[j] := by
        cases cons with
        | true =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | false =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
      obtain ⟨hl, hargs⟩ := hargs
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      refine .cons rfl rfl hl hargs (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (hvs.get k hk) (hμw _ (List.getElem_mem (by omega))) (hvv.get k hk) (hgv k hk)
  | symbolicElim hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
      exact .symbolicElim rfl rfl hin
  | symbolicSubtype hv ht hin =>
      intro Γwf Αwf allowDead Γv hw hτ hav hg
      subst hv; subst ht
      simp only [Value.expand, BC.Value.sanitize, BC.Value.expand]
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
        simpa only [Value.expand, BC.Value.expand, ↓reduceIte] using hih
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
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
        simpa only [Value.expand, BC.Value.expand, ↓reduceIte, Bool.false_eq_true]
          using hih
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry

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
  BC.SharedSubtype.transRule (resLoan_view0 hD h hτ hcx) (shr_bridge hD Γ hτ hcτ).2


/-- **Simplification preserves LLBCα-to-BC shared subtyping** from well-formed
    values with valid lifetimes whose conditionals on the guard select the
    simplified branch, towards a target closed outside its layout annotations. -/
theorem SharedSubtypeVT.expand {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {Γv : LftCtx} (hw : v.WellFormed D Δ Γwf Αwf allowDead) (hτ : τ.WellFormedL D Δ.toBC)
    (hτc : τ.LCv []) (hav : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    SharedSubtypeVT D Δ Γ (v.expand s c) (τ.expand s c) := by
  have hmain := SharedSubtypeVT.expand_sanitized hD hsym s c h hw hτ hav hg
  have hwk := Value.WellFormed.expand hD hsym s c hw hav hg
  have hwe := ((BC.Value.compat_expandRec s c τ hτ).wellFormedL_iff hD).mpr hτ
  have hbr := (shr_bridge hD Γ hwe (hτc.expand s c)).2
  rw [← BC.Value.expand_sanitize] at hbr
  exact SharedSubtypeVT.trans hD hwk hmain hbr

end BorrowCheck.LLBCA

end
