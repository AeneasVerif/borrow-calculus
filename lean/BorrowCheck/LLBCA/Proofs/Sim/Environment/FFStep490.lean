module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487

@[expose] public section

/-! # R10.3 data of a realization step (round m490B, R10.3 round I)

Proof-only (`reports/bc3-wI-m488.md` cp. 1–3). Every step class of the call-time realization pass
(`Env.RealStepClass_m75D`) carries, since round m490B, the implication `R10.3 Ω → Env.StepFF_m490B`:
when R10.3 (`Env.FoldedFieldsAtEmpty`) holds before the step, the step is

* a **fold-field rewrite re-checked at `∅`** (`Env.FoldFieldFF_m490B`): in a binding, the node `N`
  at the loan spine `P` of the field `k` of a folded value `K` (at `Q`) is replaced by `u`, `u`
  keeps R10.3 when `N` does, and the new field `f'` is typed at `∅` against `K`'s field type (the
  re-check the fold-site descents produce at their derivation index, `∅` under R10.3); or
* a **rewrite keeping the BC view** (`Env.ViewKeptFF_m490B`): the node `u` at `Q` is replaced by
  `u'` with the same BC view, `u'` keeping R10.3 when `u` does (the in-content rewrites of an
  activated node).

Both forms give R10.3 after the step when the step keeps `Γ^Ω` (`Env.StepFF_m490B.ff`): the class
steps keep the hidden lifetimes and the anchors (`Env.RealRel_m68D`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The chosen fold-field index (round m490B; moved here from `HidingShapesResInPath.lean` in
    round m493B, so that the row types can store a re-check at it) -/

section
variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}

open Classical in
/-- Proof-only (round m490B): **the chosen fold-field index**: `∅` when R10.3 holds (the R10.3
    instance), the fold's value index otherwise (the well-formedness instance). -/
noncomputable def Env.foldIdx_m490B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q₀ : PathElems) : BC.LftSet :=
  if Env.FoldedFieldsAtEmpty D Δ Γ [] Ω then ∅ else Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀

/-- The chosen index is `∅` when R10.3 holds. -/
theorem Env.foldIdx_ff_m490B (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (root : Value)
    (Q₀ : PathElems) : Env.foldIdx_m490B D Δ Γ Ω root Q₀ = ∅ := by
  classical
  simp only [Env.foldIdx_m490B, if_pos hff]

/-- **Back to the value index** (trans-free form): a derivation at the chosen index is one at the
    fold's value index (`∅` is below every index). -/
theorem Env.foldIdx_upTF_m490B {Γ' : BC.LftCtx} {root : Value} {Q₀ : PathElems} {σ τ : BC.Ty}
    (h : BC.SubtypeTF D Δ.toBC Γ' (Env.foldIdx_m490B D Δ Γ Ω root Q₀) σ τ) :
    BC.SubtypeTF D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ τ := by
  classical
  by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω
  · rw [Env.foldIdx_ff_m490B hff] at h
    exact h.of_empty_alpha
  · simpa only [Env.foldIdx_m490B, if_neg hff] using h

/-- **Back to the value index**: a derivation at the chosen index is one at the fold's value
    index. -/
theorem Env.foldIdx_up_m490B {Γ' : BC.LftCtx} {root : Value} {Q₀ : PathElems} {σ τ : BC.Ty}
    (h : BC.Subtype D Δ.toBC Γ' (Env.foldIdx_m490B D Δ Γ Ω root Q₀) σ τ) :
    BC.Subtype D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ τ := by
  classical
  by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω
  · rw [Env.foldIdx_ff_m490B hff] at h
    exact h.of_empty_alpha
  · simpa only [Env.foldIdx_m490B, if_neg hff] using h

end

/-- Proof-only (round m490B): **a fold-field rewrite re-checked at `∅`**: in the binding `i`, the
    node `N` at the loan spine `P` of the field `k` of the folded value at `Q` becomes `u` (R10.3
    of `N` gives that of `u`), and the new field `f'` is typed at `∅` against the field type. -/
def Env.FoldFieldFF_m490B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (b : Binder) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length)
    (P : PathElems) (N u f' : Value),
    Ω.bindings[i]? = some (b, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧ Write vs[k] P u f' ∧
    (N.FFAR D Δ (Env.hctx Γ Ω) → u.FFAR D Δ (Env.hctx Γ Ω)) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) ∅ f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Proof-only (round m490B): **a rewrite keeping the BC view**: in the binding `i`, the node `u`
    at `Q` becomes `u'` with the same BC view, R10.3 of `u` giving that of `u'`. -/
def Env.ViewKeptFF_m490B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (b : Binder) (root out : Value) (Q : PathElems) (u u' : Value),
    Ω.bindings[i]? = some (b, root) ∧ Read root Q u ∧ Write root Q u' out ∧
    u'.toBC = u.toBC ∧ (u.FFAR D Δ (Env.hctx Γ Ω) → u'.FFAR D Δ (Env.hctx Γ Ω)) ∧
    Ω' = Ω.update i out

/-- Proof-only (round m490B): **the R10.3 data of a realization step** (one of the two forms). -/
def Env.StepFF_m490B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.FoldFieldFF_m490B D Δ Γ Ω Ω' ∨ Env.ViewKeptFF_m490B D Δ Γ Ω Ω'

section
variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **A write along a loan spine keeps R10.3** when the written node keeps it. -/
theorem Value.FFAR.write_loanSpine_m490B {act : Bool} {v v' N u : Value} {P : PathElems}
    {Γh : BC.LftCtx} (h : v.FFAR D Δ Γh) (hP : v.LoanSpineAlong act P) (hr : Read v P N)
    (hw : Write v P u v') (hu : N.FFAR D Δ Γh → u.FFAR D Δ Γh) : v'.FFAR D Δ Γh :=
  h.write_spine hP hw (hu (h.read hr))

/-- **R10.3 across a fold-field rewrite re-checked at `∅`**, when the step keeps `Γ^Ω`. -/
theorem Env.FoldFieldFF_m490B.ff {Ω Ω' : Env} (h : Env.FoldFieldFF_m490B D Δ Γ Ω Ω')
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, b, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, u, f', hget, hrK, hwK,
    hP, hrN, hwP, hu, hre0, rfl⟩ := h
  have hK := hff.read_m487A hget hrK
  have hvk : vs[k].FFAR D Δ (Env.hctx Γ Ω) := (Value.FFAR_iff_children.mp hK).2 (.field k) vs[k]
    (by simp [Value.childAt, List.getElem?_eq_getElem hk])
  exact hff.update_same_m487A hget hW ((hff.root_m487A hget).writeField hrK hwK hk
    (hvk.write_loanSpine_m490B hP hrN hwP hu) fun T_d hT hk' => hre0 T_d hT hk')

/-- **R10.3 across a rewrite keeping the BC view**, when the step keeps `Γ^Ω`. -/
theorem Env.ViewKeptFF_m490B.ff {Ω Ω' : Env} (h : Env.ViewKeptFF_m490B D Δ Γ Ω Ω')
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, b, root, out, Q, u, u', hget, hr, hw, hto, hu, rfl⟩ := h
  exact hff.update_same_m487A hget hW
    ((hff.root_m487A hget).write_toBC hw hr (hu (hff.read_m487A hget hr)) hto)

/-- **The R10.3 data of a located fold-field write** (round m493B, R10.3 round I-b): in the binding
    `i`, the node `N` at the loan spine `R` of the field `k` of the folded value at `Q₀` is replaced
    by `u` (the binding becomes `out`, written at the whole path `Q₀ ++ field k :: R`); when `u`
    keeps R10.3 and every new field is typed at `∅`, the step carries its R10.3 data. The field
    `f'` and the rebuilt fold are recovered by determinism of `Write`, so a producer needs only
    the located write it performed. -/
theorem Env.stepFF_of_write_m493B {Ω Ω' : Env} {i : Nat} {b : Binder} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {R : PathElems} {N u out : Value}
    (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false R) (hrN : Read vs[k] R N)
    (hw : Write root (Q₀ ++ .field k :: R) u out) (hΩ' : Ω' = Ω.update i out)
    (hu : N.FFAR D Δ (Env.hctx Γ Ω) → u.FFAR D Δ (Env.hctx Γ Ω))
    (hre0 : ∀ f', Write vs[k] R u f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) ∅ f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.StepFF_m490B D Δ Γ Ω Ω' := by
  obtain ⟨f', hwP⟩ := read_write_exists hrN u
  obtain ⟨out', hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hw' : Write root (Q₀ ++ .field k :: R) u out' :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  cases Write.det hw hw'
  exact .inl ⟨i, b, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, N, u, f', hget, hrK,
    hwK, hP, hrN, hwP, hu, hre0 f' hwP, hΩ'⟩

/-- **The R10.3 data of a located view-keeping rewrite** (round m493B): the node `u` at `Q` of the
    binding `i` becomes `u'` with the same BC view, `u'` keeping R10.3 when `u` does. -/
theorem Env.viewKeptFF_of_write_m493B {Ω Ω' : Env} {i : Nat} {b : Binder} {root out : Value}
    {Q : PathElems} {u u' : Value} (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root Q u)
    (hw : Write root Q u' out) (hto : u'.toBC = u.toBC)
    (hu : u.FFAR D Δ (Env.hctx Γ Ω) → u'.FFAR D Δ (Env.hctx Γ Ω)) (hΩ' : Ω' = Ω.update i out) :
    Env.StepFF_m490B D Δ Γ Ω Ω' :=
  .inr ⟨i, b, root, out, Q, u, u', hget, hr, hw, hto, hu, hΩ'⟩

/-- **The R10.3 data of an in-content rewrite of an activated reserved loan** (round m493B): the
    node `N₀` at the loan spine `P` of the content becomes `u₀` (keeping R10.3), the ARL's view
    (its header) is kept. -/
theorem Env.viewKeptFF_arl_m493B {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {c c' N₀ u₀ : Value}
    (hget : Ω.bindings[i]? = some (b, root))
    (hrA : Read root Q (.activatedResLoan α τp τc β τf c))
    (hwA : Write root Q (.activatedResLoan α τp τc β τf c') out)
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀) (hwP : Write c P u₀ c')
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) :=
  Env.viewKeptFF_of_write_m493B hget hrA hwA (by simp only [Value.toBC])
    (fun h => by
      simp only [Value.FFAR] at h ⊢
      exact h.write_loanSpine_m490B hP hrN hwP hu₀) rfl

/-- **The R10.3 data of an in-content rewrite of an activated reserved borrow** (round m493B). -/
theorem Env.viewKeptFF_arb_m493B {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τf : BC.Ty} {c c' N₀ u₀ : Value}
    (hget : Ω.bindings[i]? = some (b, root))
    (hrA : Read root Q (.activatedResBorrow α τp β τf c))
    (hwA : Write root Q (.activatedResBorrow α τp β τf c') out)
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀) (hwP : Write c P u₀ c')
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) :=
  Env.viewKeptFF_of_write_m493B hget hrA hwA (by simp only [Value.toBC])
    (fun h => by
      simp only [Value.FFAR] at h ⊢
      exact h.write_loanSpine_m490B hP hrN hwP hu₀) rfl

/-- **R10.3 across a step with its R10.3 data**, when the step keeps `Γ^Ω`. -/
theorem Env.StepFF_m490B.ff {Ω Ω' : Env} (h : Env.StepFF_m490B D Δ Γ Ω Ω')
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  rcases h with h | h
  · exact h.ff hff hW
  · exact h.ff hff hW

end

end BorrowCheck.LLBCA

end
