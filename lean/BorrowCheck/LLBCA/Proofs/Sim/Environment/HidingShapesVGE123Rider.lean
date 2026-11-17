module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Lift

@[expose] public section

/-! # VGE and the relaxed rider (round m123D)

Proof-only (`reports/bc3-wD-m123.md`). A VGE keeps every node's position: the children of
related nodes are related (`Value.VGE_m123D.childRel`), so reads correspond in both directions
(`Value.VGE_m123D.read_back`, `.read_fwd`). The target of a VGE at a live mutable borrow is the
same borrow with a VGE'd content, at a variable node the same node, and at a folded ADT hiding a
lifetime the same ADT. Hence `Value.VGERider_m123D` reduces to the transport of the content
typings at `∅` along a VGE (`Value.VGEContentDown_m123D`, false as stated for unfolds; the row
asks the realization form `Value.VGERealRider_m123D`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m123D): two optional children related by some VGE. -/
def Value.VGEChild_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (c c' : Option Value) : Prop :=
  (c = none ∧ c' = none) ∨ ∃ A x x', c = some x ∧ c' = some x' ∧ Value.VGE_m123D D Δ Γ A x x'

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

theorem childRel_refl (o : Option Value) : Value.VGEChild_m123D D Δ Γ o o := by
  cases o with
  | none => exact .inl ⟨rfl, rfl⟩
  | some x => exact .inr ⟨∅, x, x, rfl, rfl, .refl⟩

theorem childRel_list {A : BC.LftSet} {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.VGE_m123D D Δ Γ A vs[i] vs'[i]) (i : Nat) :
    Value.VGEChild_m123D D Δ Γ vs[i]? vs'[i]? := by
  by_cases hi : i < vs.length
  · exact .inr ⟨A, vs[i], vs'[i], List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega), h i hi⟩
  · exact .inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)⟩

/-- **The children of VGE-related nodes are VGE-related.** -/
theorem childRel {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    (e : PathElem) : Value.VGEChild_m123D D Δ Γ (v.childAt e) (v'.childAt e) := by
  induction h with
  | refl => exact childRel_refl _
  | @hide A ℓ δ w w' _ hv _ =>
      cases e with
      | loan => exact .inr ⟨A, w, w', rfl, rfl, hv⟩
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @shrLoan A vis ℓ δ w w' _ hv _ =>
      cases e with
      | loan => exact .inr ⟨_, w, w', rfl, rfl, hv⟩
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @box A w w' hv _ =>
      cases e with
      | deref => exact .inr ⟨A, w, w', rfl, rfl, hv⟩
      | loan | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @fakeMutLoan A α w w' hv _ =>
      cases e with
      | loan => exact .inr ⟨A, w, w', rfl, rfl, hv⟩
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @mutBorrow A ℓ α₀ α τ_p_0 τ_p w w' hv _ =>
      cases e with
      | deref => exact .inr ⟨_, w, w', rfl, rfl, hv⟩
      | loan | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' hv _ _ _ _ _ _ _ =>
      cases e with
      | loan => exact .inr ⟨_, w, w', rfl, rfl, hv⟩
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @ifThenElse A s b w w' τ_i_0 τ τ' hv _ _ _ =>
      cases e with
      | ifThenElse => exact .inr ⟨A, w, w', rfl, rfl, hv⟩
      | deref | loan | bot | var | cycle | field => exact .inl ⟨rfl, rfl⟩
  | tuple hlen hv _ =>
      cases e with
      | field i => exact childRel_list hlen hv i
      | deref | loan | bot | var | cycle | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | cons hlen hv _ =>
      cases e with
      | field i => exact childRel_list hlen hv i
      | deref | loan | bot | var | cycle | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | unfold hlen _ hv _ _ =>
      cases e with
      | field i => exact childRel_list hlen hv i
      | deref | loan | bot | var | cycle | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
      | some w =>
          cases e with
          | bot => exact childRel_refl _
          | deref | loan | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @virtualMutLoan A α₀ α w τ_f τs τs' _ _ _ _ =>
      cases e with
      | loan => exact childRel_refl (some w)
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @cyclicMutBorrow A ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ_c' w _ _ =>
      cases e with
      | cycle => exact childRel_refl (some w)
      | deref | loan | bot | var | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @pinnedMutBorrow A ℓ α₀ β τ_p_0 τ_p τ_c τ_c' w _ _ =>
      cases e with
      | deref => exact childRel_refl (some w)
      | loan | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @activatedResBorrow A α β τ_p τ_p' τ_f w _ _ _ =>
      cases e with
      | loan => exact childRel_refl (some w)
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @cyclicResLoan A vis ℓ Α_c β₀ β τ_f τs τs' w _ _ _ =>
      cases e with
      | loan => exact childRel_refl (some w)
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩
  | @activatedResLoan A α β τ_p τ_c τ_c' τ_f τ_f' w _ _ _ _ _ =>
      cases e with
      | loan => exact childRel_refl (some w)
      | deref | bot | var | cycle | field | ifThenElse => exact .inl ⟨rfl, rfl⟩

/-- **Reads correspond backwards.** -/
theorem read_back : ∀ (P : PathElems) {A : BC.LftSet} {v v' x' : Value},
    Value.VGE_m123D D Δ Γ A v v' → Read v' P x' →
      ∃ A' x, Read v P x ∧ Value.VGE_m123D D Δ Γ A' x x'
  | [], A, v, _, _, h, hr => by
      obtain rfl := hr.det (.base rfl rfl)
      exact ⟨A, v, .base rfl rfl, h⟩
  | e :: P, _, _, _, _, h, hr => by
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rcases h.childRel e with ⟨-, hn⟩ | ⟨A₁, x, x₁, hx, hx₁, hv⟩
      · rw [hn] at hc'
        cases hc'
      · rw [hx₁] at hc'
        cases hc'
        obtain ⟨A', y, hry, hvy⟩ := read_back P hv hrc
        exact ⟨A', y, Read.cons_iff.mpr ⟨x, hx, hry⟩, hvy⟩

/-- **Reads correspond forwards.** -/
theorem read_fwd : ∀ (P : PathElems) {A : BC.LftSet} {v v' x : Value},
    Value.VGE_m123D D Δ Γ A v v' → Read v P x →
      ∃ A' x', Read v' P x' ∧ Value.VGE_m123D D Δ Γ A' x x'
  | [], A, _, v', _, h, hr => by
      obtain rfl := hr.det (.base rfl rfl)
      exact ⟨A, v', .base rfl rfl, h⟩
  | e :: P, _, _, _, _, h, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      rcases h.childRel e with ⟨hn, -⟩ | ⟨A₁, x₀, x₁, hx₀, hx₁, hv⟩
      · rw [hn] at hc
        cases hc
      · rw [hx₀] at hc
        cases hc
        obtain ⟨A', y, hry, hvy⟩ := read_fwd P hv hrc
        exact ⟨A', y, Read.cons_iff.mpr ⟨x₁, hx₁, hry⟩, hvy⟩

/-- At a live mutable borrow, the source of a VGE is the same borrow (content VGE'd). -/
theorem inv_mutBorrow {A : BC.LftSet} {x : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Value.VGE_m123D D Δ Γ A x (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ A' w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Value.VGE_m123D D Δ Γ A' w w' := by
  generalize ht : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w' = t at h
  cases h with
  | refl => exact ⟨∅, w', ht.symm, .refl⟩
  | mutBorrow hv =>
      injection ht with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, _, rfl, hv⟩
  | hide | shrLoan | box | fakeMutLoan | tuple | mutLoan | cyclicMutLoan | virtualMutLoan
  | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow | cyclicResBorrow
  | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan | ifThenElse | cons
  | unfold => cases ht

/-- At a variable node, the source of a VGE is the same node. -/
theorem inv_var {A : BC.LftSet} {x : Value} {a : String} {w : Value}
    (h : Value.VGE_m123D D Δ Γ A x (.var a w)) : x = .var a w := by
  generalize ht : Value.var a w = t at h
  cases h with
  | refl => rfl
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse | cons | unfold => cases ht

/-- At a folded ADT with a hidden lifetime, the target of a VGE is the same ADT. -/
theorem inv_hiding {A : BC.LftSet} {x' : Value} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hη : ηs ≠ [])
    (h : Value.VGE_m123D D Δ Γ A (.adt T n false αs τs υs ηs ζ φ) x') :
    x' = .adt T n false αs τs υs ηs ζ φ := by
  generalize hs : Value.adt T n false αs τs υs ηs ζ φ = s at h
  cases h with
  | refl => rfl
  | cons => cases hs
  | unfold =>
      injection hs with h1 h2 h3 h4 h5 h6 h7
      exact absurd h7 hη
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse => cases hs

end Value.VGE_m123D

/-- Proof-only (round m123D): **the content typings at `∅` are transported along every VGE**, in
    every context: the only piece of `Value.VGERider_m123D` not kept by every VGE
    (`Value.vgeRider_of_contentDown_m123D`). Verdict: FALSE-as-stated (argued): it asks no
    well-formedness and quantifies over every VGE, and an in-place unfold whose fields are left
    unchanged turns a folded view `T⟨αs, τs⟩` into `T.C⟨τs⟩ (field views)`, which is below
    `T⟨αs, τs⟩` only through the field typings of the folded value (at its index, in the
    state's context). TRUE-argued for a VGE with no in-place unfold (the view goes down in every
    context and at every index). Kept as the statement of what remains of the rider; the row asks
    `Value.VGERealRider_m123D` (only the realizing VGE, see `reports/bc3-wD-m123.md`). -/
def Value.VGEContentDown_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (A : BC.LftSet) (w w' : Value), Value.VGE_m123D D Δ Γ A w w' →
    ∀ (Γk : BC.LftCtx) (τ : BC.Ty), HasType D Δ Γk ∅ w τ → HasType D Δ Γk ∅ w' τ

/-- **The rider from the content transport** (round m123D, proved): positions, headers,
    variable nodes and hiding folds are kept by every VGE; only the content typings are asked. -/
theorem Value.vgeRider_of_contentDown_m123D {Δ : TyVarCtx}
    (hC : Value.VGEContentDown_m123D D Δ) : Value.VGERider_m123D D Δ := by
  intro Γ A v v' h _ _
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => ?_, fun R name w hr => ?_⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨A'', w, rfl, hvw⟩ := Value.VGE_m123D.inv_mutBorrow hvx
    refine ⟨R, w, hrx, hC Γ A'' w w' hvw, fun ch hin => ?_⟩
    obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hrf, hη⟩ := hin
    have hne : ηs ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    obtain ⟨A₁, y, hry, hvy⟩ := Value.VGE_m123D.read_fwd Q_f h hrf
    rw [Value.VGE_m123D.inv_hiding hne hvy] at hry
    exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hry, hη⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    exact ⟨R, by rw [← Value.VGE_m123D.inv_var hvx]; exact hrx⟩

end BorrowCheck.LLBCA

end
