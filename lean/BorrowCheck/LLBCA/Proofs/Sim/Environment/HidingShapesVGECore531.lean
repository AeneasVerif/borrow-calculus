module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Wf

@[expose] public section

/-! # VGE: positions and the view going down (rounds m123D / m126D; moved in round m531A)

Moved verbatim (names kept) in round m531A (`reports/bc3-wA-m531.md`) from
`HidingShapesVGE123Rider.lean` (the child relation, `Value.VGE_m123D.read_back` / `.read_fwd`, the
inversions at a live mutable borrow, a variable node and a folded ADT hiding a lifetime) and from
`HidingShapesUE126Down.lean` (`Value.VGE_m123D.viewDown`: every VGE lowers the view at `∅` in its
context) and from `HidingShapesVGE123Lift.lean` (`Value.VGE_m123D.forgettable`), so that the
walk's ARB dispatch (`Cleanup/WalkArbActLift531.lean`, below
`HidingShapesActLift121` in the import order) can read them. -/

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
  | variants hlen hv _ _ _ _ =>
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
  | unfold | variants => cases ht

/-- At a variable node, the source of a VGE is the same node. -/
theorem inv_var {A : BC.LftSet} {x : Value} {a : String} {w : Value}
    (h : Value.VGE_m123D D Δ Γ A x (.var a w)) : x = .var a w := by
  generalize ht : Value.var a w = t at h
  cases h with
  | refl => rfl
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse | cons | unfold | variants => cases ht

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
  | ifThenElse | variants => cases hs

end Value.VGE_m123D

/-! ## Stored views go down -/

theorem StoredErase_m123D.le_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ₀ : BC.Ty} {τs τs' : List BC.Ty} (h : StoredErase_m123D D Γ τ₀ τs τs')
    (hw : (latestFuture τ₀ τs).WellFormed D Δ.toBC) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture τ₀ τs') (latestFuture τ₀ τs) := by
  rcases h with rfl | ⟨τ', X, rfl, hE⟩
  · exact .refl
  · rw [latestFuture_append_m123D]
    exact hE.le hD hw Γ ∅

theorem TyErase_m123D.le_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Ty} (h : TyErase_m123D D Γ τ τ') (hw : τ.WellFormed D Δ.toBC) :
    BC.Subtype D Δ.toBC Γ ∅ τ' τ := by
  obtain ⟨X, hE⟩ := h
  exact hE.le hD hw Γ ∅

theorem Subtype.empty_mono_m126D {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {A : BC.LftSet}
    {τ τ' : BC.Ty} (h : BC.Subtype D Δ Γ ∅ τ τ') : BC.Subtype D Δ Γ A τ τ' :=
  h.mono_alpha (Finset.empty_subset A)

/-! ## Every VGE goes down -/

/-- **Every VGE lowers the view at `∅`, in its context** (round m126D, proved; needs the
    constructor `unfold`'s premise of round m126D). -/
theorem Value.VGE_m123D.viewDown (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v.toBC.WellFormed D Δ.toBC → BC.Subtype D Δ.toBC Γ ∅ v'.toBC v.toBC := by
  induction h with
  | refl => exact fun _ => .refl
  | @hide A ℓ δ w w' _ _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .trans (ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1) (BC.Subtype.shrIntro_m117C ∅ δ _)
  | @shrLoan A vis ℓ δ w w' _ _ ih =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .shrLoan rfl rfl .refl (Subtype.empty_mono_m126D
            (ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1))
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact ih hw
  | box _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .box rfl rfl (ih (BC.Ty.WellFormed.box_iff.mp hw))
  | fakeMutLoan _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutLoan rfl rfl .refl (ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
  | @tuple A vs vs' hlen _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      have hws := BC.Ty.WellFormed.tuple_iff.mp hw
      refine .tuple rfl rfl (by simp [hlen]) fun i hi => ?_
      have hi' : i < vs.length := by simp at hi; omega
      simp only [List.getElem_map]
      exact ih i hi' (hws _ (List.mem_map.mpr ⟨vs[i], List.getElem_mem hi', rfl⟩))
  | mutBorrow _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (ih (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | @mutLoan A vis ℓ α₀ α τ_f τs τs' hse _ _ =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .mutLoan (α := some α) (β := some α) rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact hse.le_m126D hD hw
  | @cyclicMutLoan A vis ℓ Α_c α τ_f τs τs' hse _ _ =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .mutLoan rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact hse.le_m126D hD hw
  | @virtualMutLoan A α₀ α w τ_f τs τs' hse _ _ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutLoan (α := some α) (β := some α) rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
  | deadMutBorrow hτ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | cyclicMutBorrow hτ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | pinnedMutBorrow hτ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | @resBorrow A res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs τs' hse _ _ =>
      intro hw
      cases res with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .resBorrow (α := some α) (α' := some α) (β := β) (β' := β) rfl rfl .refl .refl (Subtype.empty_mono_m126D
            (hse.le_m126D hD (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1)) .refl
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
            (hse.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | cyclicResBorrow hse _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hse.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | activatedResBorrow hτ _ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .resBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1)) .refl
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ hse _ _ _ _ _ ih =>
      intro hw
      cases res with
      | true =>
          simp only [Value.toBC] at hw ⊢
          obtain ⟨-, -, -, hwc, hwf, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
          exact .resLoan rfl rfl .refl .refl .refl (Subtype.empty_mono_m126D (ih hwc))
            (hse.le_m126D hD hwf)
      | false =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hw ⊢
              exact .mutLoan rfl rfl .refl
                (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
          | false =>
              simp only [Value.toBC] at hw ⊢
              exact hse.le_m126D hD hw
  | @cyclicResLoan A vis ℓ Α_c β₀ β τ_f τs τs' w hse _ _ =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .mutLoan (α := some β) (β := some β) rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact hse.le_m126D hD hw
  | activatedResLoan hc hf _ _ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      obtain ⟨-, -, -, hwc, hwf, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl rfl .refl .refl .refl (Subtype.empty_mono_m126D (hc.le_m126D hD hwc))
        (hf.le_m126D hD hwf)
  | @ifThenElse A s b w w' τ_i_0 τ τ' _ hτ _ ih =>
      intro hw
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hw ⊢
          obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElse rfl rfl (ih hw₀) (hτ.le_m126D hD hw₁)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElse rfl rfl (hτ.le_m126D hD hw₀) (ih hw₁)
  | @cons A T n τs vs vs' ζ φ hlen _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      obtain ⟨-, -, hws⟩ := BC.Ty.WellFormed.cons_iff.mp hw
      refine .cons rfl rfl rfl (fun _ _ => BC.Compat.reflOld rfl) (by simp [hlen]) fun k hk => ?_
      have hk' : k < vs.length := by simp at hk; omega
      simp only [List.getElem_map]
      exact ih k hk' (hws _ (List.mem_map.mpr ⟨vs[k], List.getElem_mem hk', rfl⟩))
  | unfold _ _ _ hdown _ => exact fun _ => hdown
  | @variants A T n τs vs vs' V V' hlen _ hE _ hside ih =>
      intro hw
      obtain ⟨X, hE⟩ := hE
      simp only [Value.toBC] at hw ⊢
      by_cases hnV : n < V.length
      · have hE' := snapErasure_variants_set_m637A (x := some (vs.map Value.toBC)) hE hside.1
        refine .trans (subtype_variants_set_m637A (hE'.wellFormed hD hw) (by simp [hlen])
          fun k hk hk' => ?_) (hE'.le hD hw Γ ∅)
        have hk₀ : k < vs.length := by simp at hk'; omega
        have hwk := hw.variants_inv.2 n _ (BC.Variants.lookup_set_self hnV) k hk'
        simp only [List.getElem_map] at hwk ⊢
        exact ih k hk₀ hwk
      · obtain ⟨V₂, hV₂, hVV, -⟩ := BC.SnapErasure.inv_variants hE
        obtain ⟨-, -, hV⟩ := BC.Ty.variants.inj hV₂
        subst hV
        rw [List.set_eq_of_length_le (by omega)] at hw ⊢
        rw [List.set_eq_of_length_le (by omega)]
        exact hE.le hD hw Γ ∅

/-- **Forgettability of a VGE result** (round m123D, proved): at `inside = true` the index is
    inert, so `Forgettable.of_toBC` at the VGE's own index applies. -/
theorem Value.VGE_m123D.forgettable (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    (hwf : v.WellFormed D Δ Γ A) (hval : v.AllValidLifetimes Γ) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hf : BC.Forgettable D Δ.toBC Γ ∅ true v'.toBC) :
    Forgettable D Δ Γ ∅ true v' :=
  (Forgettable.of_toBC hD (h.wf hD hwf hHL) (h.valid hval) rfl hf.change_alpha_inside
    (h.hiddenLive hHL) ((h.anchors Γ).1 hAD)).change_alpha_inside

end BorrowCheck.LLBCA

end
