module

public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BL.Spec.LdWalkOrder
public import BorrowCheck.BL.Spec.LdOrder

@[expose] public section

/-! (`ldloan`) A write at a place below the type there, at the owner's order, leaves the root below the old root;
    a shared loan relent at its own lifetime is below itself. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

set_option linter.concreteInstances false

variable [Adts] {W : Type*} {A : Type} [Worlds W A] [LeafLe W BCK] {ι : Interp A}

theorem forall₂_set_refl_l {α : Type*} {R : α → α → Prop} (hR : ∀ x, R x x) :
    ∀ {l : List α} {i : Nat} {x x' : α}, l[i]? = some x → R x' x → List.Forall₂ R (l.set i x') l
  | [], _, _, _, h, _ => by simp at h
  | y :: l, 0, x, x', h, r => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact .cons r (List.forall₂_same.2 fun z _ => hR z)
  | y :: l, i + 1, x, x', h, r => by
    simp only [List.getElem?_cons_succ] at h
    exact .cons (hR y) (forall₂_set_refl_l hR h r)

theorem shareIn_write_le {Γ : LftCtx} {τ υ υ' τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P k υ Pi) (hk : k = .noDerefShr) (hw : Ty.Write τ Pi υ' τ')
    (hle : ∀ w : W, w ⊩ shareIn ι υ' ≤ₕ shareIn ι υ) (hpin : (shareIn ι υ').pinOf = (shareIn ι υ).pinOf)
    (hs : υ'.shape = υ.shape) :
    (∀ w : W, w ⊩ shareIn ι τ' ≤ₕ shareIn ι τ) ∧ (shareIn ι τ').pinOf = (shareIn ι τ).pinOf ∧
      τ'.shape = τ.shape := by
  induction hp using Ty.PlaceProj.rec generalizing τ' with
  | base _ hps' => subst hps'; rw [write_nil_inv hw]; exact ⟨hle, hpin, hs⟩
  | derefBox hv _ hps' _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    obtain ⟨h₁, hp₁, e₂⟩ := ih hk hw' hle hpin hs
    refine ⟨fun w => ?_, by simp [Share.pinOf], by simp [Ty.shape, e₂]⟩
    simp only [shareIn_box, shapeOf_eq e₂]
    exact leHf_ptr (h₁ w) (.inr hp₁)
  | derefMutBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv' hw
    obtain ⟨h₁, -, e₂⟩ := ih hk hw' hle hpin hs
    refine ⟨fun w => ?_, by simp [Share.pinOf], by simp [Ty.shape, e₂]⟩
    simp only [shareIn_mutBorrow, shapeOf_eq e₂, layoutOf_eq e₂]
    exact leHf_ptr (leHf_edit_same (h₁ w) (leHf_refl _ _))
  | derefShrBorrow _ _ _ _ hk' _ =>
    subst hk; rcases hk' with h | ⟨_, h, _⟩ <;> cases h
  | enterMutLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv hw
    obtain ⟨h₁, -, e₂⟩ := ih hk hw' hle hpin hs
    exact ⟨fun w => by simp only [shareIn_mutLoan]; exact leHf_loan_loan (h₁ w) fun _ _ => id,
      by simp [Share.pinOf], by simp [Ty.shape, e₂]⟩
  | enterShrLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    obtain ⟨h₁, -, e₂⟩ := ih hk hw' hle hpin hs
    exact ⟨fun w => by simp only [shareIn_shrLoan]; exact leHf_show_show fun v _ => h₁ v,
      by simp [shareIn_shrLoan, Share.pinOf], by simp [Ty.shape, e₂]⟩
  | enterResLoan hv hps' _ _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv' hw
    obtain ⟨h₁, -, e₂⟩ := ih hk hw' hle hpin hs
    refine ⟨fun w => ?_, ?_, by simp [Ty.shape, e₂]⟩
    · simp only [shareIn_resLoan_ite, e₂, layoutOf_eq e₂]
      split
      · exact leHf_edit_of (h₁ w) (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id
      · exact leHf_refl _ _
    · simp only [shareIn_resLoan_ite, e₂, layoutOf_eq e₂]
      split <;> first | rfl | simp [Share.pinOf]
  | fieldTuple hv _ hps' hi _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_tuple_inv hi hw
    obtain ⟨h₁, -, e₂⟩ := ih hk hw' hle hpin hs
    refine ⟨fun w => ?_, by simp [Share.pinOf], ?_⟩
    · simp only [shareIn_tuple, List.map_set]
      exact leHf_tuple (forall₂_set_refl_l (leHf_refl w) (by simp [List.getElem?_eq_getElem hi]) (h₁ w))
    · simp only [Ty.shape]; rw [map_set_getElem _ _ _ hi _ e₂]
  | fieldCons hv _ hps' hf _ ih =>
    subst hv hps'
    obtain ⟨υ₁, rfl, hw'⟩ := write_cons_inv hf hw
    obtain ⟨h₁, -, -⟩ := ih hk hw' hle hpin hs
    refine ⟨fun w => ?_, by simp [Share.pinOf], by simp [Ty.shape]⟩
    simp only [shareIn_cons, List.map_set]
    exact leHf_con (forall₂_set_refl_l (leHf_refl w) (by simp [List.getElem?_eq_getElem hf]) (h₁ w))

/-- Relending a shared loan at its own lifetime, at a place reached without a shared dereference, leaves the root
    below the old root. -/
theorem shareIn_write_relend {Γ : LftCtx} {τ τ_l τ' : Ty} {P : List Proj} {Pi : PathElems} {γ : Option LftVar}
    (hp : Ty.PlaceProj Γ τ P .noDerefShr (.shrLoan γ τ_l) Pi) (hw : Ty.Write τ Pi (.shrLoan γ (.shrLoan γ τ_l)) τ')
    (w : W) : w ⊩ shareIn ι τ' ≤ₕ shareIn ι τ :=
  (shareIn_write_le hp rfl hw (fun _ => by simp only [shareIn_shrLoan]; exact leHf_show_idem)
    (by simp [shareIn_shrLoan, Share.pinOf]) (by simp [Ty.shape])).1 w

end BorrowCheck.BL
