module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
/-- Lean-only: the folded values of `v` met by `transportForgettableBackward`'s descent (outside
    bottoms) have a fold anchor dead in their context, or fields forgettable in their field
    context `Γ ∪ {η⃗, ζ ≤ η⃗}` at the index and position of `Forgettable-Adt`. It follows from
    `Forgettable` itself (`Forgettable.foldsOk`) and from dead anchors with live hidden lifetimes
    (`Value.FoldsOk.of_anchorsDead`). -/
def Value.FoldsOk (D : BC.DeclCtx) (Δ : TyVarCtx) : LftCtx → BC.LftSet → Bool → Value → Prop
  | _, _, _, .lit _ _ => True
  | _, _, _, .var _ _ => True
  | Γ, Α, inside, .tuple vs => Values.FoldsOk D Δ Γ Α inside vs
  | Γ, Α, inside, .variants _ _ _ vs _ => Values.FoldsOk D Δ Γ Α inside vs
  | _, _, _, .mutLoan .. => True
  | Γ, Α, _, .mutBorrow _ _ β _ _ v => v.FoldsOk D Δ Γ (BC.LftSet.filterLe Γ β Α) true
  | _, _, _, .deadMutBorrow .. => True
  | _, _, _, .cyclicMutLoan .. => True
  | Γ, Α, _, .cyclicMutBorrow _ _ α _ _ _ _ v => v.FoldsOk D Δ Γ (BC.LftSet.filterLe Γ α Α) true
  | Γ, Α, _, .pinnedMutBorrow _ _ β _ _ _ v => v.FoldsOk D Δ Γ (BC.LftSet.filterLe Γ β Α) true
  | Γ, Α, inside, .virtualMutLoan _ _ v _ _ => v.FoldsOk D Δ Γ Α inside
  | Γ, Α, inside, .fakeMutLoan _ v => v.FoldsOk D Δ Γ Α inside
  | Γ, Α, inside, .shrLoan vis _ β v =>
      v.FoldsOk D Δ Γ (if vis = true then insert β Α else Α) inside
  | _, _, _, .shrBorrow .. => True
  | _, _, _, .deadShrBorrow .. => True
  | _, _, _, .resBorrow .. => True
  | Γ, Α, inside, .activatedResBorrow _ _ _ _ v => v.FoldsOk D Δ Γ Α inside
  | _, _, _, .cyclicResBorrow .. => True
  | Γ, Α, _, .resLoan res _ _ α _ v _ _ _ _ _ =>
      res = true → v.FoldsOk D Δ Γ (BC.LftSet.filterLe Γ α Α) true
  | Γ, Α, inside, .activatedResLoan _ _ _ _ _ v => v.FoldsOk D Δ Γ Α inside
  | _, _, _, .cyclicResLoan .. => True
  | Γ, Α, _, .box v => v.FoldsOk D Δ Γ Α true
  | Γ, Α, inside, .adt _ _ _ _ _ vs ηs ζ _ =>
      (BC.LftDead Γ ζ ∨ ∀ k (hk : k < vs.length),
        Forgettable D Δ (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
          (⟨some ζ, some η⟩ : BC.LftOptConstraint))) Α inside vs[k]) ∧
      Values.FoldsOk D Δ (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
          (⟨some ζ, some η⟩ : BC.LftOptConstraint))) Α inside vs
  | _, _, _, .bot _ _ => True
  | _, _, _, .fnPtr .. => True
  | Γ, Α, inside, .ifThenElse _ _ v _ _ => v.FoldsOk D Δ Γ Α inside

def Values.FoldsOk (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → BC.LftSet → Bool → List Value → Prop
  | _, _, _, [] => True
  | Γ, Α, inside, v :: vs => v.FoldsOk D Δ Γ Α inside ∧ Values.FoldsOk D Δ Γ Α inside vs
end

theorem Values.FoldsOk.get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {vs : List Value} (h : Values.FoldsOk D Δ Γ Α inside vs) :
    ∀ k (hk : k < vs.length), vs[k].FoldsOk D Δ Γ Α inside := by
  induction vs with
  | nil => intro k hk; simp at hk
  | cons v vs ih =>
      intro k hk
      cases k with
      | zero => exact h.1
      | succ k => exact ih h.2 k (by simpa using hk)

theorem Values.FoldsOk.of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {vs : List Value}
    (h : ∀ k (hk : k < vs.length), vs[k].FoldsOk D Δ Γ Α inside) :
    Values.FoldsOk D Δ Γ Α inside vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun k hk => h (k + 1) (by simpa using hk))⟩

mutual
/-- Inside a mutable borrow the index of `Value.FoldsOk` is inert, as `Forgettable`'s is. -/
theorem Value.FoldsOk.change_alpha_inside {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α Α' : BC.LftSet} {v : Value},
      v.FoldsOk D Δ Γ Α true → v.FoldsOk D Δ Γ Α' true
  | _, _, _, .lit _ _, _ => trivial
  | _, _, _, .var _ _, _ => trivial
  | _, _, _, .tuple vs, h => Values.FoldsOk.change_alpha_inside (vs := vs) h
  | _, _, _, .variants _ _ _ vs _, h => Values.FoldsOk.change_alpha_inside (vs := vs) h
  | _, _, _, .mutLoan .., _ => trivial
  | _, _, _, .mutBorrow _ _ _ _ _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .deadMutBorrow .., _ => trivial
  | _, _, _, .cyclicMutLoan .., _ => trivial
  | _, _, _, .cyclicMutBorrow _ _ _ _ _ _ _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .pinnedMutBorrow _ _ _ _ _ _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .virtualMutLoan _ _ v _ _, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .fakeMutLoan _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .shrLoan _ _ _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .shrBorrow .., _ => trivial
  | _, _, _, .deadShrBorrow .., _ => trivial
  | _, _, _, .resBorrow .., _ => trivial
  | _, _, _, .activatedResBorrow _ _ _ _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .cyclicResBorrow .., _ => trivial
  | _, _, _, .resLoan _ _ _ _ _ v _ _ _ _ _, h => fun hr =>
      Value.FoldsOk.change_alpha_inside (v := v) (h hr)
  | _, _, _, .activatedResLoan _ _ _ _ _ v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .cyclicResLoan .., _ => trivial
  | _, _, _, .box v, h => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, .adt _ _ _ _ _ vs _ _ _, h =>
      ⟨h.1.imp_right fun hf k hk => (hf k hk).change_alpha_inside,
        Values.FoldsOk.change_alpha_inside (vs := vs) h.2⟩
  | _, _, _, .bot _ _, _ => trivial
  | _, _, _, .fnPtr .., _ => trivial
  | _, _, _, .ifThenElse _ _ v _ _, h => Value.FoldsOk.change_alpha_inside (v := v) h

theorem Values.FoldsOk.change_alpha_inside {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α Α' : BC.LftSet} {vs : List Value},
      Values.FoldsOk D Δ Γ Α true vs → Values.FoldsOk D Δ Γ Α' true vs
  | _, _, _, [], _ => trivial
  | _, _, _, v :: vs, h =>
      ⟨Value.FoldsOk.change_alpha_inside (v := v) h.1,
        Values.FoldsOk.change_alpha_inside (vs := vs) h.2⟩
end

/-- The cover premise of `Forgettable.change_alpha` passes below a shared loan. -/
theorem BC.LftSet.cover_ite_insert {Γ : LftCtx} {Α Α' : BC.LftSet} {inside vis : Bool}
    {β : Option Lifetime}
    (hΑ : ∀ b ∈ Α, inside = true ∨ BC.LftDead Γ b ∨ ∃ γ ∈ Α', BC.LftLe Γ b γ) :
    ∀ b ∈ (if vis = true then insert β Α else Α), inside = true ∨ BC.LftDead Γ b ∨
      ∃ γ ∈ (if vis = true then insert β Α' else Α'), BC.LftLe Γ b γ := by
  intro b hb
  by_cases hvt : vis = true
  · rw [if_pos hvt] at hb ⊢
    rcases Finset.mem_insert.mp hb with rfl | hbΑ
    · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.reflOld rfl⟩)
    · exact BC.LftSet.allowed_insert (hΑ b hbΑ)
  · rw [if_neg hvt] at hb ⊢
    exact hΑ b hb

/-- Hidden lifetimes live in `Γ` are live in a field context `Γ ∪ {η⃗, ζ ≤ η⃗}`. -/
theorem BC.LftCtx.live_extend_anchor {Γ : LftCtx} {ηs : List Lifetime}
    {ζ : Option Lifetime} {x : Lifetime} (hx : x ∈ Γ.live) :
    x ∈ (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))).live :=
  (BC.LftCtx.mem_extend_live_iff_of_longer (BC.anchorConstraints_longer ζ ηs)).mpr (Or.inl hx)

mutual
/-- `Forgettable.change_alpha` for `Value.FoldsOk`. -/
theorem Value.FoldsOk.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α Α' : BC.LftSet} {inside : Bool} {v : Value},
      v.FoldsOk D Δ Γ Α inside →
      (∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
      v.HiddenLive Γ → v.FoldsOk D Δ Γ Α' inside
  | _, _, _, _, .lit _ _, _, _, _ => trivial
  | _, _, _, _, .var _ _, _, _, _ => trivial
  | _, _, _, _, .tuple vs, h, hΑ, hl => Values.FoldsOk.change_alpha (vs := vs) h hΑ hl
  | _, _, _, _, .variants _ _ _ vs _, h, hΑ, hl => Values.FoldsOk.change_alpha (vs := vs) h hΑ hl
  | _, _, _, _, .mutLoan .., _, _, _ => trivial
  | _, _, _, _, .mutBorrow _ _ _ _ _ v, h, _, _ => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, _, .deadMutBorrow .., _, _, _ => trivial
  | _, _, _, _, .cyclicMutLoan .., _, _, _ => trivial
  | _, _, _, _, .cyclicMutBorrow _ _ _ _ _ _ _ v, h, _, _ =>
      Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, _, .pinnedMutBorrow _ _ _ _ _ _ v, h, _, _ =>
      Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, _, .virtualMutLoan _ _ v _ _, h, hΑ, hl =>
      Value.FoldsOk.change_alpha (v := v) h hΑ hl
  | _, _, _, _, .fakeMutLoan _ v, h, hΑ, hl => Value.FoldsOk.change_alpha (v := v) h hΑ hl
  | _, _, _, _, .shrLoan _ _ _ v, h, hΑ, hl =>
      Value.FoldsOk.change_alpha (v := v) h (BC.LftSet.cover_ite_insert hΑ) hl
  | _, _, _, _, .shrBorrow .., _, _, _ => trivial
  | _, _, _, _, .deadShrBorrow .., _, _, _ => trivial
  | _, _, _, _, .resBorrow .., _, _, _ => trivial
  | _, _, _, _, .activatedResBorrow _ _ _ _ v, h, hΑ, hl =>
      Value.FoldsOk.change_alpha (v := v) h hΑ hl
  | _, _, _, _, .cyclicResBorrow .., _, _, _ => trivial
  | _, _, _, _, .resLoan _ _ _ _ _ v _ _ _ _ _, h, _, _ => fun hr =>
      Value.FoldsOk.change_alpha_inside (v := v) (h hr)
  | _, _, _, _, .activatedResLoan _ _ _ _ _ v, h, hΑ, hl =>
      Value.FoldsOk.change_alpha (v := v) h hΑ hl
  | _, _, _, _, .cyclicResLoan .., _, _, _ => trivial
  | _, _, _, _, .box v, h, _, _ => Value.FoldsOk.change_alpha_inside (v := v) h
  | _, _, _, _, .adt _ _ _ _ _ vs ηs ζ _, h, hΑ, hl => by
      have hΑh := BC.LftSet.allowed_extend_anchor (ηs := ηs) (ζ := ζ) hΑ
        (fun η hη _ hn => absurd (hl η (List.mem_append_left _ hη)) hn)
      have hlh : ∀ η ∈ Values.hidden vs, η ∈ (_ : LftCtx).live := fun η hη =>
        BC.LftCtx.live_extend_anchor (ηs := ηs) (ζ := ζ) (hl η (List.mem_append_right _ hη))
      exact ⟨h.1.imp_right fun hf k hk => (hf k hk).change_alpha hΑh
          (fun η hη => hlh η (Values.mem_hidden_of_getElem hk hη)),
        Values.FoldsOk.change_alpha (vs := vs) h.2 hΑh hlh⟩
  | _, _, _, _, .bot _ _, _, _, _ => trivial
  | _, _, _, _, .fnPtr .., _, _, _ => trivial
  | _, _, _, _, .ifThenElse _ _ v _ _, h, hΑ, hl => Value.FoldsOk.change_alpha (v := v) h hΑ hl

theorem Values.FoldsOk.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α Α' : BC.LftSet} {inside : Bool} {vs : List Value},
      Values.FoldsOk D Δ Γ Α inside vs →
      (∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
      (∀ η ∈ Values.hidden vs, η ∈ Γ.live) → Values.FoldsOk D Δ Γ Α' inside vs
  | _, _, _, _, [], _, _, _ => trivial
  | _, _, _, _, v :: vs, h, hΑ, hl =>
      ⟨Value.FoldsOk.change_alpha (v := v) h.1 hΑ
          (fun η hη => hl η (List.mem_append_left _ hη)),
        Values.FoldsOk.change_alpha (vs := vs) h.2 hΑ
          (fun η hη => hl η (List.mem_append_right _ hη))⟩
end

/-- `Value.FoldsOk` only weakens as the index grows. -/
theorem Value.FoldsOk.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value} (h : v.FoldsOk D Δ Γ Α inside)
    (hsub : Α ⊆ Α') (hl : v.HiddenLive Γ) : v.FoldsOk D Δ Γ Α' inside :=
  h.change_alpha (fun β hβ => Or.inr (Or.inr ⟨β, hsub hβ, BC.LftLe.reflOld rfl⟩)) hl

/-- A forgettable value meets `Value.FoldsOk` at the same context, index and position. -/
theorem Forgettable.foldsOk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value} (h : Forgettable D Δ Γ Α inside v) :
    v.FoldsOk D Δ Γ Α inside := by
  induction h with
  | var hv | lit hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv
  | shrBorrow hv | deadShrBorrow hv | resBorrow hv | cyclicResLoan hv
  | cyclicResBorrow hv | bot hv | fnPtr hv =>
      subst hv; trivial
  | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | shrLoan hv _ _ ih
  | activatedResBorrow hv _ _ ih | activatedResLoan hv _ _ ih | box hv _ ih
  | mutBorrow hv _ _ ih | cyclicMutBorrow hv _ _ ih | pinnedMutBorrow hv _ _ ih =>
      subst hv; exact ih
  | resLoan hv _ _ _ ih => subst hv; exact fun _ => ih
  | tuple hv _ ih => subst hv; exact Values.FoldsOk.of_get ih
  | variants hv _ _ ih => subst hv; exact Values.FoldsOk.of_get ih
  | adt hv _ _ _ _ _ _ hΓh hf ih =>
      subst hv hΓh
      exact ⟨Or.inr hf, Values.FoldsOk.of_get ih⟩
  | ifThenElse hv _ _ ih => subst hv; exact ih

mutual
/-- Dead fold anchors with live hidden lifetimes give `Value.FoldsOk` at any index: the field
    context of every folded value met is the context itself. -/
theorem Value.FoldsOk.of_anchorsDead {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value},
      v.AnchorsDead Γ → v.HiddenLive Γ → v.FoldsOk D Δ Γ Α inside
  | _, _, _, .lit _ _, _, _ => trivial
  | _, _, _, .var _ _, _, _ => trivial
  | _, _, _, .tuple vs, h, hl => Values.FoldsOk.of_anchorsDead (vs := vs) h hl
  | _, _, _, .variants _ _ _ vs _, h, hl => Values.FoldsOk.of_anchorsDead (vs := vs) h hl
  | _, _, _, .mutLoan .., _, _ => trivial
  | _, _, _, .mutBorrow _ _ _ _ _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .deadMutBorrow .., _, _ => trivial
  | _, _, _, .cyclicMutLoan .., _, _ => trivial
  | _, _, _, .cyclicMutBorrow _ _ _ _ _ _ _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .pinnedMutBorrow _ _ _ _ _ _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .virtualMutLoan _ _ v _ _, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .fakeMutLoan _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .shrLoan _ _ _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .shrBorrow .., _, _ => trivial
  | _, _, _, .deadShrBorrow .., _, _ => trivial
  | _, _, _, .resBorrow .., _, _ => trivial
  | _, _, _, .activatedResBorrow _ _ _ _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .cyclicResBorrow .., _, _ => trivial
  | _, _, _, .resLoan _ _ _ _ _ v _ _ _ _ _, h, hl => fun _ =>
      Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .activatedResLoan _ _ _ _ _ v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | _, _, _, .cyclicResLoan .., _, _ => trivial
  | _, _, _, .box v, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl
  | Γ, _, _, .adt _ _ _ _ _ vs ηs ζ _, h, hl => by
      have hΓh := BC.LftCtx.extend_anchor_eq_of_live (Γ := Γ) (ζ := ζ)
        (fun η hη => hl η (List.mem_append_left _ hη)) h.1
      refine ⟨Or.inl h.1, ?_⟩
      rw [hΓh]
      exact Values.FoldsOk.of_anchorsDead (vs := vs) h.2
        (fun η hη => hl η (List.mem_append_right _ hη))
  | _, _, _, .bot _ _, _, _ => trivial
  | _, _, _, .fnPtr .., _, _ => trivial
  | _, _, _, .ifThenElse _ _ v _ _, h, hl => Value.FoldsOk.of_anchorsDead (v := v) h hl

theorem Values.FoldsOk.of_anchorsDead {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {vs : List Value},
      Values.AnchorsDead Γ vs → (∀ η ∈ Values.hidden vs, η ∈ Γ.live) →
      Values.FoldsOk D Δ Γ Α inside vs
  | _, _, _, [], _, _ => trivial
  | _, _, _, v :: vs, h, hl =>
      ⟨Value.FoldsOk.of_anchorsDead (v := v) h.1
          (fun η hη => hl η (List.mem_append_left _ hη)),
        Values.FoldsOk.of_anchorsDead (vs := vs) h.2
          (fun η hη => hl η (List.mem_append_right _ hη))⟩
end

/-- Lean-only: `v'` keeps `v`'s `Value.FoldsOk` at every weakening `Γe` of `Γ` that keeps its
    live lifetimes, and at every index covering `Α` (the premise of `Forgettable.change_alpha`).
    The BC → LLBCα subtyping lift guarantees it: it rebuilds the containers around the folded
    values but retains their fields verbatim (`transportSubtypeBackwardCoreHKept`). -/
def Value.FoldsKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v v' : Value) : Prop :=
  ∀ ⦃Γe : LftCtx⦄ ⦃Αe : BC.LftSet⦄ ⦃inside : Bool⦄, BC.Ctx.Le Γ Γe →
    (∀ x ∈ Γ.live, x ∈ Γe.live) →
    (∀ β ∈ Α, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ) →
    v.FoldsOk D Δ Γe Αe inside → v'.FoldsOk D Δ Γe Αe inside

/-- `v'` keeps the dead fold anchors of `v`, and its contained fold anchors wherever `v` has dead
    fold anchors. A derivation built by the transport (`transportSubtypeSequenceBackward`) has
    this property, but not every subtyping derivation (`Subtype.anchors`): Subtype-Bot-Bot-Value
    may wrap a Subtype-VirtualMutableLoan-Right below a bottom. So it is threaded from the
    transport to the steps writing its result. -/
def Value.ACKept (v v' : Value) : Prop :=
  ∀ {Γa : BC.LftCtx}, v.AnchorsDead Γa →
    v'.AnchorsDead Γa ∧ (v.AnchorsContained Γa → v'.AnchorsContained Γa)

theorem Value.ACKept.refl (v : Value) : v.ACKept v := fun hd => ⟨hd, id⟩

theorem Value.ACKept.trans {v₀ v₁ v₂ : Value} (h₀ : v₀.ACKept v₁) (h₁ : v₁.ACKept v₂) :
    v₀.ACKept v₂ := fun hd =>
  ⟨(h₁ (h₀ hd).1).1, fun hc => (h₁ (h₀ hd).1).2 ((h₀ hd).2 hc)⟩

theorem Value.FoldsKept.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    (v : Value) : v.FoldsKept D Δ Γ Α v :=
  fun _ _ _ _ _ _ h => h

theorem Value.FoldsKept.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v₀ v₁ v₂ : Value} (h₀ : v₀.FoldsKept D Δ Γ Α v₁) (h₁ : v₁.FoldsKept D Δ Γ Α v₂) :
    v₀.FoldsKept D Δ Γ Α v₂ :=
  fun _ _ _ hle hl hΑ h => h₁ hle hl hΑ (h₀ hle hl hΑ h)

/-- A target meeting `Value.FoldsOk` everywhere (no folded value on the descent) is kept. -/
theorem Value.FoldsKept.of_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v v' : Value}
    (h : ∀ Γe Αe inside, v'.FoldsOk D Δ Γe Αe inside) : v.FoldsKept D Δ Γ Α v' :=
  fun _ _ _ _ _ _ _ => h _ _ _

/-- `Value.FoldsKept` below a mutable borrow, where the index is inert. -/
theorem Value.FoldsKept.apply_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γe : LftCtx}
    {Α X Y : BC.LftSet} {w w' : Value} (h : w.FoldsKept D Δ Γ Α w') (hle : BC.Ctx.Le Γ Γe)
    (hl : ∀ x ∈ Γ.live, x ∈ Γe.live) (hw : w.FoldsOk D Δ Γe X true) :
    w'.FoldsOk D Δ Γe Y true :=
  Value.FoldsOk.change_alpha_inside (h hle hl (fun _ _ => Or.inl rfl) hw)

/-- A hidden mutable loan's arbitrary functional image can be forgotten once
    its wrapper is rebuilt at the dead current lifetime. -/
private theorem forgettableOfHiddenMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .mutLoan false ℓ α₀ α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  subst hτ
  subst hv
  exact .mutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))

/-- The analogous reconstruction for a hidden cyclic mutable loan. -/
private theorem forgettableOfHiddenCyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .cyclicMutLoan false ℓ Α_c α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  subst hτ
  subst hv
  exact .cyclicMutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.1 rfl)))

/-- BC forgettability of the exact functional image of a well-formed value
    implies LLBCα forgettability, given its folded values' own fields (`Value.FoldsOk`):
    BC's forgettability of a folded value only speaks of its header. -/
theorem transportForgettableBackwardFolds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ)
    (hHL : v.HiddenLive Γ)
    (hanc : v.FoldsOk D Δ Γ Α inside) :
    Forgettable D Δ Γ Α inside v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v τ Α inside allowDead with
  | h n ih =>
      subst τ
      have hH := hforget.forgetHead hD (hwf.toBC.toWF hwf.toBC_closed)
      cases v with
      | lit q lv => exact .lit rfl
      | fnPtr f τs τ_fn => exact .fnPtr rfl
      | ifThenElse s b inner τ_i_0 τ =>
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.ForgetHead] at hH
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1 rfl hH.2 hHL hanc rfl) hH.1
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.ForgetHead] at hH
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1 rfl hH.1 hHL hanc rfl) hH.2
      | var name inner =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          exact .var rfl hH
      | tuple vs =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          refine .tuple rfl (fun i hi => ?_)
          apply ih (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf i hi)
            (Values.AllValidLifetimes.get hval i hi) rfl ?_
            (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη)) (Values.FoldsOk.get hanc i hi)
            rfl
          · have hlt := Value.getElem_size_lt vs i hi
            omega
          · exact hH _ (List.mem_map_of_mem (List.getElem_mem hi))
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenMutLoan hwf rfl rfl hforget
          | true =>
              simp only [Value.toBC] at hforget
              exact .mutLoan rfl hforget
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          refine .mutBorrow rfl hH.1 ?_
          -- inside an indirection the index is inert: run the IH at the content's WF index
          have hc := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hval.2.2.2.2 rfl hH.2.change_alpha_inside hHL
            (Value.FoldsOk.change_alpha_inside hanc) rfl
          exact hc.change_alpha_inside
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          exact .deadMutBorrow rfl hH.1
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenCyclicMutLoan hwf rfl rfl hforget
          | true =>
              exact .cyclicMutLoan rfl (by simpa only [Value.toBC] using hforget)
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          -- the content is typed at `τ_c` (WF), whose forgettability BC checks
          have hi : BC.Forgettable D Δ.toBC Γ ∅ true inner.toBC :=
            hwf.2.2.1.forgettable_leftRecCS hH.2.change_alpha_inside
          have hc := ih (sizeOf inner) (by
            simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hval.2.2.2.2.2.2 rfl hi.change_alpha_inside hHL
            (Value.FoldsOk.change_alpha_inside hanc) rfl
          exact .cyclicMutBorrow rfl
            (hH.1.mono (BC.Ctx.Le.kill_dead hwf.2.1))
            hc.change_alpha_inside
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          have hi : BC.Forgettable D Δ.toBC Γ ∅ true inner.toBC :=
            hwf.2.2.1.forgettable_leftRecCS hH.2.change_alpha_inside
          have hc := ih (sizeOf inner) (by
            simp only [Value.pinnedMutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hval.2.2.2.2.2 rfl hi.change_alpha_inside hHL
            (Value.FoldsOk.change_alpha_inside hanc) rfl
          exact .pinnedMutBorrow rfl hH.1 hc.change_alpha_inside
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC] at hforget hH
          simp only [BC.ForgetHead] at hH
          obtain ⟨hdead, hinner, -⟩ := hH
          cases inside with
          | true =>
              exact .virtualMutLoan rfl hforget hwf.2.2.2.2.1.of_empty_alpha
          | false =>
              have hcurrentDead : BC.LftDead Γ (some α) := by
                rcases hdead with he | hd
                · cases he
                · exact hd
              have hfixedDead : BC.LftDead Γ (some α₀) :=
                .leDead hcurrentDead hwf.2.1
              have hbaseForget : BC.Forgettable D Δ.toBC Γ Α false τ_f :=
                (hwf.2.2.2.1.baseToLatest).forgettable_left hinner
              have hkillForget :
                  BC.Forgettable D Δ.toBC (Γ.killOpt (some α₀)) Α false inner.toBC :=
                hwf.2.2.1.forgettable_leftRecCS
                  (hbaseForget.mono (BC.Ctx.Le.kill_self Γ (some α₀)))
              have hcurrentForget :=
                hkillForget.mono (BC.Ctx.Le.kill_dead_reverse hfixedDead)
              refine .virtualMutLoan rfl hforget ?_
              exact ih (sizeOf inner) (by
                simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
                omega) hwf.1 hval.2.2.1 rfl hcurrentForget hHL hanc rfl
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          refine .fakeMutLoan rfl hH.1 ?_
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hval.2 rfl hH.2.1 hHL hanc rfl
      | shrLoan vis ℓ α inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              refine .shrLoan rfl (by simp) ?_
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 rfl hforget hHL hanc rfl
          | true =>
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
              refine .shrLoan rfl (fun _ => hH.1) ?_
              rw [if_pos rfl]
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 rfl hH.2.1 hHL hanc rfl
      | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
          cases res with
          | false =>
              obtain ⟨hd, ht, hf⟩ := hwf.2.2.2.2.2.2.2.1 rfl
              have hfuture : BC.Forgettable D Δ.toBC Γ Α inside
                  (.mutLoan β (latestFuture τ_f τs)) := by
                cases vis with
                | false =>
                    simp only [Value.toBC] at hforget
                    exact .mutLoan rfl hforget (Or.inr (hwf.2.2.2.2.2.2.2.2.1 rfl))
                | true => simpa only [Value.toBC] using hforget
              exact .resLoan rfl
                (ht.mono (BC.Ctx.Le.kill_self Γ α)) hf.change_alpha_inside hfuture
          | true =>
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
              obtain ⟨⟨hsub, hcurrent⟩, hdead, hfi, -⟩ := hH
              have hc := ih (sizeOf inner) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega) hwf.2.2.2.1 hval.2.2.2.2.1 rfl hcurrent.change_alpha_inside hHL
                (Value.FoldsOk.change_alpha_inside (hanc rfl)) rfl
              exact .resLoan rfl hsub (hc.change_alpha_inside)
                (.mutLoan rfl hfi hdead)
      | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f =>
          cases res_b with
          | false => exact .resBorrow rfl (by simpa only [Value.toBC] using hforget)
          | true =>
              simp only [Value.toBC] at hforget
              exact .resBorrow rfl (.subtype (.resBorrowRight (α := some α) rfl rfl) hforget)
      | activatedResLoan α τ_p τ_c β τ_f inner =>
          simp only [Value.toBC] at hforget hH
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          obtain ⟨⟨hsub, -⟩, hdead, hfi, -⟩ := hH
          have hi := hwf.2.2.2.forgettable_leftRecCS
            (BC.Forgettable.mutLoan rfl hfi hdead)
          exact .activatedResLoan rfl hsub
            (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.2.1 hval.2.2.1 rfl hi hHL hanc rfl)
      | activatedResBorrow α τ_p β τ_f inner =>
          simp only [Value.toBC] at hforget
          have hi := hwf.2.2.forgettable_leftRecCS
            (BC.Forgettable.subtype (.resBorrowRight rfl rfl) hforget)
          exact .activatedResBorrow rfl hforget
            (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.1 hval.2.2.1 rfl hi hHL hanc rfl)
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact .cyclicResLoan rfl
                (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))
          | true =>
              simp only [Value.toBC] at hforget
              exact .cyclicResLoan rfl hforget
      | cyclicResBorrow ℓ Α_c β₀ β τ_f τ_p τs =>
          simp only [Value.toBC] at hforget
          exact .cyclicResBorrow rfl hforget
      | box inner =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          refine .box rfl ?_
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hval rfl hH hHL hanc rfl
      | adt T m cons αs τs vs ηs ζ φ =>
          obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hm, hc, hnc, hlen, hcomp, htype, hvsW, -⟩ :=
            hwf
          have hlenvs : vs.length = (T_d.ctor m).fields.length := by
            simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
              List.length_map] using hlen
          have hvs : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hval.2
            | some _ => exact hval.2.2.2.2
          cases cons with
          | true =>
              obtain ⟨rfl, rfl, rfl⟩ := hc rfl
              simp only [Value.toBC, BC.ForgetHead] at hH
              refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                (by simp) rfl (fun k hk => ?_)
              simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil]
              have hfo : Values.FoldsOk D Δ Γ Α inside vs := by
                have h := hanc.2
                simpa only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil]
                  using h
              apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvsW k hk)
                (Values.AllValidLifetimes.get hvs k hk) rfl ?_
                (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                (Values.FoldsOk.get hfo k hk) rfl
              · have hlt := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact hH _ (List.mem_map_of_mem (List.getElem_mem hk))
          | false =>
              have hsome : ∃ lfts, αs = some lfts := by
                cases αs with
                | none => simp at hshape
                | some lfts => exact ⟨lfts, rfl⟩
              obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                at hlen hcomp htype
              simp only [Value.toBC] at hforget hH
              rw [coeLft_eq_map] at hforget hH
              simp only [BC.ForgetHead, List.map_map, Function.comp_def,
                BC.LftVar.toFree?_ofOpt, List.map_id'] at hH
              rcases hanc.1 with hdead | hfields
              · /- The hidden lifetimes are live and the anchor is dead: the field context
                   `Γ ∪ {η⃗, ζ ≤ η⃗}` of Forgettable-Adt is `Γ`, and the fields are typed in
                   `kill(Γ, ζ) = Γ` at the hidden instantiation `η⃗`, which BC's forgettability
                   of the folded type covers. -/
                have hηs : ∀ η ∈ ηs, η ∈ Γ.live := fun η hη => hHL η (List.mem_append_left _ hη)
                have hΓh := BC.LftCtx.extend_anchor_eq_of_live (ζ := ζ) hηs hdead
                have hkill : Γ.killOpt ζ = Γ := BC.LftCtx.kill_eq_of_dead hdead
                have hfo : Values.FoldsOk D Δ Γ Α inside vs := by
                  have h := hanc.2
                  rwa [hΓh] at h
                refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                  (fun _ => ⟨lfts, θ₀, rfl, (hlenα lfts θ₀ rfl).1.symm, hforget⟩) rfl
                  (fun k hk => ?_)
                rw [hΓh]
                have hsub := htype trivial k hk (hlen ▸ hk)
                rw [hkill] at hsub
                apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvsW k hk)
                  (Values.AllValidLifetimes.get hvs k hk) rfl ?_
                  (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                  (Values.FoldsOk.get hfo k hk) rfl
                · have hlt := Values.getElem_sizeOf_lt vs k hk
                  simp only [Value.adt.sizeOf_spec] at hsize
                  omega
                · exact hsub.forgettable_leftRecCS
                    (hH T_d hd m (ηs.map some) _ (List.getElem_mem (hlen ▸ hk)))
              · -- the fields are forgettable in their own field context
                exact .adt rfl hd hshape hlenτ.symm hm hlenvs
                  (fun _ => ⟨lfts, θ₀, rfl, (hlenα lfts θ₀ rfl).1.symm, hforget⟩) rfl hfields
      | variants T idx τs vs V =>
          obtain ⟨hnone, ⟨T_d, hd, hn, hV, -⟩, hvs⟩ := hwf
          obtain ⟨-, ⟨T_d', hd', hτlen, hVlen, hlenF, -⟩, -⟩ :=
            BC.Ty.WellFormedL.variants_iff.mp hV.toL
          obtain rfl := hd.unique hd'
          rw [List.length_set] at hVlen
          have hne : ∀ m υs, BC.Variants.lookup V m = some υs → m ≠ idx := by
            rintro m υs hm rfl
            rw [hnone] at hm
            cases hm
          have hnV : idx < V.length := hVlen ▸ hn
          simp only [Value.toBC, BC.ForgetHead] at hH
          have hset := BC.Variants.lookup_set_self (x := some (vs.map Value.toBC)) hnV
          refine .variants rfl (fun k hk => ?_) ?_
          · apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvs k hk)
              (Values.AllValidLifetimes.get hval.1 k hk) rfl ?_
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hk hη))
              (Values.FoldsOk.get hanc k hk) rfl
            · have hlt := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            · exact hH _ (BC.Variants.lookup_mem hset) _
                (List.mem_map_of_mem (List.getElem_mem hk))
          · refine .variants rfl hd hτlen hVlen.symm (fun m υs hm => (hlenF m υs
                (by rw [BC.Variants.lookup_set_ne (hne m υs hm)]; exact hm)).symm)
              (fun m υs hm k hk => hH υs ?_ _ (List.getElem_mem hk))
            have hmn : m ≠ idx := hne m υs hm
            exact BC.Variants.lookup_mem (by rw [BC.Variants.lookup_set_ne hmn]; exact hm)
      | bot inner τ => exact .bot rfl

/-- `transportForgettableBackwardFolds` for a value whose fold anchors are dead. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ)
    (hHL : v.HiddenLive Γ)
    (hanc : v.AnchorsDead Γ) :
    Forgettable D Δ Γ Α inside v :=
  transportForgettableBackwardFolds hD hwf hval hto hforget hHL
    (Value.FoldsOk.of_anchorsDead hanc hHL)

/-- The content of a pinned mutable borrow is forgettable (Forgettable-PinnedMutableBorrow). -/
theorem Forgettable.pinnedMutBorrow_content {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v : Value}
    (h : Forgettable D Δ K Α inside (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v)) :
    Forgettable D Δ K ∅ true v := by
  generalize hy : Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v = y at h
  cases h with
  | pinnedMutBorrow ht _ hbc =>
      rw [← hy] at ht
      cases ht
      exact hbc.change_alpha_inside
  | _ => subst_vars; simp_all

/-- The content of a cyclic mutable borrow is forgettable (Forgettable-CyclicMutableBorrow). -/
theorem Forgettable.cyclicMutBorrow_content {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (h : Forgettable D Δ K Α inside (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) :
    Forgettable D Δ K ∅ true v := by
  generalize hy : Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v = y at h
  cases h with
  | cyclicMutBorrow ht _ hbc =>
      rw [← hy] at ht
      cases ht
      exact hbc.change_alpha_inside
  | _ => subst_vars; simp_all

end BorrowCheck.LLBCA

end
