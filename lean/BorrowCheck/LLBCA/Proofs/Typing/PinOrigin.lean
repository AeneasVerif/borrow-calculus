module

public import BorrowCheck.LLBCA.Proofs.Typing.InvisibleBorrows
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.HiddenCtx

@[expose] public section

/-!
  The pinnable mutable borrows of the target of an LLBCα subtyping come from pinnable mutable
  borrows of the source (L7.2 across Reorg-Subtype, `RetargetedBindings.pinOrigin`).

  Subtyping keeps every pinning blocker with its content, except two rules:
  - Subtype-VirtualMutableLoan-Dead-Left unwraps a virtual mutable loan whose lifetime is dead.
    Every virtual mutable loan of every value of a derivation from a source whose virtual mutable
    loans are live has a live lifetime (`Value.VmlLive`, carried along the derivation), so this
    rule never applies.
  - Subtype-ReservedLoan may turn `res = false` into `res' = true`. The back-map therefore
    ignores the reserved-loan clause of `Value.PinBlocks` (`Value.PinBlocksW`) and records instead
    that every reserved loan the source path enters is entered by the target path, with the same
    loan (`Value.RLOn`): subtyping never removes a reserved loan from a path.
-/

namespace BorrowCheck.LLBCA

/-- The loan of a reserved loan; `none` for other values. -/
def Value.resLoanId : Value → Option LoanId
  | .resLoan _ ℓ _ _ _ _ _ _ _ _ _ => some ℓ
  | _ => none

/-- `Value.PinBlocks` without its reserved-loan clause. -/
def Value.PinBlocksW (H : Lifetime → Prop) (u : Value) : Prop :=
  u.PinBlocks H ∧ u.resLoanId = none

/-- `Value.PinnableAlong` for `Value.PinBlocksW`. -/
def Value.PinW (H : Lifetime → Prop) (v : Value) (P : PathElems) : Prop :=
  ∀ P₁ e P₂ u, P = P₁ ++ e :: P₂ → Read v P₁ u → ¬ u.PinBlocksW H

/-- The path `P` enters the content of a reserved loan of loan `r`. -/
def Value.RLOn (v : Value) (P : PathElems) (r : LoanId) : Prop :=
  ∃ P₁ e P₂ u, P = P₁ ++ e :: P₂ ∧ Read v P₁ u ∧ u.resLoanId = some r

/-- Every virtual mutable loan of `v` has a live current lifetime. -/
def Value.VmlLive (Γ : BC.LftCtx) (v : Value) : Prop :=
  ∀ P α₀ α inner τ_f τs, Read v P (.virtualMutLoan α₀ α inner τ_f τs) → BC.LftLive Γ α

/-- The weakly pinnable mutable borrows of `v'` are weakly pinnable mutable borrows of `v` with
    the same loan, initial lifetime and initial promise, along a path entering the reserved loans
    the target path enters. -/
def Value.PinOriginW (H : Lifetime → Prop) (v v' : Value) : Prop :=
  ∀ (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → v'.PinW H P' →
    ∃ (P : PathElems) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w : Value),
      Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w) ∧ v.PinW H P ∧ ∀ r, v.RLOn P r → v'.RLOn P' r

/-- The loan and the reservation flag of a reserved loan; `none` for other values. -/
def Value.resLoanFlag : Value → Option (LoanId × Bool)
  | .resLoan res ℓ _ _ _ _ _ _ _ _ _ => some (ℓ, res)
  | _ => none

/-- A reserved loan that blocks pinning is not reserved. -/
theorem Value.resLoanFlag_of_pinBlocks {H : Lifetime → Prop} {u : Value} {r : LoanId}
    (hr : u.resLoanId = some r) (hb : u.PinBlocks H) : u.resLoanFlag = some (r, false) := by
  cases u with
  | resLoan res =>
      cases res <;> simp_all [Value.resLoanId, Value.resLoanFlag, Value.PinBlocks,
        Value.ownHidden, Value.foldInfo]
  | _ => simp [Value.resLoanId] at hr

/-- A reserved loan that does not block pinning is reserved. -/
theorem Value.resLoanFlag_of_not_pinBlocks {H : Lifetime → Prop} {u : Value} {r : LoanId}
    (hr : u.resLoanId = some r) (hb : ¬ u.PinBlocks H) : u.resLoanFlag = some (r, true) := by
  cases u with
  | resLoan res =>
      cases res <;> simp_all [Value.resLoanId, Value.resLoanFlag, Value.PinBlocks]
  | _ => simp [Value.resLoanId] at hr

namespace PinOriginW

theorem pinW_cons {H : Lifetime → Prop} {v : Value} {E : PathElem} {P : PathElems} :
    v.PinW H (E :: P) ↔ ¬ v.PinBlocksW H ∧ ∀ c, v.childAt E = some c → c.PinW H P := by
  constructor
  · intro h
    refine ⟨h [] E P v rfl (.base rfl rfl), fun c hc P₁ e P₂ u hP hu => ?_⟩
    exact h (E :: P₁) e P₂ u (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hu⟩)
  · rintro ⟨hroot, hch⟩ P₁ e P₂ u hP hu
    cases P₁ with
    | nil =>
        cases Read.det hu (.base rfl rfl)
        exact hroot
    | cons a P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hu
        exact hch c hc P₁ e P₂ u rfl hcu

theorem rlOn_nil {v : Value} {r : LoanId} : ¬ v.RLOn [] r := by
  rintro ⟨P₁, e, P₂, u, hP, -, -⟩
  have := congrArg List.length hP
  simp at this

theorem rlOn_cons {v : Value} {E : PathElem} {P : PathElems} {r : LoanId} :
    v.RLOn (E :: P) r ↔ v.resLoanId = some r ∨ ∃ c, v.childAt E = some c ∧ c.RLOn P r := by
  constructor
  · rintro ⟨P₁, e, P₂, u, hP, hu, hr⟩
    cases P₁ with
    | nil =>
        cases Read.det hu (.base rfl rfl)
        exact .inl hr
    | cons a P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hu
        exact .inr ⟨c, hc, P₁, e, P₂, u, rfl, hcu, hr⟩
  · rintro (hr | ⟨c, hc, P₁, e, P₂, u, hP, hu, hr⟩)
    · exact ⟨[], E, P, v, rfl, .base rfl rfl, hr⟩
    · exact ⟨E :: P₁, e, P₂, u, by rw [hP]; rfl, Read.cons_iff.mpr ⟨c, hc, hu⟩, hr⟩

theorem refl {H : Lifetime → Prop} (v : Value) : v.PinOriginW H v :=
  fun P' _ _ α _ τ_p w' hr hp => ⟨P', α, τ_p, w', hr, hp, fun _ h => h⟩

theorem trans {H : Lifetime → Prop} {v₀ v₁ v₂ : Value} (h₁ : v₀.PinOriginW H v₁)
    (h₂ : v₁.PinOriginW H v₂) : v₀.PinOriginW H v₂ := by
  intro P₂ ℓ α₀ α τ_p_0 τ_p w₂ hr hp
  obtain ⟨P₁, α₁, τ₁, w₁, hr₁, hp₁, hrl₁⟩ := h₂ P₂ ℓ α₀ α τ_p_0 τ_p w₂ hr hp
  obtain ⟨P₀, α', τ', w', hr₀, hp₀, hrl₀⟩ := h₁ P₁ ℓ α₀ α₁ τ_p_0 τ₁ w₁ hr₁ hp₁
  exact ⟨P₀, α', τ', w', hr₀, hp₀, fun r h => hrl₁ r (hrl₀ r h)⟩

/-- A node of the target with a single child `E`, stepped to from the source's child at `E`. -/
theorem node {H : Lifetime → Prop} {v v' c c' : Value} {E : PathElem}
    (hrootMB : ∀ ℓ α₀ α τ_p_0 τ_p w', v' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' →
      ∃ α₁ τ₁ w, v = .mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w)
    (hch' : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (hc : v.childAt E = some c) (ih : c.PinOriginW H c')
    (hblk : ¬ v'.PinBlocksW H → ¬ v.PinBlocksW H)
    (hrl : ∀ r, v.resLoanId = some r → v'.resLoanId = some r) : v.PinOriginW H v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr hp
  cases P' with
  | nil =>
      obtain ⟨α₁, τ₁, w, rfl⟩ := hrootMB ℓ α₀ α τ_p_0 τ_p w' (Read.det hr (.base rfl rfl)).symm
      exact ⟨[], α₁, τ₁, w, .base rfl rfl, fun P₁ e P₂ u hP => by
        have := congrArg List.length hP; simp at this, fun r h => absurd h rlOn_nil⟩
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      obtain ⟨hnb', hpc'⟩ := pinW_cons.mp hp
      obtain ⟨P, α₁, τ₁, w, hrP, hpP, hrlP⟩ := ih R ℓ α₀ α τ_p_0 τ_p w' hrd (hpc' d hd)
      refine ⟨e :: P, α₁, τ₁, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩,
        pinW_cons.mpr ⟨hblk hnb', fun c₀ hc₀ => by rw [hc] at hc₀; cases hc₀; exact hpP⟩,
        fun r h => ?_⟩
      rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
      · exact rlOn_cons.mpr (.inl (hrl r h))
      · rw [hc] at hc₀
        cases hc₀
        exact rlOn_cons.mpr (.inr ⟨d, hd, hrlP r h⟩)

/-- A target whose root blocks pinning (and is not a mutable borrow): nothing to map. -/
theorem blocked {H : Lifetime → Prop} {v v' : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hb : v'.PinBlocksW H) : v.PinOriginW H v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr hp
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R => exact absurd hb (pinW_cons.mp hp).1

/-- A target without children that is not a mutable borrow. -/
theorem leaf {H : Lifetime → Prop} {v v' : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (h : ∀ e, v'.childAt e = none) : v.PinOriginW H v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr _
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      rw [h e] at hd
      cases hd

/-- A source wrapper the subtyping removes (the `-Left` rules), when it does not block. -/
theorem unwrap {H : Lifetime → Prop} {v c v' : Value} {E : PathElem}
    (hc : v.childAt E = some c) (ih : c.PinOriginW H v') (hnb : ¬ v.PinBlocksW H)
    (hrl : v.resLoanId = none) : v.PinOriginW H v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr hp
  obtain ⟨P, α₁, τ₁, w, hrP, hpP, hrlP⟩ := ih P' ℓ α₀ α τ_p_0 τ_p w' hr hp
  refine ⟨E :: P, α₁, τ₁, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩,
    pinW_cons.mpr ⟨hnb, fun c₀ hc₀ => by rw [hc] at hc₀; cases hc₀; exact hpP⟩, fun r h => ?_⟩
  rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
  · rw [hrl] at h
    cases h
  · rw [hc] at hc₀
    cases hc₀
    exact hrlP r h

/-- A target wrapper the subtyping adds (the `-Right` rules). -/
theorem wrap {H : Lifetime → Prop} {v v' c' : Value} {E : PathElem}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hch' : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (ih : v.PinOriginW H c') : v.PinOriginW H v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr hp
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      obtain ⟨P, α₁, τ₁, w, hrP, hpP, hrlP⟩ :=
        ih R ℓ α₀ α τ_p_0 τ_p w' hrd ((pinW_cons.mp hp).2 d hd)
      exact ⟨P, α₁, τ₁, w, hrP, hpP, fun r h => rlOn_cons.mpr (.inr ⟨d, hd, hrlP r h⟩)⟩

/-- Fields of a tuple or ADT value, pointwise. -/
theorem fields {H : Lifetime → Prop} {v v' : Value} {vs vs' : List Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hc : ∀ k, v.childAt (.field k) = vs[k]?) (hc' : ∀ k, v'.childAt (.field k) = vs'[k]?)
    (hother : ∀ e, (∀ k, e ≠ .field k) → v'.childAt e = none)
    (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs[k].PinOriginW H vs'[k])
    (hblk : ¬ v'.PinBlocksW H → ¬ v.PinBlocksW H) (hrl : v.resLoanId = none) :
    v.PinOriginW H v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr hp
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      by_cases he : ∃ k, e = .field k
      · obtain ⟨k, rfl⟩ := he
        have hd' := hd
        rw [hc'] at hd'
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd'
        have hk : k < vs.length := hlen ▸ hk'
        obtain ⟨hnb', hpc'⟩ := pinW_cons.mp hp
        obtain ⟨P, α₁, τ₁, w, hrP, hpP, hrlP⟩ :=
          ih k hk hk' R ℓ α₀ α τ_p_0 τ_p w' hrd (hpc' _ hd)
        have hck : v.childAt (.field k) = some vs[k] := by rw [hc, List.getElem?_eq_getElem hk]
        refine ⟨.field k :: P, α₁, τ₁, w, Read.cons_iff.mpr ⟨_, hck, hrP⟩,
          pinW_cons.mpr ⟨hblk hnb', fun c₀ hc₀ => by rw [hck] at hc₀; cases hc₀; exact hpP⟩,
          fun r h => ?_⟩
        rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
        · rw [hrl] at h
          cases h
        · rw [hck] at hc₀
          cases hc₀
          exact rlOn_cons.mpr (.inr ⟨_, hd, hrlP r h⟩)
      · rw [hother e (fun k h => he ⟨k, h⟩)] at hd
        cases hd

end PinOriginW

namespace VmlLive

theorem child {Γ : BC.LftCtx} {v c : Value} {E : PathElem} (h : v.VmlLive Γ)
    (hc : v.childAt E = some c) : c.VmlLive Γ :=
  fun P α₀ α inner τ_f τs hr => h (E :: P) α₀ α inner τ_f τs (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem of_children {Γ : BC.LftCtx} {v : Value}
    (hroot : ∀ α₀ α inner τ_f τs, v = .virtualMutLoan α₀ α inner τ_f τs → BC.LftLive Γ α)
    (hch : ∀ e d, v.childAt e = some d → d.VmlLive Γ) : v.VmlLive Γ := by
  intro P α₀ α inner τ_f τs hr
  cases P with
  | nil => exact hroot α₀ α inner τ_f τs (Read.det hr (.base rfl rfl)).symm
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      exact hch e d hd R α₀ α inner τ_f τs hrd

theorem of_allValidLifetimes {Γ : BC.LftCtx} {v : Value} (h : v.AllValidLifetimes Γ) :
    v.VmlLive Γ := by
  intro P α₀ α inner τ_f τs hr
  exact (Value.AllValidLifetimes.read h hr).2.1

end VmlLive

open PinOriginW in
/-- **Subtyping keeps the virtual mutable loans live and maps the weakly pinnable mutable borrows
    of the target back to the source.** -/
theorem Subtype.pinOriginW {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (H : Lifetime → Prop)
    (h : Subtype D Δ Γ Α Λ v v') : v.VmlLive Γ → v'.VmlLive Γ ∧ v.PinOriginW H v' := by
  induction h with
  | refl he =>
      subst he
      exact fun hv => ⟨hv, PinOriginW.refl _⟩
  | transRule _ _ ih₁ ih₂ =>
      intro hv
      obtain ⟨hu, h₁⟩ := ih₁ hv
      obtain ⟨hv', h₂⟩ := ih₂ hu
      exact ⟨hv', PinOriginW.trans h₁ h₂⟩
  | literalValue hv hv' | shrBorrow hv hv'
  | mutLoan hv hv' | cyclicMutLoan hv hv' | resBorrow hv hv' | cyclicResBorrow hv hv'
  | fnPtr hv hv' | botBotEmpty hv hv' | symbolicElim hv hv' | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun hvl => ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp [Value.childAt] at h),
        leaf (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)⟩
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h; exact ⟨_, _, _, rfl⟩) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => h)⟩
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | box hv hv' _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih (VmlLive.child hvl (E := .ifThenElse) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        node (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) rfl hp (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) (fun r h => by simp [Value.resLoanId] at h)⟩
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      intro hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact VmlLive.child hvl (E := .cycle) rfl),
        blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | pinnedMutBorrow hv hv' =>
      subst hv hv'
      intro hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact VmlLive.child hvl (E := .deref) rfl),
        blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | cyclicResLoan hv hv' =>
      subst hv hv'
      intro hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact VmlLive.child hvl (E := .loan) rfl),
        blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | virtualMutLoan hv hv' hle _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', -⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => ?_) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'), blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
      cases h
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      by_contra hβ
      cases (BC.LftDead.dead rfl hβ).leDead hle with
      | dead hdeq hn => cases hdeq; exact hn hα
      | emptyDead hdeq => cases hdeq
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv hdead hlen h0 hlast _ _ ih =>
      subst hv
      intro hvl
      exfalso
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      cases hdead with
      | dead hdeq hn => cases hdeq; exact hn hα
      | emptyDead hdeq => cases hdeq
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hv', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨hv', unwrap (E := .loan) rfl hp (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) rfl⟩
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hv', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨hv', unwrap (E := .loan) rfl hp (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) rfl⟩
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hv', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨hv', unwrap (E := .loan) rfl hp (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) rfl⟩
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hv', hp⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨hv', unwrap (E := .loan) rfl hp (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) rfl⟩
  | activatedResBorrowRight hv' _ =>
      subst hv'
      intro hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hvl),
        wrap (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) (PinOriginW.refl _)⟩
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      intro hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hvl),
        wrap (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) (PinOriginW.refl _)⟩
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        wrap (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) hp⟩
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', hp⟩ := ih hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        wrap (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h; exact ⟨rfl, h.symm⟩) hp⟩
  | virtualMutLoanRight hv hv' hlive _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', -⟩ := ih hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => ?_) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'), blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
      cases h
      exact hlive
  | deadMutBorrow hv hv' | deadShrBorrow hv hv' =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        blocked (fun _ _ _ _ _ _ h => by cases h)
          (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
      cases ‹Option Value› with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
      | some w =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact VmlLive.child hvl (E := .bot) rfl
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | bot hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', -⟩ := ih hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | botBotValue hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', -⟩ := ih (VmlLive.child hvl (E := .bot) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at h
          subst h; exact hc'),
        blocked (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | deadMutBorrowValue hv hv' _ _ _ _ _ _ ih | deadShrBorrowValue hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc', -⟩ := ih (VmlLive.child hvl (E := .bot) rfl)
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact hc'
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h),
        blocked (fun _ _ _ _ _ _ h => by cases h)
          (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | mutBorrowDeadRight hv' _ _ _ _ _ ih | shrBorrowDeadRight hv' _ _ _ _ ih =>
      subst hv'
      intro hvl
      obtain ⟨hc', -⟩ := ih hvl
      exact ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact hc'
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h),
        blocked (fun _ _ _ _ _ _ h => by cases h)
          (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
          (fun e he => by cases e <;> first | exact absurd rfl (he _) | rfl)
          hlen (fun k hk _ => (ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))).2) (fun _ => by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId]) rfl⟩
      cases e with
      | field k =>
          simp only [Value.childAt] at h
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact (ih k (by omega) (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt]))).1
      | _ => simp [Value.childAt] at h
  | adt hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
          (fun e he => by cases e <;> first | exact absurd rfl (he _) | rfl)
          hlen (fun k hk _ => (ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))).2) (fun h => by simpa [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.resLoanId] using h) rfl⟩
      cases e with
      | field k =>
          simp only [Value.childAt] at h
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact (ih k (by omega) (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt]))).1
      | _ => simp [Value.childAt] at h
  | variants hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | var | deref | loan | cycle | bot | ifThenElse => rfl)
          hlen (fun k hk _ => (ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))).2)
          (fun _ => by
            simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
              Value.resLoanId]) rfl⟩
      cases e with
      | field k =>
          simp only [Value.childAt] at h
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact (ih k (by omega) (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt]))).1
      | _ => simp [Value.childAt] at h
  | consVariants hv hv' _ _ _ _ hlen _ ih =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | var | deref | loan | cycle | bot | ifThenElse => rfl)
          hlen (fun k hk _ => (ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))).2)
          (fun _ => by
            simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
              Value.resLoanId]) rfl⟩
      cases e with
      | field k =>
          simp only [Value.childAt] at h
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact (ih k (by omega) (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt]))).1
      | _ => simp [Value.childAt] at h
  | variantsCons hv hv' _ _ _ hlen _ ih =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | var | deref | loan | cycle | bot | ifThenElse => rfl)
          hlen (fun k hk _ => (ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))).2)
          (fun _ => by
            simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
              Value.resLoanId]) rfl⟩
      cases e with
      | field k =>
          simp only [Value.childAt] at h
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact (ih k (by omega) (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt]))).1
      | _ => simp [Value.childAt] at h
  | variantsAdt hv hv' _ _ hlen _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine ⟨VmlLive.of_children (fun _ _ _ _ _ h => by cases h) (fun e d h => ?_),
        fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | var | deref | loan | cycle | bot | ifThenElse => rfl)
          hlen (fun k hk _ => (ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))).2)
          (fun _ => by
            simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
              Value.resLoanId]) rfl⟩
      cases e with
      | field k =>
          simp only [Value.childAt] at h
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact (ih k (by omega) (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt]))).1
      | _ => simp [Value.childAt] at h

end BorrowCheck.LLBCA

end
