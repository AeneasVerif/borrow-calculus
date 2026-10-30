module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.DeadLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenConeMono
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetHyps
public import BorrowCheck.LLBCA.Proofs.Typing.TransportHasTypeForget

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Inverting extended forgettability at the shapes of BC images -/

section Inversions

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
  {Α : BC.LftSet} {inside : Bool}

private theorem xf_var_inv {a : String}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.var a)) : BC.TyVarForget Δ a := by
  cases h with
  | var hv htv => cases hv; exact htv
  | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_box_inv {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.box τ)) : BC.ExtForgettable D Δ Γ μ Α true τ := by
  cases h with
  | box hv hτ => cases hv; exact hτ
  | var hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_tuple_inv {Γ₀ : BC.LftCtx} {τs : List BC.Value}
    (h : BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside (.tuple τs)) :
    ∀ i (hi : i < τs.length), BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside τs[i] := by
  cases h with
  | tuple hv hsplit hlenΓ hfields =>
      cases hv
      intro i hi
      have hP := (BC.ExtLftCtx.Plain.split (Γ := .ext Γ₀) ⟨rfl, rfl⟩ hsplit i (by omega))
      have hk := hfields i hi
      rwa [hP.eq_ext, hsplit.ctx_eq i (by omega)] at hk
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_mutLoan_inv {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ)) :
    BC.ExtForgettable D Δ Γ.seal μ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ.ctx β) := by
  cases h with
  | mutLoan hv _ hτ hor =>
      injection hv with hβ hτ'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hτ'
      exact ⟨hτ, hor⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

theorem xf_mutBorrow_inv {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.ExtSubtype D Δ (Γ.kill β) ∅ .regular τ_c τ_p ∧
      BC.ExtForgettable D Δ Γ β (BC.LftSet.filterLe Γ.ctx β Α) true τ_c := by
  cases h with
  | mutBorrow hv _ hsub hc =>
      injection hv with hβ hp hc'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hp hc'
      exact ⟨hsub, hc⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_shrLoan_inv {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.shrLoan β τ)) :
    BC.ExtForgettable D Δ (Γ.restrict β) μ (insert β Α) inside τ ∧
      (inside = true ∨ BC.LftDead Γ.ctx β ∨
        ∃ γ ∈ Α, Γ.NotForbidden γ ∧ BC.LftLe Γ.ctx β γ) := by
  cases h with
  | shrLoan hv _ hτ hor =>
      injection hv with hβ hτ'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hτ'
      exact ⟨hτ, hor⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_resLoan_inv {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.resLoan α τ_p τ_c β τ_f)) :
    BC.ExtForgettable D Δ Γ μ Α inside (.mutBorrow α τ_p τ_c) ∧
      BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ_f) := by
  cases h with
  | resLoan hv hb hl =>
      injection hv with hα hp hc hβ hf'
      rw [BC.LftVar.monadLift_inj] at hα hβ
      subst hα hp hc hβ hf'
      exact ⟨hb, hl⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_ifThenElse_inv {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.ifThenElse s τ₀ τ₁)) :
    BC.ExtForgettable D Δ Γ μ Α inside τ₀ ∧ BC.ExtForgettable D Δ Γ μ Α inside τ₁ := by
  cases h with
  | ifThenElse hv h₀ h₁ => cases hv; exact ⟨h₀, h₁⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv
  | struct hv | symbolic hv => cases hv

/-- The fields of a constructor application forgettable in `ext(Γ₀)` are forgettable in
    `ext(Γ₀)`: ExtForgettable-Cons-Exists binds no lifetime there. -/
private theorem xf_cons_inv {Γ₀ : BC.LftCtx} {T : String} {n : Nat} {τs υs : List BC.Value}
    (h : BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside υs[k] := by
  cases h with
  | cons hv _ _ _ _ hsplit hlenΓ hfields =>
      cases hv
      intro k hk
      have hP := (BC.ExtLftCtx.Plain.split (Γ := .ext Γ₀) ⟨rfl, rfl⟩ hsplit k (by omega))
      have hf := hfields k hk
      rwa [hP.eq_ext, hsplit.ctx_eq k (by omega)] at hf
  | consExists hv _ _ _ _ _ hsub _ hΓ' hsplit hlenΓ hfields =>
      cases hv
      have hγs := List.eq_nil_iff_forall_not_mem.mpr
        (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
      subst hγs hΓ'
      intro k hk
      have hP := (BC.ExtLftCtx.Plain.split
        (Γ := ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists \
          ([] : List Lifetime).toFinset)).extendC (BC.LftOptConstraint.leEach μ []))
        ⟨by simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists,
            BC.ExtLftCtx.ext],
          by simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists,
            BC.ExtLftCtx.ext]⟩ hsplit k (by omega))
      have hf := hfields k hk
      rw [hP.eq_ext, hsplit.ctx_eq k (by omega)] at hf
      have hctx : (((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists \
          ([] : List Lifetime).toFinset)).extendC (BC.LftOptConstraint.leEach μ [])).ctx = Γ₀ :=
        BC.LftCtx.extend_nil_leEach_none Γ₀ []
      rwa [hctx] at hf
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

end Inversions

/-- A budget covering the hidden lifetimes of a value covers those of a value hiding less. -/
private theorem budget_of_hiddenOf_le {v w : Value} {Y : Multiset Lifetime}
    (hle : w.hiddenOf ≤ v.hiddenOf) (hY : v.hiddenOf ≤ Y) : w.hiddenOf ≤ Y :=
  le_trans hle hY

/-- The hidden lifetimes of a value hiding less than `v` are in every set containing those of
    `v`. -/
private theorem hidden_of_hiddenOf_le {v w : Value} {H : Finset Lifetime}
    (hle : w.hiddenOf ≤ v.hiddenOf) (h : ∀ a ∈ v.hiddenOf, a ∈ H) : ∀ a ∈ w.hiddenOf, a ∈ H :=
  fun a ha => h a (Multiset.mem_of_le hle ha)

/-- A leaf premise `chain_forget` holds with the empty chain when the image is extended
    forgettable in `ext(Γ)` (nothing is bound). -/
private theorem chainForget_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ : BC.Value} (h : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    chainForget D Δ (.ext Γ) μ Α Y inside τ :=
  chainForget.of_extForgettable h

/-- The cone condition of the backward transport of forgettability: no hidden lifetime of `v` is
    below `μ^?` or below a lifetime seen by BC in the image of `v` (in particular the current
    lifetime of a mutable borrow or reserved loan of `v`, at which its content is forgotten).
    Moving a forgettability of `v` to `μ^?` extends the field contexts of its folded ADTs by
    `μ^? ≤ η⃗`, which gives a hidden lifetime below `μ^?` new upper bounds. It holds when `μ^?` and
    the lifetimes of the image are not hidden (`HiddenCone.of_not_hidden`). Proof-only. -/
def HiddenCone (Γ : LftCtx) (μ : Option Lifetime) (v : Value) : Prop :=
  ∀ x ∈ v.hiddenOf, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ ∧
    ∀ a ∈ v.toBC.lifetimes, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) (some a)

namespace HiddenCone

variable {Γ : LftCtx} {μ : Option Lifetime} {v c : Value}

theorem of_not_hidden (hH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden)
    (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) (hL : ∀ a ∈ v.toBC.lifetimes, a ∉ Γ.hidden) :
    HiddenCone Γ μ v :=
  fun x hx => ⟨LftCtx.not_le_of_hidden (hH x hx) hμ, fun a ha =>
    LftCtx.not_le_of_hidden (hH x hx) (fun y hy => by cases hy; exact hL a ha)⟩

theorem mu (h : HiddenCone Γ μ v) : ∀ x ∈ v.hiddenOf, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ :=
  fun x hx => (h x hx).1

/-- A child hiding less and seeing fewer lifetimes, forgotten at the same `μ^?`. -/
theorem child (h : HiddenCone Γ μ v) (hH : c.hiddenOf ≤ v.hiddenOf)
    (hL : c.toBC.lifetimes ⊆ v.toBC.lifetimes) : HiddenCone Γ μ c :=
  fun x hx => ⟨(h x (Multiset.mem_of_le hH hx)).1,
    fun a ha => (h x (Multiset.mem_of_le hH hx)).2 a (hL ha)⟩

/-- A child forgotten at a lifetime `α^?` seen by BC in the image of `v` (the content of a
    mutable borrow or reserved loan at its current lifetime). -/
theorem child_lft {α : Option Lifetime} (h : HiddenCone Γ μ v)
    (hHH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden) (hH : c.hiddenOf ≤ v.hiddenOf)
    (hL : c.toBC.lifetimes ⊆ v.toBC.lifetimes) (hα : ∀ a, α = some a → a ∈ v.toBC.lifetimes) :
    HiddenCone Γ α c := by
  intro x hx
  have hxv := Multiset.mem_of_le hH hx
  refine ⟨?_, fun a ha => (h x hxv).2 a (hL ha)⟩
  cases α with
  | none => exact LftCtx.not_le_of_hidden (hHH x hxv) (fun y hy => by cases hy)
  | some a => exact (h x hxv).2 a (hα a rfl)

end HiddenCone

/-- The cone condition `HiddenCone Γ μ v` at a weakening `Γ₀` of `Γ`, which gives no hidden lifetime
    of `v` an upper bound that `Γ` does not give. Proof-only. -/
def HiddenConeAt (Γ : LftCtx) (Γ₀ : BC.LftCtx) (μ : Option Lifetime) (v : Value) : Prop :=
  HiddenCone Γ μ v ∧ ConeOn v.hiddenOf.toFinset Γ Γ₀

namespace HiddenConeAt

variable {Γ : LftCtx} {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {v c : Value}

theorem refl (h : HiddenCone Γ μ v) : HiddenConeAt Γ Γ μ v :=
  ⟨h, fun _ _ _ hδ => hδ⟩

theorem cone_sub (h : HiddenConeAt Γ Γ₀ μ v) (hH : c.hiddenOf ≤ v.hiddenOf) :
    ConeOn c.hiddenOf.toFinset Γ Γ₀ :=
  fun γ hγ δ hδ => h.2 γ (Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le hH (Multiset.mem_toFinset.mp hγ))) δ hδ

/-- No hidden lifetime of a child of `v` is below `μ^?` in `Γ₀`. -/
theorem mu_sub (h : HiddenConeAt Γ Γ₀ μ v) (hH : c.hiddenOf ≤ v.hiddenOf) :
    ∀ x ∈ c.hiddenOf, ¬ BC.LftLe Γ₀ (some x) μ :=
  fun x hx hxμ => h.1.mu x (Multiset.mem_of_le hH hx)
    (h.2 x (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hH hx)) μ hxμ)

theorem child (h : HiddenConeAt Γ Γ₀ μ v) (hH : c.hiddenOf ≤ v.hiddenOf)
    (hL : c.toBC.lifetimes ⊆ v.toBC.lifetimes) : HiddenConeAt Γ Γ₀ μ c :=
  ⟨h.1.child hH hL, h.cone_sub hH⟩

theorem child_lft {α : Option Lifetime} (h : HiddenConeAt Γ Γ₀ μ v)
    (hHH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden) (hH : c.hiddenOf ≤ v.hiddenOf)
    (hL : c.toBC.lifetimes ⊆ v.toBC.lifetimes) (hα : ∀ a, α = some a → a ∈ v.toBC.lifetimes) :
    HiddenConeAt Γ Γ₀ α c :=
  ⟨h.1.child_lft hHH hH hL hα, h.cone_sub hH⟩

/-- The field context `Γ₀ ∪ {μ^? ≤ η⃗}` of Forgettable-Adt, for `η⃗` hidden by `v`. -/
theorem extend (h : HiddenConeAt Γ Γ₀ μ v) {ηs : List Lifetime}
    (hηs : ∀ η ∈ ηs, η ∈ v.hiddenOf) :
    ConeOn v.hiddenOf.toFinset Γ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs)) := by
  have hμE : MuChange v.hiddenOf.toFinset (.ext Γ₀) none μ :=
    Or.inr ⟨.deadLe .empty, fun x hx => h.mu_sub le_rfl x (Multiset.mem_toFinset.mp hx)⟩
  have hE := (MuChange.extendC
    (⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ hδ => hδ⟩ :
      ExtConeLe v.hiddenOf.toFinset (.ext Γ₀) (.ext Γ₀)) hμE
    (fun η hη => Multiset.mem_toFinset.mpr (hηs η hη))).1.2.2.2.2
  simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend_ext,
    BC.LftCtx.extend_nil_leEach_none] at hE
  exact fun γ hγ δ hδ => h.2 γ hγ δ (hE γ hγ δ hδ)

end HiddenConeAt

/-- The side conditions under which `transportForgettableBackward_aux` forgets the payloads stored
    with an LLBCα derivation (Q6(a) of `exadt-budget-questions.md`): the side conditions of N3
    (`TransportSide`, `μ^?` not hidden, no hidden lifetime of `v` below a lifetime of the index), the
    cone condition of the weakening `Γ₀` of `Γ` on the hidden lifetimes of `v`, and `Γ₀` presented as
    an LLBCα context `Γp` with the hidden, live and frozen lifetimes of `Γ` (`Γ₀` is `Γ` extended by
    the field contexts `{μ^? ≤ η⃗}` of the folded ADTs above `v`). Proof-only. -/
def TransportVisible (Γ : LftCtx) (Γ₀ : BC.LftCtx) (μ : Option Lifetime) (Α : BC.LftSet)
    (v : Value) : Prop :=
  TransportSide Γ v ∧ (∀ a, μ = some a → a ∉ Γ.hidden) ∧ ConeOn v.hiddenOf.toFinset Γ Γ₀ ∧
    ∃ Γp : LftCtx, (Γp : BC.LftCtx) = Γ₀ ∧ Γp.hidden = Γ.hidden ∧
      (Γp : BC.LftCtx).live = (Γ : BC.LftCtx).live ∧
      (Γp : BC.LftCtx).frozen = (Γ : BC.LftCtx).frozen ∧ BelowNone Γp Α v.hiddenOf.toFinset

namespace TransportVisible

variable {Γ : LftCtx} {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {v c : Value}

/-- At `Γ₀ = Γ`. -/
theorem refl (hside : TransportSide Γ v) (hμ : ∀ a, μ = some a → a ∉ Γ.hidden)
    (hB : BelowNone Γ Α v.hiddenOf.toFinset) : TransportVisible Γ Γ μ Α v :=
  ⟨hside, hμ, fun _ _ _ hδ => hδ, Γ, rfl, rfl, rfl, rfl, hB⟩

/-- A part of `v` hiding less, at a lifetime `μ'^?` that is not hidden and an index `Α'` above no
    hidden lifetime of the part. -/
theorem descend (h : TransportVisible Γ Γ₀ μ Α v) (hle : c.hiddenOf ≤ v.hiddenOf)
    (hside : TransportSide Γ c) {μ' : Option Lifetime} (hμ' : ∀ a, μ' = some a → a ∉ Γ.hidden)
    {Α' : BC.LftSet}
    (hΑ : ∀ Γp : LftCtx, (Γp : BC.LftCtx) = Γ₀ → Γp.hidden = Γ.hidden →
      BelowNone Γp Α c.hiddenOf.toFinset → BelowNone Γp Α' c.hiddenOf.toFinset) :
    TransportVisible Γ Γ₀ μ' Α' c := by
  obtain ⟨_, _, hcone, Γp, hΓp, hHp, hLp, hFp, hB⟩ := h
  have hsub : c.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset := fun _ hx =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))
  exact ⟨hside, hμ', fun x hx => hcone x (hsub hx), Γp, hΓp, hHp, hLp, hFp,
    hΑ Γp hΓp hHp (hB.mono hsub)⟩

/-- A part of `v` at the same lifetime and index. -/
theorem child (h : TransportVisible Γ Γ₀ μ Α v) (hle : c.hiddenOf ≤ v.hiddenOf)
    (hside : TransportSide Γ c) : TransportVisible Γ Γ₀ μ Α c :=
  h.descend hle hside h.2.1 fun _ _ _ hB => hB

/-- No hidden lifetime of `v` is below `μ^?` in `Γ₀`. -/
theorem mu (h : TransportVisible Γ Γ₀ μ Α v) (hHH : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∀ x ∈ v.hiddenOf, ¬ BC.LftLe Γ₀ (some x) μ :=
  fun x hx hle => LftCtx.not_le_of_hidden (hHH x hx) h.2.1
    (h.2.2.1 x (Multiset.mem_toFinset.mpr hx) μ hle)

/-- A field of a folded ADT of `v` hiding `η⃗`, in the field context `Γ₀ ∪ {μ^? ≤ η⃗}`. -/
theorem extend (h : TransportVisible Γ Γ₀ μ Α v) (hHH : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    {ηs : List Lifetime} (hηs : ∀ η ∈ ηs, η ∈ v.hiddenOf) (hle : c.hiddenOf ≤ v.hiddenOf)
    (hside : TransportSide Γ c) :
    TransportVisible Γ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs)) μ Α c := by
  obtain ⟨_, hμ, hcone, Γp, hΓp, hHp, hLp, hFp, hB⟩ := h
  subst hΓp
  have hsub : c.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset := fun _ hx =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))
  have hHHp : ∀ a ∈ v.hiddenOf, a ∈ Γp.hidden := fun a ha => by
    rw [hHp]
    exact hHH a ha
  have hμp : ∀ a, μ = some a → a ∉ Γp.hidden := fun a ha => by
    rw [hHp]
    exact hμ a ha
  have hηL : ∀ η ∈ ηs, η ∈ (Γp : BC.LftCtx).live := fun η hη => by
    by_contra hn
    exact LftCtx.not_dead_of_hidden (hHHp η (hηs η hη)) (.mem hn)
  obtain ⟨Γq, hΓq, hHq, hLq⟩ := LftCtx.exists_extend_leEach Γp hμp hηL
  have hE := (ExtConeLe.ext_extend_leEach (E := v.hiddenOf.toFinset) (Γ₀ := (Γp : BC.LftCtx))
    (μ := μ) (ηs := ηs)
    (fun x hx => LftCtx.not_le_of_hidden (hHHp x (Multiset.mem_toFinset.mp hx)) hμp)
    (fun η hη => Multiset.mem_toFinset.mpr (hηs η hη))).2.2.2.2
  refine ⟨hside, hμ, fun x hx δ hδ => hcone x (hsub hx) δ (hE x (hsub hx) δ hδ), Γq, hΓq,
    hHq.trans hHp, hLq.trans hLp, ?_, ?_⟩
  · rw [hΓq, BC.LftCtx.extend_leEach_frozen hηL]
    exact hFp
  · refine (hB.mono hsub).of_cone fun x hx δ hδ => hE x (hsub hx) δ ?_
    rw [← hΓq]
    exact hδ

end TransportVisible

/-- A payload `w` stored with its typing `has_type(Γ, Αw, w, τ)` is forgettable in `ext(Γ₀)`, funded
    by its hidden lifetimes, when `τ` has a `chain_forget` binding nothing there: N3
    (`HasTypeY.forgetA` at `Z = 0`) in the LLBCα presentation `Γp` of `Γ₀`, the typing moved from
    `Γ` to `Γp` under the cone condition (`TransportVisible`). -/
private theorem forgetStored {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α Αw Αt : BC.LftSet} {inside allowDead : Bool}
    {w : Value} {τ : BC.Value} (hΓ : BC.Ctx.Le (Γ : BC.LftCtx) Γ₀) (hty : HasType D Δ Γ Αt w τ)
    (hwf : w.WellFormed D Δ Γ Αw allowDead) (hvis : TransportVisible Γ Γ₀ μ Α w)
    (hret : AlphaRetargetHidden Γ₀ w.hiddenOf.toFinset Αw Α)
    (hrett : AlphaRetargetHidden Γ₀ w.hiddenOf.toFinset Αt Α) (hdist : w.HiddenDistinct)
    (hHH : ∀ a ∈ w.hiddenOf, a ∈ Γ.hidden) (hc : chainForget D Δ (.ext Γ₀) μ Α 0 inside τ) :
    Forgettable D Δ (.ext Γ₀) μ Α w.hiddenOf inside w := by
  obtain ⟨hside, hμ, hcone, Γp, hΓp, hHp, hLp, hFp, hB⟩ := hvis
  subst hΓp
  have hR : ExtConeLe w.hiddenOf.toFinset (.ext (Γ : BC.LftCtx)) (.ext (Γp : BC.LftCtx)) :=
    ⟨rfl, rfl, rfl, hΓ, hcone⟩
  have htyp : HasType D Δ Γp Αt w τ :=
    HasTypeY.mono_cone hD hty hR (LLBCA.LftSet.Retarget.refl' _) le_rfl
      (fun x hx => Multiset.mem_toFinset.mpr hx) (fun x hx => Multiset.mem_toFinset.mpr hx)
      ⟨_, _, _, hwf⟩
  have hwfp := Value.WellFormed.to_binders hD hΓ hcone hHp hLp hFp
    (fun x hx => Multiset.mem_toFinset.mpr hx) hwf
  have hHHp : ∀ a ∈ w.hiddenOf, a ∈ Γp.hidden := fun a ha => by
    rw [hHp]
    exact hHH a ha
  have hfb := HasTypeY.forgetA hD htyp rfl rfl
    (fun _ w _ => chainTransportW hD (sizeOf w + 1) w (Nat.lt_succ_self _)) μ Α Αw
    w.hiddenOf.toFinset 0 inside allowDead hwfp hret hrett
    (fun a ha => Multiset.mem_toFinset.mpr (by simpa using ha))
    (fun a ha => Multiset.mem_toFinset.mpr ha)
    (.zero fun a ha => by
      rw [hHp]
      exact hμ a ha) hB hHHp
    (hside.of_hidden_eq hHp) hdist le_rfl (fun a ha => hHHp a (Multiset.mem_toFinset.mp ha)) hc
    (Multiset.le_add_right _ _)
  rw [add_zero] at hfb
  exact hfb

/-- Retargeting with witnesses outside `S` is retargeting with witnesses outside a smaller set. -/
private theorem AlphaRetargetHidden.shrinkTo {Γ : BC.LftCtx} {S S' : Finset Lifetime}
    {Α Α' : BC.LftSet} (h : AlphaRetargetHidden Γ S Α Α') (hS : S' ⊆ S) :
    AlphaRetargetHidden Γ S' Α Α' := by
  intro β hβ
  rcases h β hβ with hd | hm | ⟨γ, hγ, hout, hle⟩
  case inl => exact Or.inl hd
  case inr.inl => exact Or.inr (Or.inl hm)
  case inr.inr => exact Or.inr (Or.inr ⟨γ, hγ, fun a ha has => hout a ha (hS has), hle⟩)

/-- A composition of index retargetings. -/
private theorem AlphaRetargetHidden.trans {Γ : BC.LftCtx} {S : Finset Lifetime}
    {Α₁ Α₂ Α₃ : BC.LftSet} (h₁ : AlphaRetargetHidden Γ S Α₁ Α₂)
    (h₂ : AlphaRetargetHidden Γ S Α₂ Α₃) : AlphaRetargetHidden Γ S Α₁ Α₃ := by
  intro β hβ
  rcases h₁ β hβ with hdead | hmem | ⟨γ, hγ, hnf, hle⟩
  case inl => exact Or.inl hdead
  case inr.inl => exact h₂ β hmem
  case inr.inr =>
    rcases h₂ γ hγ with hdead | hmem | ⟨δ, hδ, hnf', hle'⟩
    case inl => exact Or.inl (hdead.leDead hle)
    case inr.inl => exact Or.inr (Or.inr ⟨γ, hmem, hnf, hle⟩)
    case inr.inr => exact Or.inr (Or.inr ⟨δ, hδ, hnf', .trans hle hle'⟩)

/-- The retargeting at a weakening `Γ₀` of `Γ`, filtered below `α^?` in `Γ` on the
    well-formedness side and in `Γ₀` on the forgettability side. -/
private theorem AlphaRetargetHidden.filterLe_weak {Γ Γ₀ : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ₀)
    {S : Finset Lifetime} {Αw Α : BC.LftSet} (h : AlphaRetargetHidden Γ₀ S Αw Α)
    (α : Option Lifetime) :
    AlphaRetargetHidden Γ₀ S (BC.LftSet.filterLe Γ α Αw) (BC.LftSet.filterLe Γ₀ α Α) :=
  (AlphaRetargetHidden.filterLe_ctxLe hΓ).trans (h.filterLe α)

/-- BC forgettability in `ext(Γ₀)` binds nothing, so it is kept along any weakening of `Γ₀`
    (the cone condition on the empty set of bound lifetimes is trivial). -/
private theorem extForgettable_ext_mono {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ₀ Γ₁ : BC.LftCtx} (hle : BC.Ctx.Le Γ₀ Γ₁) {μ : Option Lifetime} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (hw : τ.WellFormed D Δ.toBC)
    (h : BC.ExtForgettable D Δ.toBC (.ext Γ₀) μ Α inside τ) :
    BC.ExtForgettable D Δ.toBC (.ext Γ₁) μ Α inside τ := by
  have hX : ∀ Γ : BC.LftCtx,
      (BC.ExtLftCtx.ext Γ).withExists ((BC.ExtLftCtx.ext Γ).exists ∪ ∅) = .ext Γ := by
    intro Γ
    simp [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext]
  have hR : ExtConeLe ∅ (.ext Γ₀) (.ext Γ₁) :=
    ⟨rfl, rfl, rfl, hle, fun _ hγ => absurd hγ (Finset.notMem_empty _)⟩
  have h' := hR.extForgettable_step hD (X := ∅) (subset_refl _)
    (fun x hx => absurd hx (Finset.notMem_empty x)) (LftSet.Retarget.refl' _) hw
    (by rw [hX]; exact h)
  rwa [hX] at h'

private theorem mem_freeLifetimes_coe {a : Lifetime} :
    a ∈ BC.LftVar.freeLifetimes ((some a : Option Lifetime) : Option BC.LftVar) := by
  simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]

/-- `transportForgettableBackward_budget`, by strong induction on the size of the value, in a
    weakening `Γ₀` of the LLBCα context `Γ` (the forgettability is BUILT in `ext(Γ₀)` from the BC
    forgettability there, which binds nothing; the well-formedness and the hidden facts of the
    value stay at `Γ`). The fields of an ADT are checked in `Γ₀ ∪ {μ^? ≤ η⃗}`
    (Forgettable-Adt), a further weakening, so no cone condition is needed to move them there.
    The well-formedness index `Αw` is retargeted into the forgettability index `Α`
    (`AlphaRetargetHidden Γ₀ S Αw Α`, witnesses outside the set `S`, which covers the budget).
    The retargeting is carried into the contents of mutable borrows and reserved loans by
    `AlphaRetargetHidden.filterLe_weak` (both indices are filtered at the initial lifetime,
    D-FILT) and into shared loans by `AlphaRetargetHidden.insert`. The budget `Y` covers the
    hidden lifetimes of the value, whose hidden lists are pairwise distinct (so that `hidden(v)`
    splits over the components, `Value.HiddenDistinct.hiddenOf_tuple`), and are hidden in `Γ`.

    The payloads stored with an LLBCα derivation at `Γ` are forgotten from it in the LLBCα
    presentation of `Γ₀` (`forgetStored`), which needs the side conditions of N3 and the cone
    condition of `Γ₀` on their hidden lifetimes: `TransportVisible Γ Γ₀ μ Α v` (Q6(a)), carried into
    the parts of `v` and the field contexts of its folded ADTs. The optional hypothesis
    `C → HiddenConeAt Γ Γ₀ μ v` (`C = True` under the cone condition of the whole value) is
    threaded but no longer needed. -/
private theorem transportForgettableBackward_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {S : Finset Lifetime} {C : Prop} (hD : D.WellFormed) (n : Nat) :
    ∀ {Γ₀ : BC.LftCtx} {v : Value} {μ : Option Lifetime} {Α Αw : BC.LftSet}
      {Y : Multiset Lifetime} {inside allowDead : Bool},
      BC.Ctx.Le (Γ : BC.LftCtx) Γ₀ →
      sizeOf v < n → v.WellFormed D Δ Γ Αw allowDead →
      AlphaRetargetHidden Γ₀ S Αw Α → (∀ a ∈ Y, a ∈ S) →
      v.hiddenOf ≤ Y → v.HiddenDistinct → (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
      (C → HiddenConeAt Γ Γ₀ μ v) → TransportVisible Γ Γ₀ μ Α v →
      BC.ExtForgettable D Δ.toBC (.ext Γ₀) μ Α inside v.toBC →
      Forgettable D Δ (.ext Γ₀) μ Α Y inside v := by
  induction n with
  | zero =>
      intro _ v _ _ _ _ _ _ _ hs
      omega
  | succ n ih =>
      intro Γ₀ v μ Α Αw Y inside allowDead hΓ hs hwf hret hS hY hdist hHH hcone hvis hf
      have hP : (BC.ExtLftCtx.ext Γ₀).Plain := ⟨rfl, rfl⟩
      cases v with
      | lit q lv => exact .lit rfl
      | var name inner =>
          simp only [Value.toBC] at hf
          exact .var rfl (xf_var_inv hf)
      | tuple vs =>
          simp only [Value.toBC] at hf
          refine .tupleY rfl (Ys := vs.map Value.hiddenOf)
            (by simp) (by unfold lftBudgetSum; rw [← hdist.hiddenOf_tuple]; exact hY)
            (fun i hi hi' => by simp only [List.getElem_map]; exact le_refl _) (fun i hi _ => ?_)
          have hiv : i < vs.length := hi
          have hlt : sizeOf vs[i] < n := by
            have := Values.getElem_sizeOf_lt vs i hiv
            simp only [Value.tuple.sizeOf_spec] at hs
            omega
          have hsumY : lftBudgetSum (vs.map Value.hiddenOf) ≤ Y := by
            unfold lftBudgetSum
            rw [← hdist.hiddenOf_tuple]
            exact hY
          have hiS : ∀ a ∈ vs[i].hiddenOf, a ∈ S := fun a ha => by
            refine hS a (Multiset.mem_of_le hsumY (Multiset.mem_of_le
              (lftBudgetSum_ge (i := i) (by simpa using hiv)) ?_))
            simpa only [List.getElem_map] using ha
          have hiV : vs[i].hiddenOf ≤ (Value.tuple vs).hiddenOf := by
            have hle := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := i) (by simpa using hiv)
            unfold lftBudgetSum at hle
            rw [← hdist.hiddenOf_tuple] at hle
            simpa only [List.getElem_map] using hle
          have hiH : ∀ a ∈ vs[i].hiddenOf, a ∈ Γ.hidden := hidden_of_hiddenOf_le hiV hHH
          have hiL : vs[i].toBC.lifetimes ⊆ (Value.tuple vs).toBC.lifetimes := by
            simp only [Value.toBC, BC.Value.lifetimes]
            exact BC.Values.lifetimes_subset_foldl (List.mem_map.mpr ⟨_, List.getElem_mem hiv, rfl⟩)
          have hfi := xf_tuple_inv hf i (by simpa using hiv)
          rw [List.getElem_map] at hfi
          simp only [List.getElem_map]
          exact ih hΓ hlt (Values.WellFormed.get hwf i hiv) hret hiS (le_refl _)
            (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))) hiH
            (fun hC => (hcone hC).child hiV hiL)
            (hvis.child hiV (hvis.1.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl
              (.base rfl rfl)))) hfi
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hf
              exact .mutLoan rfl (chainForget_ext hf)
          | false =>
              simp only [Value.toBC] at hf
              exact .mutLoan rfl (chainForget_ext (.mutLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _)
                (by rw [BC.ExtLftCtx.seal_ext]; exact hf) (Or.inr (hΓ.lftDead (hwf.2.1 rfl)))))
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC] at hf
          obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv hf
          have hle : inner.hiddenOf ≤ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          have hconec : C → HiddenConeAt Γ Γ₀ α inner := fun hC =>
            (hcone hC).child_lft hHH hle
              (by simp only [Value.toBC, BC.Value.lifetimes]; exact Finset.subset_union_right)
              (fun a ha => by
                subst ha
                simp only [Value.toBC, BC.Value.lifetimes]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ mem_freeLifetimes_coe))
          refine .mutBorrow rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub)
            (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) ?_
          exact ih hΓ (by simp only [Value.mutBorrow.sizeOf_spec] at hs; omega) hwf.2.2.2.1
            (hret.filterLe_weak hΓ (some α₀)) hS (budget_of_hiddenOf_le hle hY)
            (hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
            hconec
            (hvis.descend hle (hvis.1.read (.derefMutBorrow rfl rfl (.base rfl rfl)))
              (hvis.1.here.1 ℓ α₀ α τ_p_0 τ_p inner rfl) fun Γp hΓp _ hB => by
                subst hΓp
                exact hB.filterLe _)
            hc.change_alpha_inside
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
          exact .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hf
              exact .cyclicMutLoan rfl (chainForget_ext hf)
          | false =>
              simp only [Value.toBC] at hf
              exact .cyclicMutLoan rfl (chainForget_ext (.mutLoan rfl
                (BC.ExtLftCtx.notForbidden_ext _ _) (by rw [BC.ExtLftCtx.seal_ext]; exact hf)
                (Or.inr (hΓ.lftDead (hwf.1 rfl)))))
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC] at hf
          obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv hf
          have hdead : BC.LftDead Γ₀ β := hΓ.lftDead hwf.2.1
          rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hdead] at hsub
          refine .cyclicMutBorrow rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub) ?_
          -- the content from its OWN stored typing `has_type(inner, τ_c)` at `∅` (`hwf.2.2.1`,
          -- funded by `hidden(inner) ≤ Y`) and the BC forgettability `hc` of `τ_c`, which binds
          -- nothing (`HasTypeY.forgetA` with `Z = 0`; `β` is dead, so not hidden, and the content
          -- index `filterLe(Γ, β, Α)` is made of dead lifetimes, hence retargets into `Α_c`)
          have hle : inner.hiddenOf ≤
              (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          have hinH : ∀ a ∈ inner.hiddenOf, a ∈ Γ.hidden := hidden_of_hiddenOf_le hle hHH
          have hβH : ∀ a, β = some a → a ∉ Γ.hidden := fun a ha hah =>
            LftCtx.not_dead_of_hidden hah (ha ▸ hwf.2.1)
          have hsubI : inner.hiddenOf.toFinset ⊆
              (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner).hiddenOf.toFinset :=
            fun _ hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))
          by_cases hΑc : BelowNone Γ Α_c inner.hiddenOf.toFinset
          · case pos =>
              have hc' : chainForget D Δ (.ext Γ₀) β Α_c 0 true τ_c :=
                (chainForget.of_extForgettable hc).change_alpha_core
                  (S := inner.hiddenOf.toFinset)
                  (.of_kept fun _ hy => Or.inl (BC.LftSet.dead_of_mem_filterLe hdead hy))
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
                  (fun a ha => absurd ha (Multiset.notMem_zero a))
              have hvisc : TransportVisible Γ Γ₀ β Α_c inner :=
                hvis.descend hle (hvis.1.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hβH
                  fun Γp hΓp _ _ => hΑc.of_cone fun x hx δ hδ =>
                    hvis.2.2.1 x (hsubI hx) δ (hΓp ▸ hδ)
              exact (forgetStored hD hΓ hwf.2.2.1 hwf.2.2.2.1 hvisc
                (.of_kept fun _ hγ => Or.inr hγ)
                (.of_kept fun _ hγ => absurd hγ (Finset.notMem_empty _))
                (hdist.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hinH hc').mono_budget
                (Multiset.le_add_right _ _)
          · case neg =>
              -- TODO(exadt-w4): Q5 residual, state part (the chain part is empty here: `hc`
              -- binds nothing). The CMB content is forgotten from its own stored typing above
              -- (under `TransportVisible`) when no hidden lifetime of `inner` is below a lifetime
              -- of the index `Α_c` of the cyclic pair (Q5 binder form, `BelowNone`; it holds when
              -- `Α_c` holds no hidden lifetime). Missing otherwise: `Α_c` may hold the hidden
              -- lifetime `e` of an enclosing shared loan of a folded value (session 31 Q2), and no
              -- invariant keeps the hidden lifetimes of the content (retained lists, cyclic-borrow
              -- budgets, hidden lists) from being below `e` (candidate invariant I5, shape (B)
              -- open: documented gap, owner decision).
              sorry
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC] at hf
          have hlt : sizeOf inner < n := by
            simp only [Value.virtualMutLoan.sizeOf_spec] at hs
            omega
          refine .virtualMutLoan rfl (chainForget_ext hf) ?_
          have hinY : inner.hiddenOf ≤ Y :=
            budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY
          have hinS : ∀ a ∈ inner.hiddenOf, a ∈ S := fun a ha => hS a (Multiset.mem_of_le hinY ha)
          have hinV : inner.hiddenOf ≤ (Value.virtualMutLoan α₀ α inner τ_f τs).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          cases inside with
          | true =>
              -- the stored forgettability `Forgettable₀ (ext Γ) Αw true inner`, moved from `Γ`
              -- to `Γ₀` and from `μ^? = ∅` to `μ^?` (`ForgettableU.mono_cone_mu`), then
              -- retargeted into `Α`
              by_cases hc : ConeOn inner.hiddenOf.toFinset Γ Γ₀ ∧
                  (BC.LftDead Γ₀ μ ∨ ∀ x ∈ inner.hiddenOf, ¬ BC.LftLe Γ₀ (some x) μ)
              · case pos =>
                  have hR : ExtConeLe inner.hiddenOf.toFinset (.ext Γ) (.ext Γ₀) :=
                    ⟨rfl, rfl, rfl, hΓ, hc.1⟩
                  rcases hc.2 with hμ | hnμ
                  · case inl =>
                      have h₁ : Forgettable D Δ (.ext Γ₀) none Αw inner.hiddenOf true inner :=
                        Forgettable.mono_cone hD hwf.2.2.2.2.1 hR (LLBCA.LftSet.Retarget.refl' _)
                          (fun x hx => Multiset.mem_toFinset.mpr hx)
                          (fun x hx => Multiset.mem_toFinset.mpr hx) ⟨_, _, _, hwf.1⟩
                      exact ((Forgettable.none_mu_dead hμ h₁).change_alpha_core hret
                        (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hinS
                        hinS).mono_budget hinY
                  · case inr =>
                      have h₁ : ForgettableU D Δ (.ext Γ₀) μ Αw inner.hiddenOf inner.hiddenOf true
                          inner :=
                        ForgettableU.mono_cone_mu hD hwf.2.2.2.2.1 hR
                          (Or.inr ⟨.deadLe .empty, fun x hx => hnμ x (Multiset.mem_toFinset.mp hx)⟩)
                          (LLBCA.LftSet.Retarget.refl' _) le_rfl
                          (fun x hx => Multiset.mem_toFinset.mpr hx)
                          (fun x hx => Multiset.mem_toFinset.mpr hx) ⟨_, _, _, hwf.1⟩
                      exact (Forgettable.change_alpha_core h₁ hret
                        (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hinS
                        hinS).mono_budget hinY
              · case neg =>
                  have hvisi : TransportVisible Γ Γ₀ μ Α inner :=
                    hvis.child hinV (hvis.1.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
                  exact absurd ⟨hvisi.2.2.1, Or.inr (hvisi.mu (hidden_of_hiddenOf_le hinV hHH))⟩ hc
          | false =>
              -- the content from its stored typing `has_type(inner, τ_f)` in `kill(Γ, α₀) = Γ`
              -- (`α`, hence `α₀`, is dead outside a borrow) by `HasTypeY.forgetA`, with the
              -- `chain_forget` of `τ_f`: the image's (binding nothing), prefixed by the
              -- future-view sequence (as in the VML case of `chainTransportW`)
              have hvisi : TransportVisible Γ Γ₀ μ Α inner :=
                hvis.child hinV (hvis.1.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
              have hcf : chainForget D Δ (.ext Γ₀) μ Α 0 false
                  (.mutLoan (some α) (latestFuture τ_f τs)) := chainForget_ext hf
              have hαd : BC.LftDead (Γ : BC.LftCtx) (some α) := by
                obtain ⟨-, -, -, Γp, hΓp, -, hLp, -, -⟩ := hvis
                have hd : BC.LftDead Γ₀ (some α) := hcf.mutLoan_dead
                rw [← hΓp] at hd
                cases hd with
                | mem hn => exact .mem (by rw [← hLp]; exact hn)
              have hα₀d : BC.LftDead (Γ : BC.LftCtx) (some α₀) := hαd.leDead hwf.2.1
              have htype := hwf.2.2.1
              rw [LftCtx.kill_eq_of_dead hα₀d] at htype
              have hR : ExtConeLe inner.hiddenOf.toFinset (.ext Γ) (.ext Γ₀) :=
                ⟨rfl, rfl, rfl, hΓ, hvisi.2.2.1⟩
              have hwτf : τ_f.WellFormed D Δ.toBC :=
                htype.wf_fwd hD (Value.WellFormed.toBC_wf hD hwf.1)
              have hpre : Chain D Δ (.ext Γ₀) (0 : Multiset Lifetime) Α .regular τ_f
                  (latestFuture τ_f τs) :=
                (hR.chain hD (fun x hx => absurd hx (Multiset.notMem_zero x))
                  (fun x hx => absurd hx (Multiset.notMem_zero x)) (LLBCA.LftSet.Retarget.refl' _)
                  hwτf (Chain.of_ext hwf.2.2.2.1.baseToLatest)).change_alpha_core hret
                  (fun a ha => by simp at ha)
              have hc := chainForget.prepend hpre (chainForget.of_mutLoan_ext (β := some α) hcf)
              rw [zero_add] at hc
              have hret' : AlphaRetargetHidden Γ₀ inner.hiddenOf.toFinset Αw Α :=
                hret.shrinkTo fun _ ha => hinS _ (Multiset.mem_toFinset.mp ha)
              exact (forgetStored hD hΓ htype hwf.1 hvisi hret' hret'
                (hdist.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
                (hidden_of_hiddenOf_le hinV hHH) hc).mono_budget hinY
      | fakeMutLoan α inner =>
          simp only [Value.toBC] at hf
          obtain ⟨hc, hor⟩ := xf_mutLoan_inv hf
          rw [BC.ExtLftCtx.seal_ext] at hc
          have hle : inner.hiddenOf ≤ (Value.fakeMutLoan α inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          exact .fakeMutLoan rfl hor
            (ih hΓ (by simp only [Value.fakeMutLoan.sizeOf_spec] at hs; omega) hwf hret hS
              (budget_of_hiddenOf_le hle hY) (hdist.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
              (hidden_of_hiddenOf_le hle hHH)
              (fun hC => (hcone hC).child hle (fun y hy => by
                simp [Value.toBC, BC.Value.lifetimes, hy]))
              (hvis.child hle (hvis.1.read (.fakeMutLoan rfl rfl (.base rfl rfl)))) hc)
      | shrLoan vis ℓ α inner =>
          have hlt : sizeOf inner < n := by
            simp only [Value.shrLoan.sizeOf_spec] at hs
            omega
          have hle : inner.hiddenOf ≤ (Value.shrLoan vis ℓ α inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          cases vis with
          | false =>
              simp only [Value.toBC] at hf
              refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
              rw [if_neg Bool.false_ne_true]
              exact ih hΓ hlt hwf.2 hret hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                (fun hC => (hcone hC).child hle (fun y hy => by simp [Value.toBC, hy]))
                (hvis.child hle (hvis.1.read (.shrLoan rfl rfl (.base rfl rfl)))) hf
          | true =>
              simp only [Value.toBC] at hf
              obtain ⟨hc, hor⟩ := xf_shrLoan_inv hf
              rw [BC.ExtLftCtx.restrict_ext] at hc
              refine .shrLoan rfl (fun _ => ?_) ?_
              · rcases hor with h | h | ⟨γ, hγ, _, hle⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨γ, hγ, hle⟩)
              · rw [if_pos rfl]
                exact ih hΓ hlt hwf.2 (hret.insert α) hS (budget_of_hiddenOf_le hle hY)
                  (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                  (fun hC => (hcone hC).child hle (fun y hy => by
                    simp [Value.toBC, BC.Value.lifetimes, hy]))
                  (hvis.descend hle (hvis.1.read (.shrLoan rfl rfl (.base rfl rfl))) hvis.2.1
                    fun Γp _ hHp hB => hB.insert (fun x hx => by
                      rw [hHp]
                      exact hHH x (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx)))
                      (fun a ha => by
                        rw [hHp]
                        exact hvis.1.here.2.2 ℓ α inner rfl a ha)) hc
      | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          cases res with
          | false =>
              simp only [Value.toBC] at hf
              exact .resBorrow rfl (fun h => by cases h) (fun _ => chainForget_ext hf)
          | true =>
              simp only [Value.toBC] at hf
              have hf' : BC.ExtForgettable D Δ.toBC (.ext Γ₀) μ Α inside
                  (.resBorrow ((some α : Option Lifetime)) (latestFuture τ_p τs) β τ_f) := hf
              exact .resBorrow rfl (fun _ => chainForget_ext hf') (fun h => by cases h)
      | activatedResBorrow α τ_p β τ_f v_b =>
          simp only [Value.toBC] at hf
          refine .activatedResBorrow rfl (chainForget_ext hf) ?_
          have hbY : v_b.hiddenOf ≤ Y :=
            budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY
          have hbS : ∀ a ∈ v_b.hiddenOf, a ∈ S := fun a ha => hS a (Multiset.mem_of_le hbY ha)
          have hbV : v_b.hiddenOf ≤ (Value.activatedResBorrow α τ_p β τ_f v_b).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          -- the payload from its stored typing `has_type(v_b, &β mut τ_f τ_p)` at `Αw`
          -- (`HasTypeY.forgetA`) and the `chain_forget` of `&β mut τ_f τ_p`: the image's (binding
          -- nothing), prefixed by ExtSubtype-ReservedBorrow-Right (as in the ARB case of
          -- `chainTransportW`), when the context is `Γ` itself
          have hvisb : TransportVisible Γ Γ₀ μ Α v_b :=
            hvis.child hbV (hvis.1.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
          have nf := BC.ExtLftCtx.notForbidden_ext Γ₀
          have hpre : Chain D Δ (.ext Γ₀) (0 : Multiset Lifetime) Α .regular
              (.mutBorrow β τ_f τ_p) (.resBorrow α τ_p β τ_f) :=
            Chain.of_ext (.resBorrowRight rfl rfl ⟨nf _, nf _⟩)
          have hc := chainForget.prepend hpre (chainForget_ext (Y := 0) hf)
          rw [zero_add] at hc
          have hret' : AlphaRetargetHidden Γ₀ v_b.hiddenOf.toFinset Αw Α :=
            hret.shrinkTo fun _ ha => hbS _ (Multiset.mem_toFinset.mp ha)
          exact (forgetStored hD hΓ hwf.2.2 hwf.2.1 hvisb hret' hret'
            (hdist.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
            (hidden_of_hiddenOf_le hbV hHH) hc).mono_budget hbY
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          simp only [Value.toBC] at hf
          exact .cyclicResBorrow rfl (chainForget_ext hf)
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          have hlt : sizeOf v_c < n := by
            simp only [Value.resLoan.sizeOf_spec] at hs
            omega
          cases res with
          | false =>
              obtain ⟨hd, ht, hfc⟩ := hwf.2.2.2.2.2.2.2.1 rfl
              have hfuture : BC.ExtForgettable D Δ.toBC (.ext Γ₀) μ Α inside
                  (.mutLoan β (latestFuture τ_f τs)) := by
                cases vis with
                | false =>
                    simp only [Value.toBC] at hf
                    exact .mutLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _)
                      (by rw [BC.ExtLftCtx.seal_ext]; exact hf)
                      (Or.inr (hΓ.lftDead (hwf.2.2.2.2.2.2.2.2.1 rfl)))
                | true =>
                    simp only [Value.toBC] at hf
                    exact hf
              have hdead : BC.LftDead Γ₀ α := hΓ.lftDead hd
              have hYc : v_c.hiddenOf ≤ Y :=
                budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY
              have hle : v_c.hiddenOf ≤
                  (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).hiddenOf := by
                simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
              -- the stored typing `ht` and forgettability `hfc` of `v_c`, moved from `Γ` to `Γ₀`
              by_cases hc : ConeOn v_c.hiddenOf.toFinset Γ Γ₀
              · case pos =>
                  have hR : ExtConeLe v_c.hiddenOf.toFinset (.ext Γ) (.ext Γ₀) :=
                    ⟨rfl, rfl, rfl, hΓ, hc⟩
                  have hchain : Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) v_c.hiddenOf ∅ .regular
                      v_c.toBC τ_p := by
                    rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hdead]
                    exact hR.chain hD (fun x hx => Multiset.mem_toFinset.mpr hx)
                      (fun x hx => by simp [BC.ExtLftCtx.ext]) (LLBCA.LftSet.Retarget.refl' _)
                      (Value.WellFormed.toBC_wf hD hwf.2.2.2.1) ht.toChain
                  have hfc' := Forgettable.mono_cone hD hfc hR (LLBCA.LftSet.Retarget.refl' _)
                    (fun x hx => Multiset.mem_toFinset.mpr hx)
                    (fun x hx => Multiset.mem_toFinset.mpr hx) ⟨_, _, _, hwf.2.2.2.1⟩
                  exact .resLoan rfl hYc (by simp [BC.ExtLftCtx.ext]) hchain
                    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
                    ((Forgettable.none_mu_dead hdead (hfc'.change_alpha_core
                      (hret.filterLe_weak hΓ (some α₀))
                      (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
                      (fun a ha => hS a (Multiset.mem_of_le hYc ha))
                      (fun a ha => hS a (Multiset.mem_of_le hYc ha)))).mono_budget hYc)
                    (chainForget_ext hfuture)
              · case neg =>
                  exact absurd (fun x hx => hvis.2.2.1 x (Multiset.mem_toFinset.mpr
                    (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx)))) hc
          | true =>
              simp only [Value.toBC] at hf
              obtain ⟨hborrow, hfuture⟩ := xf_resLoan_inv hf
              obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv hborrow
              have hle : v_c.hiddenOf ≤
                  (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).hiddenOf := by
                simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
              have hconec : C → HiddenConeAt Γ Γ₀ α v_c := fun hC =>
                (hcone hC).child_lft hHH hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy])
                  (fun a ha => by
                    subst ha
                    simp only [Value.toBC, BC.Value.lifetimes]
                    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ mem_freeLifetimes_coe))))
              refine .resLoan rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub)
                (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) ?_
                (chainForget_ext hfuture)
              exact ih hΓ hlt hwf.2.2.2.1 (hret.filterLe_weak hΓ (some α₀)) hS
                (budget_of_hiddenOf_le hle hY)
                (hdist.read (.resLoan rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                hconec
                (hvis.descend hle (hvis.1.read (.resLoan rfl rfl (.base rfl rfl)))
                  (hvis.1.here.2.1 ℓ α₀ α τ_p v_c vis β₀ β τ_f τs rfl) fun Γp hΓp _ hB => by
                    subst hΓp
                    exact hB.filterLe _)
                hc.change_alpha_inside
      | activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
          simp only [Value.toBC] at hf
          obtain ⟨-, hloan⟩ := xf_resLoan_inv hf
          refine .activatedResLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _) (chainForget_ext hloan) ?_
          have hlV : v_l.hiddenOf ≤ (Value.activatedResLoan α τ_p τ_c β τ_f v_l ηs).hiddenOf := by
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
            exact Multiset.le_add_right _ _
          have hlY : v_l.hiddenOf ≤ Y := budget_of_hiddenOf_le hlV hY
          have hlS : ∀ a ∈ v_l.hiddenOf, a ∈ S := fun a ha => hS a (Multiset.mem_of_le hlY ha)
          -- the payload from its stored typing `has_type(v_l, mutLoan β τ_f)` at `Αw`
          -- (`HasTypeY.forgetA`) and the empty `chain_forget` of the BC forgettability `hloan` of
          -- `mutLoan β τ_f`, when the context is `Γ` itself
          have hvisl : TransportVisible Γ Γ₀ μ Α v_l :=
            hvis.child hlV (hvis.1.read (.activatedResLoan rfl rfl (.base rfl rfl)))
          have hc : chainForget D Δ (.ext Γ₀) μ Α 0 inside (.mutLoan β τ_f) :=
            chainForget_ext hloan
          have hret' : AlphaRetargetHidden Γ₀ v_l.hiddenOf.toFinset Αw Α :=
            hret.shrinkTo fun _ ha => hlS _ (Multiset.mem_toFinset.mp ha)
          exact (forgetStored hD hΓ hwf.2.2.2 hwf.2.2.1 hvisl hret' hret'
            (hdist.read (.activatedResLoan rfl rfl (.base rfl rfl)))
            (hidden_of_hiddenOf_le hlV hHH) hc).mono_budget hlY
      | ghost v_l ηs =>
          simp only [Value.toBC] at hf
          have hle : v_l.hiddenOf ≤ (Value.ghost v_l ηs).hiddenOf := by
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
            exact Multiset.le_add_right _ _
          exact .ghost rfl (ih hΓ (by simp only [Value.ghost.sizeOf_spec] at hs; omega) hwf hret
            hS (budget_of_hiddenOf_le hle hY) (hdist.read (.ghost rfl rfl (.base rfl rfl)))
            (hidden_of_hiddenOf_le hle hHH)
            (fun hC => (hcone hC).child hle (fun y hy => by simp [Value.toBC, hy]))
            (hvis.child hle (hvis.1.read (.ghost rfl rfl (.base rfl rfl)))) hf)
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hf
              exact .cyclicResLoan rfl (chainForget_ext hf)
          | false =>
              simp only [Value.toBC] at hf
              exact .cyclicResLoan rfl (chainForget_ext (.mutLoan rfl
                (BC.ExtLftCtx.notForbidden_ext _ _) (by rw [BC.ExtLftCtx.seal_ext]; exact hf)
                (Or.inr (hΓ.lftDead (hwf.2.1 rfl)))))
      | box inner =>
          simp only [Value.toBC] at hf
          have hle : inner.hiddenOf ≤ (Value.box inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          exact .box rfl
            (ih hΓ (by simp only [Value.box.sizeOf_spec] at hs; omega) hwf hret hS
              (budget_of_hiddenOf_le hle hY) (hdist.read (.derefBox rfl rfl (.base rfl rfl)))
              (hidden_of_hiddenOf_le hle hHH)
              (fun hC => (hcone hC).child hle (fun y hy => by
                simp [Value.toBC, BC.Value.lifetimes, hy]))
              (hvis.child hle (hvis.1.read (.derefBox rfl rfl (.base rfl rfl)))) (xf_box_inv hf))
      | adt T m cons αs τs vs ηs =>
          obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hm, _, hrest⟩ := hwf.1
          have hlenvs : vs.length = (T_d.ctor m).fields.length := by
            simpa only [BC.TypeDecl.fieldTypes, List.length_map] using (hrest _ rfl).1
          have hvs : ∀ k (hk : k < vs.length), sizeOf vs[k] < n := fun k hk => by
            have := Values.getElem_sizeOf_lt vs k hk
            simp only [Value.adt.sizeOf_spec] at hs
            omega
          have hwk : ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Αw allowDead :=
            fun k hk => Values.WellFormed.get hwf.2.1 k hk
          have hsum : (vs.map Value.hiddenOf).sum ≤ (Value.adt T m cons αs τs vs ηs).hiddenOf := by
            rw [hdist.hiddenOf_adt]
            exact Multiset.le_add_left _ _
          have hkV : ∀ k (hk : k < vs.length),
              vs[k].hiddenOf ≤ (Value.adt T m cons αs τs vs ηs).hiddenOf := fun k hk => by
            have hle := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := k) (by simpa using hk)
            unfold lftBudgetSum at hle
            simp only [List.getElem_map] at hle
            exact le_trans hle hsum
          -- the field context `ext(Γ₀) ∪ {μ^? ≤ η⃗}` of Forgettable-Adt, a weakening of `Γ₀`
          have hext : (BC.ExtLftCtx.ext Γ₀).extendC (BC.LftOptConstraint.leEach μ ηs) =
              .ext (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs)) := by
            rw [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend_ext]
          have hΓ₁ : BC.Ctx.Le Γ₀ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs)) :=
            BC.Ctx.Le.self_extend_nil _ _
          have hηV : ∀ η ∈ ηs, η ∈ (Value.adt T m cons αs τs vs ηs).hiddenOf := fun η hη => by
            rw [hdist.hiddenOf_adt]
            exact Multiset.mem_add.mpr (Or.inl (by simpa using hη))
          -- the fields, forgettable in the field context: built there from the BC
          -- forgettability, which binds nothing and is kept along the weakening
          have hfield : ∀ k (hk : k < vs.length),
              Forgettable D Δ (.ext (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs))) μ Α
                vs[k].hiddenOf inside vs[k] := by
            intro k hk
            have hkS : ∀ a ∈ vs[k].hiddenOf, a ∈ S := fun a ha =>
              hS a (Multiset.mem_of_le hY (Multiset.mem_of_le (hkV k hk) ha))
            cases cons with
            | true =>
                simp only [Value.toBC] at hf
                have hfk := xf_cons_inv hf k (by simpa using hk)
                rw [List.getElem_map] at hfk
                exact ih (hΓ.trans hΓ₁) (hvs k hk) (hwk k hk) (hret.ctxLe hΓ₁) hkS (le_refl _)
                  (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
                  (hidden_of_hiddenOf_le (hkV k hk) hHH)
                  (fun hC => (show HiddenConeAt Γ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs))
                      μ (Value.adt T m true αs τs vs ηs) from
                    ⟨(hcone hC).1, (hcone hC).extend hηV⟩).child (hkV k hk) (fun y hy => by
                      simp only [Value.toBC, BC.Value.lifetimes]
                      exact BC.Values.lifetimes_subset_foldl
                        (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩) hy))
                  (hvis.extend hHH hηV (hkV k hk) (hvis.1.read (.fieldAdt rfl
                    (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))))
                  (extForgettable_ext_mono hD hΓ₁ (Value.WellFormed.toBC_wf hD (hwk k hk)) hfk)
            | false =>
                obtain ⟨lfts, rfl⟩ : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                simp only [Option.getD_some] at hrest
                simp only [Value.toBC] at hf
                obtain ⟨hlenf, _, htype⟩ := hrest _ rfl
                obtain ⟨_, hlenη, hty⟩ := htype trivial
                cases hf with
                | struct hv hd' _ _ hone hnoex _ _ hfeq hsplit hlenΓ hfields =>
                    obtain ⟨rfl, hl, rfl⟩ := BC.Value.adt.inj hv
                    rw [coeLft_eq_map, BC.LftVar.map_ofOpt_inj] at hl
                    subst hl hfeq
                    obtain rfl := hd.unique hd'
                    have hm0 : m = 0 := by omega
                    subst hm0
                    have hη : ηs = [] := List.eq_nil_of_length_eq_zero (by rw [hlenη, hnoex]; rfl)
                    subst hη
                    have hkf : k < (T_d.fieldTypes 0 lfts τs (List.map some ([] : List Lifetime))).length := by
                      rw [← hlenf]
                      exact hk
                    have hkΓ : k < _ := hlenΓ ▸ (hlenvs ▸ hk)
                    have hPk := hP.split hsplit k hkΓ
                    have hfk := hfields k hkΓ hkf
                    rw [hPk.eq_ext, hsplit.ctx_eq k hkΓ] at hfk
                    -- N3 at a field of a folded struct: `vs[k]` from its field typing `hty`
                    -- at `Αw` (retargeted into `Α`, witnesses outside `hidden(vs[k])`) and the
                    -- empty `chain_forget` of the BC forgettability `hfk` of its declared type
                    -- (`HasTypeY.forgetA`, at `Z = 0`), when the field context is `Γ` itself
                    have hnil : Γ₀.extend [] (BC.LftOptConstraint.leEach μ []) = Γ₀ :=
                      BC.LftCtx.extend_nil_leEach_none _ []
                    rw [hnil]
                    have hc : chainForget D Δ (.ext Γ₀) μ Α 0 inside
                        (T_d.fieldTypes 0 lfts τs (List.map some []))[k] := chainForget_ext hfk
                    have hret' : AlphaRetargetHidden Γ₀ vs[k].hiddenOf.toFinset Αw Α :=
                      hret.shrinkTo fun _ ha => hkS _ (Multiset.mem_toFinset.mp ha)
                    have hr : Read (.adt T 0 false (some lfts) τs vs []) [.field k] vs[k] :=
                      .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)
                    exact forgetStored hD hΓ (hty k hk hkf) (hwk k hk)
                      (hvis.child (hkV k hk) (hvis.1.read hr)) hret' hret' (hdist.read hr)
                      (hidden_of_hiddenOf_le (hkV k hk) hHH) hc
                | adt hv hd' _ _ _ _ hlft hvars =>
                    obtain ⟨rfl, hl, rfl⟩ := BC.Value.adt.inj hv
                    rw [coeLft_eq_map, BC.LftVar.map_ofOpt_inj] at hl
                    subst hl
                    obtain rfl := hd.unique hd'
                    have hkf : k < (T_d.fieldTypes m lfts τs (ηs.map some)).length := by
                      rw [← hlenf]
                      exact hk
                    -- N3 at a field of a folded ADT: `vs[k]` from its field typing `hty` and the
                    -- empty `chain_forget` of the extended forgettability of its declared type
                    -- (`BC.TypeDecl.fieldTypes_extForgettable_exists`, no condition on the hidden
                    -- instantiation `η⃗`), in `Γ`; then moved into the field context
                    -- `Γ ∪ {μ^? ≤ η⃗}`, which gives the hidden lifetimes of the ADT no new upper
                    -- bound since `μ^?` is not hidden (`ExtConeLe.ext_extend_leEach`)
                    have hbc₀ := BC.TypeDecl.fieldTypes_extForgettable_exists hD hd hlenτ
                      hwf.2.2 hlft (fun j hj hfj => by
                        simpa only [BC.ExtLftCtx.seal_ext] using hvars j hj hfj) m
                      (List.getElem_mem hkf)
                    have hbcx := (hbc₀.mu_plain ⟨rfl, rfl⟩ μ).change_alpha (Α' := Α)
                      (fun β hβ => absurd hβ (Finset.notMem_empty β))
                    have hbc : BC.ExtForgettable D Δ.toBC (.ext Γ₀) μ Α inside
                        (T_d.fieldTypes m lfts τs (ηs.map some))[k] := by
                      cases inside with
                      | false => exact hbcx
                      | true => exact hbcx.inside_true
                    have hc : chainForget D Δ (.ext Γ₀) μ Α 0 inside
                        (T_d.fieldTypes m lfts τs (ηs.map some))[k] := chainForget_ext hbc
                    have hret' : AlphaRetargetHidden Γ₀ vs[k].hiddenOf.toFinset Αw Α :=
                      hret.shrinkTo fun _ ha => hkS _ (Multiset.mem_toFinset.mp ha)
                    have hr : Read (.adt T m false (some lfts) τs vs ηs) [.field k] vs[k] :=
                      .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)
                    have hfb := forgetStored hD hΓ (hty k hk hkf) (hwk k hk)
                      (hvis.child (hkV k hk) (hvis.1.read hr)) hret' hret' (hdist.read hr)
                      (hidden_of_hiddenOf_le (hkV k hk) hHH) hc
                    have hR := ExtConeLe.ext_extend_leEach (E :=
                        (Value.adt T m false (some lfts) τs vs ηs).hiddenOf.toFinset)
                      (Γ₀ := Γ₀) (μ := μ) (ηs := ηs)
                      (fun x hx => hvis.mu hHH x (Multiset.mem_toFinset.mp hx))
                      (fun η hη => Multiset.mem_toFinset.mpr (hηV η hη))
                    exact Forgettable.mono_cone hD hfb hR (LLBCA.LftSet.Retarget.refl' _)
                      (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk) hx))
                      (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk) hx))
                      ⟨_, _, _, hwk k hk⟩
                | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv
                | mutLoan hv | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | cons hv
                | consExists hv | symbolic hv | ifThenElse hv => cases hv
          cases cons with
          | true =>
              refine .adtY rfl hd hshape hlenτ.symm hm hlenvs (fun h => by cases h) rfl
                (Ys := vs.map Value.hiddenOf)
                (by simp) (fun _ => ⟨le_trans hsum hY, fun k hk hk' => by
                  simp only [List.getElem_map]; exact le_refl _⟩)
                (fun h => by cases h) (fun k hk _ => ?_)
              simp only [List.getElem_map]
              rw [hext]
              exact hfield k hk
          | false =>
              obtain ⟨lfts, rfl⟩ : ∃ lfts, αs = some lfts := by
                cases αs with
                | none => simp at hshape
                | some lfts => exact ⟨lfts, rfl⟩
              simp only [Value.toBC] at hf
              refine .adtY rfl hd hshape hlenτ.symm hm hlenvs
                (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm,
                  chainForget_ext (coeLft_eq_map lfts ▸ hf)⟩) rfl
                (Ys := vs.map Value.hiddenOf) (by simp)
                (fun h => by cases h) (fun _ k hk hk' => by simp)
                (fun k hk _ => ?_)
              simp only [List.getElem_map]
              rw [hext]
              exact hfield k hk
      | bot inner τ => exact .bot rfl
      | fnPtr f τs τ_fn τ_fn_0 => exact .fnPtr rfl
      | ifThenElse s b inner τ_i_0 τ =>
          have hlt : sizeOf inner < n := by
            simp only [Value.ifThenElse.sizeOf_spec] at hs
            omega
          have hle : inner.hiddenOf ≤ (Value.ifThenElse s b inner τ_i_0 τ).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          cases b with
          | true =>
              simp only [Value.toBC, ↓reduceIte] at hf
              obtain ⟨h₀, h₁⟩ := xf_ifThenElse_inv hf
              exact .ifThenElse rfl (ih hΓ hlt hwf.1 hret hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                (fun hC => (hcone hC).child hle (fun y hy => by
                  simp [Value.toBC, BC.Value.lifetimes, hy]))
                (hvis.child hle (hvis.1.read (.ifThenElse rfl rfl (.base rfl rfl)))) h₀)
                (chainForget_ext h₁)
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf
              obtain ⟨h₀, h₁⟩ := xf_ifThenElse_inv hf
              exact .ifThenElse rfl (ih hΓ hlt hwf.1 hret hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                (fun hC => (hcone hC).child hle (fun y hy => by
                  simp [Value.toBC, BC.Value.lifetimes, hy]))
                (hvis.child hle (hvis.1.read (.ifThenElse rfl rfl (.base rfl rfl)))) h₁)
                (chainForget_ext h₀)

/-- `transportForgettableBackward_budget_cone` with the well-formedness index `Αw` retargeted into
    the forgettability index `Α`: every lifetime of `Αw` is dead, kept in `Α`, or below a
    lifetime of `Α` that the budget does not bind. Without this hypothesis the statement is
    FALSE (D-α, session 2026-10-28w: a folded field typed through a witness of `Αw` hiding a
    shared loan is not forgettable at an index without that witness). -/
theorem transportForgettableBackward_budget_cone_w {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αw allowDead)
    (hret : AlphaRetargetHidden Γ Y.toFinset Αw Α)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) (hcone : HiddenCone Γ μ v)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  subst hto
  obtain ⟨hside, hμ, hB⟩ : TransportSide Γ v ∧ (∀ a, μ = some a → a ∉ Γ.hidden) ∧
      BelowNone Γ Α v.hiddenOf.toFinset := by
    -- TODO(exadt-w4): Q6(a), as in `transportForgettableBackward_budget_w`: the side conditions
    -- of `transportForgettableBackward_budget_vis`, not implied by the cone condition.
    sorry
  exact transportForgettableBackward_aux (C := True) hD (sizeOf v + 1) (BC.Ctx.Le.refl _)
    (Nat.lt_succ_self _) hwf hret (fun _ ha => Multiset.mem_toFinset.mpr ha) hY hdist hhid
    (fun _ => .refl hcone) (.refl hside hμ hB) hforget

/-- **The backward transport of forgettability** under the cone condition `HiddenCone Γ μ v` (no
    hidden lifetime of `v` below `μ^?` or below a lifetime of its image; e.g. when neither is
    hidden, `HiddenCone.of_not_hidden`): BC (extended) forgettability of the exact functional
    image of a well-formed value implies LLBCα forgettability, at a budget covering the hidden
    lifetimes of the value, whose hidden lists are pairwise distinct and hidden in `Γ`. -/
theorem transportForgettableBackward_budget_cone {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) (hcone : HiddenCone Γ μ v)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v :=
  transportForgettableBackward_budget_cone_w hD hwf (.of_kept fun _ hβ => Or.inr hβ) hY hdist
    hhid hcone hto hforget

/-- `transportForgettableBackward_budget_cone_w` without the cone condition: the forgettability is
    built in `ext(Γ)` itself and in the field contexts `Γ ∪ {μ^? ≤ η⃗}` of ADTs from the BC
    forgettability, which binds nothing (`transportForgettableBackward_aux` at `C = False`).
    The payloads stored with an LLBCα derivation (contents of cyclic mutable borrows, virtual
    mutable loans and reserved loans with `res = false`, payloads of activated reserved borrows
    and loans, fields of folded ADTs) are forgotten from their stored derivations, in the field
    contexts of the folded ADTs above them, under the side conditions of N3 (`hside`, `hμ`, `hB`:
    `TransportVisible`, Q6(a)); the content of a cyclic mutable borrow also needs its hidden
    lifetimes below no lifetime of the index of its cyclic pair (the remaining gap in
    `transportForgettableBackward_aux`).

    (Session 28 claimed this statement FALSE without the cone condition: `v` a folded
    `struct S<∃'e> { f: C<'e> }` hiding `[η]`, the field `C{ RB(…, β = η, current G{&x u32}) }`
    hiding `[x]`, `x ≤ m` hidden, `μ^? = m`. The failure was that of the PROOF METHOD (moving a
    derivation built in `Γ` into `Γ ∪ {m ≤ η}`): built in `Γ ∪ {m ≤ η}` directly, the reserved
    borrow's `chain_forget` is the empty chain from its BC forgettability, which binds nothing.) -/
theorem transportForgettableBackward_budget_vis {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αw allowDead)
    (hret : AlphaRetargetHidden Γ Y.toFinset Αw Α)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hside : TransportSide Γ v) (hμ : ∀ a, μ = some a → a ∉ Γ.hidden)
    (hB : BelowNone Γ Α v.hiddenOf.toFinset)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  subst hto
  exact transportForgettableBackward_aux (C := False) hD (sizeOf v + 1) (BC.Ctx.Le.refl _)
    (Nat.lt_succ_self _) hwf hret (fun _ ha => Multiset.mem_toFinset.mpr ha) hY hdist hhid
    (fun h => h.elim) (.refl hside hμ hB) hforget

/-- `transportForgettableBackward_budget_vis` without its side conditions (Q6(a)), which the
    callers are still to discharge. -/
theorem transportForgettableBackward_budget_w {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αw allowDead)
    (hret : AlphaRetargetHidden Γ Y.toFinset Αw Α)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  obtain ⟨hside, hμ, hB⟩ : TransportSide Γ v ∧ (∀ a, μ = some a → a ∉ Γ.hidden) ∧
      BelowNone Γ Α v.hiddenOf.toFinset := by
    -- TODO(exadt-w4): Q6(a): the side conditions of `transportForgettableBackward_budget_vis`
    -- (the current lifetimes of the mutable borrows and reserved loans of `v` and the lifetimes
    -- of its visible shared loans not hidden, `μ^?` not hidden, no hidden lifetime of `v` below a
    -- lifetime of `Α`), which the payloads stored with an LLBCα typing need (N3, `forgetA`, in the
    -- field contexts of the folded ADTs above them). Not implied by the well-formedness: hidden
    -- current lifetimes of mutable borrows are reachable (session 32, Cex 2), and no invariant
    -- gives them (I6 refuted, `exadt-i6.md` §2: an end-write lands below `MB(c)`, `c` hidden, at
    -- `μ^? = c`, with a hidden `x ≤ c` of the written value below the enclosing `SL(x)`). At
    -- every caller the forgotten value is an arbitrary value (a reserved loan's content, a
    -- restored or given-back value, the source of a BC step to `⊥` or to a live mutable loan),
    -- never `⊥` itself, so the forgettability is not trivial there (session 51 audit). The
    -- statement is not known to fail in that state; what fails is the proof method (moving the
    -- stored payload typings into the descent context). Callers that know the side conditions
    -- use the `_vis` variant.
    sorry
  exact transportForgettableBackward_budget_vis hD hwf hret hY hdist hhid hside hμ hB hto hforget

/-- BC (extended) forgettability of the exact functional image of a well-formed value implies
    LLBCα forgettability, at a budget covering the hidden lifetimes of the value, whose
    hidden lists are pairwise distinct (e.g. any value read from `Ω` under `hidden_wf`,
    `HiddenWf.hiddenDistinct`) and hidden in `Γ`. -/
theorem transportForgettableBackward_budget {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v :=
  transportForgettableBackward_budget_w hD hwf (.of_kept fun _ hβ => Or.inr hβ) hY hdist hhid hto
    hforget

end BorrowCheck.LLBCA

end
