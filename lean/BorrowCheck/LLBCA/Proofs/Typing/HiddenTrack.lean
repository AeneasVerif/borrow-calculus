/-
  BorrowCheck.LLBCA.Proofs.Typing.HiddenTrack — tracking the logical reads of
  `hidden_constraints_valid(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts) through a moved
  content: the subtyping steps of `subtyped_val_sequence`, and the other changes of the contents
  moved by the lifetime-ending rules.

  A logical read is a chain of segments (reads satisfying the path conditions) starting below a
  shared loan and jumping from a cyclic mutable loan (resp. a cyclic reserved borrow) to the
  content of its cyclic mutable borrow (resp. cyclic reserved loan). When a value moves through
  subtyping, two things must follow it:
  - the *segments* ending at a hidden key (an ADT value, a cyclic mutable loan, a cyclic reserved
    borrow): `Subtype.hiddenSegTargets` (`Typing/SubtypeHiddenSeg.lean`);
  - the *anchors* where segments start (`Value.IsHcvAnchor`): the shared loans whose lifetime is
    not dead (a justifying loan has a live lifetime above the live shorter lifetime), the cyclic
    mutable borrows and the cyclic reserved loans (the jump targets). Their images keep the
    identifier (and the initial lifetime of a cyclic reserved loan; the lifetime of a shared loan
    may grow), their contents being related by `T` (`Value.HcvAnchor`). This file proves it for
    subtyping (`Subtype.anchorTargets`), with `T` any relation containing the subtyping steps in
    the same context.

  Main API (reusable for any change moving contents through subtyping):
  - `Value.HcvTrack Γ λ T src tgt`: segments for a fixed shorter lifetime `λ` and anchors
    transport from `src` to `tgt`; `refl`, `trans`;
  - `Subtype.hcvTrack`: subtyping in `Γx` gives `HcvTrack Γx.ctx λ T` for every `λ`;
  - `Value.HcvEndStep D Δ Γ`: a subtyping step in `ext(Γ)`, or overwriting a cyclic reserved
    borrow of dead initial lifetime by a leaf without head
    (ReorgEnd-CyclicReservedBorrow-MutableReturn); `Value.HcvEndSteps` its reflexive-transitive
    closure; `Value.HcvEndSteps.hcvTrack`: `HcvTrack Γ λ (HcvEndSteps D Δ Γ)` for every live `λ`;
    `subtypedValSequence.hcvEndSteps`.
  - `Value.hcvHead`: the head of a value inspected by `hidden_constraints_valid`, and
    `HiddenPathConds.of_heads`: the path conditions transport to a read whose prefixes have the
    same heads.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenSeg

@[expose] public section

namespace BorrowCheck.LLBCA


/-! ### The heads inspected by `hidden_constraints_valid` -/

/-- Proof-only: the head of a value as inspected by `hidden_constraints_valid`. -/
inductive HcvHead where
  | mutBorrow (α₀ : Lifetime)
  | resLoan (α₀ : Lifetime)
  | cyclicMutBorrow (ℓ : LoanId)
  | cyclicResLoan (ℓ : LoanId) (β₀ : Lifetime)
  | adt (ηs : List Lifetime)
  | cyclicMutLoan (ℓ : LoanId)
  | cyclicResBorrow (ℓ : LoanId) (β₀ : Lifetime)
  | shrLoan (ρ : Option Lifetime)
  | other

/-- Proof-only: the head of `v` inspected by `hidden_constraints_valid`. -/
def Value.hcvHead : Value → HcvHead
  | .mutBorrow _ α₀ _ _ _ _ => .mutBorrow α₀
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => .resLoan α₀
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ _ => .cyclicMutBorrow ℓ
  | .cyclicResLoan _ ℓ _ β₀ _ _ _ _ => .cyclicResLoan ℓ β₀
  | .adt _ _ _ _ _ _ ηs => .adt ηs
  | .cyclicMutLoan _ ℓ _ _ _ _ => .cyclicMutLoan ℓ
  | .cyclicResBorrow ℓ _ β₀ _ _ _ _ _ => .cyclicResBorrow ℓ β₀
  | .shrLoan _ _ ρ _ => .shrLoan ρ
  | _ => .other

theorem Value.hcvHead_eq_mutBorrow {v : Value} {α₀ : Lifetime}
    (h : v.hcvHead = .mutBorrow α₀) :
    ∃ ℓ α τ_p_0 τ_p c, v = .mutBorrow ℓ α₀ α τ_p_0 τ_p c := by
  cases v with
  | mutBorrow ℓ α₀' α τ_p_0 τ_p c =>
      simp only [Value.hcvHead, HcvHead.mutBorrow.injEq] at h
      subst h
      exact ⟨ℓ, α, τ_p_0, τ_p, c, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_resLoan {v : Value} {α₀ : Lifetime}
    (h : v.hcvHead = .resLoan α₀) :
    ∃ res ℓ α τ_p c vis β₀ β τ_f τs, v = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  cases v with
  | resLoan res ℓ α₀' α τ_p c vis β₀ β τ_f τs =>
      simp only [Value.hcvHead, HcvHead.resLoan.injEq] at h
      subst h
      exact ⟨res, ℓ, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicMutBorrow {v : Value} {ℓ : LoanId}
    (h : v.hcvHead = .cyclicMutBorrow ℓ) :
    ∃ Α_c α τ_p_0 τ_p τ_c_0 τ_c c, v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c := by
  cases v with
  | cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      simp only [Value.hcvHead, HcvHead.cyclicMutBorrow.injEq] at h
      subst h
      exact ⟨Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, c, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicResLoan {v : Value} {ℓ : LoanId} {β₀ : Lifetime}
    (h : v.hcvHead = .cyclicResLoan ℓ β₀) :
    ∃ vis Α_c β τ_f τs c, v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c := by
  cases v with
  | cyclicResLoan vis ℓ' Α_c β₀' β τ_f τs c =>
      simp only [Value.hcvHead, HcvHead.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨vis, Α_c, β, τ_f, τs, c, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_adt {v : Value} {ηs : List Lifetime}
    (h : v.hcvHead = .adt ηs) :
    ∃ T n cons αs? τs vs, v = .adt T n cons αs? τs vs ηs := by
  cases v with
  | adt T n cons αs? τs vs ηs' =>
      simp only [Value.hcvHead, HcvHead.adt.injEq] at h
      subst h
      exact ⟨T, n, cons, αs?, τs, vs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicMutLoan {v : Value} {ℓ : LoanId}
    (h : v.hcvHead = .cyclicMutLoan ℓ) :
    ∃ vis Α_c α τ_f τs, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases v with
  | cyclicMutLoan vis ℓ' Α_c α τ_f τs =>
      simp only [Value.hcvHead, HcvHead.cyclicMutLoan.injEq] at h
      subst h
      exact ⟨vis, Α_c, α, τ_f, τs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicResBorrow {v : Value} {ℓ : LoanId} {β₀ : Lifetime}
    (h : v.hcvHead = .cyclicResBorrow ℓ β₀) :
    ∃ Α_c β τ_f_0 τ_f τ_p τs, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs := by
  cases v with
  | cyclicResBorrow ℓ' Α_c β₀' β τ_f_0 τ_f τ_p τs =>
      simp only [Value.hcvHead, HcvHead.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Α_c, β, τ_f_0, τ_f, τ_p, τs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_shrLoan {v : Value} {ρ : Option Lifetime}
    (h : v.hcvHead = .shrLoan ρ) :
    ∃ vis ℓ v_l, v = .shrLoan vis ℓ ρ v_l := by
  cases v with
  | shrLoan vis ℓ ρ' v_l =>
      simp only [Value.hcvHead, HcvHead.shrLoan.injEq] at h
      subst h
      exact ⟨vis, ℓ, v_l, rfl⟩
  | _ => simp [Value.hcvHead] at h

/-- A write strictly below a node keeps its head. -/
theorem Write.hcvHead_eq {v n out : Value} {P : PathElems}
    (h : Write v P n out) (hP : P ≠ []) : v.hcvHead = out.hcvHead := by
  cases h with
  | base hp _ => exact (hP hp).elim
  | var hv _ ho _ | derefBox hv _ ho _ | derefMutBorrow hv _ ho _
  | cyclicMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _
  | fakeMutLoan hv _ ho _ | bot hv _ ho _ | shrLoan hv _ ho _ | activatedResBorrow hv _ ho _
  | resLoan hv _ ho _ | activatedResLoan hv _ ho _ | ghost hv _ ho _ | cyclicResLoan hv _ ho _
  | fieldTuple hv _ _ ho _ | fieldAdt hv _ _ ho _ | ifThenElse hv _ ho _ =>
      subst hv ho
      rfl


/-! ### Helpers -/

/-- No lifetime above a live lifetime is dead. -/
theorem live_not_dead_of_le {Γ : BC.LftCtx} {«λ» : Lifetime} {α : Option Lifetime}
    (hlive : BC.LftLive Γ «λ») (hle : BC.LftLe Γ (some «λ») α) : ¬ BC.LftDead Γ α := by
  intro hd
  have hd' := BC.LftDead.leDead hd hle
  cases hd' with
  | mem hn => exact hn hlive

/-- The image of a hidden key is a hidden key. -/
theorem Value.HiddenKey.image {a b : Value} (h : Value.HiddenKey a b) : Value.HiddenKey b b := by
  cases a with
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := h
      exact ⟨T', n', cons', αs'?, τs', vs', rfl⟩
  | cyclicMutLoan vis ℓ Α α τ_f τs =>
      obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := h
      exact ⟨vis', Α', α', τ_f', τs', rfl⟩
  | cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =>
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := h
      exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact h.elim

/-- A value with the head of a hidden key is related to it. -/
theorem Value.HiddenKey.of_hcvHead {a b : Value} (hk : Value.HiddenKey a a)
    (he : a.hcvHead = b.hcvHead) : Value.HiddenKey a b := by
  cases a with
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := Value.hcvHead_eq_adt he.symm
      exact ⟨T', n', cons', αs'?, τs', vs', rfl⟩
  | cyclicMutLoan vis ℓ Α α τ_f τs =>
      obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := Value.hcvHead_eq_cyclicMutLoan he.symm
      exact ⟨vis', Α', α', τ_f', τs', rfl⟩
  | cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =>
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := Value.hcvHead_eq_cyclicResBorrow he.symm
      exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact hk.elim

/-- The source of a cyclic reserved borrow related as a hidden key is a cyclic reserved borrow
    with the same identifier and initial lifetime. -/
theorem Value.HiddenKey.crb_left {a b : Value} (h : Value.HiddenKey a b) {ℓ : LoanId}
    {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value}
    {τs : List BC.Value} (hb : b = .cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ Α' β' τ_f_0' τ_f' τ_p' τs', a = .cyclicResBorrow ℓ Α' β₀ β' τ_f_0' τ_f' τ_p' τs' := by
  subst hb
  cases a with
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      cases h
  | cyclicMutLoan vis ℓ Α α τ_f τs =>
      obtain ⟨_, _, _, _, _, h⟩ := h
      cases h
  | cyclicResBorrow ℓ' Α' β₀' β' τ_f_0' τ_f' τ_p' τs' =>
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      simp only [Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, -, rfl, -⟩ := h
      exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact h.elim

/-- Concatenation of read paths satisfying the path conditions. -/
theorem ShcPath.append {Γ : BC.LftCtx} {«λ» : Lifetime} :
    ∀ {P₁ P₂ : PathElems} {a b : Value}, ShcPath Γ «λ» a P₁ → Read a P₁ b →
      ShcPath Γ «λ» b P₂ → ShcPath Γ «λ» a (P₁ ++ P₂) := by
  intro P₁
  induction P₁ with
  | nil =>
      intro P₂ a b _ hr h
      have he := Read.det hr (Read.base rfl rfl)
      subst he
      exact h
  | cons e P₁ ih =>
      intro P₂ a b h₁ hr h₂
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hh := ShcPath.head h₁
      exact ShcPath.step hc hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 (ih (h₁.tail hc) hrc h₂)

/-- The path conditions transport to a read whose strict prefixes have the heads of those of the
    source read. -/
theorem HiddenPathConds.of_heads {Γ : BC.LftCtx} {«λ» : Lifetime} {a a' : Value}
    {P : PathElems}
    (hrefl : ∀ {P₁ P₂ : PathElems} {X' : Value}, P = P₁ ++ P₂ → P₂ ≠ [] → Read a' P₁ X' →
      ∃ X, Read a P₁ X ∧ X.hcvHead = X'.hcvHead)
    (h : HiddenPathConds Γ «λ» a P) : HiddenPathConds Γ «λ» a' P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hPe hb
    obtain ⟨X, hX, he⟩ := hrefl hPe (by simp) hb
    obtain ⟨Α', α', τ'_p_0, τ'_p, τ'_c_0, τ'_c, c', rfl⟩ := Value.hcvHead_eq_cyclicMutBorrow he
    exact h.1 P₁ P₂ ℓ' Α' α' τ'_p_0 τ'_p τ'_c_0 τ'_c c' hPe hX
  · intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs' v_c hPe hb
    obtain ⟨X, hX, he⟩ := hrefl hPe (by simp) hb
    obtain ⟨vis'', Α', β', τ'_f, τs'', c', rfl⟩ := Value.hcvHead_eq_cyclicResLoan he
    exact h.2.1 P₁ P₂ vis'' ℓ' Α' β₀ β' τ'_f τs'' c' hPe hX
  · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hPe hb
    obtain ⟨X, hX, he⟩ := hrefl hPe (by simp) hb
    obtain ⟨ℓ'', α', τ'_p_0, τ'_p, c', rfl⟩ := Value.hcvHead_eq_mutBorrow he
    exact h.2.2.1 P₁ P₂ ℓ'' α₀ α' τ'_p_0 τ'_p c' hPe hX
  · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hPe hb
    obtain ⟨X, hX, he⟩ := hrefl hPe (by simp) hb
    obtain ⟨res', ℓ'', α', τ'_p, c', vis'', β₀', β', τ'_f, τs'', rfl⟩ :=
      Value.hcvHead_eq_resLoan he
    exact h.2.2.2 P₁ P₂ res' ℓ'' α₀ α' τ'_p c' vis'' β₀' β' τ'_f τs'' hPe hX

/-! ### Anchors -/

/-- Lean-only: the *anchors* of the logical reads of `hidden_constraints_valid`, where segments
    start: the shared loans whose lifetime is not dead, the cyclic mutable borrows and the cyclic
    reserved loans. -/
def Value.IsHcvAnchor (Γ : BC.LftCtx) : Value → Prop
  | .shrLoan _ _ ρ _ => ¬ BC.LftDead Γ ρ
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => True
  | .cyclicResLoan _ _ _ _ _ _ _ _ => True
  | _ => False

/-- Lean-only: an anchor related to its image: same kind and identifier (and the initial lifetime
    of a cyclic reserved loan; the lifetime of a shared loan may only grow), the contents being
    related by `T`. -/
def Value.HcvAnchor (Γ : BC.LftCtx) (T : Value → Value → Prop) : Value → Value → Prop
  | .shrLoan _ ℓ ρ c, w => ¬ BC.LftDead Γ ρ ∧
      ∃ vis' ρ' c', w = .shrLoan vis' ℓ ρ' c' ∧ BC.LftLe Γ ρ ρ' ∧ T c c'
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ c, w =>
      ∃ Α β τ_p_0 τ_p τ_c_0 τ_c c', w = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c c' ∧ T c c'
  | .cyclicResLoan _ ℓ _ β₀ _ _ _ c, w =>
      ∃ vis Α β τ_f τs c', w = .cyclicResLoan vis ℓ Α β₀ β τ_f τs c' ∧ T c c'
  | _, _ => False

namespace Value.HcvAnchor

variable {Γ : BC.LftCtx} {T : Value → Value → Prop}

theorem refl (hrefl : ∀ v, T v v) {w : Value} (h : w.IsHcvAnchor Γ) :
    Value.HcvAnchor Γ T w w := by
  cases w with
  | shrLoan vis ℓ ρ c => exact ⟨h, vis, ρ, c, rfl, BC.LftLe.refl rfl, hrefl c⟩
  | cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c c =>
      exact ⟨Α, β, τ_p_0, τ_p, τ_c_0, τ_c, c, rfl, hrefl c⟩
  | cyclicResLoan vis ℓ Α β₀ β τ_f τs c => exact ⟨vis, Α, β, τ_f, τs, c, rfl, hrefl c⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan | activatedResLoan
  | ghost | box | bot | fnPtr | ifThenElse | adt | cyclicMutLoan | cyclicResBorrow =>
      exact h.elim

theorem left {a b : Value} (h : Value.HcvAnchor Γ T a b) : a.IsHcvAnchor Γ := by
  cases a with
  | shrLoan => exact h.1
  | cyclicMutBorrow => trivial
  | cyclicResLoan => trivial
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan | activatedResLoan
  | ghost | box | bot | fnPtr | ifThenElse | adt | cyclicMutLoan | cyclicResBorrow =>
      exact h.elim

theorem right {a b : Value} (h : Value.HcvAnchor Γ T a b) : b.IsHcvAnchor Γ := by
  cases a with
  | shrLoan vis ℓ ρ c =>
      obtain ⟨hnd, vis', ρ', c', rfl, hle, -⟩ := h
      exact fun hd => hnd (hd.leDead hle)
  | cyclicMutBorrow =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := h
      trivial
  | cyclicResLoan =>
      obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h
      trivial
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan | activatedResLoan
  | ghost | box | bot | fnPtr | ifThenElse | adt | cyclicMutLoan | cyclicResBorrow =>
      exact h.elim

theorem trans (htrans : ∀ {a b c}, T a b → T b c → T a c) {a b c : Value}
    (h₁ : Value.HcvAnchor Γ T a b) (h₂ : Value.HcvAnchor Γ T b c) : Value.HcvAnchor Γ T a c := by
  cases a with
  | shrLoan vis ℓ ρ x =>
      obtain ⟨hnd, vis', ρ', x', rfl, hle, hx⟩ := h₁
      obtain ⟨-, vis'', ρ'', x'', rfl, hle', hx'⟩ := h₂
      exact ⟨hnd, vis'', ρ'', x'', rfl, hle.trans hle', htrans hx hx'⟩
  | cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c x =>
      obtain ⟨Α', β', a₁, a₂, a₃, a₄, x', rfl, hx⟩ := h₁
      obtain ⟨Α'', β'', b₁, b₂, b₃, b₄, x'', rfl, hx'⟩ := h₂
      exact ⟨Α'', β'', b₁, b₂, b₃, b₄, x'', rfl, htrans hx hx'⟩
  | cyclicResLoan vis ℓ Α β₀ β τ_f τs x =>
      obtain ⟨vis', Α', β', τ_f', τs', x', rfl, hx⟩ := h₁
      obtain ⟨vis'', Α'', β'', τ_f'', τs'', x'', rfl, hx'⟩ := h₂
      exact ⟨vis'', Α'', β'', τ_f'', τs'', x'', rfl, htrans hx hx'⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan | activatedResLoan
  | ghost | box | bot | fnPtr | ifThenElse | adt | cyclicMutLoan | cyclicResBorrow =>
      exact h₁.elim

end Value.HcvAnchor

/-- Lean-only: every anchor of `src` has an image in `tgt` (`Value.HcvAnchor Γ T`). -/
structure Value.AnchorTargets (Γ : BC.LftCtx) (T : Value → Value → Prop) (src tgt : Value) :
    Prop where
  read : ∀ {P : PathElems} {w : Value}, Read src P w → w.IsHcvAnchor Γ →
    ∃ P' w', Read tgt P' w' ∧ Value.HcvAnchor Γ T w w'

namespace Value.AnchorTargets

variable {Γ : BC.LftCtx} {T : Value → Value → Prop}

theorem refl (hrefl : ∀ v, T v v) {v : Value} : Value.AnchorTargets Γ T v v :=
  ⟨fun {P w} hr hw => ⟨P, w, hr, Value.HcvAnchor.refl hrefl hw⟩⟩

theorem trans (htrans : ∀ {a b c}, T a b → T b c → T a c) {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.AnchorTargets Γ T v₀ v₁) (h₁₂ : Value.AnchorTargets Γ T v₁ v₂) :
    Value.AnchorTargets Γ T v₀ v₂ := by
  constructor
  intro P w hr hw
  obtain ⟨P₁, w₁, hr₁, ha₁⟩ := h₀₁.read hr hw
  obtain ⟨P₂, w₂, hr₂, ha₂⟩ := h₁₂.read hr₁ ha₁.right
  exact ⟨P₂, w₂, hr₂, Value.HcvAnchor.trans (Γ := Γ) (T := T) htrans ha₁ ha₂⟩

theorem mono {T' : Value → Value → Prop} (hm : ∀ {a b}, T a b → T' a b) {v v' : Value}
    (h : Value.AnchorTargets Γ T v v') : Value.AnchorTargets Γ T' v v' := by
  constructor
  intro P w hr hw
  obtain ⟨P', w', hr', ha⟩ := h.read hr hw
  refine ⟨P', w', hr', ?_⟩
  cases w with
  | shrLoan vis ℓ ρ c =>
      obtain ⟨hnd, vis', ρ', c', rfl, hle, hc⟩ := ha
      exact ⟨hnd, vis', ρ', c', rfl, hle, hm hc⟩
  | cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨Α', β', a₁, a₂, a₃, a₄, c', rfl, hc⟩ := ha
      exact ⟨Α', β', a₁, a₂, a₃, a₄, c', rfl, hm hc⟩
  | cyclicResLoan vis ℓ Α β₀ β τ_f τs c =>
      obtain ⟨vis', Α', β', τ_f', τs', c', rfl, hc⟩ := ha
      exact ⟨vis', Α', β', τ_f', τs', c', rfl, hm hc⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan | activatedResLoan
  | ghost | box | bot | fnPtr | ifThenElse | adt | cyclicMutLoan | cyclicResBorrow =>
      exact ha.elim

/-- The structural case: the root is related if it is an anchor, and every child of `src` has a
    child of `tgt` at the same projection. -/
theorem children {src tgt : Value}
    (hroot : src.IsHcvAnchor Γ → Value.HcvAnchor Γ T src tgt)
    (hchild : ∀ e c, src.childAt e = some c →
      ∃ c', tgt.childAt e = some c' ∧ Value.AnchorTargets Γ T c c') :
    Value.AnchorTargets Γ T src tgt := by
  constructor
  intro P w hr hw
  cases P with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      subst he
      exact ⟨[], tgt, .base rfl rfl, hroot hw⟩
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hct⟩ := hchild e c hc
      obtain ⟨Q', w', hr', ha⟩ := hct.read hrc hw
      exact ⟨e :: Q', w', Read.cons_iff.mpr ⟨c', hc', hr'⟩, ha⟩

/-- A wrapper of `src` which is not an anchor, removed (the Dead-Left subtyping rules). -/
theorem dropLeft {src child tgt : Value} (hk : ¬ src.IsHcvAnchor Γ)
    (hsrc : ∀ e c, src.childAt e = some c → c = child)
    (h : Value.AnchorTargets Γ T child tgt) : Value.AnchorTargets Γ T src tgt := by
  constructor
  intro P w hr hw
  cases P with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      subst he
      exact (hk hw).elim
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have he := hsrc e c hc
      subst he
      exact h.read hrc hw

/-- A wrapper added around the target (Subtype-Bot, the Right subtyping rules). -/
theorem addRight {src child tgt : Value} {e : PathElem} (hc : tgt.childAt e = some child)
    (h : Value.AnchorTargets Γ T src child) : Value.AnchorTargets Γ T src tgt := by
  constructor
  intro P w hr hw
  obtain ⟨P', w', hr', ha⟩ := h.read hr hw
  exact ⟨e :: P', w', Read.cons_iff.mpr ⟨child, hc, hr'⟩, ha⟩

/-- Single-child case. -/
theorem child {src tgt c c' : Value} (e₀ : PathElem)
    (hroot : src.IsHcvAnchor Γ → Value.HcvAnchor Γ T src tgt)
    (hsrc : ∀ e c₁, src.childAt e = some c₁ → e = e₀ ∧ c₁ = c)
    (htgt : tgt.childAt e₀ = some c') (h : Value.AnchorTargets Γ T c c') :
    Value.AnchorTargets Γ T src tgt := by
  refine Value.AnchorTargets.children hroot ?_
  intro e c₁ hc
  obtain ⟨rfl, rfl⟩ := hsrc e c₁ hc
  exact ⟨c', htgt, h⟩

/-- Leaf case. -/
theorem leaf {src tgt : Value} (hroot : src.IsHcvAnchor Γ → Value.HcvAnchor Γ T src tgt)
    (hsrc : ∀ e c, src.childAt e = some c → False) : Value.AnchorTargets Γ T src tgt :=
  Value.AnchorTargets.children hroot fun e c hc => (hsrc e c hc).elim

/-- Componentwise case (tuples, ADT values). -/
theorem fields {src tgt : Value} {vs vs' : List Value}
    (hroot : src.IsHcvAnchor Γ → Value.HcvAnchor Γ T src tgt)
    (hsrc : ∀ e c, src.childAt e = some c → ∃ i, e = .field i ∧ vs[i]? = some c)
    (htgt : ∀ i, tgt.childAt (.field i) = vs'[i]?)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.AnchorTargets Γ T vs[i] vs'[i]) :
    Value.AnchorTargets Γ T src tgt := by
  refine Value.AnchorTargets.children hroot ?_
  intro e c hc
  obtain ⟨i, rfl, hi⟩ := hsrc e c hc
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨vs'[i]'(hlen ▸ hlt), ?_, h i hlt⟩
  rw [htgt i]
  exact List.getElem?_eq_getElem _

end Value.AnchorTargets

/-- **LLBCα subtyping keeps the anchors** of the logical reads of `hidden_constraints_valid`,
    their contents being related by any relation `T` containing the subtyping steps in the same
    context: Subtype-SharedLoan, Subtype-CyclicMutableBorrow and Subtype-CyclicReservedLoan
    subtype the content; Subtype-SharedLoan-Dead-Left only drops a loan of dead lifetime; no
    other rule drops or creates an anchor. -/
theorem Subtype.anchorTargets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {T : Value → Value → Prop}
    (hT : ∀ {Α Λ a b}, Subtype D Δ Γx Α Λ a b → T a b) (hrefl : ∀ v, T v v)
    (htrans : ∀ {a b c}, T a b → T b c → T a c)
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γx Α Λ v v') : Value.AnchorTargets Γx.ctx T v v' := by
  induction hsub with
  | refl heq =>
      subst heq
      exact Value.AnchorTargets.refl hrefl
  | transRule _ _ ih₀₁ ih₁₂ => exact Value.AnchorTargets.trans (T := T) htrans ih₀₁ ih₁₂
  | literalValue =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      subst_vars
      refine Value.AnchorTargets.child .deref (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow hv hv' _ _ _ _ _ hs _ ih =>
      subst hv hv'
      refine Value.AnchorTargets.child .cycle (fun _ => by exact ⟨_, _, _, _, _, _, _, rfl, hT hs⟩) ?_
        rfl ih
      intro e c hc
      cases e with
      | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrBorrow =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutLoan =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutLoan =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanDeadLeft =>
      rename_i v v' v_inner α₀ α τ_f τ_s vl hv _ hlen h0 hn _ _ ih
      subst hv
      have hchain : ∀ k (hk : k < vl.length), Value.AnchorTargets Γx.ctx T vl[0] vl[k] := by
        intro k
        induction k with
        | zero => exact fun _ => Value.AnchorTargets.refl hrefl
        | succ k ihk =>
            intro hk
            exact Value.AnchorTargets.trans (T := T) htrans (ihk (by omega)) (ih k (by omega))
      have hall : Value.AnchorTargets Γx.ctx T vl[0] vl[(τ_f :: τ_s).length] :=
        hchain _ (by omega)
      rw [h0, hn] at hall
      refine Value.AnchorTargets.dropLeft ?_ ?_ hall
      · intro h
        exact h.elim
      · intro e c hc
        cases e with
        | loan => exact (Option.some.inj hc).symm
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoanDeadLeft =>
      subst_vars
      refine Value.AnchorTargets.dropLeft (fun h => by exact h.elim) ?_ ‹_›
      intro e c hc
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan hv hv' hle _ _ hs ih =>
      subst hv hv'
      refine Value.AnchorTargets.children (fun hnd => by exact ⟨hnd, _, _, _, rfl, hle, hT hs⟩) ?_
      intro e c hc
      cases e with
      | loan =>
          cases hc
          exact ⟨_, rfl, ih⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | resBorrow =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResBorrow =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrowLeft =>
      subst_vars
      refine Value.AnchorTargets.dropLeft (fun h => by exact h.elim) ?_ ‹_›
      intro e c hc
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrowRight =>
      subst_vars
      exact Value.AnchorTargets.addRight (e := .loan) rfl (Value.AnchorTargets.refl hrefl)
  | resLoan =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan hv hv' _ _ _ _ hs _ ih =>
      subst hv hv'
      refine Value.AnchorTargets.child .loan (fun _ => by exact ⟨_, _, _, _, _, _, rfl, hT hs⟩) ?_ rfl ih
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoanLeft =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoanRight =>
      subst_vars
      exact Value.AnchorTargets.addRight (e := .loan) rfl (Value.AnchorTargets.refl hrefl)
  | ghost =>
      subst_vars
      refine Value.AnchorTargets.child .loan (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | box =>
      subst_vars
      refine Value.AnchorTargets.child .deref (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fnPtr =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot =>
      subst_vars
      exact Value.AnchorTargets.addRight (e := .bot) rfl ‹_›
  | botBotEmpty =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | botBotValue =>
      subst_vars
      refine Value.AnchorTargets.child .bot (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | bot => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoanDeadLeft hv hdead _ ih =>
      subst hv
      refine Value.AnchorTargets.dropLeft (fun h => by exact h hdead) ?_ ih
      intro e c hc
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanRight =>
      subst_vars
      exact Value.AnchorTargets.addRight (e := .loan) rfl ‹_›
  | fakeMutLoanRight =>
      subst_vars
      exact Value.AnchorTargets.addRight (e := .loan) rfl ‹_›
  | shrLoanRight =>
      subst_vars
      exact Value.AnchorTargets.addRight (e := .loan) rfl ‹_›
  | tuple =>
      rename_i vs vs' hs ht hlen _ ih
      subst hs ht
      refine Value.AnchorTargets.fields (vs := vs) (vs' := vs') (fun h => by exact h.elim) ?_
        (fun _ => rfl) hlen ih
      intro e c hc
      cases e with
      | field i => exact ⟨i, rfl, hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt =>
      rename_i Tn n cons cons' αs? αs'? τs τs' vs vs' ηs hs ht _ _ _ _ _ hlen _ _ ih
      subst hs ht
      refine Value.AnchorTargets.fields (vs := vs) (vs' := vs') (fun h => by exact h.elim) ?_
        (fun _ => rfl) hlen ih
      intro e c hc
      cases e with
      | field i => exact ⟨i, rfl, hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | symbolicElim =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | symbolicSubtype =>
      subst_vars
      refine Value.AnchorTargets.leaf (fun h => by exact h.elim) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      subst_vars
      refine Value.AnchorTargets.child .ifThenElse (fun h => by exact h.elim) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc

/-! ### Writes below an anchor -/

theorem Write.shrLoan_inv {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {c n x' : Value}
    {S : PathElems} (h : Write (.shrLoan vis ℓ ρ c) S n x') (hS : S ≠ []) :
    ∃ S' c', S = .loan :: S' ∧ Write c S' n c' ∧ x' = .shrLoan vis ℓ ρ c' := by
  cases h with
  | base hp _ => exact (hS hp).elim
  | shrLoan hv hp ho hw =>
      cases hv
      exact ⟨_, _, hp, hw, ho⟩
  | cyclicMutBorrow hv _ _ _ | cyclicResLoan hv _ _ _ => cases hv
  | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | virtualMutLoan hv _ _ _
  | fakeMutLoan hv _ _ _ | bot hv _ _ _ | activatedResBorrow hv _ _ _ | resLoan hv _ _ _
  | activatedResLoan hv _ _ _ | ghost hv _ _ _ | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _
  | ifThenElse hv _ _ _ =>
      cases hv

theorem Write.cyclicMutBorrow_inv {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c n x' : Value} {S : PathElems}
    (h : Write (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c c) S n x') (hS : S ≠ []) :
    ∃ S' c', S = .cycle :: S' ∧ Write c S' n c' ∧
      x' = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c c' := by
  cases h with
  | base hp _ => exact (hS hp).elim
  | cyclicMutBorrow hv hp ho hw =>
      cases hv
      exact ⟨_, _, hp, hw, ho⟩
  | shrLoan hv _ _ _ | cyclicResLoan hv _ _ _ => cases hv
  | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | virtualMutLoan hv _ _ _
  | fakeMutLoan hv _ _ _ | bot hv _ _ _ | activatedResBorrow hv _ _ _ | resLoan hv _ _ _
  | activatedResLoan hv _ _ _ | ghost hv _ _ _ | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _
  | ifThenElse hv _ _ _ =>
      cases hv

theorem Write.cyclicResLoan_inv {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {c n x' : Value} {S : PathElems}
    (h : Write (.cyclicResLoan vis ℓ Α β₀ β τ_f τs c) S n x') (hS : S ≠ []) :
    ∃ S' c', S = .loan :: S' ∧ Write c S' n c' ∧
      x' = .cyclicResLoan vis ℓ Α β₀ β τ_f τs c' := by
  cases h with
  | base hp _ => exact (hS hp).elim
  | cyclicResLoan hv hp ho hw =>
      cases hv
      exact ⟨_, _, hp, hw, ho⟩
  | shrLoan hv _ _ _ | cyclicMutBorrow hv _ _ _ => cases hv
  | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | virtualMutLoan hv _ _ _
  | fakeMutLoan hv _ _ _ | bot hv _ _ _ | activatedResBorrow hv _ _ _ | resLoan hv _ _ _
  | activatedResLoan hv _ _ _ | ghost hv _ _ _ | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _
  | ifThenElse hv _ _ _ =>
      cases hv

/-- A read not below a write: the result holds a value with the same head at the same path,
    unchanged or rewritten below. -/
theorem Write.read_fwd {a n b x : Value} {Pi X : PathElems} (hw : Write a Pi n b)
    (hnot : ¬ Pi <+: X) (hr : Read a X x) :
    ∃ x', Read b X x' ∧ x.hcvHead = x'.hcvHead ∧
      (x' = x ∨ ∃ S, Pi = X ++ S ∧ S ≠ [] ∧ Write x S n x') := by
  by_cases hX : X <+: Pi
  · obtain ⟨S, hS⟩ := hX
    have hS' : S ≠ [] := by
      rintro rfl
      exact hnot (by rw [← hS, List.append_nil])
    rw [← hS] at hw
    obtain ⟨x₁, x₁', hx₁, hw₁, hw₀⟩ := Write.split hw
    have he := hx₁.det hr
    subst he
    exact ⟨x₁', hw₀.readback, hw₁.hcvHead_eq hS', .inr ⟨S, hS.symm, hS', hw₁⟩⟩
  · exact ⟨x, (hw.read_disjoint_value ⟨hnot, hX⟩).mpr hr, rfl, .inl rfl⟩

/-! ### Tracking segments and anchors -/

/-- Lean-only: the logical reads of `hidden_constraints_valid` for the shorter lifetime `λ`
    transport from `src` to `tgt`: every segment ending at a hidden key (at a cyclic reserved
    borrow only when the jump condition `λ ≤ β₀` holds) has an image segment ending at the
    related key, and every anchor has an image whose content is related by `T`. -/
structure Value.HcvTrack (Γ : BC.LftCtx) («λ» : Lifetime) (T : Value → Value → Prop)
    (src tgt : Value) : Prop where
  seg : ∀ {P : PathElems} {w : Value}, Read src P w → HiddenPathConds Γ «λ» src P →
    Value.HiddenKey w w →
    (∀ ℓ Α β₀ β τ_f_0 τ_f τ_p τs, w = .cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs →
      BC.LftLe Γ (some «λ») (some β₀)) →
    ∃ P' w', Read tgt P' w' ∧ HiddenPathConds Γ «λ» tgt P' ∧ Value.HiddenKey w w'
  anchor : Value.AnchorTargets Γ T src tgt

namespace Value.HcvTrack

variable {Γ : BC.LftCtx} {«λ» : Lifetime} {T : Value → Value → Prop}

theorem refl (hrefl : ∀ v, T v v) {v : Value} : Value.HcvTrack Γ «λ» T v v :=
  ⟨fun {P w} hr hP hk _ => ⟨P, w, hr, hP, hk⟩, .refl hrefl⟩

theorem trans (htrans : ∀ {a b c}, T a b → T b c → T a c) {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.HcvTrack Γ «λ» T v₀ v₁) (h₁₂ : Value.HcvTrack Γ «λ» T v₁ v₂) :
    Value.HcvTrack Γ «λ» T v₀ v₂ := by
  refine ⟨?_, Value.AnchorTargets.trans (T := T) htrans h₀₁.anchor h₁₂.anchor⟩
  intro P w hr hP hk hcrb
  obtain ⟨P₁, w₁, hr₁, hP₁, hk₁⟩ := h₀₁.seg hr hP hk hcrb
  obtain ⟨P₂, w₂, hr₂, hP₂, hk₂⟩ := h₁₂.seg hr₁ hP₁ hk₁.image
    (fun ℓ Α β₀ β τ_f_0 τ_f τ_p τs hw₁ => by
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hk₁.crb_left hw₁
      exact hcrb ℓ Α' β₀ β' τ_f_0' τ_f' τ_p' τs' rfl)
  exact ⟨P₂, w₂, hr₂, hP₂, hk₁.trans hk₂⟩

end Value.HcvTrack

/-- **LLBCα subtyping tracks the logical reads** of `hidden_constraints_valid`, for every
    shorter lifetime, the anchors' contents being related by any relation containing the
    subtyping steps in the same context. -/
theorem Subtype.hcvTrack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {T : Value → Value → Prop}
    (hT : ∀ {Α Λ a b}, Subtype D Δ Γx Α Λ a b → T a b) (hrefl : ∀ v, T v v)
    (htrans : ∀ {a b c}, T a b → T b c → T a c)
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γx Α Λ v v') («λ» : Lifetime) : Value.HcvTrack Γx.ctx «λ» T v v' :=
  ⟨fun hr hP hk _ => by
      obtain ⟨P', w', hr', hk', hc⟩ := hsub.hiddenSegTargets.read hr hk
      exact ⟨P', w', hr', hc _ _ hP, hk'⟩,
    hsub.anchorTargets hT hrefl htrans⟩

/-! ### The moves of the lifetime-ending rules -/

/-- Lean-only: one step of a content moved by a lifetime-ending rule: a subtyping step in
    `ext(Γ)` (`subtyped_val_sequence`), or the cyclic reserved borrow of dead initial lifetime of
    ReorgEnd-CyclicReservedBorrow-MutableReturn overwritten by a leaf without head. -/
inductive Value.HcvEndStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Value → Value → Prop where
  | subtype {Α : BC.LftSet} {Λ : Finset LoanId} {a b : Value} :
      Subtype D Δ (.ext Γ) Α Λ a b → Value.HcvEndStep D Δ Γ a b
  | killCrb {a b n : Value} {P : PathElems} {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} :
      Read a P (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) → BC.LftDead Γ (some β₀) →
      Write a P n b → n.hcvHead = .other → (∀ e, n.childAt e = none) →
      Value.HcvEndStep D Δ Γ a b

/-- Lean-only: the reflexive-transitive closure of `Value.HcvEndStep`. -/
def Value.HcvEndSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Value → Value → Prop :=
  Relation.ReflTransGen (Value.HcvEndStep D Δ Γ)

theorem Value.HcvEndSteps.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (v : Value) :
    Value.HcvEndSteps D Δ Γ v v :=
  Relation.ReflTransGen.refl

theorem Value.HcvEndSteps.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a b c : Value} (h₁ : Value.HcvEndSteps D Δ Γ a b) (h₂ : Value.HcvEndSteps D Δ Γ b c) :
    Value.HcvEndSteps D Δ Γ a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Value.HcvEndSteps.single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a b : Value} (h : Value.HcvEndStep D Δ Γ a b) : Value.HcvEndSteps D Δ Γ a b :=
  Relation.ReflTransGen.single h

/-- Overwriting a cyclic reserved borrow of dead initial lifetime by a leaf without head tracks
    the logical reads for a live shorter lifetime: no segment for it ends at the borrow (the
    jump would need `λ ≤ β₀`), and every anchor above it keeps its head, its content being
    rewritten the same way. -/
theorem Value.HcvEndStep.killCrb_track {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {«λ» : Lifetime} (hlive : BC.LftLive Γ «λ») {a b n : Value} {Pi : PathElems} {ℓ : LoanId}
    {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value}
    {τs : List BC.Value} (hcrb : Read a Pi (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs))
    (hd : BC.LftDead Γ (some β₀)) (hw : Write a Pi n b) (hn : n.hcvHead = .other)
    (hleaf : ∀ e, n.childAt e = none) :
    Value.HcvTrack Γ «λ» (Value.HcvEndSteps D Δ Γ) a b := by
  have hbelow : ∀ {X : PathElems} {x : Value}, Pi <+: X → Read a X x →
      x = .cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs := by
    intro X x hpre hr
    obtain ⟨S, rfl⟩ := hpre
    obtain ⟨m, hm, hmS⟩ := Read.split hr
    have he := hm.det hcrb
    subst he
    cases S with
    | nil => exact (hmS.det (.base rfl rfl))
    | cons e S =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmS
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  refine ⟨?_, ?_⟩
  · intro P w hr hP hk hjump
    by_cases hPi : Pi <+: P
    · have he := hbelow hPi hr
      exact (live_not_dead_of_le hlive (hjump _ _ _ _ _ _ _ _ he) hd).elim
    · obtain ⟨w', hw', he, -⟩ := hw.read_fwd hPi hr
      refine ⟨P, w', hw', HiddenPathConds.of_heads ?_ hP, Value.HiddenKey.of_hcvHead hk he⟩
      intro P₁ P₂ X' hPe _ hX'
      have hr' : Read a (P₁ ++ P₂) w := hPe ▸ hr
      obtain ⟨X, hX, -⟩ := Read.split hr'
      have hnot : ¬ Pi <+: P₁ := fun h => hPi (h.trans ⟨P₂, hPe.symm⟩)
      obtain ⟨X'', hX'', he', -⟩ := hw.read_fwd hnot hX
      have hx := hX''.det hX'
      subst hx
      exact ⟨X, hX, he'⟩
  · constructor
    intro X w hr hw'
    by_cases hPi : Pi <+: X
    · have he := hbelow hPi hr
      subst he
      exact hw'.elim
    · obtain ⟨w', hrw', -, hcase⟩ := hw.read_fwd hPi hr
      rcases hcase with rfl | ⟨S, hS, hS', hwS⟩
      · exact ⟨X, _, hrw', Value.HcvAnchor.refl Value.HcvEndSteps.refl hw'⟩
      · refine ⟨X, w', hrw', ?_⟩
        have hcS : Read w S (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) := by
          rw [hS] at hcrb
          obtain ⟨m, hm, hmS⟩ := Read.split hcrb
          have he := hm.det hr
          subst he
          exact hmS
        cases w with
        | shrLoan vis ℓ' ρ c =>
            obtain ⟨S', c', rfl, hwc, rfl⟩ := Write.shrLoan_inv hwS hS'
            obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hcS
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            exact ⟨hw', vis, ρ, c', rfl, BC.LftLe.refl rfl,
              .single (.killCrb hr₁ hd hwc hn hleaf)⟩
        | cyclicMutBorrow ℓ' Α' β' τ_p_0 τ_p' τ_c_0 τ_c c =>
            obtain ⟨S', c', rfl, hwc, rfl⟩ := Write.cyclicMutBorrow_inv hwS hS'
            obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hcS
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            exact ⟨Α', β', τ_p_0, τ_p', τ_c_0, τ_c, c', rfl,
              .single (.killCrb hr₁ hd hwc hn hleaf)⟩
        | cyclicResLoan vis ℓ' Α' β₀' β' τ_f' τs' c =>
            obtain ⟨S', c', rfl, hwc, rfl⟩ := Write.cyclicResLoan_inv hwS hS'
            obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hcS
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            exact ⟨vis, Α', β', τ_f', τs', c', rfl, .single (.killCrb hr₁ hd hwc hn hleaf)⟩
        | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
        | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan
        | activatedResLoan | ghost | box | bot | fnPtr | ifThenElse | adt | cyclicMutLoan
        | cyclicResBorrow =>
            exact hw'.elim

/-- **One step of a moved content tracks the logical reads** for a live shorter lifetime. -/
theorem Value.HcvEndStep.hcvTrack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {«λ» : Lifetime} (hlive : BC.LftLive Γ «λ») {a b : Value}
    (h : Value.HcvEndStep D Δ Γ a b) : Value.HcvTrack Γ «λ» (Value.HcvEndSteps D Δ Γ) a b := by
  cases h with
  | subtype hs =>
      exact hs.hcvTrack (Γx := .ext Γ) (fun h => .single (.subtype h)) Value.HcvEndSteps.refl
        (fun h₁ h₂ => Value.HcvEndSteps.trans h₁ h₂) «λ»
  | killCrb hr hd hw hn hleaf => exact Value.HcvEndStep.killCrb_track hlive hr hd hw hn hleaf

/-- **A moved content tracks the logical reads** for a live shorter lifetime. -/
theorem Value.HcvEndSteps.hcvTrack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {«λ» : Lifetime} (hlive : BC.LftLive Γ «λ») {a b : Value}
    (h : Value.HcvEndSteps D Δ Γ a b) : Value.HcvTrack Γ «λ» (Value.HcvEndSteps D Δ Γ) a b := by
  unfold Value.HcvEndSteps at h
  induction h with
  | refl => exact Value.HcvTrack.refl Value.HcvEndSteps.refl
  | tail _ hs ih =>
      exact Value.HcvTrack.trans (T := Value.HcvEndSteps D Δ Γ)
        (fun h₁ h₂ => Value.HcvEndSteps.trans h₁ h₂) ih (hs.hcvTrack hlive)

/-- The steps of `subtyped_val_sequence` in `ext(Γ)` are moves of a content. -/
theorem subtypedValSequence.hcvEndSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} :
    ∀ {τs : List BC.Value} {Λ : Finset LoanId} {v v_f : Value},
      subtypedValSequence D Δ (.ext Γ) Α Λ v τs v_f → Value.HcvEndSteps D Δ Γ v v_f := by
  intro τs
  induction τs with
  | nil =>
      intro Λ v v_f h
      have he : v = v_f := h
      subst he
      exact Value.HcvEndSteps.refl v
  | cons τ τs ih =>
      intro Λ v v_f h
      obtain ⟨v', hs, -, -, hrest⟩ := h
      exact Relation.ReflTransGen.head (.subtype hs) (ih hrest)

end BorrowCheck.LLBCA

end
