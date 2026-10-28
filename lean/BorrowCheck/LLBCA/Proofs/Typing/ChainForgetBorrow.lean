module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetLoan

@[expose] public section

/-!
# The `chain_forget` head decompositions at mutable borrows (D-N3)

The content of a mutable borrow of lifetime `α^?` is typed (HasType-MutableBorrow) and subtyped
(ExtSubtype-MutableBorrow) at the filtered set `filter(Γ, α^?, Α)`, while Forgettable-MutableBorrow
checks a chain from the content to the promise at `∅` in `kill(Γ, α^?)`. Every member of
`filter(Γ, α^?, Α)` is below `α^?`, hence dead in `kill(Γ, α^?)`: a shared loan that a step at the
filtered set removes with ExtSubtype-SharedLoan-Subsumed (witness `δ ≤ γ ≤ α^?`) is removed in
`kill(Γ, α^?)` by ExtSubtype-SharedLoan-Dead-Left. So a chain at the filtered set is a chain at
`∅` in `kill(Γ, α^?)` (`Chain.kill_filterLe`), provided killing `α^?` kills no lifetime the chain
binds (the cone condition of `BC.ExtSubtype.mono_gen`).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Every member of `filter(Γ₀, α^?, Α)` is dead in `kill(Γ₀, α^?)`. -/
theorem _root_.BorrowCheck.BC.LftSet.Retarget.filterLe_kill {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} {Α : BC.LftSet} :
    BC.LftSet.Retarget (Γ₀.kill α) (BC.LftSet.filterLe Γ₀ α Α) ∅ := by
  intro β hβ
  cases α with
  | none =>
      simp [BC.LftSet.filterLe] at hβ
  | some a =>
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hβ
      obtain ⟨γ, ⟨-, hle, -⟩, rfl⟩ := hβ
      exact Or.inr (BC.LftDead.of_le_kill (hle.kill_mono (some a)))

/-- Killing a longer lifetime weakens the context more. -/
theorem _root_.BorrowCheck.BC.Ctx.Le.kill_of_le {Γ₀ : BC.LftCtx} {β β₀ : Option Lifetime}
    (h : BC.LftLe Γ₀ β β₀) : BC.Ctx.Le (Γ₀.kill β) (Γ₀.kill β₀) := by
  cases β with
  | none => exact BC.Ctx.Le.kill_self Γ₀ β₀
  | some b =>
      refine BC.Ctx.Le.killSet_of_dead (BC.Ctx.Le.kill_self Γ₀ β₀) (fun γ hγ => ?_)
      rw [Finset.mem_singleton.mp hγ]
      exact BC.LftDead.of_le_kill (h.kill_mono β₀)

/-- Killing `β₀` rather than a shorter `β^?` gives a bindable lifetime no new upper bound when
    the bindable lifetimes below `β₀` are dead. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Cone.kill_le_of_notBelow {Γ₀ : BC.LftCtx}
    {β β₀ : Option Lifetime} {X C : Finset Lifetime} (hβ : BC.LftLe Γ₀ β β₀)
    (hX : ∀ x ∈ X, BC.LftLe Γ₀ (some x) β₀ → BC.LftDead Γ₀ (some x)) :
    (⟨Γ₀.kill β, X, C⟩ : BC.ExtLftCtx).Cone ⟨Γ₀.kill β₀, X, ∅⟩ := by
  intro γ hγ δ hle
  by_cases hd : BC.LftDead Γ₀ (some γ)
  case pos => exact .deadLe (hd.kill_mono β)
  case neg =>
    have hl : γ ∈ Γ₀.live := by
      by_contra hn
      exact hd (.mem hn)
    have hnle : ¬ BC.LftLe Γ₀ (some γ) β₀ := fun h => hd (hX γ hγ h)
    cases β₀ with
    | none => exact hle.kill_mono β
    | some a =>
        have hl' : γ ∈ (Γ₀.kill (some a)).live := BC.LftLive.kill_some_iff.mpr ⟨hl, hnle⟩
        exact (BC.LftLe.killSet_live_inv (Alpha := {a}) hle hl').kill_mono β

/-- Killing `α^?` gives a bindable lifetime no new upper bound when the bindable lifetimes below
    `α^?` are dead. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Cone.kill_of_notBelow {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} {X : Finset Lifetime}
    (hX : ∀ x ∈ X, BC.LftLe Γ₀ (some x) α → BC.LftDead Γ₀ (some x)) :
    (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).Cone ⟨Γ₀.kill α, X, ∅⟩ :=
  BC.ExtLftCtx.Cone.kill_le_of_notBelow (β := none) (.deadLe .empty) hX

/-- **A chain at the filtered set `filter(Γ₀, α^?, Α)` is a chain at `∅` in `kill(Γ₀, α^?)`**,
    when the budget binds no live lifetime below `α^?`: the members of the filtered set are
    dead after the kill (`BC.LftSet.Retarget.filterLe_kill`), and the kill gives the bound
    lifetimes no new upper bound (`BC.ExtLftCtx.Cone.kill_of_notBelow`). -/
theorem Chain.kill_filterLe (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Y : LftMultiset} {Α : BC.LftSet} {a b : BC.Value}
    (h : Chain D Δ (.ext Γ₀) Y (BC.LftSet.filterLe Γ₀ α Α) .regular a b)
    (hw : a.WellFormed D Δ.toBC)
    (hY : ∀ x, 0 < Y.count x → BC.LftLe Γ₀ (some x) α → BC.LftDead Γ₀ (some x)) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y ∅ .regular a b := by
  rw [BC.ExtLftCtx.kill_ext]
  refine h.mapInv (fun c => c.WellFormed D Δ.toBC) id hw (fun _ => le_rfl) ?_
  intro X hX c c' hc hcc'
  rw [Chain.ext_ctx] at hcc' ⊢
  have hc' : c'.WellFormed D Δ.toBC := hcc'.wf_fwd hD hc
  have hmono : (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).MonoLeX ⟨Γ₀.kill α, X, ∅⟩ :=
    ⟨BC.Ctx.Le.kill_self Γ₀ α, subset_rfl, subset_rfl, subset_rfl,
      fun _ _ hx => absurd hx (Finset.notMem_empty _)⟩
  have hcone : (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).Cone ⟨Γ₀.kill α, X, ∅⟩ :=
    BC.ExtLftCtx.Cone.kill_of_notBelow (fun x hx => hY x (hX x hx))
  exact ⟨hc', BC.ExtSubtype.mono_gen.1 hcc' hD hc hc' _ ∅ .regular hmono (Or.inr hcone)
    BC.LftSet.Retarget.filterLe_kill (BC.ExtSubtypeMode.Relax.refl _)
    (BC.ExtSubtypeMode.ModeOk.regular _)⟩


/-- **Lifting a step into `kill(Γ₀, β₀)` at `∅`**: a step in `⟨kill(Γ₀, β^?), X, C⟩` with
    `β^? ≤ β₀`, at an index below `β₀`, binding no live lifetime below `β₀`. -/
theorem ExtSubtype.lift_kill (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {β β₀ : Option Lifetime}
    {X C : Finset Lifetime} {Αk : BC.LftSet} {a b : BC.Value} (hβ : BC.LftLe Γ₀ β β₀)
    (hX : ∀ x ∈ X, BC.LftLe Γ₀ (some x) β₀ → BC.LftDead Γ₀ (some x))
    (hΑ : ∀ y ∈ Αk, BC.LftLe Γ₀ y β₀) (hwa : a.WellFormed D Δ.toBC)
    (hwb : b.WellFormed D Δ.toBC)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀.kill β, X, C⟩ Αk .regular a b) :
    BC.ExtSubtype D Δ.toBC ⟨Γ₀.kill β₀, X, ∅⟩ ∅ .regular a b :=
  BC.ExtSubtype.mono_gen.1 h hD hwa hwb _ ∅ .regular
    ⟨BC.Ctx.Le.kill_of_le hβ, subset_rfl, Finset.empty_subset _,
      Finset.union_subset_union subset_rfl (Finset.empty_subset _),
      fun _ _ hx => absurd hx (Finset.notMem_empty _)⟩
    (Or.inr (BC.ExtLftCtx.Cone.kill_le_of_notBelow hβ hX))
    (fun y hy => Or.inr (BC.LftDead.of_le_kill ((hΑ y hy).kill_mono β₀)))
    (BC.ExtSubtypeMode.Relax.refl _) (BC.ExtSubtypeMode.ModeOk.regular _)

/-! ### The mutable-borrow spine -/

/-- `a` is a mutable borrow `&β mut p c` or a reserved borrow of mutable part `(β, p)` and
    content `c`, wrapped in loans. Proof-only. -/
inductive MutSpine : BC.Value → Option Lifetime → BC.Value → BC.Value → Prop where
  | mutBorrow {a p c : BC.Value} {β : Option Lifetime} :
      a = .mutBorrow β p c → MutSpine a β p c
  | resBorrow {a p c : BC.Value} {α β : Option Lifetime} :
      a = .resBorrow α c β p → MutSpine a β p c
  | mutLoan {a a' p c : BC.Value} {α : Option BC.LftVar} {β : Option Lifetime} :
      a = .mutLoan α a' → MutSpine a' β p c → MutSpine a β p c
  | resLoan {a a' τ_p τ_c p c : BC.Value} {α γ : Option BC.LftVar} {β : Option Lifetime} :
      a = .resLoan α τ_p τ_c γ a' → MutSpine a' β p c → MutSpine a β p c
  | shrLoan {a a' p c : BC.Value} {α : Option Lifetime} {β : Option Lifetime} :
      a = .shrLoan α a' → MutSpine a' β p c → MutSpine a β p c

/-- The heads a `MutSpine` source may have. -/
def MutSpineHead : BC.Value → Prop
  | .mutBorrow _ _ _ => True
  | .resBorrow _ _ _ _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace MutSpine

theorem head_ok {a p c : BC.Value} {β : Option Lifetime} (h : MutSpine a β p c) :
    MutSpineHead a := by
  cases h with
  | mutBorrow he => subst he; trivial
  | resBorrow he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ => subst he; trivial

theorem mutBorrow_inv {α β : Option Lifetime} {p c p' c' : BC.Value}
    (h : MutSpine (.mutBorrow α p c) β p' c') : β = α ∧ p' = p ∧ c' = c := by
  cases h with
  | mutBorrow he =>
    injection he with hα hp hc
    rw [BC.LftVar.monadLift_inj] at hα
    exact ⟨hα.symm, hp.symm, hc.symm⟩
  | resBorrow he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he

theorem resBorrow_inv {α β γ : Option Lifetime} {p c p' c' : BC.Value}
    (h : MutSpine (.resBorrow α c γ p) β p' c') : β = γ ∧ p' = p ∧ c' = c := by
  cases h with
  | resBorrow he =>
    injection he with _ hc hγ hp
    rw [BC.LftVar.monadLift_inj] at hγ
    exact ⟨hγ.symm, hp.symm, hc.symm⟩
  | mutBorrow he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he

theorem mutLoan_inv {α : Option BC.LftVar} {τ p c : BC.Value} {β : Option Lifetime}
    (h : MutSpine (.mutLoan α τ) β p c) : MutSpine τ β p c := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he

theorem resLoan_inv {α γ : Option BC.LftVar} {τ_p τ_c τ_f p c : BC.Value} {β : Option Lifetime}
    (h : MutSpine (.resLoan α τ_p τ_c γ τ_f) β p c) : MutSpine τ_f β p c := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact hi
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ p c : BC.Value} {β : Option Lifetime}
    (h : MutSpine (.shrLoan α τ) β p c) : MutSpine τ β p c := by
  cases h with
  | shrLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he

/-- The promise and content of a well-formed spine are well formed. -/
theorem wf {a p c : BC.Value} {β : Option Lifetime} (h : MutSpine a β p c)
    (hw : a.WellFormed D Δ.toBC) : p.WellFormed D Δ.toBC ∧ c.WellFormed D Δ.toBC := by
  induction h with
  | mutBorrow he =>
    subst he
    rw [BC.Value.WellFormed.mutBorrow_iff] at hw
    exact ⟨hw.2.1, hw.2.2.1⟩
  | resBorrow he =>
    subst he
    rw [BC.Value.WellFormed.resBorrow_iff] at hw
    exact ⟨hw.2.2.1, hw.2.1⟩
  | mutLoan he _ ih =>
    subst he
    rw [BC.Value.WellFormed.mutLoan_iff] at hw
    exact ih hw.1
  | resLoan he _ ih =>
    subst he
    rw [BC.Value.WellFormed.resLoan_iff] at hw
    exact ih hw.2.2.2.2.1
  | shrLoan he _ ih =>
    subst he
    rw [BC.Value.WellFormed.shrLoan_iff] at hw
    exact ih hw.1

end MutSpine

/-- Replacing dead lifetimes keeps a `MutSpine` head. -/
theorem MutSpineHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : MutSpineHead τ) {Γ : BC.LftCtx}
    {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | mutBorrow _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resBorrow _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | lit _ | var _ | tuple _ | box _ | shrBorrow _ _
  | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
    simp [MutSpineHead] at h

theorem _root_.BorrowCheck.BC.ExtForgettable.mutBorrow_inv' {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime}
    {p c : BC.Value} (h : BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutBorrow β p c)) :
    BC.ExtSubtype D Δ.toBC (Γ.kill β) ∅ .regular c p ∧
      BC.ExtForgettable D Δ.toBC Γ β (BC.LftSet.filterLe Γ.ctx β Α) true c := by
  cases h with
  | mutBorrow hv _ hsub hc =>
      injection hv with hβ hp hc'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hp hc'
      exact ⟨hsub, hc⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

theorem _root_.BorrowCheck.BC.ExtForgettable.resBorrow_inv' {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {α β : Option Lifetime}
    {p c : BC.Value} (h : BC.ExtForgettable D Δ.toBC Γ μ Α inside (.resBorrow α c β p)) :
    BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutBorrow β p c) := by
  cases h with
  | resBorrow hv hm =>
      injection hv with _ hc hβ hp
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hp hc
      exact hm
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

/-- The kill step of a forgotten spine: `kill(Γ', β^?) ⊢ c ≤ p` at `∅`, in a context binding a part
    of the bindable lifetimes. Proof-only. -/
def MutKill (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (X : Finset Lifetime)
    (β : Option Lifetime) (p c : BC.Value) : Prop :=
  ∃ C : Finset Lifetime, BC.ExtSubtype D Δ.toBC ⟨Γ₀.kill β, X, C⟩ ∅ .regular c p

/-- **Forgetting a wrapped mutable borrow gives its kill step.** -/
theorem MutSpine.xf {Γ₀ : BC.LftCtx} :
    ∀ {a p c : BC.Value} {β : Option Lifetime}, MutSpine a β p c →
      ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool},
      Γ.ctx = Γ₀ → BC.ExtForgettable D Δ.toBC Γ μ Α inside a →
      ∃ X ⊆ Γ.exists, MutKill D Δ Γ₀ X β p c := by
  intro a p c β h
  induction h with
  | @mutBorrow a p c β he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨hk, -⟩ := hf.mutBorrow_inv'
    refine ⟨Γ.exists ∩ (Γ.ctx.kill β).live, Finset.inter_subset_left, Γ.consumed, ?_⟩
    rw [← hΓ]
    exact hk
  | @resBorrow a p c α β he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨hk, -⟩ := hf.resBorrow_inv'.mutBorrow_inv'
    refine ⟨Γ.exists ∩ (Γ.ctx.kill β).live, Finset.inter_subset_left, Γ.consumed, ?_⟩
    rw [← hΓ]
    exact hk
  | mutLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨X, hX, hk⟩ := ih (Γ := Γ.seal) hΓ hf.mutLoan_inv'
    exact ⟨X, hX.trans (by simp [BC.ExtLftCtx.seal]), hk⟩
  | resLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨X, hX, hk⟩ := ih (Γ := Γ.seal) hΓ hf.resLoan_inv'.mutLoan_inv'
    exact ⟨X, hX.trans (by simp [BC.ExtLftCtx.seal]), hk⟩
  | shrLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨-, hin⟩ := hf.shrLoan_inv'
    obtain ⟨X, hX, hk⟩ := ih (Γ := Γ.restrict _) hΓ hin
    exact ⟨X, hX.trans (restrict_exists_subset Γ _), hk⟩

/-! ### One step -/

/-- The promise moves back by at most one step binding nothing. Proof-only. -/
def MutPSeg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (p' p : BC.Value) : Prop :=
  p' = p ∨ BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ .regular p' p

/-- The content moves by at most one step binding `X`, at an enclosing set below `β^?`.
    Proof-only. -/
def MutCSeg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (X : Finset Lifetime)
    (β : Option Lifetime) (c c' : BC.Value) : Prop :=
  c = c' ∨ ∃ (C : Finset Lifetime) (Αk : BC.LftSet), (∀ y ∈ Αk, BC.LftLe Γ₀ y β) ∧
    BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, C⟩ Αk .regular c c'

/-- A stop: the content moves by at most one step binding nothing, then reaches by a kill step
    (at a lifetime below `β^?`, binding a part of the bindable lifetimes of `Γ`) a promise that
    reaches `p` by at most one step binding nothing. Proof-only. -/
def MutStop (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (β : Option Lifetime) (p c : BC.Value) : Prop :=
  ∃ (β' : Option Lifetime) (p' c' : BC.Value), BC.LftLe Γ₀ β' β ∧ MutCSeg D Δ Γ₀ ∅ β c c' ∧
    (∃ X ⊆ Γ.exists, MutKill D Δ Γ₀ X β' p' c') ∧ MutPSeg D Δ Γ₀ p' p

/-- The outcome of one step from a wrapped mutable borrow `(β, p, c)`: a wrapped mutable borrow
    `(β', p', c')` with `β' ≤ β`, the content moved forward and the promise backward by at most
    one step, or a stop. Proof-only. -/
def MutStepResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (b : BC.Value) (β : Option Lifetime) (p c : BC.Value) : Prop :=
  (∃ (β' : Option Lifetime) (p' c' : BC.Value), MutSpine b β' p' c' ∧ BC.LftLe Γ₀ β' β ∧
    (∃ X ⊆ Γ.exists, MutCSeg D Δ Γ₀ X β c c') ∧ MutPSeg D Δ Γ₀ p' p) ∨
    MutStop D Δ Γ₀ Γ β p c

theorem MutPSeg.trans {Γ₀ : BC.LftCtx} {p₀ p₁ p₂ : BC.Value} (h₁ : MutPSeg D Δ Γ₀ p₂ p₁)
    (h₀ : MutPSeg D Δ Γ₀ p₁ p₀) : MutPSeg D Δ Γ₀ p₂ p₀ := by
  rcases h₁ with rfl | h₁
  case inl => exact h₀
  case inr =>
    rcases h₀ with rfl | h₀
    case inl => exact Or.inr h₁
    case inr =>
      refine Or.inr (.transRule (v₁ := p₁) ?_ ?_)
      · rw [BC.ExtLftCtx.seal_ext]
        exact h₁
      · rw [BC.ExtLftCtx.seal_ext]
        exact h₀

theorem MutCSeg.trans₀ {Γ₀ : BC.LftCtx} {β β' : Option Lifetime} {c₀ c₁ c₂ : BC.Value}
    (h₀ : MutCSeg D Δ Γ₀ ∅ β c₀ c₁) (h₁ : MutCSeg D Δ Γ₀ ∅ β' c₁ c₂)
    (hβ : BC.LftLe Γ₀ β' β) : MutCSeg D Δ Γ₀ ∅ β c₀ c₂ := by
  rcases h₀ with rfl | ⟨C₀, Α₀, hΑ₀, h₀⟩
  case inl =>
    rcases h₁ with rfl | ⟨C₁, Α₁, hΑ₁, h₁⟩
    case inl => exact Or.inl rfl
    case inr => exact Or.inr ⟨C₁, Α₁, fun y hy => (hΑ₁ y hy).trans hβ, h₁⟩
  case inr =>
    rcases h₁ with rfl | ⟨C₁, Α₁, hΑ₁, h₁⟩
    case inl => exact Or.inr ⟨C₀, Α₀, hΑ₀, h₀⟩
    case inr =>
      have e₀ := BC.ExtSubtype.drop_consumed (Finset.empty_subset C₀) h₀
      have e₁ := BC.ExtSubtype.drop_consumed (Finset.empty_subset C₁) h₁
      have e₀' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) (Α₀ ∪ Α₁) .regular c₀ c₁ :=
        e₀.retarget_alpha (fun y hy => Or.inr (Or.inl (Finset.mem_union_left _ hy)))
      have e₁' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) (Α₀ ∪ Α₁) .regular c₁ c₂ :=
        e₁.retarget_alpha (fun y hy => Or.inr (Or.inl (Finset.mem_union_right _ hy)))
      refine Or.inr ⟨∅, Α₀ ∪ Α₁, fun y hy => ?_, .transRule (v₁ := c₁) ?_ ?_⟩
      · rcases Finset.mem_union.mp hy with hy | hy
        case inl => exact hΑ₀ y hy
        case inr => exact (hΑ₁ y hy).trans hβ
      · rw [show (⟨Γ₀, ∅, ∅⟩ : BC.ExtLftCtx) = .ext Γ₀ from rfl, BC.ExtLftCtx.seal_ext]
        exact e₀'
      · rw [show (⟨Γ₀, ∅, ∅⟩ : BC.ExtLftCtx) = .ext Γ₀ from rfl, BC.ExtLftCtx.seal_ext]
        exact e₁'

/-- A result in a context binding fewer lifetimes. -/
theorem MutStepResult.mono_exists {Γ₀ : BC.LftCtx} {Γ Γ' : BC.ExtLftCtx} {b p c : BC.Value}
    {β : Option Lifetime} (hsub : Γ'.exists ⊆ Γ.exists)
    (h : MutStepResult D Δ Γ₀ Γ' b β p c) : MutStepResult D Δ Γ₀ Γ b β p c := by
  rcases h with ⟨β', p', c', hR, hβ, ⟨X, hX, hc⟩, hp⟩ | ⟨β', p', c', hβ, hc, ⟨X, hX, hk⟩, hp⟩
  case inl => exact Or.inl ⟨β', p', c', hR, hβ, ⟨X, hX.trans hsub, hc⟩, hp⟩
  case inr => exact Or.inr ⟨β', p', c', hβ, hc, ⟨X, hX.trans hsub, hk⟩, hp⟩

/-- Wrapping the target of a result. -/
theorem MutStepResult.wrap {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {b b' p c : BC.Value}
    {β : Option Lifetime} (hw : ∀ β' p' c', MutSpine b' β' p' c' → MutSpine b β' p' c')
    (h : MutStepResult D Δ Γ₀ Γ b' β p c) : MutStepResult D Δ Γ₀ Γ b β p c := by
  rcases h with ⟨β', p', c', hR, hβ, hc, hp⟩ | h
  case inl => exact Or.inl ⟨β', p', c', hw _ _ _ hR, hβ, hc, hp⟩
  case inr => exact Or.inr h

/-- A stop from a forgettability derivation of the spine. -/
theorem MutStepResult.of_xf {Γ : BC.ExtLftCtx} {a b p c : BC.Value} {β : Option Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} (hR : MutSpine a β p c)
    (hf : BC.ExtForgettable D Δ.toBC Γ μ Α inside a) : MutStepResult D Δ Γ.ctx Γ b β p c := by
  obtain ⟨X, hX, hk⟩ := hR.xf rfl hf
  exact Or.inr ⟨β, p, c, BC.LftLe.refl rfl, Or.inl rfl, ⟨X, hX, hk⟩, Or.inl rfl⟩

/-- Composing the results of two steps in the sealed context. -/
theorem MutStepResult.trans {Γ : BC.ExtLftCtx} {v₁ v₂ p c : BC.Value} {β : Option Lifetime}
    (h₀ : MutStepResult D Δ Γ.ctx Γ.seal v₁ β p c)
    (h₁ : ∀ β' p' c', MutSpine v₁ β' p' c' → MutStepResult D Δ Γ.ctx Γ.seal v₂ β' p' c') :
    MutStepResult D Δ Γ.ctx Γ v₂ β p c := by
  have hS : Γ.seal.exists ⊆ Γ.exists := by simp [BC.ExtLftCtx.seal]
  have h0 : ∀ X : Finset Lifetime, X ⊆ Γ.seal.exists → X = ∅ := fun X hX =>
    Finset.subset_empty.mp (by simpa [BC.ExtLftCtx.seal] using hX)
  rcases h₀ with ⟨β₁, p₁, c₁, hR₁, hβ₁, ⟨X₁, hX₁, hc₁⟩, hp₁⟩ | h₀
  case inr => exact MutStepResult.mono_exists hS (Or.inr h₀)
  case inl =>
    obtain rfl := h0 X₁ hX₁
    rcases h₁ β₁ p₁ c₁ hR₁ with ⟨β₂, p₂, c₂, hR₂, hβ₂, ⟨X₂, hX₂, hc₂⟩, hp₂⟩ |
      ⟨β₂, p₂, c₂, hβ₂, hc₂, ⟨X₂, hX₂, hk⟩, hp₂⟩
    case inl =>
      obtain rfl := h0 X₂ hX₂
      exact Or.inl ⟨β₂, p₂, c₂, hR₂, hβ₂.trans hβ₁,
        ⟨∅, Finset.empty_subset _, hc₁.trans₀ hc₂ hβ₁⟩, hp₂.trans hp₁⟩
    case inr =>
      exact Or.inr ⟨β₂, p₂, c₂, hβ₂.trans hβ₁, hc₁.trans₀ hc₂ hβ₁, ⟨X₂, hX₂.trans hS, hk⟩,
        hp₂.trans hp₁⟩

/-- **One step from a wrapped mutable borrow** in a regular-mode chain context: the step is
    simulated on the content (forward) and the promise (backward) by at most one step each, with
    a lifetime that may only shrink, or is a stop (ExtSubtype-Bot, the forgettability premise of
    ExtSubtype-MutableLoan-Right). -/
theorem MutSpine.step {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) (hm : m = .regular)
    {β : Option Lifetime} {p c : BC.Value} (hR : MutSpine a β p c) :
    MutStepResult D Δ Γ.ctx Γ b β p c := by
  revert hR
  revert c
  revert p
  revert β
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular → ∀ (β : Option Lifetime) (p c : BC.Value),
      MutSpine a β p c → MutStepResult D Δ Γ.ctx Γ b β p c)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | shrBorrow | box | tuple | adt | cons | consAdt | adtStruct
    | symbolicElim | symbolicSubtype | ifThenElse =>
    intros
    subst_vars
    exact absurd ‹MutSpine _ _ _ _›.head_ok (by simp [MutSpineHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹MutSpine _ _ _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ β p c hR
    subst he₀ he₁
    exact Or.inl ⟨β, p, c, hR, BC.LftLe.refl rfl, ⟨∅, Finset.empty_subset _, Or.inl rfl⟩,
      Or.inl rfl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm β p c hR
    exact MutStepResult.trans (ih₀ hm β p c hR) (fun β' p' c' hR' => ih₁ hm β' p' c' hR')
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ hp hc _ _ hm β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.mutBorrow_inv
    exact Or.inl ⟨β, τ'_p, τ'_c, .mutBorrow rfl, hge,
      ⟨Γ.exists, subset_rfl, Or.inr ⟨Γ.consumed, BC.LftSet.filterLe Γ.ctx β₀ Α,
        fun _ hy => BC.LftSet.le_of_mem_filterLe hy, hc⟩⟩, Or.inr hp.unseal⟩
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hge _ hp hf _ _ hm β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.resBorrow_inv
    exact Or.inl ⟨β', τ'_f, τ'_p, .resBorrow rfl, hge,
      ⟨∅, Finset.empty_subset _, Or.inr ⟨Γ.forbidden, BC.LftSet.filterLe Γ.ctx β₀ Α,
        fun _ hy => BC.LftSet.le_of_mem_filterLe hy, hp⟩⟩, Or.inr hf.unseal⟩
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ hm β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.resBorrow_inv
    exact Or.inl ⟨β₀, p₀, c₀, .mutBorrow rfl, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩, Or.inl rfl⟩
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hm β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.mutBorrow_inv
    exact Or.inl ⟨β₀, p₀, c₀, .resBorrow rfl, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩, Or.inl rfl⟩
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf
    intros
    subst he₀
    exact MutStepResult.of_xf ‹MutSpine _ _ _ _› hxf
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ _ hxf
    intros
    subst he₀
    exact MutStepResult.of_xf ‹MutSpine _ _ _ _› hxf
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact ((ih rfl β₀ p c hR.mutLoan_inv).wrap (fun _ _ _ h => .mutLoan rfl h)).mono_exists
      (by simp [BC.ExtLftCtx.seal])
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact ((ih rfl β₀ p c hR).wrap (fun _ _ _ h => .mutLoan rfl h)).mono_exists
      (by simp [BC.ExtLftCtx.seal])
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      β₀ p c hR
    subst he₀ he₁ hm
    exact ((ihf rfl β₀ p c hR.resLoan_inv).wrap (fun _ _ _ h => .resLoan rfl h)).mono_exists
      (by simp [BC.ExtLftCtx.seal])
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁
    intros
    subst he₀ he₁
    exact Or.inl ⟨_, _, _, .mutLoan rfl ‹MutSpine _ _ _ _›.resLoan_inv, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩, Or.inl rfl⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁
    intros
    subst he₀ he₁
    exact Or.inl ⟨_, _, _, .resLoan rfl ‹MutSpine _ _ _ _›.mutLoan_inv, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩, Or.inl rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact ih rfl β₀ p c hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact ((ih rfl β₀ p c hR.shrLoan_inv).wrap (fun _ _ _ h => .shrLoan rfl h)).mono_exists
      (restrict_exists_subset Γ α)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact (ih rfl β₀ p c hR.shrLoan_inv).mono_exists (restrict_exists_subset Γ α)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact (ih rfl β₀ p c hR.shrLoan_inv).mono_exists (restrict_exists_subset Γ α)
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm β₀ p c hR
    subst he₀ he₁ hm
    exact ((ih rfl β₀ p c hR).wrap (fun _ _ _ h => .shrLoan rfl h)).mono_exists
      (restrict_exists_subset Γ α)

end BorrowCheck.LLBCA

end
