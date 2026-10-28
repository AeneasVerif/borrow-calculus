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

/-- `a` is a mutable borrow `&β mut p c`, a reserved borrow of mutable part `(β, p)` and
    content `c`, or a reserved loan of borrow part `(β, p, c)`, wrapped in loans. A reserved loan
    may be read as a wrapper (its future continues the spine) or as the core. Proof-only. -/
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
  | resLoanCore {a p c f : BC.Value} {β : Option Lifetime} {γ : Option BC.LftVar} :
      a = .resLoan β p c γ f → MutSpine a β p c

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
  | resLoanCore he => subst he; trivial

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
  | resLoanCore he => cases he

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
  | resLoanCore he => cases he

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
  | resLoanCore he => cases he

theorem resLoan_inv {α : Option Lifetime} {γ : Option BC.LftVar} {τ_p τ_c τ_f p c : BC.Value}
    {β : Option Lifetime} (h : MutSpine (.resLoan α τ_p τ_c γ τ_f) β p c) :
    MutSpine τ_f β p c ∨ (β = α ∧ p = τ_p ∧ c = τ_c) := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact Or.inl hi
  | resLoanCore he =>
    injection he with hα hp hc
    rw [BC.LftVar.monadLift_inj] at hα
    exact Or.inr ⟨hα.symm, hp.symm, hc.symm⟩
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
  | resLoanCore he => cases he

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
  | resLoanCore he =>
    subst he
    rw [BC.Value.WellFormed.resLoan_iff] at hw
    exact ⟨hw.2.2.1, hw.2.2.2.1⟩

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

theorem _root_.BorrowCheck.BC.ExtForgettable.resLoan_borrow_inv' {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {α : Option Lifetime}
    {γ : Option BC.LftVar} {p c f : BC.Value}
    (h : BC.ExtForgettable D Δ.toBC Γ μ Α inside (.resLoan α p c γ f)) :
    BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutBorrow α p c) := by
  cases h with
  | resLoan hv hb _ =>
      injection hv with hα hp hc
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hp hc
      exact hb
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | adt hv | cons hv | consExists hv | struct hv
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
  | @resLoanCore a p c f β γ he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨hk, -⟩ := hf.resLoan_borrow_inv'.mutBorrow_inv'
    refine ⟨Γ.exists ∩ (Γ.ctx.kill β).live, Finset.inter_subset_left, Γ.consumed, ?_⟩
    rw [← hΓ]
    exact hk

/-- The content half of a forgotten spine: the content is extended forgettable at
    `inside = true` and `μ^? = β^?` (the lifetime of the borrow), at some index, in a context
    binding a part of the bindable lifetimes and consuming nothing. Proof-only. -/
def MutXf (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (X : Finset Lifetime)
    (β : Option Lifetime) (c : BC.Value) : Prop :=
  ∃ Αc : BC.LftSet, BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ β Αc true c

/-- **Forgetting a wrapped mutable borrow forgets its content** at `inside = true` and
    `μ^? = β^?` (ExtForgettable-MutableBorrow). -/
theorem MutSpine.xfContent {Γ₀ : BC.LftCtx} :
    ∀ {a p c : BC.Value} {β : Option Lifetime}, MutSpine a β p c →
      ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool},
      Γ.ctx = Γ₀ → BC.ExtForgettable D Δ.toBC Γ μ Α inside a →
      ∃ X ⊆ Γ.exists, MutXf D Δ Γ₀ X β c := by
  intro a p c β h
  induction h with
  | @mutBorrow a p c β he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨-, hc⟩ := hf.mutBorrow_inv'
    have hx := xf_dropConsumed hc
    rw [hΓ] at hx
    exact ⟨Γ.exists, subset_rfl, _, hx⟩
  | @resBorrow a p c α β he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨-, hc⟩ := hf.resBorrow_inv'.mutBorrow_inv'
    have hx := xf_dropConsumed hc
    rw [hΓ] at hx
    exact ⟨Γ.exists, subset_rfl, _, hx⟩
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
  | resLoanCore he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨-, hc⟩ := hf.resLoan_borrow_inv'.mutBorrow_inv'
    have hx := xf_dropConsumed hc
    rw [hΓ] at hx
    exact ⟨Γ.exists, subset_rfl, _, hx⟩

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
    reaches `p` by at most one step binding nothing; the content is then forgettable (the content
    half, `MutXf`). Proof-only. -/
def MutStop (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (β : Option Lifetime) (p c : BC.Value) : Prop :=
  ∃ (β' : Option Lifetime) (p' c' : BC.Value), BC.LftLe Γ₀ β' β ∧ MutCSeg D Δ Γ₀ ∅ β c c' ∧
    (∃ X ⊆ Γ.exists, MutKill D Δ Γ₀ X β' p' c') ∧ MutPSeg D Δ Γ₀ p' p ∧
    (∃ X ⊆ Γ.exists, MutXf D Δ Γ₀ X β' c')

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
  rcases h with ⟨β', p', c', hR, hβ, ⟨X, hX, hc⟩, hp⟩ |
    ⟨β', p', c', hβ, hc, ⟨X, hX, hk⟩, hp, ⟨X', hX', hx⟩⟩
  case inl => exact Or.inl ⟨β', p', c', hR, hβ, ⟨X, hX.trans hsub, hc⟩, hp⟩
  case inr =>
    exact Or.inr ⟨β', p', c', hβ, hc, ⟨X, hX.trans hsub, hk⟩, hp, ⟨X', hX'.trans hsub, hx⟩⟩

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
  obtain ⟨X', hX', hx⟩ := hR.xfContent rfl hf
  exact Or.inr ⟨β, p, c, BC.LftLe.refl rfl, Or.inl rfl, ⟨X, hX, hk⟩, Or.inl rfl, ⟨X', hX', hx⟩⟩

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
      ⟨β₂, p₂, c₂, hβ₂, hc₂, ⟨X₂, hX₂, hk⟩, hp₂, ⟨X₃, hX₃, hx⟩⟩
    case inl =>
      obtain rfl := h0 X₂ hX₂
      exact Or.inl ⟨β₂, p₂, c₂, hR₂, hβ₂.trans hβ₁,
        ⟨∅, Finset.empty_subset _, hc₁.trans₀ hc₂ hβ₁⟩, hp₂.trans hp₁⟩
    case inr =>
      exact Or.inr ⟨β₂, p₂, c₂, hβ₂.trans hβ₁, hc₁.trans₀ hc₂ hβ₁, ⟨X₂, hX₂.trans hS, hk⟩,
        hp₂.trans hp₁, ⟨X₃, hX₃.trans hS, hx⟩⟩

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
    rcases hR.resLoan_inv with hR' | ⟨rfl, rfl, rfl⟩
    case inl =>
      exact ((ihf rfl β₀ p c hR').wrap (fun _ _ _ h => .resLoan rfl h)).mono_exists
        (by simp [BC.ExtLftCtx.seal])
    case inr =>
      exact Or.inl ⟨α', τ'_p, τ'_c, .resLoanCore rfl, ‹BC.LftGe Γ.ctx _ α'›,
        ⟨Γ.exists, subset_rfl, Or.inr ⟨Γ.consumed, BC.LftSet.filterLe Γ.ctx β₀ Α,
          fun _ hy => BC.LftSet.le_of_mem_filterLe hy,
          ‹BC.ExtSubtype _ _ Γ (BC.LftSet.filterLe _ _ _) _ _ τ'_c›⟩⟩,
        Or.inr ‹BC.ExtSubtype _ _ Γ.seal ∅ _ τ'_p _›.unseal⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ hxf _ _ ihf hm β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    rcases hR.resLoan_inv with hR' | ⟨rfl, rfl, rfl⟩
    case inl =>
      exact ((ihf rfl β₀ p₀ c₀ hR').wrap (fun _ _ _ h => .mutLoan rfl h)).mono_exists
        (by simp [BC.ExtLftCtx.seal])
    case inr => exact MutStepResult.of_xf (.mutBorrow rfl) hxf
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

/-! ### Along a chain: the kill chain of Forgettable-MutableBorrow -/

/-- The empty budget. Proof-only. -/
def zeroBudget : LftMultiset := ⟨fun _ => 0⟩

private theorem ite_mem_le_of_subset {X X' : Finset Lifetime} (hX : X ⊆ X') (γ : Lifetime) :
    (if γ ∈ X then 1 else 0) ≤ (if γ ∈ X' then 1 else 0) := by
  by_cases hγ : γ ∈ X
  case pos => simp [hγ, hX hγ]
  case neg => simp [hγ]

/-- The state of a chain from `&β₀ mut p₀ σ`: a wrapped mutable borrow `(β, p, c)` with
    `β ≤ β₀`, the content reached from `σ` and the promise reaching `p₀` by chains at `∅` in
    `kill(Γ₀, β₀)` (the latter binding nothing), or a complete kill chain from `σ` to `p₀`.
    Proof-only. -/
def MutKillState (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (β₀ : Option Lifetime)
    (Y : LftMultiset) (σ p₀ b : BC.Value) : Prop :=
  (∃ (β : Option Lifetime) (p c : BC.Value), MutSpine b β p c ∧ BC.LftLe Γ₀ β β₀ ∧
    Chain D Δ (.ext (Γ₀.kill β₀)) Y ∅ .regular σ c ∧
    Chain D Δ (.ext (Γ₀.kill β₀)) zeroBudget ∅ .regular p p₀) ∨
    Chain D Δ (.ext (Γ₀.kill β₀)) Y ∅ .regular σ p₀

/-- Closing a state with a kill step `kill(Γ₀, β') ⊢ c' ≤ p'` (`β' ≤ β₀`) binding `X`. -/
private theorem MutKillState.close (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {β₀ β' : Option Lifetime} {Y Y' : LftMultiset} {σ p₀ c' p' : BC.Value}
    {X C : Finset Lifetime} (hβ : BC.LftLe Γ₀ β' β₀)
    (hX : ∀ x ∈ X, BC.LftLe Γ₀ (some x) β₀ → BC.LftDead Γ₀ (some x))
    (hc : Chain D Δ (.ext (Γ₀.kill β₀)) Y ∅ .regular σ c')
    (hk : BC.ExtSubtype D Δ.toBC ⟨Γ₀.kill β', X, C⟩ ∅ .regular c' p')
    (hp : Chain D Δ (.ext (Γ₀.kill β₀)) zeroBudget ∅ .regular p' p₀)
    (hwc : c'.WellFormed D Δ.toBC)
    (hY : ∀ γ, Y.count γ + (if γ ∈ X then 1 else 0) ≤ Y'.count γ) :
    Chain D Δ (.ext (Γ₀.kill β₀)) Y' ∅ .regular σ p₀ := by
  have hk' := ExtSubtype.lift_kill hD hβ hX (fun _ hy => absurd hy (Finset.notMem_empty _)) hwc
    (hk.wf_fwd hD hwc) hk
  have h₁ : Chain D Δ (.ext (Γ₀.kill β₀)) Y' ∅ .regular σ p' := by
    refine hc.snoc_bind (X := X) ?_ hY
    rw [Chain.ext_ctx]
    exact hk'
  exact h₁.append hp (fun γ => by simp [zeroBudget])

private theorem MutSpine.chain_aux (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet}
    {β₀ : Option Lifetime} {σ p₀ : BC.Value} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      (τs 0).WellFormed D Δ.toBC →
      MutKillState D Δ Γ₀ β₀ zeroBudget σ p₀ (τs 0) →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, BC.LftLe Γ₀ (some γ) β₀ → BC.LftDead Γ₀ (some γ)) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      MutKillState D Δ Γ₀ β₀ Y σ p₀ (τs (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y _ h0 _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e]
    rcases h0 with ⟨β, p, c, hR, hβ, hc, hp⟩ | hc
    case inl => exact Or.inl ⟨β, p, c, hR, hβ, hc.mono_budget (fun _ => Nat.zero_le _), hp⟩
    case inr => exact Or.inr (hc.mono_budget (fun _ => Nat.zero_le _))
  | succ n ih =>
    intro τs Xs Y hw0 h0 hY hnb hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre hw0 h0
      (fun _ => le_rfl) (fun i => hnb i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [Chain.ext_ctx] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    have hwall : ∀ i : Fin (n + 2), (τs i).WellFormed D Δ.toBC := by
      intro i
      induction i using Fin.induction with
      | zero => exact hw0
      | succ i ihw =>
        have hs := hsteps i
        exact hs.wf_fwd hD ihw
    have hwb : (τs (Fin.last n).castSucc).WellFormed D Δ.toBC := hwall _
    have hwb' : (τs (Fin.last n).succ).WellFormed D Δ.toBC := hwall _
    rcases hpre with ⟨β, p, c, hR, hβ, hc, hp⟩ | hdone
    case inr =>
      exact Or.inr (hdone.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ)))
    case inl =>
      obtain ⟨hwp, hwc⟩ := hR.wf hwb
      have hnbX : ∀ X ⊆ Xs (Fin.last n), ∀ x ∈ X, BC.LftLe Γ₀ (some x) β₀ →
          BC.LftDead Γ₀ (some x) := fun X hX x hx => hnb (Fin.last n) x (hX hx)
      rcases MutSpine.step hlast rfl hR with
        ⟨β', p', c', hR', hβ', ⟨X, hX, hcs⟩, hps⟩ |
        ⟨β', p', c', hβ', hcs, ⟨X, hX, C, hk⟩, hps, -⟩
      case inl =>
        obtain ⟨hwp', hwc'⟩ := hR'.wf hwb'
        refine Or.inl ⟨β', p', c', hR', hβ'.trans hβ, ?_, ?_⟩
        · rcases hcs with rfl | ⟨C, Αk, hΑk, hcs⟩
          case inl =>
            exact hc.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
          case inr =>
            have hl := ExtSubtype.lift_kill (β := none) (β₀ := β₀) hD (BC.LftLe.deadLe .empty) (hnbX X hX)
              (fun y hy => (hΑk y hy).trans hβ) hwc hwc' hcs
            refine hc.snoc_bind (X := X) ?_ (fun γ =>
              (Nat.add_le_add_left (ite_mem_le_of_subset hX γ) _).trans (hYpre γ))
            rw [Chain.ext_ctx]
            exact hl
        · rcases hps with rfl | hps
          case inl => exact hp
          case inr =>
            have hl := ExtSubtype.lift_kill (β := none) (β₀ := β₀) (X := ∅) (C := ∅) hD
              (BC.LftLe.deadLe .empty) (fun _ hx => absurd hx (Finset.notMem_empty _))
              (fun _ hy => absurd hy (Finset.notMem_empty _)) hwp' hwp hps
            exact Chain.cons hl hp
      case inr =>
        rcases hcs with rfl | ⟨C₁, Αk, hΑk, hcs⟩
        case inl =>
          have hwp' : p'.WellFormed D Δ.toBC := hk.wf_fwd hD hwc
          refine Or.inr (MutKillState.close hD (hβ'.trans hβ) (hnbX X hX) hc hk ?_ hwc
            (fun γ => (Nat.add_le_add_left (ite_mem_le_of_subset hX γ) _).trans (hYpre γ)))
          rcases hps with rfl | hps
          case inl => exact hp
          case inr =>
            exact Chain.cons (ExtSubtype.lift_kill (β := none) (β₀ := β₀) (X := ∅) (C := ∅) hD
              (BC.LftLe.deadLe .empty) (fun _ hx => absurd hx (Finset.notMem_empty _))
              (fun _ hy => absurd hy (Finset.notMem_empty _)) hwp' hwp hps) hp
        case inr =>
          have hwc' : c'.WellFormed D Δ.toBC := hcs.wf_fwd hD hwc
          have hwp' : p'.WellFormed D Δ.toBC := hk.wf_fwd hD hwc'
          have hl := ExtSubtype.lift_kill (β := none) (β₀ := β₀) (X := ∅) hD (BC.LftLe.deadLe .empty)
            (fun _ hx => absurd hx (Finset.notMem_empty _))
            (fun y hy => (hΑk y hy).trans hβ) hwc hwc' hcs
          have hc' : Chain D Δ (.ext (Γ₀.kill β₀)) Ypre ∅ .regular σ c' := by
            refine hc.snoc ?_
            exact hl
          refine Or.inr (MutKillState.close hD (hβ'.trans hβ) (hnbX X hX) hc' hk ?_ hwc'
            (fun γ => (Nat.add_le_add_left (ite_mem_le_of_subset hX γ) _).trans (hYpre γ)))
          rcases hps with rfl | hps
          case inl => exact hp
          case inr =>
            exact Chain.cons (ExtSubtype.lift_kill (β := none) (β₀ := β₀) (X := ∅) (C := ∅) hD
              (BC.LftLe.deadLe .empty) (fun _ hx => absurd hx (Finset.notMem_empty _))
              (fun _ hy => absurd hy (Finset.notMem_empty _)) hwp' hwp hps) hp

/-- **The kill chain of a `chain_forget` of a wrapped mutable borrow** (`MutSpine a β p σ`; e.g. a
    mutable borrow `&β mut p σ` or a reserved loan of borrow part `(β, p, σ)`): a `chain_forget` of
    `a` in `ext(Γ₀)` gives the chain `kill(Γ₀, β) ⊢ σ ≤* p` at `∅` that Forgettable-MutableBorrow
    checks, within the budget, when the budget binds no live lifetime below `β`. The content steps
    of the chain run at enclosing sets below the borrow lifetime, which are dead after the kill
    (`ExtSubtype.lift_kill`); the promise steps run backward at `∅`; the chain ends in a kill step
    (the forgettability of the final wrapped mutable borrow, or a stop). -/
theorem chainForget.spine_kill (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime}
    {a p σ : BC.Value} (hR0 : MutSpine a β p σ)
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside a)
    (hw : a.WellFormed D Δ.toBC)
    (hY : ∀ x ∈ Y, BC.LftLe Γ₀ (some x) β → BC.LftDead Γ₀ (some x)) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill β) Y ∅ .regular σ p := by
  obtain ⟨Y₁, X, τ', hle, _, hch, hxf⟩ := h
  rw [BC.ExtLftCtx.kill_ext]
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := hch
  have hw0 : (τs 0).WellFormed D Δ.toBC := by
    rw [h0]
    exact hw
  have hst := MutSpine.chain_aux (σ := σ) (p₀ := p) (β₀ := β) hD n τs Xs Y₁ hw0
    (Or.inl ⟨β, p, σ, h0 ▸ hR0, BC.LftLe.refl rfl, Chain.refl σ, Chain.refl p⟩) hcov
    (fun i γ hγ => hY γ (Multiset.mem_of_le hY₁
      (LftMultiset.Bounds.mem_ofMultiset (LftMultiset.Covers.bounds hcov i) hγ)))
    hsteps
  rw [hn] at hst
  have hwτ' : τ'.WellFormed D Δ.toBC := by
    rw [← hn]
    exact (Chain.wf_fwd ⟨n, τs, Xs, rfl, rfl, hcov, hsteps⟩ hD hw0)
  rcases hst with ⟨β', p', c', hR, hβ', hc, hp⟩ | hdone
  case inr =>
    exact hdone.mono_budget (fun γ => Multiset.le_iff_count.mp hY₁ γ)
  case inl =>
    rw [Chain.ext_ctx] at hxf
    obtain ⟨X', hX', C, hk⟩ := hR.xf rfl hxf
    obtain ⟨-, hwc⟩ := hR.wf hwτ'
    refine MutKillState.close hD hβ' (fun x hx => hY x (Multiset.mem_of_le hle
      (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr (hX' hx)))))) hc hk hp hwc (fun γ => ?_)
    have h₂ := Multiset.le_iff_count.mp hle γ
    rw [Multiset.count_add] at h₂
    have h₃ : (if γ ∈ X' then 1 else 0) ≤ X.val.count γ := by
      by_cases hγ : γ ∈ X'
      case pos =>
        rw [if_pos hγ]
        exact Multiset.one_le_count_iff_mem.mpr (Finset.mem_val.mpr (hX' hγ))
      case neg =>
        rw [if_neg hγ]
        exact Nat.zero_le _
    change Y₁.count γ + _ ≤ Y.count γ
    omega

/-! ### Along a chain: the content half of Forgettable-MutableBorrow

The content steps of a chain from `&β₀ mut p σ` run at enclosing sets `filter(Γ₀, β_i, Α_i)`
whose members are below the current lifetime `β_i ≤ β₀`, but may be below the shared loans the
chain wraps around the borrow rather than below a lifetime of the chain's index. Under a shared
loan of lifetime `β₀` itself every such member has the witness `β₀`; when every bindable
lifetime is above `β₀`, that loan restricts nothing. So the content is followed under the wrapper
`shrLoan(β₀, ·)`, prefixed by ExtSubtype-SharedLoan-Right, at any index, and forgotten at
`inside = true`, where the wrapper needs no side condition. -/

/-- Forgetting the content of a borrow of lifetime `β' ≤ β₀` under a shared loan of lifetime
    `β₀`, in a context whose bindable lifetimes are above and not below `β₀`. -/
theorem MutXf.wrap (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {X : Finset Lifetime}
    {β' β₀ : Option Lifetime} {c : BC.Value} (Α' : BC.LftSet) (h : MutXf D Δ Γ₀ X β' c)
    (hβ : BC.LftLe Γ₀ β' β₀) (hw : c.WellFormed D Δ.toBC)
    (habove : ∀ x ∈ X, BC.LftLe Γ₀ β₀ (some x)) (hnb : ∀ x ∈ X, ¬ BC.LftLe Γ₀ (some x) β₀) :
    BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ β₀ Α' true (.shrLoan β₀ c) := by
  obtain ⟨Αc, hx⟩ := h
  have hnb' : BC.ExtLftCtx.NotBelow ⟨Γ₀, X, ∅⟩ β₀ := hnb
  have hx' := hx.le_mu hD hw (fun _ _ hx => absurd hx (Finset.notMem_empty _)) hnb' hβ
  refine .shrLoan rfl ?_ ?_ (Or.inl rfl)
  · intro a ha hmem
    subst ha
    simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
    exact hnb a hmem (BC.LftLe.refl rfl)
  · rw [restrict_of_le habove]
    exact hx'.change_alpha_inside

/-- **Lifting a content step under the shared loan `shrLoan(β₀, ·)`**, at any index: every member
    of the step's enclosing set is below `β₀`, which witnesses it. -/
theorem MutCSeg.lift {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {β β₀ : Option Lifetime}
    {c c' : BC.Value} (Α' : BC.LftSet) (h : MutCSeg D Δ Γ₀ X β c c') (hβ : BC.LftLe Γ₀ β β₀)
    (habove : ∀ x ∈ X, BC.LftLe Γ₀ β₀ (some x)) (hnb : ∀ x ∈ X, ¬ BC.LftLe Γ₀ (some x) β₀) :
    c = c' ∨
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α' .regular (.shrLoan β₀ c) (.shrLoan β₀ c') := by
  rcases h with rfl | ⟨C, Αk, hΑk, hs⟩
  case inl => exact Or.inl rfl
  case inr =>
    have hnf : (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).NotForbidden β₀ := by
      intro a ha hmem
      subst ha
      simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
      exact hnb a hmem (BC.LftLe.refl rfl)
    have e := BC.ExtSubtype.drop_consumed (Finset.empty_subset C) hs
    refine Or.inr (.shrLoan rfl rfl (BC.LftLe.refl rfl) ⟨hnf, hnf⟩ ?_)
    rw [restrict_of_le habove]
    exact e.retarget_alpha (fun y hy =>
      Or.inr (Or.inr ⟨β₀, Finset.mem_insert_self _ _, hnf, (hΑk y hy).trans hβ⟩))

/-- The state of a chain from `&β₀ mut p₀ σ`, for the content: a wrapped mutable borrow
    `(β, p, c)` with `β ≤ β₀` whose content is reached from `σ` under `shrLoan(β₀, ·)`, or a
    complete `chain_forget` of `shrLoan(β₀, σ)` at `μ^? = β₀`, `inside = true`. Proof-only. -/
def MutContentState (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (β₀ : Option Lifetime)
    (Α' : BC.LftSet) (Y : LftMultiset) (σ b : BC.Value) : Prop :=
  (∃ (β : Option Lifetime) (p c : BC.Value), MutSpine b β p c ∧ BC.LftLe Γ₀ β β₀ ∧
    Chain D Δ (.ext Γ₀) Y Α' .regular (.shrLoan β₀ σ) (.shrLoan β₀ c)) ∨
    ∃ (Y' : LftMultiset) (X : Finset Lifetime) (ρ : BC.Value),
      (∀ γ, Y'.count γ + (if γ ∈ X then 1 else 0) ≤ Y.count γ) ∧
      Chain D Δ (.ext Γ₀) Y' Α' .regular (.shrLoan β₀ σ) ρ ∧
      BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ β₀ Α' true ρ

private theorem MutSpine.content_aux (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α Α' : BC.LftSet}
    {β₀ : Option Lifetime} {σ : BC.Value} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      (τs 0).WellFormed D Δ.toBC →
      MutContentState D Δ Γ₀ β₀ Α' zeroBudget σ (τs 0) →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, BC.LftLe Γ₀ β₀ (some γ) ∧ ¬ BC.LftLe Γ₀ (some γ) β₀) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      MutContentState D Δ Γ₀ β₀ Α' Y σ (τs (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y _ h0 _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e]
    rcases h0 with ⟨β, p, c, hR, hβ, hc⟩ | ⟨Y', X, ρ, hb, hc, hx⟩
    case inl => exact Or.inl ⟨β, p, c, hR, hβ, hc.mono_budget (fun _ => Nat.zero_le _)⟩
    case inr =>
      exact Or.inr ⟨Y', X, ρ, fun γ => (hb γ).trans (Nat.zero_le _), hc, hx⟩
  | succ n ih =>
    intro τs Xs Y hw0 h0 hY hX hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre hw0 h0
      (fun _ => le_rfl) (fun i => hX i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [Chain.ext_ctx] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    have hwall : ∀ i : Fin (n + 2), (τs i).WellFormed D Δ.toBC := by
      intro i
      induction i using Fin.induction with
      | zero => exact hw0
      | succ i ihw =>
        have hs := hsteps i
        exact hs.wf_fwd hD ihw
    have hwb : (τs (Fin.last n).castSucc).WellFormed D Δ.toBC := hwall _
    have hab : ∀ x ∈ Xs (Fin.last n), BC.LftLe Γ₀ β₀ (some x) := fun x hx => (hX _ x hx).1
    have hnb : ∀ x ∈ Xs (Fin.last n), ¬ BC.LftLe Γ₀ (some x) β₀ := fun x hx => (hX _ x hx).2
    rcases hpre with ⟨β, p, c, hR, hβ, hc⟩ | ⟨Y', X, ρ, hb, hc, hx⟩
    case inr =>
      refine Or.inr ⟨Y', X, ρ, fun γ => ?_, hc, hx⟩
      have h₁ := hb γ
      have h₂ := hYpre γ
      omega
    case inl =>
      obtain ⟨-, hwc⟩ := hR.wf hwb
      rcases MutSpine.step hlast rfl hR with
        ⟨β', p', c', hR', hβ', ⟨X, hX', hcs⟩, -⟩ |
        ⟨β', p', c', hβ', hcs, -, -, ⟨X, hX', hxc⟩⟩
      case inl =>
        refine Or.inl ⟨β', p', c', hR', hβ'.trans hβ, ?_⟩
        rcases hcs.lift Α' hβ (fun x hx => hab x (hX' hx)) (fun x hx => hnb x (hX' hx)) with
          rfl | hcs
        case inl => exact hc.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
        case inr =>
          refine hc.snoc_bind (X := X) ?_ (fun γ =>
            (Nat.add_le_add_left (ite_mem_le_of_subset hX' γ) _).trans (hYpre γ))
          rw [Chain.ext_ctx]
          exact hcs
      case inr =>
        have hc' : Chain D Δ (.ext Γ₀) Ypre Α' .regular (.shrLoan β₀ σ) (.shrLoan β₀ c') := by
          rcases hcs.lift Α' hβ (fun _ hx => absurd hx (Finset.notMem_empty _))
            (fun _ hx => absurd hx (Finset.notMem_empty _)) with rfl | hcs
          case inl => exact hc
          case inr => exact hc.snoc hcs
        have hwc' : c'.WellFormed D Δ.toBC := by
          rcases hcs with rfl | ⟨C, Αk, -, hcs⟩
          case inl => exact hwc
          case inr => exact hcs.wf_fwd hD hwc
        refine Or.inr ⟨Ypre, X, _, fun γ => (Nat.add_le_add_left (ite_mem_le_of_subset hX' γ) _).trans
          (hYpre γ), hc', ?_⟩
        exact hxc.wrap hD Α' (hβ'.trans hβ) hwc' (fun x hx => hab x (hX' hx))
          (fun x hx => hnb x (hX' hx))

private theorem count_finset_val' (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- **The content half of a `chain_forget` of a wrapped mutable borrow** (`MutSpine a β p σ`): a
    `chain_forget` of `a` in `ext(Γ₀)`, at any `inside`, gives a `chain_forget` of the content `σ` at
    `μ^? = β`, `inside = true` and any index (the second premise of Forgettable-MutableBorrow),
    when every budget lifetime is above and not below `β` (as the hidden lifetimes of the content
    of a borrow of lifetime `β` are, by the hidden constraints `β ≤ η`). -/
theorem chainForget.spine_content (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {β : Option Lifetime} {a p σ : BC.Value} (Α' : BC.LftSet) (hR0 : MutSpine a β p σ)
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside a)
    (hw : a.WellFormed D Δ.toBC)
    (habove : ∀ x ∈ Y, BC.LftLe Γ₀ β (some x)) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) β) :
    chainForget D Δ (.ext Γ₀) β Α' Y true σ := by
  obtain ⟨Y₁, X, τ', hle, _, hch, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := hch
  have hw0 : (τs 0).WellFormed D Δ.toBC := by
    rw [h0]
    exact hw
  have hmem : ∀ i, ∀ γ ∈ Xs i, γ ∈ Y := fun i γ hγ => Multiset.mem_of_le hY₁
    (LftMultiset.Bounds.mem_ofMultiset (LftMultiset.Covers.bounds hcov i) hγ)
  have hst := MutSpine.content_aux (σ := σ) (β₀ := β) (Α' := Α') hD n τs Xs Y₁ hw0
    (Or.inl ⟨β, p, σ, h0 ▸ hR0, BC.LftLe.refl rfl, Chain.refl _⟩) hcov
    (fun i γ hγ => ⟨habove γ (hmem i γ hγ), hnb γ (hmem i γ hγ)⟩) hsteps
  rw [hn] at hst
  have hwτ' : τ'.WellFormed D Δ.toBC := by
    rw [← hn]
    exact (Chain.wf_fwd ⟨n, τs, Xs, rfl, rfl, hcov, hsteps⟩ hD hw0)
  have nf := BC.ExtLftCtx.notForbidden_ext Γ₀
  have hpre : BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α' .regular σ (.shrLoan β σ) := by
    refine .shrLoanRight rfl rfl (nf _) ?_
    rw [BC.ExtLftCtx.restrict_ext]
    exact BC.ExtSubtype.refl_ext _
  have hXY : ∀ X' ⊆ X, ∀ x ∈ X', x ∈ Y := fun X' hX' x hx =>
    Multiset.mem_of_le hle (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr (hX' hx))))
  rcases hst with ⟨β', p', c', hR, hβ', hc⟩ | ⟨Y', X', ρ, hb, hc, hx⟩
  case inl =>
    rw [Chain.ext_ctx] at hxf
    obtain ⟨X', hX', hx⟩ := hR.xfContent rfl hxf
    obtain ⟨-, hwc⟩ := hR.wf hwτ'
    refine ⟨Y₁, X', .shrLoan β c',
      le_trans (Multiset.add_le_add_iff_left.mpr (Finset.val_le_iff.mpr hX')) hle,
      by simp [BC.ExtLftCtx.ext], Chain.cons hpre hc, ?_⟩
    rw [Chain.ext_ctx]
    exact hx.wrap hD Α' hβ' hwc (fun x hx => habove x (hXY X' hX' x hx))
      (fun x hx => hnb x (hXY X' hX' x hx))
  case inr =>
    refine ⟨Y₁ - X'.val, X', ρ, ?_, by simp [BC.ExtLftCtx.ext], ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro γ
      have h₁ := hb γ
      have h₂ := Multiset.le_iff_count.mp hle γ
      rw [Multiset.count_add, Multiset.count_sub, count_finset_val']
      rw [Multiset.count_add, count_finset_val'] at h₂
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      generalize (if γ ∈ X' then 1 else 0) = c at h₁ ⊢
      generalize (if γ ∈ X then 1 else 0) = d at h₂
      omega
    · refine (Chain.cons hpre hc).mono_budget (fun γ => ?_)
      have h₁ := hb γ
      change Y'.count γ ≤ (Y₁ - X'.val).count γ
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      rw [Multiset.count_sub, count_finset_val']
      omega
    · rw [Chain.ext_ctx]
      exact hx

/-- `chainForget.spine_kill` at a mutable borrow. -/
theorem chainForget.mutBorrow_kill (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime}
    {p σ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.mutBorrow β p σ))
    (hw : (BC.Value.mutBorrow β p σ).WellFormed D Δ.toBC)
    (hY : ∀ x ∈ Y, BC.LftLe Γ₀ (some x) β → BC.LftDead Γ₀ (some x)) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill β) Y ∅ .regular σ p :=
  chainForget.spine_kill hD (.mutBorrow rfl) h hw hY

/-- `chainForget.spine_content` at a mutable borrow. -/
theorem chainForget.mutBorrow_content (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {β : Option Lifetime} {p σ : BC.Value} (Α' : BC.LftSet)
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.mutBorrow β p σ))
    (hw : (BC.Value.mutBorrow β p σ).WellFormed D Δ.toBC)
    (habove : ∀ x ∈ Y, BC.LftLe Γ₀ β (some x)) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) β) :
    chainForget D Δ (.ext Γ₀) β Α' Y true σ :=
  chainForget.spine_content hD Α' (.mutBorrow rfl) h hw habove hnb

/-- **The reserved-loan head, borrow part**: a `chain_forget` of `resLoan(α, τ_p, σ, β, τ_f)`
    gives the kill chain `kill(Γ₀, α) ⊢ σ ≤* τ_p` at `∅` of Forgettable-ReservedLoan. -/
theorem chainForget.resLoan_kill (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {α : Option Lifetime}
    {β : Option BC.LftVar} {τ_p σ τ_f : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.resLoan α τ_p σ β τ_f))
    (hw : (BC.Value.resLoan α τ_p σ β τ_f).WellFormed D Δ.toBC)
    (hY : ∀ x ∈ Y, BC.LftLe Γ₀ (some x) α → BC.LftDead Γ₀ (some x)) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y ∅ .regular σ τ_p :=
  chainForget.spine_kill hD (.resLoanCore rfl) h hw hY

/-- **The reserved-loan head, content part**: a `chain_forget` of `resLoan(α, τ_p, σ, β, τ_f)`
    gives a `chain_forget` of the content `σ` at `μ^? = α`, `inside = true` and any index, when
    every budget lifetime is above and not below `α`. -/
theorem chainForget.resLoan_content (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {α : Option Lifetime} {β : Option BC.LftVar} {τ_p σ τ_f : BC.Value} (Α' : BC.LftSet)
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.resLoan α τ_p σ β τ_f))
    (hw : (BC.Value.resLoan α τ_p σ β τ_f).WellFormed D Δ.toBC)
    (habove : ∀ x ∈ Y, BC.LftLe Γ₀ α (some x)) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) α) :
    chainForget D Δ (.ext Γ₀) α Α' Y true σ :=
  chainForget.spine_content hD Α' (.resLoanCore rfl) h hw habove hnb

end BorrowCheck.LLBCA

end
