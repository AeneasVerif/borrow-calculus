/- The reserved-borrow conjunct of `hidden_wf` (`doc/Proofs/llbca.typ`, § Lifetime contexts):
   the lifetimes of the reserved borrows are hidden only together with their initial
   reservation lifetime. Accessors and transfer lemmas. -/
module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The condition the reserved-borrow conjunct of `hidden_wf` imposes on one reserved borrow
    `RB res ℓ α₀ α τ_p τ⃗_s β₀ β? τ_(f,0) τ_f`. -/
def HiddenRBOk (Γ : LftCtx) (α₀ α : Lifetime) (β : Option Lifetime) : Prop :=
  (BC.LftLe Γ (some α₀) (some α) ∧ (α ∈ Γ.hidden → α = α₀)) ∧
    ((∀ b, β = some b → b ∈ Γ.hidden → b = α₀) ∧
      (BC.LftDead Γ β ∨ BC.LftLe Γ (some α₀) β ∨
        ∃ γ ∈ Γ.toBC.live, some γ ≠ β ∧ BC.LftLe Γ (some α₀) (some γ) ∧
          BC.LftLe Γ β (some γ)))

/-- Every reserved borrow read in `v` satisfies `HiddenRBOk`. -/
def Value.HiddenRBs (Γ : LftCtx) (v : Value) : Prop :=
  ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
    Read v P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) → HiddenRBOk Γ α₀ α β

/-- Every reserved borrow read in `Ω` satisfies `HiddenRBOk`: the reserved-borrow conjunct of
    `hidden_wf`. -/
def Env.HiddenRBs (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
    EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) → HiddenRBOk Γ α₀ α β

theorem HiddenWf.named {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} (h : HiddenWf D Γ Ω) :
    ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅ :=
  h.2.2.1

theorem HiddenWf.rbs {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} (h : HiddenWf D Γ Ω) :
    Env.HiddenRBs Γ Ω :=
  h.2.2.2

/-- The reserved-borrow conjunct transfers to an environment whose reserved borrows are all
    read in `Ω`. -/
theorem Env.HiddenRBs.of_reads {Γ : LftCtx} {Ω Ω' : Env}
    (hall : ∀ {π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f},
      EnvRead Ω' π (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
        ∃ π' res' ℓ' τ'_p τ'_s β'₀ τ'_f_0 τ'_f,
          EnvRead Ω π' (.resBorrow res' ℓ' α₀ α τ'_p τ'_s β'₀ β τ'_f_0 τ'_f))
    (h : Env.HiddenRBs Γ Ω) : Env.HiddenRBs Γ Ω' := by
  intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  obtain ⟨π', res', ℓ', τ'_p, τ'_s, β'₀, τ'_f_0, τ'_f, hr'⟩ := hall hr
  exact h π' res' ℓ' α₀ α τ'_p τ'_s β'₀ β τ'_f_0 τ'_f hr'

/-- `HiddenRBOk` transfers to a lifetime context with more constraints, fewer hidden
    lifetimes, more lifetimes BC sees, and in which `β?` stays dead if it was (only the
    orderings from `α₀` and from `β?` need to transport). -/
theorem HiddenRBOk.mono {Γ Γ' : LftCtx} {α₀ α : Lifetime} {β : Option Lifetime}
    (hle : ∀ {y}, BC.LftLe Γ (some α₀) y → BC.LftLe Γ' (some α₀) y)
    (hleβ : ∀ {y}, BC.LftLe Γ β y → BC.LftLe Γ' β y)
    (hhid : Γ'.hidden ⊆ Γ.hidden)
    (hlive : Γ.toBC.live ⊆ Γ'.toBC.live)
    (hdead : BC.LftDead Γ β → BC.LftDead Γ' β)
    (h : HiddenRBOk Γ α₀ α β) : HiddenRBOk Γ' α₀ α β := by
  obtain ⟨⟨hαle, hαhid⟩, hβhid, hβ⟩ := h
  refine ⟨⟨hle hαle, fun hm => hαhid (hhid hm)⟩, fun b hb hm => hβhid b hb (hhid hm), ?_⟩
  rcases hβ with hd | hl | ⟨γ, hγ, hne, h₁, h₂⟩
  · exact Or.inl (hdead hd)
  · exact Or.inr (Or.inl (hle hl))
  · exact Or.inr (Or.inr ⟨γ, hlive hγ, hne, hle h₁, hleβ h₂⟩)

/-- The reserved borrows of a value read in `Ω` are reserved borrows of `Ω`. -/
theorem Env.HiddenRBs.read {Γ : LftCtx} {Ω : Env} {π : Path} {old : Value}
    (h : Env.HiddenRBs Γ Ω) (ho : EnvRead Ω π old) : old.HiddenRBs Γ := by
  intro P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  obtain ⟨pos, Q⟩ := π
  exact h _ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (ho.append hr)

theorem Value.HiddenRBs.of_read {Γ : LftCtx} {v u : Value} {Q : PathElems}
    (h : v.HiddenRBs Γ) (hu : Read v Q u) : u.HiddenRBs Γ :=
  fun P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr =>
    h _ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (hu.append hr)

/-- A value which is not a reserved borrow and whose only child is `old`: its reserved borrows
    are those of `old`. -/
theorem Value.HiddenRBs.of_oneChild {Γ : LftCtx} {w old : Value} {e : PathElem}
    (hnot : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      w ≠ .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)
    (hch : ∀ e' c, w.childAt e' = some c → e' = e ∧ c = old)
    (h : old.HiddenRBs Γ) : w.HiddenRBs Γ := by
  intro S res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  cases S with
  | nil => exact (hnot res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (hr.det (.base rfl rfl)).symm).elim
  | cons e' S' =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch e' c hc
      exact h S' res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hrc

/-- A value which is not a reserved borrow and whose children satisfy the reserved-borrow
    conjunct satisfies it. -/
theorem Value.HiddenRBs.of_children {Γ : LftCtx} {w : Value}
    (hnot : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      w ≠ .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)
    (hch : ∀ e c, w.childAt e = some c → c.HiddenRBs Γ) : w.HiddenRBs Γ := by
  intro S res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  cases S with
  | nil => exact (hnot res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (hr.det (.base rfl rfl)).symm).elim
  | cons e S' =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hch e c hc S' res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hrc

/-- A reserved borrow has no child, so no write strictly below a value produces one. -/
theorem Write.not_resBorrow_target {old new : Value} {S : PathElems} {res : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τ_s : List BC.Value}
    (h : Write old S new (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)) (hS : S ≠ []) :
    False := by
  cases h with
  | base hP _ => exact hS hP
  | var _ _ hout _ => cases hout
  | derefBox _ _ hout _ => cases hout
  | derefMutBorrow _ _ hout _ => cases hout
  | cyclicMutBorrow _ _ hout _ => cases hout
  | virtualMutLoan _ _ hout _ => cases hout
  | fakeMutLoan _ _ hout _ => cases hout
  | bot _ _ hout _ => cases hout
  | shrLoan _ _ hout _ => cases hout
  | activatedResBorrow _ _ hout _ => cases hout
  | resLoan _ _ hout _ => cases hout
  | activatedResLoan _ _ hout _ => cases hout
  | ghost _ _ hout _ => cases hout
  | cyclicResLoan _ _ hout _ => cases hout
  | fieldTuple _ _ _ hout _ => cases hout
  | fieldAdt _ _ _ hout _ => cases hout
  | ifThenElse _ _ hout _ => cases hout

/-- Writing a value whose reserved borrows satisfy the conjunct keeps the reserved-borrow
    conjunct of `hidden_wf`. -/
theorem Env.HiddenRBs.write {Γ : LftCtx} {Ω Ω' : Env} {p : Path} {new : Value}
    (h : Env.HiddenRBs Γ Ω) (hnew : new.HiddenRBs Γ) (hw : EnvWrite Ω p new Ω') :
    Env.HiddenRBs Γ Ω' := by
  intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hrS⟩ | ⟨S, -, hS, old, -, hwo⟩
  · exact h π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr₀
  · exact hnew S res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hrS
  · exact (hwo.not_resBorrow_target hS).elim

/-- Writing a value whose reserved borrows satisfy the conjunct inside a value satisfying it
    keeps the reserved-borrow conjunct. -/
theorem Value.HiddenRBs.write {Γ : LftCtx} {v v' new : Value} {P : PathElems}
    (h : v.HiddenRBs Γ) (hnew : new.HiddenRBs Γ) (hw : Write v P new v') : v'.HiddenRBs Γ := by
  intro R res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hrS⟩ | ⟨S, -, hS, old, -, hwo⟩
  · exact h R res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr₀
  · exact hnew S res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hrS
  · exact (hwo.not_resBorrow_target hS).elim

end BorrowCheck.LLBCA

end
