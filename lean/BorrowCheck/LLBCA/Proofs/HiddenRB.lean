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
  h.2.2.2.1

/-- The second item of `HiddenRBOk` (the condition on `β?`). -/
def HiddenRBOkβ (Γ : LftCtx) (α₀ : Lifetime) (β : Option Lifetime) : Prop :=
  (∀ b, β = some b → b ∈ Γ.hidden → b = α₀) ∧
    (BC.LftDead Γ β ∨ BC.LftLe Γ (some α₀) β ∨
      ∃ γ ∈ Γ.toBC.live, some γ ≠ β ∧ BC.LftLe Γ (some α₀) (some γ) ∧
        BC.LftLe Γ β (some γ))

theorem HiddenRBOk.β {Γ : LftCtx} {α₀ α : Lifetime} {β : Option Lifetime}
    (h : HiddenRBOk Γ α₀ α β) : HiddenRBOkβ Γ α₀ β :=
  h.2

/-- The condition the future-view conjunct of `hidden_wf` imposes on the image `τ_r`, in a
    stored view, of a reserved borrow of initial reservation lifetime `α₀`: a reserved-borrow
    image satisfies `HiddenRBOk` with `α₀`, a mutable-borrow image its second item. -/
def HiddenViewOk (Γ : LftCtx) (α₀ : Lifetime) (τ_r : BC.Value) : Prop :=
  (∀ (α' : Lifetime) τ'_p (β' : Option Lifetime) τ'_f,
    τ_r = .resBorrow (some α') τ'_p β' τ'_f → HiddenRBOk Γ α₀ α' β') ∧
  (∀ (β' : Option Lifetime) τ'_p τ'_c, τ_r = .mutBorrow β' τ'_p τ'_c → HiddenRBOkβ Γ α₀ β')

/-- The future-view conjunct of `hidden_wf` for a content `v_c` and one of its stored views
    `τ_v`. -/
def Value.HiddenFutureView (Γ : LftCtx) (v_c : Value) (τ_v : BC.Value) : Prop :=
  ∀ Pi_v Pi_t, Pi_v.withoutLoanIf = Pi_t.withoutLoanIf →
    ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r,
      Read v_c Pi_v (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
      ReadTy τ_v Pi_t τ_r → HiddenViewOk Γ α₀ τ_r

/-- The future-view conjunct of `hidden_wf`: every view stored for a content of `Ω` respects
    the reserved-borrow conjunct. -/
def Env.HiddenFutureViews (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ v_c τ_v, StoredContentView Ω v_c τ_v → v_c.HiddenFutureView Γ τ_v

theorem HiddenWf.futureViews {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} (h : HiddenWf D Γ Ω) :
    Env.HiddenFutureViews Γ Ω :=
  h.2.2.2.2

/-- The values holding a stored content or one of the views of `StoredContentView`. -/
def Value.ViewHolder : Value → Prop
  | .virtualMutLoan .. => True
  | .mutLoan .. => True
  | .mutBorrow .. => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow .. => True
  | .resLoan .. => True
  | .resBorrow .. => True
  | .cyclicResLoan .. => True
  | .cyclicResBorrow .. => True
  | .activatedResBorrow .. => True
  | _ => False

/-- The stored contents and views of `Ω'` are those of `Ω` when every view holder read
    in `Ω'` is read in `Ω`. -/
theorem StoredContentView.of_reads {Ω Ω' : Env} {v_c : Value} {τ_l : BC.Value}
    (hall : ∀ {π w}, EnvRead Ω' π w → w.ViewHolder → ∃ π', EnvRead Ω π' w)
    (h : StoredContentView Ω' v_c τ_l) : StoredContentView Ω v_c τ_l := by
  cases h with
  | virtualMutLoan hr hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      exact .virtualMutLoan hr hτ
  | mutLoan hr hr' hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      obtain ⟨_, hr'⟩ := hall hr' trivial
      exact .mutLoan hr hr' hτ
  | cyclicMutLoan hr hr' hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      obtain ⟨_, hr'⟩ := hall hr' trivial
      exact .cyclicMutLoan hr hr' hτ
  | resLoan hr hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      exact .resLoan hr hτ
  | resLoanResBorrow hr hr' hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      obtain ⟨_, hr'⟩ := hall hr' trivial
      exact .resLoanResBorrow hr hr' hτ
  | cyclicResLoan hr hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      exact .cyclicResLoan hr hτ
  | cyclicResLoanCyclicResBorrow hr hr' hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      obtain ⟨_, hr'⟩ := hall hr' trivial
      exact .cyclicResLoanCyclicResBorrow hr hr' hτ
  | activatedResBorrow hr hτ =>
      obtain ⟨_, hr⟩ := hall hr trivial
      exact .activatedResBorrow hr hτ

/-- The future-view conjunct transfers to an environment whose view holders are all read in
    `Ω`. -/
theorem Env.HiddenFutureViews.of_reads {Γ : LftCtx} {Ω Ω' : Env}
    (hall : ∀ {π w}, EnvRead Ω' π w → w.ViewHolder → ∃ π', EnvRead Ω π' w)
    (h : Env.HiddenFutureViews Γ Ω) : Env.HiddenFutureViews Γ Ω' :=
  fun v_c τ_l hv => h v_c τ_l (hv.of_reads hall)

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

/-- `HiddenViewOk` transfers to a lifetime context with more constraints, fewer hidden
    lifetimes, more lifetimes BC sees, and in which dead lifetimes stay dead. -/
theorem HiddenViewOk.mono {Γ Γ' : LftCtx} {α₀ : Lifetime} {τ_r : BC.Value}
    (hle : ∀ {x y}, BC.LftLe Γ x y → BC.LftLe Γ' x y)
    (hdead : ∀ {y}, BC.LftDead Γ y → BC.LftDead Γ' y)
    (hhid : Γ'.hidden ⊆ Γ.hidden) (hlive : Γ.toBC.live ⊆ Γ'.toBC.live)
    (h : HiddenViewOk Γ α₀ τ_r) : HiddenViewOk Γ' α₀ τ_r := by
  obtain ⟨hrb, hmb⟩ := h
  refine ⟨fun α' τ'_p β' τ'_f he => ?_, fun β' τ'_p τ'_c he => ?_⟩
  · exact (hrb α' τ'_p β' τ'_f he).mono hle hle hhid hlive hdead
  · obtain ⟨h₂, h₃⟩ := hmb β' τ'_p τ'_c he
    refine ⟨fun b hb hm => h₂ b hb (hhid hm), ?_⟩
    rcases h₃ with hd | hl | ⟨γ, hγ, hne, h₁, h₄⟩
    · exact Or.inl (hdead hd)
    · exact Or.inr (Or.inl (hle hl))
    · exact Or.inr (Or.inr ⟨γ, hlive hγ, hne, hle h₁, hle h₄⟩)

theorem Value.HiddenFutureView.mono {Γ Γ' : LftCtx} {v_c : Value} {τ_v : BC.Value}
    (hle : ∀ {x y}, BC.LftLe Γ x y → BC.LftLe Γ' x y)
    (hdead : ∀ {y}, BC.LftDead Γ y → BC.LftDead Γ' y)
    (hhid : Γ'.hidden ⊆ Γ.hidden) (hlive : Γ.toBC.live ⊆ Γ'.toBC.live)
    (h : v_c.HiddenFutureView Γ τ_v) : v_c.HiddenFutureView Γ' τ_v :=
  fun Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht =>
    (h Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht).mono hle hdead hhid hlive

theorem Env.HiddenFutureViews.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hle : ∀ {x y}, BC.LftLe Γ x y → BC.LftLe Γ' x y)
    (hdead : ∀ {y}, BC.LftDead Γ y → BC.LftDead Γ' y)
    (hhid : Γ'.hidden ⊆ Γ.hidden) (hlive : Γ.toBC.live ⊆ Γ'.toBC.live)
    (h : Env.HiddenFutureViews Γ Ω) : Env.HiddenFutureViews Γ' Ω :=
  fun v_c τ_v hv => (h v_c τ_v hv).mono hle hdead hhid hlive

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

/-! ### Transfer of the future-view conjunct -/

/-- Every reserved borrow of `v` is, with the same initial reservation lifetime, a reserved
    borrow of `c` at a path equal up to `↓` and `↓_if` steps (the future-view conjunct only
    depends on `α₀` and on the path without these steps). -/
def Value.RBsWithin (v c : Value) : Prop :=
  ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
    Read v P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
    ∃ P' res' ℓ' α' τ'_p τ'_s β'₀ β' τ'_f_0 τ'_f, P'.withoutLoanIf = P.withoutLoanIf ∧
      Read c P' (.resBorrow res' ℓ' α₀ α' τ'_p τ'_s β'₀ β' τ'_f_0 τ'_f)

theorem Value.RBsWithin.refl {v : Value} : v.RBsWithin v :=
  fun P res ℓ _ α τ_p τ_s β₀ β τ_f_0 τ_f hr => ⟨P, res, ℓ, α, τ_p, τ_s, β₀, β, τ_f_0, τ_f, rfl, hr⟩

/-- A value without reserved borrow has its reserved borrows within any value. -/
theorem Value.RBsWithin.of_noRB {v c : Value}
    (h : ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      ¬ Read v P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)) : v.RBsWithin c :=
  fun P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr => (h P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr).elim

theorem PathElems.withoutLoanIf_append (A B : PathElems) :
    (A ++ B).withoutLoanIf = A.withoutLoanIf ++ B.withoutLoanIf := by
  simp [PathElems.withoutLoanIf, List.filter_append]

theorem Value.HiddenFutureView.of_rbsWithin {Γ : LftCtx} {v c : Value} {τ_l : BC.Value}
    (hw : v.RBsWithin c) (h : c.HiddenFutureView Γ τ_l) : v.HiddenFutureView Γ τ_l := by
  intro Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
  obtain ⟨P', res', ℓ', α', τ'_p, τ'_s, β'₀, β', τ'_f_0, τ'_f, hP, hr'⟩ :=
    hw Pi_v res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  exact h P' Pi_t (hP.trans he) res' ℓ' α₀ α' τ'_p τ'_s β'₀ β' τ'_f_0 τ'_f τ_r hr' ht

/-- A wrapper which is not a reserved borrow, whose only child `c` is entered by a `↓` or `↓_if`
    step, has its reserved borrows within `c`. -/
theorem Value.RBsWithin.of_oneChild {w c : Value} {e : PathElem}
    (hnot : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      w ≠ .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)
    (hch : ∀ e' c', w.childAt e' = some c' → e' = e ∧ c' = c)
    (he : e = .loan ∨ e = .ifThenElse) : w.RBsWithin c := by
  intro P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  cases P with
  | nil => exact (hnot res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (hr.det (.base rfl rfl)).symm).elim
  | cons e' P' =>
      obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch e' c' hc
      refine ⟨P', res, ℓ, α, τ_p, τ_s, β₀, β, τ_f_0, τ_f, ?_, hrc⟩
      rcases he with rfl | rfl
      · simp [PathElems.withoutLoanIf]
      · simp [PathElems.withoutLoanIf]

/-- The view holders of a wrapper which is not a view holder and whose only child is `c` are
    those of `c`. -/
theorem Value.viewHolders_of_oneChild {w c : Value} {e : PathElem} (hw : ¬ w.ViewHolder)
    (hch : ∀ e' c', w.childAt e' = some c' → e' = e ∧ c' = c) :
    ∀ S x, Read w S x → x.ViewHolder → ∃ S', Read c S' x := by
  intro S x hr hx
  cases S with
  | nil =>
      obtain rfl := hr.det (.base rfl rfl)
      exact (hw hx).elim
  | cons e' S' =>
      obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch e' c' hc
      exact ⟨S', hrc⟩

/-- Writing over `old` a value whose reserved borrows are within `old` only moves reserved
    borrows within the value. -/
theorem Write.rbsWithin {c c' w old : Value} {S : PathElems}
    (hold : Read c S old) (hwold : w.RBsWithin old)
    (h : Write c S w c') : c'.RBsWithin c := by
  intro P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  rcases h.read_cases hr with ⟨-, hr₀⟩ | ⟨S', hP, hrS⟩ | ⟨S', -, hS, old', -, hwo⟩
  · exact ⟨P, res, ℓ, α, τ_p, τ_s, β₀, β, τ_f_0, τ_f, rfl, hr₀⟩
  · obtain ⟨P₀, res', ℓ', α', τ'_p, τ'_s, β'₀, β', τ'_f_0, τ'_f, hP₀, hr₀⟩ :=
      hwold S' res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hrS
    refine ⟨S ++ P₀, res', ℓ', α', τ'_p, τ'_s, β'₀, β', τ'_f_0, τ'_f, ?_, hold.append hr₀⟩
    rw [hP, PathElems.withoutLoanIf_append, PathElems.withoutLoanIf_append, hP₀]
  · exact (hwo.not_resBorrow_target hS).elim

/-- `x` is the view holder `x₀` whose content (if any) may have lost reserved borrows, and
    whose fields not read by `StoredContentView` (the wildcards of the future-view conjunct) may
    have changed; an activated reserved borrow may also lose its borrow lifetime `β?`. -/
inductive Value.ShellOf (x₀ x : Value) : Prop where
  | same : x = x₀ → Value.ShellOf x₀ x
  | mutLoan {vis vis' : Bool} {ℓ : LoanId} {α₀ α α₀' α' : Lifetime} {τ_f : BC.Value}
      {τ_s : List BC.Value} :
      x₀ = .mutLoan vis ℓ α₀ α τ_f τ_s → x = .mutLoan vis' ℓ α₀' α' τ_f τ_s →
      Value.ShellOf x₀ x
  | cyclicMutLoan {vis vis' : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α α' : Option Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value} :
      x₀ = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s → x = .cyclicMutLoan vis' ℓ Α'_c α' τ_f τ_s →
      Value.ShellOf x₀ x
  | resBorrow {res res' : Bool} {ℓ : LoanId} {α₀ α β₀ α₀' α' β₀' : Lifetime}
      {β β' : Option Lifetime} {τ_p τ_f_0 τ_f τ'_f_0 τ'_f : BC.Value} {τ_s : List BC.Value} :
      x₀ = .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f →
      x = .resBorrow res' ℓ α₀' α' τ_p τ_s β₀' β' τ'_f_0 τ'_f → Value.ShellOf x₀ x
  | cyclicResBorrow {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β₀' : Lifetime}
      {β β' : Option Lifetime} {τ_f_0 τ_f τ'_f_0 τ'_f τ_p : BC.Value} {τ_s : List BC.Value} :
      x₀ = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τ_s →
      x = .cyclicResBorrow ℓ Α'_c β₀' β' τ'_f_0 τ'_f τ_p τ_s → Value.ShellOf x₀ x
  | mutBorrow {ℓ : LoanId} {α₀ α₀' : Lifetime} {α α' : Option Lifetime}
      {τ_p_0 τ_p τ'_p_0 τ'_p : BC.Value} {c v : Value} :
      x₀ = .mutBorrow ℓ α₀ α τ_p_0 τ_p c → x = .mutBorrow ℓ α₀' α' τ'_p_0 τ'_p v →
      v.RBsWithin c → Value.ShellOf x₀ x
  | cyclicMutBorrow {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α α' : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {c v : Value} :
      x₀ = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c →
      x = .cyclicMutBorrow ℓ Α'_c α' τ'_p_0 τ'_p τ'_c_0 τ'_c v →
      v.RBsWithin c → Value.ShellOf x₀ x
  | virtualMutLoan {α₀ α α₀' α' : Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value} {c v : Value} :
      x₀ = .virtualMutLoan α₀ α c τ_f τ_s → x = .virtualMutLoan α₀' α' v τ_f τ_s →
      v.RBsWithin c → Value.ShellOf x₀ x
  | resLoan {res vis res' vis' : Bool} {ℓ : LoanId} {α₀ β₀ α₀' β₀' : Lifetime}
      {α β α' β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Value} {τ_s : List BC.Value} {c v : Value} :
      x₀ = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τ_s →
      x = .resLoan res' ℓ α₀' α' τ'_p v vis' β₀' β' τ_f τ_s →
      v.RBsWithin c → Value.ShellOf x₀ x
  | cyclicResLoan {vis vis' : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β β₀' β' : Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value} {c v : Value} :
      x₀ = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s c →
      x = .cyclicResLoan vis' ℓ Α'_c β₀' β' τ_f τ_s v →
      v.RBsWithin c → Value.ShellOf x₀ x
  | activatedResBorrow {α α' β β' : Option Lifetime} {τ_p τ_f : BC.Value} {c v : Value} :
      x₀ = .activatedResBorrow α τ_p β τ_f c → x = .activatedResBorrow α' τ_p β' τ_f v →
      (β' = β ∨ β' = none) → v.RBsWithin c → Value.ShellOf x₀ x

theorem Value.ShellOf.mutLoan_inv {x₀ : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value}
    (hs : x₀.ShellOf (.mutLoan vis ℓ α₀ α τ_f τ_s)) :
    ∃ vis₀ α₀₀ α₁, x₀ = .mutLoan vis₀ ℓ α₀₀ α₁ τ_f τ_s := by
  cases hs with
  | same he => exact ⟨_, _, _, he.symm⟩
  | mutLoan h₀ h₁ => cases h₁; exact ⟨_, _, _, h₀⟩
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.cyclicMutLoan_inv {x₀ : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τ_s : List BC.Value}
    (hs : x₀.ShellOf (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s)) :
    ∃ vis₀ Α₀ α₁, x₀ = .cyclicMutLoan vis₀ ℓ Α₀ α₁ τ_f τ_s := by
  cases hs with
  | same he => exact ⟨_, _, _, he.symm⟩
  | cyclicMutLoan h₀ h₁ => cases h₁; exact ⟨_, _, _, h₀⟩
  | mutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.resBorrow_inv {x₀ : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Value} {τ_s : List BC.Value}
    (hs : x₀.ShellOf (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)) :
    ∃ res₀ α₀₀ α₁ β₀₀ β₁ τ₀ τ₁, x₀ = .resBorrow res₀ ℓ α₀₀ α₁ τ_p τ_s β₀₀ β₁ τ₀ τ₁ := by
  cases hs with
  | same he => exact ⟨_, _, _, _, _, _, _, he.symm⟩
  | resBorrow h₀ h₁ => cases h₁; exact ⟨_, _, _, _, _, _, _, h₀⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.cyclicResBorrow_inv {x₀ : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τ_s : List BC.Value}
    (hs : x₀.ShellOf (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τ_s)) :
    ∃ Α₀ β₀₀ β₁ τ₀ τ₁, x₀ = .cyclicResBorrow ℓ Α₀ β₀₀ β₁ τ₀ τ₁ τ_p τ_s := by
  cases hs with
  | same he => exact ⟨_, _, _, _, _, he.symm⟩
  | cyclicResBorrow h₀ h₁ => cases h₁; exact ⟨_, _, _, _, _, h₀⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.mutBorrow_inv {x₀ : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hs : x₀.ShellOf (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) :
    ∃ α₀₀ α₁ τ₀ τ₁ c, x₀ = .mutBorrow ℓ α₀₀ α₁ τ₀ τ₁ c ∧ v.RBsWithin c := by
  cases hs with
  | same he => exact ⟨_, _, _, _, _, he.symm, .refl⟩
  | mutBorrow h₀ h₁ hw => cases h₁; exact ⟨_, _, _, _, _, h₀, hw⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.cyclicMutBorrow_inv {x₀ : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value}
    (hs : x₀.ShellOf (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v)) :
    ∃ Α₀ α₁ τ₀ τ₁ τ₂ τ₃ c, x₀ = .cyclicMutBorrow ℓ Α₀ α₁ τ₀ τ₁ τ₂ τ₃ c ∧ v.RBsWithin c := by
  cases hs with
  | same he => exact ⟨_, _, _, _, _, _, _, he.symm, .refl⟩
  | cyclicMutBorrow h₀ h₁ hw => cases h₁; exact ⟨_, _, _, _, _, _, _, h₀, hw⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.virtualMutLoan_inv {x₀ : Value} {α₀ α : Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value} {v : Value}
    (hs : x₀.ShellOf (.virtualMutLoan α₀ α v τ_f τ_s)) :
    ∃ α₀₀ α₁ c, x₀ = .virtualMutLoan α₀₀ α₁ c τ_f τ_s ∧ v.RBsWithin c := by
  cases hs with
  | same he => exact ⟨_, _, _, he.symm, .refl⟩
  | virtualMutLoan h₀ h₁ hw => cases h₁; exact ⟨_, _, _, h₀, hw⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.resLoan_inv {x₀ : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {τ_s : List BC.Value} {v : Value}
    (hs : x₀.ShellOf (.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τ_s)) :
    ∃ res₀ α₀₀ α₁ τ₀ vis₀ β₀₀ β₁ c, x₀ = .resLoan res₀ ℓ α₀₀ α₁ τ₀ c vis₀ β₀₀ β₁ τ_f τ_s ∧
      v.RBsWithin c := by
  cases hs with
  | same he => exact ⟨_, _, _, _, _, _, _, _, he.symm, .refl⟩
  | resLoan h₀ h₁ hw => cases h₁; exact ⟨_, _, _, _, _, _, _, _, h₀, hw⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.cyclicResLoan_inv {x₀ : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
    {τ_s : List BC.Value} {v : Value}
    (hs : x₀.ShellOf (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v)) :
    ∃ vis₀ Α₀ β₀₀ β₁ c, x₀ = .cyclicResLoan vis₀ ℓ Α₀ β₀₀ β₁ τ_f τ_s c ∧ v.RBsWithin c := by
  cases hs with
  | same he => exact ⟨_, _, _, _, _, he.symm, .refl⟩
  | cyclicResLoan h₀ h₁ hw => cases h₁; exact ⟨_, _, _, _, _, h₀, hw⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | activatedResBorrow _ h₁ _ _ => cases h₁

theorem Value.ShellOf.activatedResBorrow_inv {x₀ : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v : Value}
    (hs : x₀.ShellOf (.activatedResBorrow α τ_p β τ_f v)) :
    ∃ α₁ β₁ c, x₀ = .activatedResBorrow α₁ τ_p β₁ τ_f c ∧ (β = β₁ ∨ β = none) ∧ v.RBsWithin c := by
  cases hs with
  | same he => exact ⟨_, _, _, he.symm, Or.inl rfl, .refl⟩
  | activatedResBorrow h₀ h₁ hβ hw => cases h₁; exact ⟨_, _, _, h₀, hβ, hw⟩
  | mutLoan _ h₁ => cases h₁
  | cyclicMutLoan _ h₁ => cases h₁
  | resBorrow _ h₁ => cases h₁
  | cyclicResBorrow _ h₁ => cases h₁
  | mutBorrow _ h₁ _ => cases h₁
  | cyclicMutBorrow _ h₁ _ => cases h₁
  | virtualMutLoan _ h₁ _ => cases h₁
  | resLoan _ h₁ _ => cases h₁
  | cyclicResLoan _ h₁ _ => cases h₁

/-- Every `HiddenFutureView` against `τ` is one against `τ'`. -/
def BCViewWeaker (τ τ' : BC.Value) : Prop :=
  ∀ Γ (v : Value), v.HiddenFutureView Γ τ → v.HiddenFutureView Γ τ'

theorem BCViewWeaker.refl (τ : BC.Value) : BCViewWeaker τ τ := fun _ _ h => h

/-- A mutable-borrow view losing its borrow lifetime is weaker: the image at its root names no
    lifetime, and the other images are unchanged. -/
theorem BCViewWeaker.mutBorrow_none (β : Option Lifetime) (τ_p τ_c : BC.Value) :
    BCViewWeaker (.mutBorrow β τ_p τ_c) (.mutBorrow none τ_p τ_c) := by
  intro Γ v h Pi_v Pi_t he res ℓ α₀ α τ'_p τ_s β₀ β' τ_f_0 τ_f τ_r hr ht
  cases ht with
  | base hv hp =>
      subst hv hp
      constructor
      · intro α' τ''_p β'' τ'_f he₁
        cases he₁
      · intro β'' τ''_p τ'_c he₁
        cases β'' with
        | none => exact ⟨fun b hb => (by cases hb), Or.inl BC.LftDead.empty⟩
        | some b => simp at he₁
  | derefMutBorrow hv hp hrest =>
      simp only [BC.Value.mutBorrow.injEq] at hv
      obtain ⟨-, rfl, rfl⟩ := hv
      exact h Pi_v Pi_t he res ℓ α₀ α τ'_p τ_s β₀ β' τ_f_0 τ_f τ_r hr
        (.derefMutBorrow (α := β) rfl hp hrest)
  | cycleMutBorrow hv hp hrest =>
      simp only [BC.Value.mutBorrow.injEq] at hv
      obtain ⟨-, rfl, rfl⟩ := hv
      exact h Pi_v Pi_t he res ℓ α₀ α τ'_p τ_s β₀ β' τ_f_0 τ_f τ_r hr
        (.cycleMutBorrow (α := β) rfl hp hrest)
  | mutLoan hv => cases hv
  | derefShrBorrow hv => cases hv
  | shrLoan hv => cases hv
  | resLoan hv => cases hv
  | derefBox hv => cases hv
  | fieldTuple hv => cases hv
  | fieldCons hv => cases hv
  | ifThenElseThen hv => cases hv
  | ifThenElseElse hv => cases hv

theorem BCViewWeaker.activatedResBorrow {β β' : Option Lifetime} (τ_p τ_f : BC.Value)
    (h : β' = β ∨ β' = none) : BCViewWeaker (.mutBorrow β τ_f τ_p) (.mutBorrow β' τ_f τ_p) := by
  rcases h with rfl | rfl
  · exact .refl _
  · exact .mutBorrow_none β τ_f τ_p

/-- The stored contents of `Ω'` come from those of `Ω` (same or weaker views, fewer reserved
    borrows) when every view holder of `Ω'` is the shell of one of `Ω`. -/
theorem StoredContentView.of_shells {Ω Ω' : Env} {v_c : Value} {τ_l : BC.Value}
    (hall : ∀ {π x}, EnvRead Ω' π x → x.ViewHolder → ∃ π' x₀, EnvRead Ω π' x₀ ∧ x₀.ShellOf x)
    (h : StoredContentView Ω' v_c τ_l) :
    ∃ c τ, StoredContentView Ω c τ ∧ v_c.RBsWithin c ∧ BCViewWeaker τ τ_l := by
  cases h with
  | virtualMutLoan hr hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, c, rfl, hw⟩ := hs.virtualMutLoan_inv
      exact ⟨c, _, .virtualMutLoan hr₀ hτ, hw, .refl _⟩
  | mutLoan hr hr' hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, hr₁, hs'⟩ := hall hr' trivial
      obtain ⟨_, _, _, rfl⟩ := hs.mutLoan_inv
      obtain ⟨_, _, _, _, c, rfl, hw⟩ := hs'.mutBorrow_inv
      exact ⟨c, _, .mutLoan hr₀ hr₁ hτ, hw, .refl _⟩
  | cyclicMutLoan hr hr' hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, hr₁, hs'⟩ := hall hr' trivial
      obtain ⟨_, _, _, rfl⟩ := hs.cyclicMutLoan_inv
      obtain ⟨_, _, _, _, _, _, c, rfl, hw⟩ := hs'.cyclicMutBorrow_inv
      exact ⟨c, _, .cyclicMutLoan hr₀ hr₁ hτ, hw, .refl _⟩
  | resLoan hr hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, _, _, _, _, _, c, rfl, hw⟩ := hs.resLoan_inv
      exact ⟨c, _, .resLoan hr₀ hτ, hw, .refl _⟩
  | resLoanResBorrow hr hr' hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, hr₁, hs'⟩ := hall hr' trivial
      obtain ⟨_, _, _, _, _, _, _, c, rfl, hw⟩ := hs.resLoan_inv
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs'.resBorrow_inv
      exact ⟨c, _, .resLoanResBorrow hr₀ hr₁ hτ, hw, .refl _⟩
  | cyclicResLoan hr hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, _, _, c, rfl, hw⟩ := hs.cyclicResLoan_inv
      exact ⟨c, _, .cyclicResLoan hr₀ hτ, hw, .refl _⟩
  | cyclicResLoanCyclicResBorrow hr hr' hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, hr₁, hs'⟩ := hall hr' trivial
      obtain ⟨_, _, _, _, c, rfl, hw⟩ := hs.cyclicResLoan_inv
      obtain ⟨_, _, _, _, _, rfl⟩ := hs'.cyclicResBorrow_inv
      exact ⟨c, _, .cyclicResLoanCyclicResBorrow hr₀ hr₁ hτ, hw, .refl _⟩
  | activatedResBorrow hr hτ =>
      obtain ⟨_, _, hr₀, hs⟩ := hall hr trivial
      obtain ⟨_, _, c, rfl, hβ, hw⟩ := hs.activatedResBorrow_inv
      subst hτ
      exact ⟨c, _, .activatedResBorrow hr₀ rfl, hw, .activatedResBorrow _ _ hβ⟩

theorem Env.HiddenFutureViews.of_shells {Γ : LftCtx} {Ω Ω' : Env}
    (hall : ∀ {π x}, EnvRead Ω' π x → x.ViewHolder → ∃ π' x₀, EnvRead Ω π' x₀ ∧ x₀.ShellOf x)
    (h : Env.HiddenFutureViews Γ Ω) : Env.HiddenFutureViews Γ Ω' := by
  intro v_c τ_l hv
  obtain ⟨c, τ, hc, hw, hτ⟩ := hv.of_shells hall
  exact hτ Γ v_c ((h c τ hc).of_rbsWithin hw)

/-- A write strictly below a view holder, of a value whose reserved borrows are within the
    overwritten one, gives a shell of it. -/
theorem Write.shellOf {x₀ x w old : Value} {S : PathElems}
    (hold : Read x₀ S old) (hwold : w.RBsWithin old)
    (h : Write x₀ S w x) (hS : S ≠ []) (hx : x.ViewHolder) : x₀.ShellOf x := by
  cases h with
  | base hP _ => exact (hS hP).elim
  | var _ _ hout _ => subst hout; exact hx.elim
  | derefBox _ _ hout _ => subst hout; exact hx.elim
  | derefMutBorrow hv hp hout hW =>
      subst hv hp
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .mutBorrow rfl hout (hW.rbsWithin hrc hwold)
  | cyclicMutBorrow hv hp hout hW =>
      subst hv hp
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .cyclicMutBorrow rfl hout (hW.rbsWithin hrc hwold)
  | virtualMutLoan hv hp hout hW =>
      subst hv hp
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .virtualMutLoan rfl hout (hW.rbsWithin hrc hwold)
  | fakeMutLoan _ _ hout _ => subst hout; exact hx.elim
  | bot _ _ hout _ => subst hout; exact hx.elim
  | shrLoan _ _ hout _ => subst hout; exact hx.elim
  | activatedResBorrow hv hp hout hW =>
      subst hv hp
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .activatedResBorrow rfl hout (Or.inl rfl) (hW.rbsWithin hrc hwold)
  | resLoan hv hp hout hW =>
      subst hv hp
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .resLoan rfl hout (hW.rbsWithin hrc hwold)
  | activatedResLoan _ _ hout _ => subst hout; exact hx.elim
  | ghost _ _ hout _ => subst hout; exact hx.elim
  | cyclicResLoan hv hp hout hW =>
      subst hv hp
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .cyclicResLoan rfl hout (hW.rbsWithin hrc hwold)
  | fieldTuple _ _ _ hout _ => subst hout; exact hx.elim
  | fieldAdt _ _ _ hout _ => subst hout; exact hx.elim
  | ifThenElse _ _ hout _ => subst hout; exact hx.elim


end BorrowCheck.LLBCA

end
