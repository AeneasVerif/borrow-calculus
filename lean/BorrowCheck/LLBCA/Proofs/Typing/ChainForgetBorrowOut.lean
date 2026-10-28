module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetBorrow

@[expose] public section

/-!
# The content half of Forgettable-MutableBorrow outside a mutable borrow (D-N3)

At `inside = false` the final forgettability of a chain rules out a blocking loan on the loan
spine (`FalseBlock`), and every step keeps a blocking loan (`BC.ExtSubtype.falseBlock`), so no type
of the chain has one. In particular every shared loan the chain wraps around a mutable borrow is
dead or below a lifetime of the chain's index `Α`. The content steps of the borrow run at
`filter(Γ₀, β_i, Α ∪ W)` (`W` the wrappers): their members are then dead or in `filter(Γ₀, β, Α)`,
and the content chain is a chain at `filter(Γ₀, β, Α)` without any hypothesis on the budget other
than the one `ExtForgettable.le_mu` needs.

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- An enclosing set justified at the index `Α` below `β^?`: each member is dead or in
    `filter(Γ₀, β^?, Α)`. Proof-only. -/
def FiltOk (Γ₀ : BC.LftCtx) (β : Option Lifetime) (Α Αk : BC.LftSet) : Prop :=
  ∀ y ∈ Αk, BC.LftDead Γ₀ y ∨ y ∈ BC.LftSet.filterLe Γ₀ β Α

namespace FiltOk

variable {Γ₀ : BC.LftCtx}

theorem filterLe (β : Option Lifetime) (Α : BC.LftSet) :
    FiltOk Γ₀ β Α (BC.LftSet.filterLe Γ₀ β Α) :=
  fun _ hy => Or.inr hy

theorem mono_le {β β' : Option Lifetime} {Α Αk : BC.LftSet} (hβ : BC.LftLe Γ₀ β β')
    (h : FiltOk Γ₀ β Α Αk) : FiltOk Γ₀ β' Α Αk := by
  intro y hy
  rcases h y hy with hd | hm
  case inl => exact Or.inl hd
  case inr =>
    obtain ⟨hv, hle, γ, hγ, hyγ⟩ := BC.LftSet.mem_filterLe.mp hm
    exact Or.inr (BC.LftSet.mem_filterLe.mpr ⟨hv, hle.trans hβ, γ, hγ, hyγ⟩)

theorem union {β : Option Lifetime} {Α Α₀ Α₁ : BC.LftSet} (h₀ : FiltOk Γ₀ β Α Α₀)
    (h₁ : FiltOk Γ₀ β Α Α₁) : FiltOk Γ₀ β Α (Α₀ ∪ Α₁) := by
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  case inl => exact h₀ y hy
  case inr => exact h₁ y hy

/-- A covered wrapper lifetime may leave the index. -/
theorem insert_cover {β α : Option Lifetime} {Α Αk : BC.LftSet}
    (hα : BC.LftDead Γ₀ α ∨ ∃ g ∈ Α, BC.LftLe Γ₀ α g) (h : FiltOk Γ₀ β (insert α Α) Αk) :
    FiltOk Γ₀ β Α Αk := by
  intro y hy
  rcases h y hy with hd | hm
  case inl => exact Or.inl hd
  case inr =>
    obtain ⟨hv, hle, γ, hγ, hyγ⟩ := BC.LftSet.mem_filterLe.mp hm
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    case inl =>
      rcases hα with hd | ⟨g, hg, hγg⟩
      case inl => exact Or.inl (hd.leDead hyγ)
      case inr => exact Or.inr (BC.LftSet.mem_filterLe.mpr ⟨hv, hle, g, hg, hyγ.trans hγg⟩)
    case inr => exact Or.inr (BC.LftSet.mem_filterLe.mpr ⟨hv, hle, γ, hγ, hyγ⟩)

end FiltOk

/-- A shared loan on the spine of a non-blocking type is covered by the index. -/
theorem not_falseBlock_shrLoan {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {α : Option Lifetime}
    {τ : BC.Value} (h : ¬ FalseBlock Γ₀ Α (.shrLoan α τ)) :
    (BC.LftDead Γ₀ α ∨ ∃ g ∈ Α, BC.LftLe Γ₀ α g) ∧ ¬ FalseBlock Γ₀ (insert α Α) τ := by
  refine ⟨?_, fun hB => h (.shrLoanInner rfl hB)⟩
  by_cases hd : BC.LftDead Γ₀ α
  case pos => exact Or.inl hd
  case neg =>
    by_cases hc : ∃ g ∈ Α, BC.LftLe Γ₀ α g
    case pos => exact Or.inr hc
    case neg =>
      exact absurd (FalseBlock.shrLoanBad rfl hd (fun g hg hle => hc ⟨g, hg, hle⟩)) h

/-- The content moves by at most one step binding `X`, at an enclosing set justified at `Α` below
    `β^?`. Proof-only. -/
def MutCSegF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (X : Finset Lifetime)
    (β : Option Lifetime) (Α : BC.LftSet) (c c' : BC.Value) : Prop :=
  c = c' ∨ ∃ (C : Finset Lifetime) (Αk : BC.LftSet), FiltOk Γ₀ β Α Αk ∧
    BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, C⟩ Αk .regular c c'

/-- A stop for the content: one segment binding nothing, then the content forgotten. -/
def MutStopF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (β : Option Lifetime) (Α : BC.LftSet) (c : BC.Value) : Prop :=
  ∃ (β' : Option Lifetime) (c' : BC.Value), BC.LftLe Γ₀ β' β ∧ MutCSegF D Δ Γ₀ ∅ β Α c c' ∧
    ∃ X ⊆ Γ.exists, MutXf D Δ Γ₀ X β' c'

/-- The outcome of one step for the content. Proof-only. -/
def MutStepResultF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (b : BC.Value) (β : Option Lifetime) (c : BC.Value) : Prop :=
  (∃ (β' : Option Lifetime) (p' c' : BC.Value), MutSpine b β' p' c' ∧ BC.LftLe Γ₀ β' β ∧
    ∃ X ⊆ Γ.exists, MutCSegF D Δ Γ₀ X β Α c c') ∨ MutStopF D Δ Γ₀ Γ β Α c

theorem MutCSegF.insert_cover {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {β α : Option Lifetime}
    {Α : BC.LftSet} {c c' : BC.Value} (hα : BC.LftDead Γ₀ α ∨ ∃ g ∈ Α, BC.LftLe Γ₀ α g)
    (h : MutCSegF D Δ Γ₀ X β (insert α Α) c c') : MutCSegF D Δ Γ₀ X β Α c c' := by
  rcases h with rfl | ⟨C, Αk, hok, hs⟩
  case inl => exact Or.inl rfl
  case inr => exact Or.inr ⟨C, Αk, hok.insert_cover hα, hs⟩

theorem MutCSegF.trans₀ {Γ₀ : BC.LftCtx} {β β' : Option Lifetime} {Α : BC.LftSet}
    {c₀ c₁ c₂ : BC.Value} (h₀ : MutCSegF D Δ Γ₀ ∅ β Α c₀ c₁) (h₁ : MutCSegF D Δ Γ₀ ∅ β' Α c₁ c₂)
    (hβ : BC.LftLe Γ₀ β' β) : MutCSegF D Δ Γ₀ ∅ β Α c₀ c₂ := by
  rcases h₀ with rfl | ⟨C₀, Α₀, hΑ₀, h₀⟩
  case inl =>
    rcases h₁ with rfl | ⟨C₁, Α₁, hΑ₁, h₁⟩
    case inl => exact Or.inl rfl
    case inr => exact Or.inr ⟨C₁, Α₁, hΑ₁.mono_le hβ, h₁⟩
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
      refine Or.inr ⟨∅, Α₀ ∪ Α₁, hΑ₀.union (hΑ₁.mono_le hβ), .transRule (v₁ := c₁) ?_ ?_⟩
      · rw [show (⟨Γ₀, ∅, ∅⟩ : BC.ExtLftCtx) = .ext Γ₀ from rfl, BC.ExtLftCtx.seal_ext]
        exact e₀'
      · rw [show (⟨Γ₀, ∅, ∅⟩ : BC.ExtLftCtx) = .ext Γ₀ from rfl, BC.ExtLftCtx.seal_ext]
        exact e₁'

namespace MutStepResultF

variable {Γ₀ : BC.LftCtx}

theorem insert_cover {Γ : BC.ExtLftCtx} {α : Option Lifetime} {Α : BC.LftSet} {b c : BC.Value}
    {β : Option Lifetime} (hα : BC.LftDead Γ₀ α ∨ ∃ g ∈ Α, BC.LftLe Γ₀ α g)
    (h : MutStepResultF D Δ Γ₀ Γ (insert α Α) b β c) : MutStepResultF D Δ Γ₀ Γ Α b β c := by
  rcases h with ⟨β', p', c', hR, hβ, ⟨X, hX, hc⟩⟩ | ⟨β', c', hβ, hc, hx⟩
  case inl => exact Or.inl ⟨β', p', c', hR, hβ, ⟨X, hX, hc.insert_cover hα⟩⟩
  case inr => exact Or.inr ⟨β', c', hβ, hc.insert_cover hα, hx⟩

theorem mono_exists {Γ Γ' : BC.ExtLftCtx} {Α : BC.LftSet} {b c : BC.Value}
    {β : Option Lifetime} (hsub : Γ'.exists ⊆ Γ.exists)
    (h : MutStepResultF D Δ Γ₀ Γ' Α b β c) : MutStepResultF D Δ Γ₀ Γ Α b β c := by
  rcases h with ⟨β', p', c', hR, hβ, ⟨X, hX, hc⟩⟩ | ⟨β', c', hβ, hc, ⟨X, hX, hx⟩⟩
  case inl => exact Or.inl ⟨β', p', c', hR, hβ, ⟨X, hX.trans hsub, hc⟩⟩
  case inr => exact Or.inr ⟨β', c', hβ, hc, ⟨X, hX.trans hsub, hx⟩⟩

theorem wrap {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {b b' c : BC.Value} {β : Option Lifetime}
    (hw : ∀ β' p' c', MutSpine b' β' p' c' → MutSpine b β' p' c')
    (h : MutStepResultF D Δ Γ₀ Γ Α b' β c) : MutStepResultF D Δ Γ₀ Γ Α b β c := by
  rcases h with ⟨β', p', c', hR, hβ, hc⟩ | h
  case inl => exact Or.inl ⟨β', p', c', hw _ _ _ hR, hβ, hc⟩
  case inr => exact Or.inr h

theorem of_xf {Γ : BC.ExtLftCtx} {Α Αf : BC.LftSet} {a b p c : BC.Value} {β : Option Lifetime}
    {μ : Option Lifetime} {inside : Bool} (hR : MutSpine a β p c)
    (hf : BC.ExtForgettable D Δ.toBC Γ μ Αf inside a) : MutStepResultF D Δ Γ.ctx Γ Α b β c := by
  obtain ⟨X, hX, hx⟩ := hR.xfContent rfl hf
  exact Or.inr ⟨β, c, BC.LftLe.refl rfl, Or.inl rfl, ⟨X, hX, hx⟩⟩

theorem trans {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {v₁ v₂ c : BC.Value} {β : Option Lifetime}
    (h₀ : MutStepResultF D Δ Γ.ctx Γ.seal Α v₁ β c)
    (h₁ : ∀ β' p' c', MutSpine v₁ β' p' c' → MutStepResultF D Δ Γ.ctx Γ.seal Α v₂ β' c') :
    MutStepResultF D Δ Γ.ctx Γ Α v₂ β c := by
  have hS : Γ.seal.exists ⊆ Γ.exists := by simp [BC.ExtLftCtx.seal]
  have h0 : ∀ X : Finset Lifetime, X ⊆ Γ.seal.exists → X = ∅ := fun X hX =>
    Finset.subset_empty.mp (by simpa [BC.ExtLftCtx.seal] using hX)
  rcases h₀ with ⟨β₁, p₁, c₁, hR₁, hβ₁, ⟨X₁, hX₁, hc₁⟩⟩ | h₀
  case inr => exact MutStepResultF.mono_exists hS (Or.inr h₀)
  case inl =>
    obtain rfl := h0 X₁ hX₁
    rcases h₁ β₁ p₁ c₁ hR₁ with ⟨β₂, p₂, c₂, hR₂, hβ₂, ⟨X₂, hX₂, hc₂⟩⟩ |
      ⟨β₂, c₂, hβ₂, hc₂, ⟨X₃, hX₃, hx⟩⟩
    case inl =>
      obtain rfl := h0 X₂ hX₂
      exact Or.inl ⟨β₂, p₂, c₂, hR₂, hβ₂.trans hβ₁,
        ⟨∅, Finset.empty_subset _, hc₁.trans₀ hc₂ hβ₁⟩⟩
    case inr =>
      exact Or.inr ⟨β₂, c₂, hβ₂.trans hβ₁, hc₁.trans₀ hc₂ hβ₁, ⟨X₃, hX₃.trans hS, hx⟩⟩

end MutStepResultF

/-- **One step from a wrapped mutable borrow, for the content, towards a non-blocking type**: the
    content moves by at most one step at an enclosing set justified at the step's index, or the
    step is a stop. -/
theorem MutSpine.stepF {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) (hm : m = .regular)
    (hnb : ¬ FalseBlock Γ.ctx Α b)
    {β : Option Lifetime} {p c : BC.Value} (hR : MutSpine a β p c) :
    MutStepResultF D Δ Γ.ctx Γ Α b β c := by
  revert hR
  revert c
  revert p
  revert β
  revert hnb
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular → ¬ FalseBlock Γ.ctx Α b →
      ∀ (β : Option Lifetime) (p c : BC.Value),
      MutSpine a β p c → MutStepResultF D Δ Γ.ctx Γ Α b β c)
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
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ β p c hR
    subst he₀ he₁
    exact Or.inl ⟨β, p, c, hR, BC.LftLe.refl rfl, ⟨∅, Finset.empty_subset _, Or.inl rfl⟩⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm hnb β p c hR
    have hnb₁ : ¬ FalseBlock Γ.seal.ctx Α v₁ := fun hB =>
      hnb (s₁.falseBlock (by subst hm; simp [BC.ExtSubtypeMode.IsShared]) hB)
    exact MutStepResultF.trans (ih₀ hm hnb₁ β p c hR)
      (fun β' p' c' hR' => ih₁ hm hnb β' p' c' hR')
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ _ hc _ _ hm _ β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.mutBorrow_inv
    exact Or.inl ⟨β, τ'_p, τ'_c, .mutBorrow rfl, hge,
      ⟨Γ.exists, subset_rfl, Or.inr ⟨Γ.consumed, BC.LftSet.filterLe Γ.ctx β₀ Α,
        FiltOk.filterLe _ _, hc⟩⟩⟩
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hge _ hp _ _ _ hm _ β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.resBorrow_inv
    exact Or.inl ⟨β', τ'_f, τ'_p, .resBorrow rfl, hge,
      ⟨∅, Finset.empty_subset _, Or.inr ⟨Γ.forbidden, BC.LftSet.filterLe Γ.ctx β₀ Α,
        FiltOk.filterLe _ _, hp⟩⟩⟩
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ hm _ β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.resBorrow_inv
    exact Or.inl ⟨β₀, p₀, c₀, .mutBorrow rfl, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩⟩
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hm _ β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.mutBorrow_inv
    exact Or.inl ⟨β₀, p₀, c₀, .resBorrow rfl, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩⟩
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf
    intros
    subst he₀
    exact MutStepResultF.of_xf ‹MutSpine _ _ _ _› hxf
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ _ hxf
    intros
    subst he₀
    exact MutStepResultF.of_xf ‹MutSpine _ _ _ _› hxf
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    exact ((ih rfl (fun hB => hnb (.mutLoanInner rfl hB)) β₀ p c hR.mutLoan_inv).wrap
      (fun _ _ _ h => .mutLoan rfl h)).mono_exists (by simp [BC.ExtLftCtx.seal])
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    exact ((ih rfl (fun hB => hnb (.mutLoanInner rfl hB)) β₀ p c hR).wrap
      (fun _ _ _ h => .mutLoan rfl h)).mono_exists (by simp [BC.ExtLftCtx.seal])
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      hnb β₀ p c hR
    subst he₀ he₁ hm
    rcases hR.resLoan_inv with hR' | ⟨rfl, rfl, rfl⟩
    case inl =>
      exact ((ihf rfl (fun hB => hnb (.resLoanInner rfl hB)) β₀ p c hR').wrap
        (fun _ _ _ h => .resLoan rfl h)).mono_exists (by simp [BC.ExtLftCtx.seal])
    case inr =>
      exact Or.inl ⟨α', τ'_p, τ'_c, .resLoanCore rfl, ‹BC.LftGe Γ.ctx _ α'›,
        ⟨Γ.exists, subset_rfl, Or.inr ⟨Γ.consumed, BC.LftSet.filterLe Γ.ctx β₀ Α,
          FiltOk.filterLe _ _,
          ‹BC.ExtSubtype _ _ Γ (BC.LftSet.filterLe _ _ _) _ _ τ'_c›⟩⟩⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ hxf _ _ ihf hm hnb β₀ p₀ c₀ hR
    subst he₀ he₁ hm
    rcases hR.resLoan_inv with hR' | ⟨rfl, rfl, rfl⟩
    case inl =>
      exact ((ihf rfl (fun hB => hnb (.mutLoanInner rfl hB)) β₀ p₀ c₀ hR').wrap
        (fun _ _ _ h => .mutLoan rfl h)).mono_exists (by simp [BC.ExtLftCtx.seal])
    case inr => exact MutStepResultF.of_xf (.mutBorrow rfl) hxf
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁
    intros
    subst he₀ he₁
    exact Or.inl ⟨_, _, _, .resLoan rfl ‹MutSpine _ _ _ _›.mutLoan_inv, BC.LftLe.refl rfl,
      ⟨∅, Finset.empty_subset _, Or.inl rfl⟩⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    exact ih rfl hnb β₀ p c hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    obtain ⟨hcov, hin⟩ := not_falseBlock_shrLoan hnb
    exact (((ih rfl hin β₀ p c hR.shrLoan_inv).insert_cover hcov).wrap
      (fun _ _ _ h => .shrLoan rfl h)).mono_exists (restrict_exists_subset Γ α)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    exact (ih rfl hnb β₀ p c hR.shrLoan_inv).mono_exists (restrict_exists_subset Γ α)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    exact (ih rfl hnb β₀ p c hR.shrLoan_inv).mono_exists (restrict_exists_subset Γ α)
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hnb β₀ p c hR
    subst he₀ he₁ hm
    obtain ⟨hcov, hin⟩ := not_falseBlock_shrLoan hnb
    exact (((ih rfl hin β₀ p c hR).insert_cover hcov).wrap
      (fun _ _ _ h => .shrLoan rfl h)).mono_exists (restrict_exists_subset Γ α)

/-! ### Along a chain -/

/-- Lifting a content segment to the index `filter(Γ₀, β₀, Α)` (`β^? ≤ β₀`). -/
theorem MutCSegF.lift {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {β β₀ : Option Lifetime}
    {Α : BC.LftSet} {c c' : BC.Value} (h : MutCSegF D Δ Γ₀ X β Α c c') (hβ : BC.LftLe Γ₀ β β₀) :
    c = c' ∨
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ (BC.LftSet.filterLe Γ₀ β₀ Α) .regular c c' := by
  rcases h with rfl | ⟨C, Αk, hok, hs⟩
  case inl => exact Or.inl rfl
  case inr =>
    refine Or.inr ((BC.ExtSubtype.drop_consumed (Finset.empty_subset C) hs).retarget_alpha
      (fun y hy => ?_))
    rcases hok.mono_le hβ y hy with hd | hm
    case inl => exact Or.inl hd
    case inr => exact Or.inr (Or.inl hm)

/-- Forgetting the content of a borrow of lifetime `β' ≤ β₀` at `μ^? = β₀`, in a context whose
    bindable lifetimes are not below `β₀`. -/
theorem MutXf.close (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {X : Finset Lifetime}
    {β' β₀ : Option Lifetime} {c : BC.Value} (Α' : BC.LftSet) (h : MutXf D Δ Γ₀ X β' c)
    (hβ : BC.LftLe Γ₀ β' β₀) (hw : c.WellFormed D Δ.toBC)
    (hnb : ∀ x ∈ X, ¬ BC.LftLe Γ₀ (some x) β₀) :
    BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ β₀ Α' true c := by
  obtain ⟨Αc, hx⟩ := h
  have hnb' : BC.ExtLftCtx.NotBelow ⟨Γ₀, X, ∅⟩ β₀ := hnb
  exact (hx.le_mu hD hw (fun _ _ hx => absurd hx (Finset.notMem_empty _)) hnb' hβ).change_alpha_inside

/-- The state of a chain from `&β₀ mut p₀ σ` towards a non-blocking type, for the content: a
    wrapped mutable borrow whose content is reached from `σ` at `filter(Γ₀, β₀, Α)`, or a complete
    `chain_forget` of `σ` there. Proof-only. -/
def MutContentStateF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (β₀ : Option Lifetime)
    (Α : BC.LftSet) (Y : LftMultiset) (σ b : BC.Value) : Prop :=
  (∃ (β : Option Lifetime) (p c : BC.Value), MutSpine b β p c ∧ BC.LftLe Γ₀ β β₀ ∧
    Chain D Δ (.ext Γ₀) Y (BC.LftSet.filterLe Γ₀ β₀ Α) .regular σ c) ∨
    ∃ (Y' : LftMultiset) (X : Finset Lifetime) (ρ : BC.Value),
      (∀ γ, Y'.count γ + (if γ ∈ X then 1 else 0) ≤ Y.count γ) ∧
      Chain D Δ (.ext Γ₀) Y' (BC.LftSet.filterLe Γ₀ β₀ Α) .regular σ ρ ∧
      BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ β₀ (BC.LftSet.filterLe Γ₀ β₀ Α) true ρ

private theorem ite_mem_le_of_subset' {X X' : Finset Lifetime} (hX : X ⊆ X') (γ : Lifetime) :
    (if γ ∈ X then 1 else 0) ≤ (if γ ∈ X' then 1 else 0) := by
  by_cases hγ : γ ∈ X
  case pos => simp [hγ, hX hγ]
  case neg => simp [hγ]

private theorem MutSpine.content_auxF (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet}
    {β₀ : Option Lifetime} {σ : BC.Value} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      (τs 0).WellFormed D Δ.toBC →
      MutContentStateF D Δ Γ₀ β₀ Α zeroBudget σ (τs 0) →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftLe Γ₀ (some γ) β₀) →
      (∀ i : Fin n, ¬ FalseBlock Γ₀ Α (τs i.succ)) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      MutContentStateF D Δ Γ₀ β₀ Α Y σ (τs (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y _ h0 _ _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e]
    rcases h0 with ⟨β, p, c, hR, hβ, hc⟩ | ⟨Y', X, ρ, hb, hc, hx⟩
    case inl => exact Or.inl ⟨β, p, c, hR, hβ, hc.mono_budget (fun _ => Nat.zero_le _)⟩
    case inr => exact Or.inr ⟨Y', X, ρ, fun γ => (hb γ).trans (Nat.zero_le _), hc, hx⟩
  | succ n ih =>
    intro τs Xs Y hw0 h0 hY hX hnbs hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre hw0 h0
      (fun _ => le_rfl) (fun i => hX i.castSucc) (fun i => hnbs i.castSucc)
      (fun i => hsteps i.castSucc)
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
    have hnbX : ∀ x ∈ Xs (Fin.last n), ¬ BC.LftLe Γ₀ (some x) β₀ := hX _
    rcases hpre with ⟨β, p, c, hR, hβ, hc⟩ | ⟨Y', X, ρ, hb, hc, hx⟩
    case inr =>
      refine Or.inr ⟨Y', X, ρ, fun γ => ?_, hc, hx⟩
      have h₁ := hb γ
      have h₂ := hYpre γ
      omega
    case inl =>
      obtain ⟨-, hwc⟩ := hR.wf hwb
      rcases MutSpine.stepF hlast rfl (hnbs (Fin.last n)) hR with
        ⟨β', p', c', hR', hβ', ⟨X, hX', hcs⟩⟩ | ⟨β', c', hβ', hcs, ⟨X, hX', hxc⟩⟩
      case inl =>
        refine Or.inl ⟨β', p', c', hR', hβ'.trans hβ, ?_⟩
        rcases hcs.lift hβ with rfl | hcs
        case inl => exact hc.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
        case inr =>
          refine hc.snoc_bind (X := X) ?_ (fun γ =>
            (Nat.add_le_add_left (ite_mem_le_of_subset' hX' γ) _).trans (hYpre γ))
          rw [Chain.ext_ctx]
          exact hcs
      case inr =>
        have hc' : Chain D Δ (.ext Γ₀) Ypre (BC.LftSet.filterLe Γ₀ β₀ Α) .regular σ c' := by
          rcases hcs.lift hβ with rfl | hcs
          case inl => exact hc
          case inr => exact hc.snoc hcs
        have hwc' : c'.WellFormed D Δ.toBC := by
          rcases hcs with rfl | ⟨C, Αk, -, hcs⟩
          case inl => exact hwc
          case inr => exact hcs.wf_fwd hD hwc
        refine Or.inr ⟨Ypre, X, c', fun γ =>
          (Nat.add_le_add_left (ite_mem_le_of_subset' hX' γ) _).trans (hYpre γ), hc', ?_⟩
        exact hxc.close hD _ (hβ'.trans hβ) hwc' (fun x hx => hnbX x (hX' hx))

private theorem count_finset_val'' (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- **The content half of a `chain_forget` of a wrapped mutable borrow outside a mutable borrow**
    (`inside = false`): a `chain_forget` of `a` (`MutSpine a β p σ`) in `ext(Γ₀)` gives a
    `chain_forget` of the content `σ` at `μ^? = β`, `inside = true` and the index
    `filter(Γ₀, β, Α)` (the second premise of Forgettable-MutableBorrow / -ReservedLoan), when no
    budget lifetime is below `β`. No hypothesis on the shared loans the chain wraps around the
    borrow: the final forgettability at `inside = false` covers them (`FalseBlock`). -/
theorem chainForget.spine_content_out (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {β : Option Lifetime}
    {a p σ : BC.Value} (hR0 : MutSpine a β p σ)
    (h : chainForget D Δ (.ext Γ₀) μ Α Y false a) (hw : a.WellFormed D Δ.toBC)
    (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) β) :
    chainForget D Δ (.ext Γ₀) β (BC.LftSet.filterLe Γ₀ β Α) Y true σ := by
  obtain ⟨Y₁, X, τ', hle, _, hch, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := hch
  have hw0 : (τs 0).WellFormed D Δ.toBC := by
    rw [h0]
    exact hw
  have hmem : ∀ i, ∀ γ ∈ Xs i, γ ∈ Y := fun i γ hγ => Multiset.mem_of_le hY₁
    (LftMultiset.Bounds.mem_ofMultiset (LftMultiset.Covers.bounds hcov i) hγ)
  have hfin : ¬ FalseBlock Γ₀ Α τ' := hxf.not_falseBlock rfl
  have hall : ∀ i : Fin (n + 1), ¬ FalseBlock Γ₀ Α (τs i) := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      rw [hn]
      exact hfin
    | cast i ih =>
      intro hB
      have hs := hsteps i
      exact ih (hs.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB)
  have hst := MutSpine.content_auxF (σ := σ) (β₀ := β) hD n τs Xs Y₁ hw0
    (Or.inl ⟨β, p, σ, h0 ▸ hR0, BC.LftLe.refl rfl, Chain.refl _⟩) hcov
    (fun i γ hγ => hnb γ (hmem i γ hγ)) (fun i => hall i.succ) hsteps
  rw [hn] at hst
  have hwτ' : τ'.WellFormed D Δ.toBC := by
    rw [← hn]
    exact (Chain.wf_fwd ⟨n, τs, Xs, rfl, rfl, hcov, hsteps⟩ hD hw0)
  have hXY : ∀ X' ⊆ X, ∀ x ∈ X', x ∈ Y := fun X' hX' x hx =>
    Multiset.mem_of_le hle (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr (hX' hx))))
  rcases hst with ⟨β', p', c', hR, hβ', hc⟩ | ⟨Y', X', ρ, hb, hc, hx⟩
  case inl =>
    rw [Chain.ext_ctx] at hxf
    obtain ⟨X', hX', hx⟩ := hR.xfContent rfl hxf
    obtain ⟨-, hwc⟩ := hR.wf hwτ'
    refine ⟨Y₁, X', c',
      le_trans (Multiset.add_le_add_iff_left.mpr (Finset.val_le_iff.mpr hX')) hle,
      by simp [BC.ExtLftCtx.ext], hc, ?_⟩
    rw [Chain.ext_ctx]
    exact hx.close hD _ hβ' hwc (fun x hx => hnb x (hXY X' hX' x hx))
  case inr =>
    refine ⟨Y₁ - X'.val, X', ρ, ?_, by simp [BC.ExtLftCtx.ext], ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro γ
      have h₁ := hb γ
      have h₂ := Multiset.le_iff_count.mp hle γ
      rw [Multiset.count_add, Multiset.count_sub, count_finset_val'']
      rw [Multiset.count_add, count_finset_val''] at h₂
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      generalize (if γ ∈ X' then 1 else 0) = c at h₁ ⊢
      generalize (if γ ∈ X then 1 else 0) = d at h₂
      omega
    · refine hc.mono_budget (fun γ => ?_)
      have h₁ := hb γ
      change Y'.count γ ≤ (Y₁ - X'.val).count γ
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      rw [Multiset.count_sub, count_finset_val'']
      omega
    · rw [Chain.ext_ctx]
      exact hx

end BorrowCheck.LLBCA

end
