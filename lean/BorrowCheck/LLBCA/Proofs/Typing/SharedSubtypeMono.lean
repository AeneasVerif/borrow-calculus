/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono — one-way weakening of the LLBCα shared
  subtyping judgement along added hidden constraints.

  The weakening `Γ ≤ Γ'` derives new orderings only from a lifetime which is not hidden to a
  hidden one (`LftCtx.NewHiddenFacts`, e.g. `Γ'` adds hidden constraints `λ ≤ η` with `λ` not
  hidden and `η` hidden). Crossing a mutable borrow or a reserved loan (`cross`) then reaches
  in `Γ'` either the mode it reached in `Γ`, or `shared-exists(λ)` for a lifetime `λ` which is
  not hidden where `Γ` reached `shared-strict`. In the second case the strict view of the
  content is lifted to `shared-exists(λ)` (`SharedSubtypeVT.liftStrict`), which needs the
  hidden constraints of the content recorded in `shared-exists(λ)`: they are a hypothesis on
  `Γ'` (saturation of the hidden constraints at `Γ'`, for every lifetime `λ` below the mode
  lifetime which is not hidden). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: every ordering entailed by `Γ'` but not by `Γ` relates a lifetime which is not
    hidden (in `Γ`) to a hidden one. Proof-only. -/
def LftCtx.NewHiddenFacts (Γ Γ' : LftCtx) : Prop :=
  ∀ a b : Option Lifetime, BC.LftLe Γ' a b → BC.LftLe Γ a b ∨
    ((∃ x, a = some x ∧ x ∉ Γ.hidden) ∧ ∃ y, b = some y ∧ y ∈ Γ.hidden)

/-- A hidden lifetime is only below hidden lifetimes (`LftCtx.hiddenConstraints`; a hidden
    lifetime is live, so `Lft-Dead-Le` does not apply). -/
theorem LftCtx.hidden_le_hidden {Γ : LftCtx} {a : Lifetime} {b : Option Lifetime}
    (h : BC.LftLe Γ (some a) b) (ha : a ∈ Γ.hidden) : ∃ y, b = some y ∧ y ∈ Γ.hidden := by
  have key : ∀ {x y : Option Lifetime}, BC.LftLe Γ x y → ∀ a, x = some a → a ∈ Γ.hidden →
      ∃ b, y = some b ∧ b ∈ Γ.hidden := by
    intro x y hxy
    induction hxy with
    | refl heq =>
        intro a hx ha
        exact ⟨a, heq ▸ hx, ha⟩
    | assum hc =>
        intro a hx ha
        cases hx
        exact ⟨_, rfl, Γ.hiddenConstraints _ hc ha⟩
    | trans _ _ ih₁ ih₂ =>
        intro a hx ha
        obtain ⟨b, hb, hbh⟩ := ih₁ a hx ha
        exact ih₂ b hb hbh
    | deadLe hd =>
        intro a hx ha
        subst hx
        cases hd with
        | mem hn => exact absurd (Γ.hiddenLive ha) hn
  exact key h a rfl ha

/-- Lean-only: the hidden constraints of `v` recorded in `shared-exists(λ)` hold in `Γ'`, for
    every lifetime `λ` not in `H` and below the lifetime of the mode `m`. Proof-only. -/
def Value.SatBelowMode (Γ' : LftCtx) (H : Finset Lifetime) (m : BC.ExtSubtypeMode)
    (v : Value) : Prop :=
  ∀ ρ, m = .sharedExists (some ρ) → ∀ «λ» : Lifetime, «λ» ∉ H →
    BC.LftLe Γ' (some «λ») (some ρ) →
    ∀ c ∈ Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v,
      BC.LftLe Γ' (some c.shorter) (some c.longer)

namespace Value.SatBelowMode

variable {Γ' : LftCtx} {H : Finset Lifetime}

theorem sharedStrict {v : Value} : Value.SatBelowMode Γ' H .sharedStrict v := by
  intro ρ h
  cases h

theorem modeStrict {m : BC.ExtSubtypeMode} {v : Value} :
    Value.SatBelowMode Γ' H m.strict v := by
  intro ρ h
  cases m with
  | sharedExists _ => cases h
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h

/-- A component whose recorded constraints (in every `shared-exists(λ)`) are among those of
    `v`. -/
theorem sub {m : BC.ExtSubtypeMode} {v w : Value}
    (hsub : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w ⊆
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v)
    (h : Value.SatBelowMode Γ' H m v) : Value.SatBelowMode Γ' H m w :=
  fun ρ hm «λ» hlam hle c hc => h ρ hm «λ» hlam hle c (hsub «λ» hc)

/-- A component recording the same constraints as `v` in every `shared-exists(λ)`. -/
theorem child {m : BC.ExtSubtypeMode} {v w : Value}
    (heq : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowMode Γ' H m v) : Value.SatBelowMode Γ' H m w :=
  h.sub (fun «λ» => (heq «λ»).symm.subset)

/-- The content `w` of a mutable borrow or a reserved loan `v` of initial lifetime `α₀`, seen
    in the mode `cross(Γ', shared-exists(ρ), γ)` for a witness `γ ≤ α₀`. -/
theorem cross {ρ γ : Option Lifetime} {α₀ : Lifetime} {v w : Value}
    (hγ : BC.LftLe Γ' γ (some α₀))
    (heq : ∀ «λ» : Lifetime, BC.LftLe Γ' (some «λ») (some α₀) →
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowMode Γ' H (.sharedExists ρ) v) :
    Value.SatBelowMode Γ' H (BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ) w := by
  intro ρc hc «λ» hlam hle c hcm
  simp only [BC.ExtSubtypeMode.cross] at hc
  by_cases h₁ : BC.LftLe Γ' ρ γ
  case pos =>
    rw [if_pos h₁] at hc
    cases hc
    have hα : BC.LftLe Γ' (some «λ») (some α₀) := (hle.trans h₁).trans hγ
    rw [← heq «λ» hα] at hcm
    exact h ρc rfl «λ» hlam hle c hcm
  case neg =>
    rw [if_neg h₁] at hc
    by_cases h₂ : BC.LftLe Γ' γ ρ
    case pos =>
      rw [if_pos h₂] at hc
      cases hc
      cases ρ with
      | none => exact absurd (BC.LftLe.deadLe BC.LftDead.empty) h₁
      | some ρ₀ =>
          have hα : BC.LftLe Γ' (some «λ») (some α₀) := hle.trans hγ
          rw [← heq «λ» hα] at hcm
          exact h ρ₀ rfl «λ» hlam (hle.trans h₂) c hcm
    case neg =>
      rw [if_neg h₂] at hc
      cases hc

end Value.SatBelowMode

/-- The recorded constraints of a mutable borrow in `shared-exists(λ)`, for `λ` below its
    initial lifetime, are those of its content. -/
private theorem shc_mutBorrow_eq {Γ' : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value} («λ» : Lifetime)
    (hα : BC.LftLe Γ' (some «λ») (some α₀)) :
    Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»))
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) =
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v_c := by
  simp only [Value.sharedHiddenConstraints, BC.ExtSubtypeMode.cross, if_pos hα]

/-- The recorded constraints of a reserved loan in `shared-exists(λ)`, for `λ` below its
    initial lifetime, are those of its content. -/
private theorem shc_resLoan_eq {Γ' : LftCtx} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    («λ» : Lifetime) (hα : BC.LftLe Γ' (some «λ») (some α₀)) :
    Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»))
        (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) =
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v_c := by
  simp only [Value.sharedHiddenConstraints, BC.ExtSubtypeMode.cross, if_pos hα]

/-- **The mode reached by crossing a mutable borrow or a reserved loan under a weakening with
    new hidden facts**: either the mode reached in `Γ`, or `shared-exists(λ)` in `Γ'` where
    `Γ` reaches `shared-strict`, for a lifetime `λ` not hidden, below the mode lifetime and
    the witness `γ`. -/
private theorem cross_newHidden {Γ Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hnew : Γ.NewHiddenFacts Γ') (ρ γ : Option Lifetime) :
    BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ =
        BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ ∨
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedStrict ∧
        ∃ ρ₀ «λ», ρ = some ρ₀ ∧
          BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ = .sharedExists (some «λ») ∧
          «λ» ∉ Γ.hidden ∧ BC.LftLe Γ' (some «λ») ρ ∧ BC.LftLe Γ' (some «λ») γ) := by
  simp only [BC.ExtSubtypeMode.cross]
  by_cases h₁ : BC.LftLe Γ ρ γ
  case pos =>
    left
    rw [if_pos h₁, if_pos (hΓΓ'.lftLe h₁)]
  case neg =>
    rw [if_neg h₁]
    by_cases h₂ : BC.LftLe Γ γ ρ
    case pos =>
      left
      rw [if_pos h₂, if_pos (hΓΓ'.lftLe h₂)]
      by_cases h₁' : BC.LftLe Γ' ρ γ
      case pos =>
        rcases hnew ρ γ h₁' with h | ⟨⟨x, rfl, hx⟩, y, rfl, hy⟩
        case inl => exact absurd h h₁
        case inr => exact absurd hy (LftCtx.not_hidden_of_le h₂ hx)
      case neg => rw [if_neg h₁']
    case neg =>
      rw [if_neg h₂]
      by_cases h₁' : BC.LftLe Γ' ρ γ
      case pos =>
        rcases hnew ρ γ h₁' with h | ⟨⟨x, rfl, hx⟩, y, rfl, hy⟩
        case inl => exact absurd h h₁
        case inr =>
          right
          rw [if_pos h₁']
          exact ⟨rfl, x, x, rfl, rfl, hx, .refl rfl, h₁'⟩
      case neg =>
        rw [if_neg h₁']
        by_cases h₂' : BC.LftLe Γ' γ ρ
        case pos =>
          rcases hnew γ ρ h₂' with h | ⟨⟨x, rfl, hx⟩, y, rfl, hy⟩
          case inl => exact absurd h h₂
          case inr =>
            right
            rw [if_pos h₂']
            exact ⟨rfl, y, x, rfl, rfl, hx, h₂', .refl rfl⟩
        case neg =>
          left
          rw [if_neg h₂']

/-- **LLBCα shared subtyping is preserved by a one-way weakening whose new orderings relate a
    lifetime which is not hidden to a hidden one** (`LftCtx.NewHiddenFacts`), given the hidden
    constraints of `v` at `Γ'` in every `shared-exists(λ)` for a lifetime `λ` not hidden below
    the mode lifetime (restated helper: the unrestricted one-way weakening is false in
    `shared-exists(ρ)`, S-ADT). Crossing a mutable borrow or a reserved loan reaches in `Γ'`
    the mode reached in `Γ`, or `shared-exists(λ)` where `Γ` reached `shared-strict`; then the
    strict view of the content is lifted (`SharedSubtypeVT.liftStrict`) with the hypothesis. -/
theorem SharedSubtypeVT.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (hD : D.WellFormed) (hsh : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hnew : Γ.NewHiddenFacts Γ')
    (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelowMode Γ' Γ.hidden m v)
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    SharedSubtypeVT D Δ Γ' m v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (hs.mono_ext hD hΓΓ' (.lit rfl))
  | symbolicElim hv hτ hs ih =>
      exact .symbolicElim hv hτ (ih hsh hΓΓ' hnew (.lit rfl)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | symbolicSubtype hv hτ hs ih =>
      exact .symbolicSubtype hv hτ (ih hsh hΓΓ' hnew (.lit rfl)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | ifThenElseTrue hv hτ hs hc ih =>
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      have hin := ih hsh hΓΓ' hnew hw.2.1
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
      rcases hsh with rfl | ⟨ρ, rfl⟩
      case inl =>
        exact .ifThenElseTrue hv hτ hin (Pin.mono_sharedStrict hD hΓΓ' hw.2.2 hc)
      case inr =>
        -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way
        -- weakening: `BC.ExtSubtype.mono_gen` carries a step binding `X` to `⟨Γ', X, ∅⟩` only
        -- when `ρ ∉ X` (`ModeOk`), which pins do not record. A step may bind `ρ`
        -- (ExtSubtype-Cons-Adt) while a nested `cross(Γ, m, β)` = `shared-strict` becomes
        -- `shared-exists(ρ)` in `Γ'`, whose `-Exists` steps need `ρ ∉ X`. Missing: the pin
        -- `pin(ext(Γ'), ∅, m, τ_c, τ'_c)`.
        exact .ifThenElseTrue hv hτ hin sorry
  | ifThenElseFalse hv hτ hc hs ih =>
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      have hin := ih hsh hΓΓ' hnew hw.2.2
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
      rcases hsh with rfl | ⟨ρ, rfl⟩
      case inl =>
        exact .ifThenElseFalse hv hτ (Pin.mono_sharedStrict hD hΓΓ' hw.2.1 hc) hin
      case inr =>
        -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way
        -- weakening (see SharedSubtype-IfThenElse-True): `ModeOk` (`ρ ∉ X` for every step)
        -- is not recorded by pins. Missing: the pin `pin(ext(Γ'), ∅, m, τ_c, τ'_c)`.
        exact .ifThenElseFalse hv hτ sorry hin
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | tuple hv hτ hlen _ ih =>
      rw [hτ, BC.Value.WellFormed.tuple_iff] at hw
      exact .tuple hv hτ hlen (fun i hi => ih i hi hsh hΓΓ' hnew (hw _ (List.getElem_mem _))
        (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_tuple_subset i hi)))
  | mutBorrow hv hτ hα hp _ ih =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hp.mono_ext hD hΓΓ' hw.2.1)
        (ih hsh.strict_isShared hΓΓ' hnew hw.2.2.1 Value.SatBelowMode.modeStrict)
  | @mutBorrowExists _ _ _ _ ρ _ α₀ _ γ _ _ _ _ τ''_c _ _ v_c hv hτ hm hγ hβ hc hcontent hs
      ih =>
      subst hm hv
      rw [hτ] at hw
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.mutBorrow_iff.mp hwsrc).2.2.1
      have hγ' := hΓΓ'.lftLe hγ
      refine .mutBorrowExists rfl hτ rfl hγ' (hΓΓ'.lftLe hβ) hc ?_
        (hs.mono_ext hD hΓΓ' hwsrc)
      rcases cross_newHidden hΓΓ' hnew ρ γ with heq | ⟨hstrict, ρ₀, «λ», rfl, hcross, hlam, hlamρ, hlamγ⟩
      case inl =>
        rw [heq]
        refine ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew hwc ?_
        rw [← heq]
        exact hsat.cross hγ' (fun «λ» hlam => shc_mutBorrow_eq «λ» hlam)
      case inr =>
        rw [hcross]
        have hstrictView : SharedSubtypeVT D Δ Γ' .sharedStrict v_c τ''_c := by
          rw [hstrict] at hcontent
          exact hcontent.mono_strict hD hΓΓ' hwc
        have hα : BC.LftLe Γ' (some «λ») (some α₀) := hlamγ.trans hγ'
        refine hstrictView.liftStrict Γ' (BC.ExtSubtypeMode.isShared_sharedExists _) ?_
        rw [← shc_mutBorrow_eq «λ» hα]
        exact hsat ρ₀ rfl «λ» hlam hlamρ
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      have hcur := Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 (hsh.strict_eq ▸ hcurrent)
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (hsh.strict_eq ▸ hcur)
  | cyclicMutBorrowExists hv hτ hm hα hc hcurrent =>
      -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way weakening:
      -- `BC.ExtSubtype.mono_gen` carries each step binding `X` to `⟨Γ', X, ∅⟩` only when
      -- `ρ ∉ X` (`ModeOk`), which pins do not record (a stronger context may turn a `cross`
      -- result into `shared-exists(ρ)`). Missing: the pin
      -- `pin(ext(Γ'), ∅, m, &mut α τ_p,0 τ_c,0, &mut β τ'_p τ'_c)`.
      exact .cyclicMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc sorry
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      have hcur := Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 (hsh.strict_eq ▸ hcurrent)
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (hsh.strict_eq ▸ hcur)
  | deadMutBorrowExists hv hτ hm hα hc hcurrent =>
      -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way weakening
      -- (see SharedSubtype-CyclicMutableBorrow-Exists): `ModeOk` is not recorded by pins.
      -- Missing: the pin `pin(ext(Γ'), ∅, m, &mut α τ_p,0 τ_c,0, &mut β τ'_p τ'_c)`.
      exact .deadMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc sorry
  | shrBorrow hv hτ hα hshared =>
      rw [hτ] at hw
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | deadShrBorrow hv hτ hα hshared =>
      rw [hτ] at hw
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoanExists hv hm hα hmem hshared =>
      exact .mutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoanExists hv hm hα hmem hshared =>
      exact .virtualMutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | fakeMutLoan hv hτ hα _ ih =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα)
        (ih hsh.strict_isShared hΓΓ' hnew hw.1 Value.SatBelowMode.modeStrict)
  | fakeMutLoanExists hv hτ hm hα _ ih =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoanExists hv hτ hm (hΓΓ'.lftLe hα)
        (ih BC.ExtSubtypeMode.isShared_sharedStrict hΓΓ' hnew hw.1
          Value.SatBelowMode.sharedStrict)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | shrLoan hv hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoan hv hτ (ih hsh hΓΓ' hnew hw.1
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resBorrow hv ha hb hmem hf hs =>
      have hrb := BC.Value.WellFormed.resBorrow_iff.mp (hs.wf_bwd hD hw)
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hrb.2.2.1)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowExists hv hm ha hb hmem hf hs =>
      exact .resBorrowExists hv hm (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem hf
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResBorrow hv ht hb hmem hf hc =>
      rw [ht, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hw.2.1)
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.1))
  | cyclicResBorrowExists hv ht hm hb hmem hf hc =>
      rw [ht] at hw
      exact .cyclicResBorrowExists hv ht hm (hΓΓ'.lftLe hb) hmem hf
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw))
  | activatedResBorrow hv ht hi ih =>
      rw [ht, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .activatedResBorrow hv ht (ih hsh hΓΓ' hnew (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | activatedResBorrowSkip hv hi ih =>
      exact .activatedResBorrowSkip hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resBorrowRight hτ hinner ih =>
      rw [hτ, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .resBorrowRight hτ (ih hsh hΓΓ' hnew (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) hsat)
  | resLoan hv ha hb hp hi hmem hs ih =>
      have hrl := BC.Value.WellFormed.resLoan_iff.mp (hs.wf_bwd hD hw)
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (ih hsh.strict_isShared hΓΓ' hnew hrl.2.2.2.1 Value.SatBelowMode.modeStrict) hmem
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | @resLoanExists _ _ _ v_c ρ _ _ _ τ'_c _ _ _ _ _ _ α₀ _ _ α' _ _ hv hm ha hb hp hcontent hmem
      hs ih =>
      subst hm hv
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.resLoan_iff.mp hwsrc).2.2.2.1
      have ha' := hΓΓ'.lftLe ha
      refine .resLoanExists rfl rfl ha' (hΓΓ'.lftLe hb) hp ?_ hmem (hs.mono_ext hD hΓΓ' hwsrc)
      rcases cross_newHidden hΓΓ' hnew ρ α' with heq | ⟨hstrict, ρ₀, «λ», rfl, hcross, hlam, hlamρ, hlamγ⟩
      case inl =>
        rw [heq]
        refine ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew hwc ?_
        rw [← heq]
        exact hsat.cross ha' (fun «λ» hlam => shc_resLoan_eq «λ» hlam)
      case inr =>
        rw [hcross]
        have hstrictView : SharedSubtypeVT D Δ Γ' .sharedStrict v_c τ'_c := by
          rw [hstrict] at hcontent
          exact hcontent.mono_strict hD hΓΓ' hwc
        have hα : BC.LftLe Γ' (some «λ») (some α₀) := hlamγ.trans ha'
        refine hstrictView.liftStrict Γ' (BC.ExtSubtypeMode.isShared_sharedExists _) ?_
        rw [← shc_resLoan_eq «λ» hα]
        exact hsat ρ₀ rfl «λ» hlam hlamρ
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResLoanExists hv hm hb hmem hs =>
      exact .cyclicResLoanExists hv hm (hΓΓ'.lftLe hb) hmem
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | activatedResLoan hv ht hd hp hc hi ih =>
      rw [ht, BC.Value.WellFormed.resLoan_iff] at hw
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.2.1))
        (ih hsh hΓΓ' hnew (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
          (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | ghost hv hi ih =>
      exact .ghost hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | activatedResLoanSkip hv hi ih =>
      exact .activatedResLoanSkip hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      rw [hτ, BC.Value.WellFormed.resLoan_iff] at hw
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf
        (ih hsh hΓΓ' hnew (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
          hsat)
  | box hv hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.box_iff] at hw
      exact .box hv hτ (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih =>
      exact .botEnter hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih =>
      exact .shrLoanLeft hv (ih hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | mutLoanRight hτ hinner _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .mutLoanRight hτ (hinner.mono_strict hD (LftCtx.ctxLe_kill hΓΓ' _) hw.1)
  | shrLoanRight hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoanRight hτ (ih hsh hΓΓ' hnew hw.1 hsat)
  | mutLoanRightExists hτ hm _ hs ih =>
      rw [hτ] at hw
      exact .mutLoanRightExists hτ hm (ih hsh hΓΓ' hnew (hs.wf_bwd hD hw) hsat)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowRightExists hτ hm _ hs ih =>
      rw [hτ] at hw
      exact .resBorrowRightExists hτ hm (ih hsh hΓΓ' hnew (hs.wf_bwd hD hw) hsat)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      rw [hτ] at hw
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hηs
        (fun ρ hmρ l hl => hΓΓ'.lftLe (hηρ ρ hmρ l hl)) hfield hlen
        (fun k hk hk' => ih k hk hk' hsh hΓΓ' hnew (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk')
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))
  | adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      rw [hτ] at hw
      exact .adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hsh hΓΓ' hnew (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk')
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      rw [hτ, BC.Value.WellFormed.cons_iff] at hw
      exact .cons hv hτ hlenτ hcompat hlen
        (fun k hk => ih k hk hsh hΓΓ' hnew (hw.2.2 _ (List.getElem_mem _))
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))

end BorrowCheck.LLBCA

end
