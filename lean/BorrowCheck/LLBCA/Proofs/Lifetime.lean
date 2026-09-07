module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.LLBCA.Env

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

/-- The frozen lifetimes are live, and liveness is closed under outliving. -/
def LftCtxWellFormed (Γ : LftCtx) : Prop :=
  Γ.frozen ⊆ Γ.live ∧
    ∀ α β : BC.Lifetime, LftLive Γ α →
      LftLe Γ (some α) (some β) → LftLive Γ β

/-- Context well-formedness is stated entirely in terms of `LftLive` and
    `LftLe`, both of which a two-way lifetime-context inclusion preserves, so it
    transports along `Reorg-Equiv`. -/
theorem LftCtxWellFormed.of_lftCtxLe {Γ Γ' : LftCtx}
    (hle : BC.LftCtx.Le Γ Γ') (hge : BC.LftCtx.Le Γ' Γ)
    (hwf : LftCtxWellFormed Γ) :
    LftCtxWellFormed Γ' := by
  refine ⟨fun α hα => hle.1 α (hwf.1 (hge.2.1 α hα)), ?_⟩
  intro α β hα hle'
  exact hle.1 β (hwf.2 α β (hge.1 α hα) (hge.2.2 _ _ hle'))

/-- If `β` is live and `α` outlives `β`, then `α` is live. -/
theorem LftCtxWellFormed.live_of_ge {Γ : LftCtx}
    (hwf : LftCtxWellFormed Γ) {α β : BC.Lifetime}
    (hβ : LftLive Γ β)
    (hαβ : BorrowCheck.BC.LftGe Γ (some α) (some β)) :
    LftLive Γ α :=
  hwf.2 β α hβ hαβ

/-- A live lifetime cannot be below the absent lifetime in a well-formed
    context. -/
theorem LftCtxWellFormed.not_le_none {Γ : LftCtx}
    (hwf : LftCtxWellFormed Γ) {α : BC.Lifetime}
    (hlive : BC.LftLive Γ α) (hle : BC.LftLe Γ (some α) none) :
    False := by
  let PLe := fun a b (_ : BC.LftLe Γ a b) =>
    ∀ α, a = some α → BC.LftLive Γ α → b ≠ none
  let PDead := fun a (_ : BC.LftDead Γ a) =>
    ∀ α, a = some α → ¬ BC.LftLive Γ α
  have hmain : PLe (some α) none hle := BC.LftLe.rec
    (motive_1 := PLe) (motive_2 := PDead)
    (fun {_ _} heq α ha _ => by
      subst_vars
      simp)
    (fun {_ _} _ _ _ _ => by simp)
    (fun {a b c} hab hbc ihab ihbc α ha hlive hnone => by
      cases b with
      | none => exact ihab α ha hlive rfl
      | some β =>
          have hβ : BC.LftLive Γ β :=
            hwf.2 α β hlive (by simpa [ha] using hab)
          exact ihbc β rfl hβ hnone)
    (fun {_ _} _ ihdead α ha hlive _ => ihdead α ha hlive)
    (fun {_} hnot α ha => by
      injection ha with h
      subst h
      exact hnot)
    (fun α ha => by simp at ha)
    (fun {a b} hdead hle ihdead ihle γ hγ hγlive => by
      cases a with
      | none =>
          exact (ihle γ hγ hγlive rfl).elim
      | some δ =>
          exact ihdead δ rfl
            (hwf.2 γ δ hγlive (by simpa [hγ] using hle)))
    hle
  exact hmain α rfl hlive rfl

/-- A lifetime cannot be both live and dead in a well-formed context. -/
theorem LftCtxWellFormed.not_live_of_dead {Γ : LftCtx}
    (hwf : LftCtxWellFormed Γ) {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    ¬ BC.LftLive Γ α := by
  intro hlive
  exact hwf.not_le_none hlive (.deadLe hdead)

/-- Killing an already-dead lifetime preserves context well-formedness. -/
private theorem LftCtxWellFormed.kill_dead {Γ : LftCtx}
    (hwf : LftCtxWellFormed Γ) {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    LftCtxWellFormed (Γ.kill (some α)) := by
  have hnot : ¬ BC.LftLive Γ α := hwf.not_live_of_dead hdead
  constructor
  · intro β hβ
    exact ⟨hwf.1 hβ.1, hβ.2⟩
  · intro β γ hβ hle
    let Alive : Option BC.Lifetime → Prop
      | none => False
      | some δ => BC.LftLive (Γ.kill (some α)) δ
    let PLe := fun a b (_ : BC.LftLe (Γ.kill (some α)) a b) =>
      ∀ β, a = some β → BC.LftLive (Γ.kill (some α)) β →
        Alive b
    let PDead := fun a (_ : BC.LftDead (Γ.kill (some α)) a) =>
      ∀ β, a = some β → ¬ BC.LftLive (Γ.kill (some α)) β
    have hmain : PLe (some β) (some γ) hle := BC.LftLe.rec
      (motive_1 := PLe) (motive_2 := PDead)
      (fun {_ _} heq β ha hβ => by
        subst heq
        simpa [Alive, ha] using hβ)
      (fun hmem δ ha hδ => by
        injection ha with heq
        subst heq
        simp only [Alive]
        have hleΓ : BC.LftLe Γ _ _ :=
          .assum (by simpa [BC.LftCtx.kill] using hmem)
        have hlongΓ : BC.LftLive Γ _ :=
          hwf.2 _ _ hδ.1 hleΓ
        exact ⟨hlongΓ, fun heq => hnot (heq ▸ hlongΓ)⟩)
      (fun {a b c} hab hbc ihab ihbc β ha hβ => by
        cases b with
        | none => exact False.elim (ihab β ha hβ)
        | some δ => exact ihbc δ rfl (ihab β ha hβ))
      (fun {_ _} hdead ihdead β ha hβ =>
        False.elim (ihdead β ha hβ))
      (fun {_} hnotLive β ha => by
        injection ha with heq
        subst heq
        exact hnotLive)
      (fun β ha => by simp at ha)
      (fun {a b} hdead hle ihdead ihle β ha hβ => by
        cases a with
        | none => exact ihle β ha hβ
        | some δ =>
            exact ihdead δ rfl (ihle β ha hβ))
      hle
    exact hmain β rfl hβ

/-- Killing a lifetime that is already dead is reversible as a context
    weakening. -/
theorem BC.Ctx.Le.kill_dead_reverse {Γ : LftCtx} {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    BC.Ctx.Le (Γ.kill (some α)) Γ := by
  constructor
  · intro c hc
    exact BC.LftLe.assum (by simpa [BC.LftCtx.kill] using hc)
  · intro β hnot
    by_cases heq : β = α
    · simpa [heq] using hdead
    · exact .mem (fun hlive =>
        hnot ⟨hlive, heq⟩)

def UsableSharedLifetime (Γ : LftCtx)
    (α : Option Lifetime) : Prop :=
  ∃ α₀, BC.LftLive Γ α₀ ∧ BC.LftLe Γ (some α₀) α

private theorem UsableSharedLifetime.live_some
    {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ∃ β, α = some β ∧ BC.LftLive Γ β := by
  obtain ⟨α₀, hα₀, hle⟩ := husable
  cases α with
  | none => exact (hΓ.not_le_none hα₀ hle).elim
  | some β => exact ⟨β, rfl, hΓ.2 α₀ β hα₀ hle⟩

theorem UsableSharedLifetime.not_dead
    {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ¬ BC.LftDead Γ α := by
  obtain ⟨β, rfl, hβ⟩ :=
    husable.live_some hΓ
  exact fun hdead => hΓ.not_live_of_dead hdead hβ

theorem UsableSharedLifetime.trans
    {Γ : LftCtx} {α β : Option Lifetime}
    (husable : UsableSharedLifetime Γ α)
    (hle : BC.LftLe Γ α β) :
    UsableSharedLifetime Γ β := by
  obtain ⟨α₀, hα₀, hle₀⟩ := husable
  exact ⟨α₀, hα₀, .trans hle₀ hle⟩

end BorrowCheck.LLBCA

end
