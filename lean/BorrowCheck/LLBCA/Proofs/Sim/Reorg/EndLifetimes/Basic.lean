module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Place

@[expose] public section

namespace BorrowCheck

namespace BC

/-- The premises and conclusion data of one BC `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  IsEndableLftGroup Γ Alpha ∧
  Endable D Δ Γ Alpha Ω ∧
  Env.EndLifetimes D Alpha Ω Ω' ∧
  Γ' = Γ.endLifetimes Alpha

end BC

namespace LLBCA

/-- The premises and conclusion data of one LLBCα `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : BC.LftCtx) (Ω' : Env) : Prop :=
  BC.IsEndableLftGroup Γ Alpha ∧
  Endable D Δ Γ Alpha Ω ∧
  Γ' = Γ.endLifetimes Alpha ∧
  ∃ Ωe,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ωe ∧
    Ωe.noLifetimeFor Alpha ∧
    Env.EndLifetimes D Alpha Ωe Ω'

theorem BC.IsEndableLftGroup.killSet_wellFormed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.killSet Alpha) := by
  constructor
  · intro α hα
    exact ⟨hwf.1 hα.1, hα.2⟩
  · intro α β hα hle
    let Alive : Option Lifetime → Prop
      | none => False
      | some δ => BC.LftLive (Γ.killSet Alpha) δ
    let PLe := fun a b (_ : BC.LftLe (Γ.killSet Alpha) a b) =>
      Alive a → Alive b
    let PDead := fun a (_ : BC.LftDead (Γ.killSet Alpha) a) =>
      ¬ Alive a
    have hmain : PLe (some α) (some β) hle := BC.LftLe.rec
      (motive_1 := PLe) (motive_2 := PDead)
      (fun heq ha => by simpa [Alive, heq] using ha)
      (fun {a b} hmem ha => by
        simp only [Alive] at ha ⊢
        have hleΓ : BC.LftLe Γ (some a) (some b) :=
          .assum (by simpa [BC.LftCtx.killSet] using hmem)
        have hbΓ : BC.LftLive Γ b :=
          hwf.2 a b ha.1 hleΓ
        have hbAlpha : b ∉ Alpha := by
          intro hb
          rcases hgroup.2.2 b hb a hleΓ with hdead | haAlpha
          · exact (hwf.not_live_of_dead hdead) ha.1
          · exact ha.2 haAlpha
        exact ⟨hbΓ, hbAlpha⟩)
      (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
      (fun _ ihdead ha => (ihdead ha).elim)
      (fun hnot ha => hnot ha)
      (fun h => h)
      (fun _ _ ihdead ihle ha => ihdead (ihle ha))
      hle
    exact hmain hα

theorem BC.LftCtx.dead_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} (hα : α ∈ Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  exact BC.LftDead.mem (fun hlive => hlive.2 hα)

theorem BC.IsEndableLftGroup.mem_of_dead_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ)
    {α : Lifetime} (hα : BC.LftLive Γ α)
    (hdead : BC.LftDead (Γ.killSet Alpha) α) :
    α ∈ Alpha := by
  by_contra hmem
  have hα' : BC.LftLive (Γ.killSet Alpha) α := by
    exact ⟨hα, hmem⟩
  exact (BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf).not_live_of_dead
    hdead hα'

theorem LftCtxWellFormed.endLifetimesCtx
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hwf : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) Alpha := by
  let Γ' := Γ.endLifetimes Alpha
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf
  have hmapLe : ∀ {a b},
      BC.LftLe (Γ.killSet Alpha) a b →
      BC.LftLe Γ' (BC.endLifetime Alpha a)
        (BC.endLifetime Alpha b) := by
    intro a b hle
    exact BC.LftLe.rec
      (motive_1 := fun a b _ =>
        BC.LftLe Γ' (BC.endLifetime Alpha a)
          (BC.endLifetime Alpha b))
      (motive_2 := fun a _ =>
        BC.LftDead Γ' (BC.endLifetime Alpha a))
      (fun heq =>
        BC.LftLe.refl
          (congrArg (BC.endLifetime Alpha) heq))
      (fun {α β} hc => by
        have hcΓ : (⟨α, β⟩ : BC.LftConstraint) ∈
            Γ.constraints := by
          simpa [BC.LftCtx.killSet] using hc
        by_cases hα : α ∈ Alpha
        · simp only [BC.endLifetime, BC.LftMem,
            hα, ↓reduceIte]
          exact BC.LftLe.deadLe BC.LftDead.empty
        · by_cases hβ : β ∈ Alpha
          · have hnot : ¬ BC.LftLive (Γ.killSet Alpha) α := by
              intro hαlive
              have hβlive : BC.LftLive
                  (Γ.killSet Alpha) β :=
                hkillWf.2 α β hαlive (.assum hc)
              exact hβlive.2 hβ
            have hdead : BC.LftDead Γ' (some α) := by
              apply BC.LftDead.mem
              intro hαlive
              exact hnot ⟨hαlive.1, hαlive.2⟩
            simpa [BC.endLifetime, BC.LftMem,
              hα, hβ] using
              (BC.LftLe.deadLe hdead :
                BC.LftLe Γ' (some α) none)
          · simp only [BC.endLifetime, BC.LftMem,
              hα, hβ, ↓reduceIte]
            exact BC.LftLe.assum (by
              simp only [Γ', BC.LftCtx.endLifetimes,
                Set.mem_sdiff, BC.LftConstraint.mentions]
              exact ⟨hcΓ, by simp [hα, hβ]⟩))
      (fun _ _ ih₀ ih₁ => BC.LftLe.trans ih₀ ih₁)
      (fun _ ihdead => BC.LftLe.deadLe ihdead)
      (fun {α} hnot => by
        by_cases hα : α ∈ Alpha
        · simpa [BC.endLifetime, BC.LftMem, hα] using
            (BC.LftDead.empty : BC.LftDead Γ' none)
        · simp only [BC.endLifetime, BC.LftMem,
            hα, ↓reduceIte]
          apply BC.LftDead.mem
          intro hlive
          exact hnot ⟨hlive.1, hlive.2⟩)
      BC.LftDead.empty
      (fun _ _ ihdead ihle =>
        BC.LftDead.leDead ihdead ihle)
      hle
  have hmapDead : ∀ {a},
      BC.LftDead (Γ.killSet Alpha) a →
      BC.LftDead Γ' (BC.endLifetime Alpha a) := by
    intro a hdead
    exact BC.LftDead.rec
      (motive_1 := fun a b _ =>
        BC.LftLe Γ' (BC.endLifetime Alpha a)
          (BC.endLifetime Alpha b))
      (motive_2 := fun a _ =>
        BC.LftDead Γ' (BC.endLifetime Alpha a))
      (fun heq =>
        BC.LftLe.refl
          (congrArg (BC.endLifetime Alpha) heq))
      (fun {α β} hc => hmapLe (.assum hc))
      (fun _ _ ih₀ ih₁ => BC.LftLe.trans ih₀ ih₁)
      (fun _ ihdead => BC.LftLe.deadLe ihdead)
      (fun {α} hnot => by
        by_cases hα : α ∈ Alpha
        · simpa [BC.endLifetime, BC.LftMem, hα] using
            (BC.LftDead.empty : BC.LftDead Γ' none)
        · simp only [BC.endLifetime, BC.LftMem,
            hα, ↓reduceIte]
          apply BC.LftDead.mem
          intro hlive
          exact hnot ⟨hlive.1, hlive.2⟩)
      BC.LftDead.empty
      (fun _ _ ihdead ihle =>
        BC.LftDead.leDead ihdead ihle)
      hdead
  exact ⟨hmapLe, hmapDead⟩
/-! ### The frame dichotomy

A binding that is not in the current frame is constrained by the *outer frames
are frozen* invariant (`doc/Proofs/llbca.typ`, § Environments): every lifetime it
mentions is `∅` or in `Γ.frozen`. `IsEndableLftGroup Γ Α` keeps `Α` disjoint from
`Γ.frozen`, so a value mentioning a *concrete* lifetime of `Α` can only sit in
the current frame — which is exactly where the reference's own `endable(D, Δ, Γ,
Α, Ω)` looks (§ Reorganizations). Nothing outside the current frame ever has to
be given back or modified while `Α` is ended. -/

/-- A binding position that is *not* in the current frame holds a value all of
    whose lifetimes are `∅` or frozen. -/
theorem Env.frozenLifetimes_of_not_curFrame {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : TypedBinder} {v : Value}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v))
    (hout : ¬ i < Ω.curFrame.bindings.length) :
    Value.FrozenLifetimes Γ v := by
  rw [Ω.bindings_eq_curFrame_append,
    List.getElem?_append_right (by omega)] at hget
  refine (hfrozen (b, v) ?_).1
  rw [Ω.outFrames_bindings]
  exact List.mem_of_getElem? hget

/-- The read form of `Env.frozenLifetimes_of_not_curFrame`: frozen-ness travels
    down a read, because `Value.AllValidLifetimes.read` is generic in the
    lifetime context and therefore applies at `{ Γ with live := Γ.frozen }`. -/
theorem Env.frozenLifetimes_of_envRead_not_curFrame {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π v)
    (hout : ¬ π.pos < Ω.curFrame.bindings.length) :
    Value.FrozenLifetimes Γ v := by
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      exact Value.AllValidLifetimes.read
        (Env.frozenLifetimes_of_not_curFrame hfrozen hget hout) hinner

/-- **A read of a mutable borrow whose initial lifetime is a concrete member of
    `Α` lands in the current frame.** The borrow mentions `α₀ ∈ Α`, and
    `IsEndableLftGroup` gives `α₀ ∉ Γ.frozen`, so the *outer frames are frozen*
    invariant rules the outer frames out. -/
theorem Env.lt_curFrame_of_envRead_mutBorrow {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha) :
    π.pos < Ω.curFrame.bindings.length := by
  by_contra hout
  have h :=
    Env.frozenLifetimes_of_envRead_not_curFrame hfrozen hread hout
  simp only [Value.FrozenLifetimes, Value.AllValidLifetimes,
    BC.LftLive] at h
  exact hgroup.2.1 α₀ hα₀ h.1

/-- The mutable-loan counterpart of `Env.lt_curFrame_of_envRead_mutBorrow`. -/
theorem Env.lt_curFrame_of_envRead_mutLoan {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hα₀ : α₀ ∈ Alpha) :
    π.pos < Ω.curFrame.bindings.length := by
  by_contra hout
  have h :=
    Env.frozenLifetimes_of_envRead_not_curFrame hfrozen hread hout
  simp only [Value.FrozenLifetimes, Value.AllValidLifetimes,
    BC.LftLive] at h
  exact hgroup.2.1 α₀ hα₀ h.1

/-- **A reorganization write inside the current frame cannot disturb the outer
    frames.** The frame dichotomy sends every give-back to the current frame, so
    this is the cheap half of the *outer frames are frozen* obligation: nothing
    has to be proved about the value written back. -/
theorem Env.OuterFramesFrozen.envWrite_of_lt {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesFrozen Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : π.pos < Ω.curFrame.bindings.length) :
    Env.OuterFramesFrozen Γ Ω' := by
  cases hwrite with
  | base _ _ hΩ =>
      subst hΩ
      exact h.update_of_lt hlt

theorem EnvRead.write_exists
    {Ω : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) :
    ∃ Ω', EnvWrite Ω π new Ω' := by
  cases hread with
  | base hlook hread =>
      obtain ⟨out, hwrite⟩ := read_write_exists hread new
      exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩

end LLBCA

end BorrowCheck

end
