module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InitsKept

@[expose] public section

open scoped Classical

namespace BorrowCheck

namespace BC

/-- The premises and conclusion data of one BC `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  NoOutliveFrozen Γ Alpha ∧
  Endable D Δ (Γ.killSet Alpha) Ω ∧
  Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω' ∧
  Γ' = Γ.endLifetimes Alpha

end BC

namespace LLBCA

/-- The premises and conclusion data of one LLBCα `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  BC.NoOutliveFrozen Γ Alpha ∧
  Endable D Δ (Γ.killSet Alpha) Ω ∧
  Γ' = Γ.killSet Alpha ∧
  ∃ Ωe,
    ReorgEnd D Δ (Γ.killSet Alpha) Ω Ωe ∧
    Ωe.noLifetimeFor (Γ.killSet Alpha) ∧
    Env.EndLifetimes D (Γ.killSet Alpha) Ωe Ω'

theorem BC.LftCtx.dead_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} (hα : α ∈ Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  exact BorrowCheck.BC.LftDead.killSet_mem Γ hα

theorem BC.NoOutliveFrozen.predecessor_not_seed
    {Γ : BC.LftCtx} {c : BC.LftConstraint}
    (hfrozen : Γ.frozen = ∅) (hc : c ∈ Γ.constraints)
    (hne : c.shorter ≠ c.longer) :
    BC.NoOutliveFrozen Γ {c.longer} ∧ BC.LftLive Γ c.shorter ∧
      BC.LftDead (Γ.killSet {c.longer}) (some c.shorter) ∧
      c.shorter ∉ ({c.longer} : Finset Lifetime) := by
  refine ⟨?_, (Γ.liveValid c hc).1, ?_, ?_⟩
  · rintro ⟨α, hα, hd⟩
    simp [hfrozen] at hα
  · exact .mem (fun hlive =>
      (Finset.mem_filter.mp hlive).2
        ⟨c.longer, Finset.mem_singleton_self c.longer, .assum hc⟩)
  · simpa only [Finset.mem_singleton] using hne

theorem LftCtxWellFormed.endLifetimesCtx
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) (Γ.killSet Alpha) :=
  BorrowCheck.BC.EndCtx.refl (Γ.killSet Alpha)
/-! ### Dying targets and the framing rule

A target whose `inits_kept` clause checks a dying lifetime lies in the current frame, in an
outer anonymous binding, or off the kept paths of an outer named binding (the framing rule,
`doc/Proofs/llbca.typ`, § Environments): frozen and hidden lifetimes survive the killing. -/

/-- A frozen lifetime survives `kill(Γ, Α)`, and so does a hidden one: neither dies. -/
private theorem Env.not_dying_of_frozen_or_hidden {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α₀ : Lifetime} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀) (h : α₀ ∈ Γ.frozen ∨ α₀ ∈ Γ.hidden) : False := by
  rcases h with hf | hh
  · exact hα₀ (hgroup.frozen_live hf)
  · exact hα₀ (hhk α₀ hh)

/-- The binding read by an `EnvRead` outside the current frame. -/
private theorem Env.outer_binding_of_envRead {Ω : Env} {π : Path} {w : Value}
    (hread : EnvRead Ω π w) (hout : ¬ π.pos < Ω.curFrame.bindings.length) :
    ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧ (b, root) ∈ Ω.outFrames.bindings ∧
      Ω.lookup π.pos = some root ∧ Read root π.projs w := by
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      refine ⟨b, root, hget, ?_, hlook, hinner⟩
      have hget' := hget
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)] at hget'
      rw [Ω.outFrames_bindings]
      exact List.mem_of_getElem? hget'

/-- An initial lifetime kept (`inits_kept`) along a kept path of an outer named binding is
    frozen or hidden. -/
private theorem Env.frozen_or_hidden_of_keptPath {Γ : LftCtx} {Ω : Env} {x : String}
    {pos : Nat} {root w : Value} {P : PathElems} {α₀ : Lifetime}
    (hkept : Env.OuterFramesInitsKept Γ Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hmem : (.named x, root) ∈ Ω.outFrames.bindings) (hlook : Ω.lookup pos = some root)
    (hp : Value.KeptPath root P w)
    (hα₀ : ∀ Y, w.InitsKept Γ.toLftCtx Y → α₀ ∈ Γ.frozen ∪ Y) :
    α₀ ∈ Γ.frozen ∨ α₀ ∈ Γ.hidden := by
  obtain ⟨Y, hY, hsub⟩ := (hkept x root hmem).keptPath hp
  rcases Finset.mem_union.mp (hα₀ Y hY) with hf | hy
  · exact Or.inl hf
  · refine Or.inr ?_
    rcases Finset.mem_union.mp (hsub hy) with hX | hl
    · exact (Finset.mem_sdiff.mp hX).1
    · exact (hhw.2.read (π := ⟨pos, []⟩) (.base hlook (.base rfl rfl))).2 hl

/-- **B1, dying mutable borrows.** A mutable borrow whose initial lifetime dies is in the current frame, in an
    outer anonymous binding, or in an outer named binding off the descent of `inits_kept`
    (strictly below a `var`, `⊥`, virtual mutable loan, cyclic mutable borrow or cyclic
    reserved loan entry, `Read.keptPath_or_unkept`). -/
theorem Env.dyingTarget_cases_mutBorrow {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hkept : Env.OuterFramesInitsKept Γ Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀) :
    π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) := by
  by_cases hlt : π.pos < Ω.curFrame.bindings.length
  · exact Or.inl hlt
  · obtain ⟨b, root, hget, hmem, hlook, -⟩ := Env.outer_binding_of_envRead hread hlt
    refine Or.inr ⟨b, root, hget, ?_⟩
    cases b with
    | anon => exact Or.inl rfl
    | named x =>
        refine Or.inr (fun hp => ?_)
        exact Env.not_dying_of_frozen_or_hidden hgroup hhk hα₀
          (Env.frozen_or_hidden_of_keptPath hkept hhw hmem hlook hp
            (fun _ hY => hY.mutBorrow_inv.1))

/-- **B1, dying mutable loans** (`Env.dyingTarget_cases_mutBorrow` for loans). -/
theorem Env.dyingTarget_cases_mutLoan {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hkept : Env.OuterFramesInitsKept Γ Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀) :
    π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs (.mutLoan vis ℓ α₀ α τ_f τs)) := by
  by_cases hlt : π.pos < Ω.curFrame.bindings.length
  · exact Or.inl hlt
  · obtain ⟨b, root, hget, hmem, hlook, -⟩ := Env.outer_binding_of_envRead hread hlt
    refine Or.inr ⟨b, root, hget, ?_⟩
    cases b with
    | anon => exact Or.inl rfl
    | named x =>
        refine Or.inr (fun hp => ?_)
        exact Env.not_dying_of_frozen_or_hidden hgroup hhk hα₀
          (Env.frozen_or_hidden_of_keptPath hkept hhw hmem hlook hp
            (fun _ hY => hY.mutLoan_inv))

/-- The position of a target classified by `Env.dyingTarget_cases_*` is a framing-rule write
    position: off the kept path, the read crosses an entry `inits_kept` does not descend into
    (`Read.keptPath_or_unkept`). -/
theorem Env.framingWritePos_of_dyingCases {Ω : Env} {π : Path} {target : Value}
    (hread : EnvRead Ω π target)
    (hcases : π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs target)) :
    Env.FramingWritePos Ω π := by
  rcases hcases with hcur | ⟨b, root, hget, hb⟩
  · exact Or.inl hcur
  · refine Or.inr ⟨b, root, hget, ?_⟩
    rcases hb with hanon | hnk
    · exact Or.inl hanon
    · cases hread with
      | @base root' hlook hinner =>
          have hlook' : Ω.lookup π.pos = some root := by
            simp only [Env.lookup, hget, Option.map_some]
          rw [hlook'] at hlook
          injection hlook with hroot
          subst root'
          rcases Read.keptPath_or_unkept hinner with hk | ⟨Q, R, e, u, c, hP, hk, hu, -⟩
          · exact absurd hk hnk
          · exact Or.inr ⟨Q, R, e, u, c, hP, hk, hu⟩

/-- `Env.ListsIn.write_kept`, together with the lists of the written value. -/
theorem Env.ListsIn.write_kept_lists {H : Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {old new : Value} (h : Env.ListsIn H Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hk : Value.ListsKept old new) :
    Env.ListsIn H Ω' ∧ new.hiddenLists ⊆ Ω.hiddenLists :=
  ⟨h.write_kept hr hw hk, (hk (h.read hr).1).2.trans hr.hiddenLists_subset⟩

/-- **The dying-target dichotomy** for an arbitrary target whose `inits_kept` clause checks
    the dying `α₀`: the target lies in the current frame, in an outer anonymous binding, or off
    the kept path of an outer named binding. -/
theorem Env.dyingTarget_cases {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {π : Path} {w : Value} {α₀ : Lifetime}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hkept : Env.OuterFramesInitsKept Γ Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hread : EnvRead Ω π w)
    (hw : ∀ Y, w.InitsKept Γ.toLftCtx Y → α₀ ∈ Γ.frozen ∪ Y)
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀) :
    π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs w) := by
  by_cases hlt : π.pos < Ω.curFrame.bindings.length
  · exact Or.inl hlt
  · obtain ⟨b, root, hget, hmem, hlook, -⟩ := Env.outer_binding_of_envRead hread hlt
    refine Or.inr ⟨b, root, hget, ?_⟩
    cases b with
    | anon => exact Or.inl rfl
    | named x =>
        refine Or.inr (fun hp => ?_)
        exact Env.not_dying_of_frozen_or_hidden hgroup hhk hα₀
          (Env.frozen_or_hidden_of_keptPath hkept hhw hmem hlook hp hw)

/-- The dichotomy of `Env.dyingTarget_cases` at a framing-rule write position. -/
theorem Env.FramingWritePos.dyingCases {Ω : Env} {π : Path} {w : Value}
    (hpos : Env.FramingWritePos Ω π) :
    π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs w) := by
  rcases hpos with hcur | ⟨b, root, hget, hb⟩
  · exact Or.inl hcur
  · refine Or.inr ⟨b, root, hget, ?_⟩
    rcases hb with hanon | ⟨Q, R, e, u, c, hP, hk, hu⟩
    · exact Or.inl hanon
    · refine Or.inr (fun hp => ?_)
      rw [hP] at hp
      exact hp.not_unkept hk.read hu

theorem Env.framingWritePos_of_dying {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {π : Path} {w : Value} {α₀ : Lifetime}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hkept : Env.OuterFramesInitsKept Γ Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hread : EnvRead Ω π w)
    (hw : ∀ Y, w.InitsKept Γ.toLftCtx Y → α₀ ∈ Γ.frozen ∪ Y)
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀) :
    Env.FramingWritePos Ω π :=
  Env.framingWritePos_of_dyingCases hread
    (Env.dyingTarget_cases hgroup hhk hkept hhw hread hw hα₀)

/-- **The framing rule and `Env.OuterCycleTargetsUnkept` across two writes at dying
    places** (a give-back, the activation of a reservation): each place holds a target whose
    `inits_kept` clause checks a dying lifetime, the first written value lists nothing, and
    the second lists only lists of `Ω`. -/
theorem Env.dying₂_framing {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    {π₁ π₂ : Path} {w₁ w₂ n₁ n₂ : Value} {a₁ a₂ : Lifetime}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hview : Env.OuterFramesViewFrozen Γ Ω) (hkept : Env.OuterFramesInitsKept Γ Ω)
    (hcyc : Env.OuterCycleTargetsUnkept Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hr₁ : EnvRead Ω π₁ w₁) (hc₁ : ∀ Y, w₁.InitsKept Γ.toLftCtx Y → a₁ ∈ Γ.frozen ∪ Y)
    (hd₁ : ¬ BC.LftLive (Γ.killSet Alpha) a₁)
    (hW₁ : EnvWrite Ω π₁ n₁ Ω₁) (hn₁ : n₁.hiddenLists = ∅)
    (hr₂ : EnvRead Ω₁ π₂ w₂) (hc₂ : ∀ Y, w₂.InitsKept Γ.toLftCtx Y → a₂ ∈ Γ.frozen ∪ Y)
    (hd₂ : ¬ BC.LftLive (Γ.killSet Alpha) a₂)
    (hW₂ : EnvWrite Ω₁ π₂ n₂ Ω₂) (hn₂ : n₂.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ Ω₂ ∧ Env.OuterFramesInitsKept Γ Ω₂ ∧
      Env.OuterCycleTargetsUnkept Ω₂ := by
  have hpos₁ : Env.FramingWritePos Ω π₁ :=
    Env.framingWritePos_of_dying hgroup hhk hkept hhw hr₁ hc₁ hd₁
  have hkept₁ : Env.OuterFramesInitsKept Γ Ω₁ :=
    hkept.envWrite_framing hW₁ (by rw [hn₁]; exact Finset.empty_subset _) hpos₁
  have hhw₁ : Env.HiddenListsWf Γ Ω₁ := ⟨hhw.1, hhw.2.write_empty hW₁ hn₁⟩
  have hpos₂ : Env.FramingWritePos Ω₁ π₂ :=
    Env.framingWritePos_of_dying hgroup hhk hkept₁ hhw₁ hr₂ hc₂ hd₂
  have hlists : Ω₂.hiddenLists ⊆ Ω.hiddenLists := by
    intro η hη
    rcases Finset.mem_union.mp (hW₂.hiddenLists_subset hη) with h | h
    · rcases Finset.mem_union.mp (hW₁.hiddenLists_subset h) with h' | h'
      · exact h'
      · rw [hn₁] at h'
        exact absurd h' (Finset.notMem_empty _)
    · exact hn₂ h
  exact ⟨hview.envWrite₂_framing hW₁ hpos₁ hW₂ hpos₂ hlists,
    hkept.envWrite₂_framing hW₁ hpos₁ hW₂ hpos₂ hlists,
    (hcyc.envWrite_framing hW₁ hpos₁).envWrite_framing hW₂ hpos₂⟩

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
