module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HiddenGrowth
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXPrep
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXExpand


@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only (round m2, w3; the P3 threading replacing the FALSE part (i) of
    `Env.TrackedUncrossable.endPhase_TODO`): **the caller carry of a step for the family `L`,
    under P3**: P3 (`Env.TrackedUncrossable`) at the source for the constant family `L` gives the
    caller kill-steps (`Env.KillCarry`) across the step and P3 at the target, for that family.
    P3 is asked at the whole family `L` (not at each sub-family): the call's body carry
    (`call_frozen_induction_step`) needs the kill-steps of the caller's whole frozen set, which
    P3 at a sub-family does not give. At the top level `Φ = fun _ => Γ.frozen` and `L = Γ.frozen`
    track nothing, so P3 holds there (`Env.TrackedUncrossable.of_untracked`). Round m50 (worker B):
    the carried P3 is P3-X (`Env.TrackedUncrossableX`, P3 at exposed borrows; P3 itself is FALSE
    after a reachable End, crate TA of `reports/bc3-w3-m27.md`). -/
def OutcomeCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Finset Lifetime) (Γ₀ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop :=
  (∀ k, Γ₀.frozen ⊆ Φ k) → Env.TrackedUncrossableX D (fun _ => L) Φ Ω →
    Env.KillCarry D Δ (fun _ => L) Φ Ξ Ω Ξ' Ω' ∧ Env.TrackedUncrossableX D (fun _ => L) Φ Ω'

theorem OutcomeCarry.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ξ Ξ₁ Ξ₂ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ₁ Ω₁) (h₂ : OutcomeCarry D Δ L Γ₀ Φ Ξ₁ Ω₁ Ξ₂ Ω₂) :
    OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ₂ Ω₂ := fun hΦ hP3 =>
  have a := h₁ hΦ hP3
  have b := h₂ hΦ a.2
  ⟨a.1.trans b.1, b.2⟩

theorem OutcomeCarry.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} (Ξ : BC.LftCtx) (Ω : Env) :
    OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ Ω := fun _ hP3 => ⟨Env.KillCarry.refl Ξ Ω, hP3⟩

/-- **A carry for a smaller family**, given that P3 for the smaller family at the source gives
    P3 for the larger one there (`hP3`). -/
theorem OutcomeCarry.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {L L' : Finset Lifetime}
    {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env}
    (h : OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ' Ω') (hL : L' ⊆ L)
    (hP3 : Env.TrackedUncrossableX D (fun _ => L') Φ Ω →
      Env.TrackedUncrossableX D (fun _ => L) Φ Ω) :
    OutcomeCarry D Δ L' Γ₀ Φ Ξ Ω Ξ' Ω' := fun hΦ hp =>
  have a := h hΦ (hP3 hp)
  ⟨a.1.mono fun _ => hL, a.2.mono (fun _ => hL) fun _ => subset_rfl⟩

/-- A carry of the family `L` and a P3 transport for it give the carry under P3. -/
theorem OutcomeCarry.of_carry {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env}
    (hk : (∀ k, Γ₀.frozen ⊆ Φ k) → Env.KillCarry D Δ (fun _ => L) Φ Ξ Ω Ξ' Ω')
    (hp : Env.TrackedUncrossableX D (fun _ => L) Φ Ω → Env.TrackedUncrossableX D (fun _ => L) Φ Ω') :
    OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ' Ω' := fun hΦ hP3 => ⟨hk hΦ, hp hP3⟩

/-- The carry of a prepared reorganization (`PreparedReorgFrameResult`'s last component) for a
    family `L` below its bound `F`. -/
theorem OutcomeCarry.of_prepared {D : BC.DeclCtx} {Δ : TyVarCtx} {L F : Finset Lifetime}
    {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env}
    (hk : ∀ L' : Nat → Finset Lifetime, (∀ k, L' k ⊆ F) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUncrossableX D L' Φ Ω →
      Env.KillCarry D Δ L' Φ Ξ Ω Ξ' Ω' ∧ Env.TrackedUncrossableX D L' Φ Ω')
    (hL : L ⊆ F) : OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ' Ω' := fun hΦ hP3 =>
  hk _ (fun _ => hL) hΦ hP3

/-- A carry for the family `L`, with frames below the current one kept, under P3. -/
theorem OutcomeCarry.of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env}
    (hk : (∀ k, Γ₀.frozen ⊆ Φ k) → Env.KillCarry D Δ (fun _ => L) Φ Ξ Ω Ξ' Ω')
    (hout : Ω'.outFrames = Ω.outFrames) : OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ' Ω' :=
  OutcomeCarry.of_carry hk fun hP3 => hP3.of_outFrames_eq hout

/-- Additional evidence about a selected execution, not a changed outcome
simulation contract. Stops carry no residual heap obligation. The last component carries the
kill-steps of the frames below the current one for the reference contexts living in `L`
(`Env.KillCarry`; `L` is the live set of the caller of a realized body, the frozen set of the
context of a call), outside the per-depth frozen sets `Φ` (`reports/bc3-hcs-design-v17.md` R5, R21:
at depth `k`, the lifetimes already there when the frames read at depth `k` became outer; the
tracked lifetimes `L \ Φ k` are the arrivals, `ExecutionStep`), for the families `Φ` above the
base frozen set `Γ₀.frozen` (every var payload is frozen there, `Env.VarFrozenAt.of_base`). -/
def OutcomeFrame (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Finset Lifetime) (Γ₀ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx) (Ω : Env) (out : Outcome) : Prop :=
  match out with
  | .outOfFuel | .abort => True
  | .state _ Ξ' Ω' =>
      FrameTransportOn L Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      OutcomeCarry D Δ L Γ₀ Φ Ξ Ω Ξ' Ω'

/-- One checking map interprets the source outcome family before instantiation;
    `Outcome.Sim` separately supplies the physical result-state map. -/
def SourceResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Φ : Nat → Finset Lifetime)
    (Γ : BC.LftCtx)
    (f_d : BC.FunDecl) (σ : BC.RenSubst) (ν₀ : SymbolicId → SymbolicId)
    (imported protectedSymbols sourceSymbols : Finset SymbolicId) (Ξs : BC.LftCtx) (Ω : Env)
    (Out : Set BC.Outcome) (out : Outcome) : Prop :=
  ∃ ρ : SymbolicId → SymbolicId,
    PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ ∧
    Outcome.Sim D Δ
      {o | SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
        (imported.image ν₀) (protectedSymbols.image ν₀) Out o} out ∧
    Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols)
      {o | SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
        (imported.image ν₀) (protectedSymbols.image ν₀) Out o} out ∧
    OutcomeFrame D Δ Γ.live Γ₀ Φ Ξs Ω out

theorem outcome_sim_mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.Sim D Δ Out out) (hs : Out ⊆ Out') :
    Outcome.Sim D Δ Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ Ω =>
      obtain ⟨hi, ν, hν, hm⟩ := h
      exact ⟨hi, ν, hν, hs hm⟩

private theorem namespace_result_mono
    {ν₀ : SymbolicId → SymbolicId} {support : Finset SymbolicId}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.NamespaceResult ν₀ support Out out) (hs : Out ⊆ Out') :
    Outcome.NamespaceResult ν₀ support Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ Ω =>
      obtain ⟨ν, hν, ha, hm⟩ := h
      exact ⟨ν, hν, ha, hs hm⟩

private theorem source_outcome_mono {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.RenSubst} {ν ρ : SymbolicId → SymbolicId}
    {F K : Finset SymbolicId} {Out Out' : Set BC.Outcome} {o : BC.Outcome}
    (h : SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K Out o) (hs : Out ⊆ Out') :
    SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K Out' o := by
  obtain ⟨p, hp, he, hw⟩ := h
  exact ⟨p, hs hp, he, hw⟩

theorem SourceResult.of_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    {ν₀ ρ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    (hρ : PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ)
    (h : Outcome.Sim D Δ Out' out)
    (hs : ∀ o ∈ Out', SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
      (imported.image ν₀) (protectedSymbols.image ν₀) Out o)
    (hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) Out' out)
    (hf : OutcomeFrame D Δ Γ.live Γ₀ Φ Ξs Ω out) :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out out := by
  exact ⟨ρ, hρ, outcome_sim_mono h hs, namespace_result_mono hn hs, hf⟩

theorem SourceResult.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out out)
    (hs : Out ⊆ Out') :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out' out := by
  obtain ⟨ρ, hρ, ho, hn, hf⟩ := h
  exact ⟨ρ, hρ, outcome_sim_mono ho (fun _ hm => source_outcome_mono hm hs),
    namespace_result_mono hn (fun _ hm => source_outcome_mono hm hs), hf⟩

theorem OutcomeFrame.prepend {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ Ξs Ξ₁ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {out : Outcome}
    (h : OutcomeFrame D Δ L Γ₀ Φ Ξ₁ Ω' out) (hf : FrameTransport Ω.outFrames Ω'.outFrames)
    (hk : OutcomeCarry D Δ L Γ₀ Φ Ξs Ω Ξ₁ Ω') :
    OutcomeFrame D Δ L Γ₀ Φ Ξs Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨(hf.toOn L).trans h.1, h.2.1, hk.trans h.2.2⟩

/-- `OutcomeFrame.prepend` after a transport renaming the initial lifetimes outside `L`. -/
theorem OutcomeFrame.prependOn {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ Ξs Ξ₁ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {out : Outcome}
    (h : OutcomeFrame D Δ L Γ₀ Φ Ξ₁ Ω' out) (hf : FrameTransportOn L Ω.outFrames Ω'.outFrames)
    (hk : OutcomeCarry D Δ L Γ₀ Φ Ξs Ω Ξ₁ Ω') :
    OutcomeFrame D Δ L Γ₀ Φ Ξs Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨hf.trans h.1, h.2.1, hk.trans h.2.2⟩

/-- A carry for a larger set of kept lifetimes is one for a smaller set, given P3 for the larger
    set from P3 for the smaller one at the source (`hP3`). -/
theorem OutcomeFrame.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {L L' : Finset Lifetime}
    {Γ₀ Ξs : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {out : Outcome} (h : OutcomeFrame D Δ L Γ₀ Φ Ξs Ω out)
    (hΓ : L' ⊆ L)
    (hP3 : Env.TrackedUncrossableX D (fun _ => L') Φ Ω →
      Env.TrackedUncrossableX D (fun _ => L) Φ Ω) : OutcomeFrame D Δ L' Γ₀ Φ Ξs Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨h.1.mono hΓ, h.2.1, h.2.2.mono hΓ hP3⟩

/-- A transport whose renaming moves only lifetimes outside the frozen lifetimes of a callee
    context moves only lifetimes outside the caller's live ones. -/
theorem FrameTransportOn.of_lift {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {A B : Env}
    (h : FrameTransportOn (liftContext Γ Ξ σ).frozen A B) : FrameTransportOn Γ.live A B :=
  h.mono fun _ hx => liftContext_caller_frozen _ _ _ hx

theorem SourceResult.prependOn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω Ω' : Env} {Out : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    {Ξ₁ : BC.LftCtx}
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξ₁ Ω' Out out)
    (hf : FrameTransportOn Γ.live Ω.outFrames Ω'.outFrames)
    (hk : OutcomeCarry D Δ Γ.live Γ₀ Φ Ξs Ω Ξ₁ Ω') :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out out := by
  obtain ⟨ρ, hρ, ho, hn, hframe⟩ := h
  exact ⟨ρ, hρ, ho, hn, hframe.prependOn hf hk⟩

theorem SourceResult.prepend {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω Ω' : Env} {Out : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    {Ξ₁ : BC.LftCtx}
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξ₁ Ω' Out out)
    (hf : FrameTransport Ω.outFrames Ω'.outFrames)
    (hk : OutcomeCarry D Δ Γ.live Γ₀ Φ Ξs Ω Ξ₁ Ω') :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out out := by
  obtain ⟨ρ, hρ, ho, hn, hframe⟩ := h
  exact ⟨ρ, hρ, ho, hn, hframe.prepend hf hk⟩

/-- Replace the carry of a prefixed outcome by one for the whole step. -/
theorem OutcomeFrame.prepend' {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ Ξs Ξ₁ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {out : Outcome}
    (h : OutcomeFrame D Δ L Γ₀ Φ Ξ₁ Ω' out) (hf : FrameTransport Ω.outFrames Ω'.outFrames)
    (hk : ∀ r Ξ Ω'', out = .state r Ξ Ω'' → OutcomeCarry D Δ L Γ₀ Φ Ξs Ω Ξ Ω'') :
    OutcomeFrame D Δ L Γ₀ Φ Ξs Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨(hf.toOn L).trans h.1, h.2.1, hk r Ξ E rfl⟩

theorem SourceResult.prepend' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs Ξ₁ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω Ω' : Env} {Out : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξ₁ Ω' Out out)
    (hf : FrameTransport Ω.outFrames Ω'.outFrames)
    (hk : ∀ r Ξ Ω'', out = .state r Ξ Ω'' → OutcomeCarry D Δ Γ.live Γ₀ Φ Ξs Ω Ξ Ω'') :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out out := by
  obtain ⟨ρ, hρ, ho, hn, hframe⟩ := h
  exact ⟨ρ, hρ, ho, hn, hframe.prepend' hf hk⟩

theorem OutcomeFrame.lift {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ₀ Ξs : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {out out' : Outcome}
    (h : OutcomeFrame D Δ L Γ₀ Φ Ξs Ω out) (hl : out.lift = some out') :
    OutcomeFrame D Δ L Γ₀ Φ Ξs Ω out' := by
  cases out with
  | outOfFuel => cases hl; trivial
  | abort => cases hl; trivial
  | state r Ξ E =>
      cases r with
      | unit => cases hl
      | «return» => cases hl; exact h
      | «break» n =>
          cases n with
          | zero => cases hl; exact h
          | succ n => cases hl; exact h
      | «continue» n =>
          cases n with
          | zero => cases hl
          | succ n => cases hl; exact h

private theorem source_outcome_lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.RenSubst} {ν ρ : SymbolicId → SymbolicId}
    {F K : Finset SymbolicId} {Out : Set BC.Outcome} {o o' : BC.Outcome}
    (h : SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K Out o)
    (hl : o.lift = some o') :
    SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K
      {q | ∃ p ∈ Out, p.lift = some q} o' := by
  obtain ⟨p, hp, hr, hw⟩ := h
  cases p with
  | state r Ξ Ω =>
      cases o with
      | state r_a Ξ_a E =>
        obtain ⟨hr, hΞ, hE⟩ := hr
        subst r_a
        subst Ξ_a
        have hstate (r' : BC.Result)
            (hr : (BC.Outcome.state r Ξ Ω).lift = some (.state r' Ξ Ω))
            (hE' : BC.Env.LayoutEquivalent D E
              (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
            SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K
              {q | ∃ p ∈ Out, p.lift = some q}
              (.state r' (liftContext Γ Ξ σ.applyLft) E) := by
          refine ⟨.state r' Ξ Ω, ⟨.state r Ξ Ω, hp, hr⟩, ⟨rfl, rfl, .inl hE'⟩, ?_⟩
          intro r'' Ξ' Ω' he
          cases he
          exact hw r Ξ Ω rfl
        cases r with
        | unit => cases hl
        | «return» =>
            cases hl
            exact hstate .return rfl (hE.resolve_right fun h => nomatch h.1)
        | «break» n =>
            cases n with
            | zero =>
                cases hl
                exact hstate .unit rfl (hE.resolve_right fun h => nomatch h.1)
            | succ n =>
                cases hl
                exact hstate (.break n) rfl (hE.resolve_right fun h => nomatch h.1)
        | «continue» n =>
            cases n with
            | zero => cases hl
            | succ n =>
                cases hl
                exact hstate (.continue n) rfl (hE.resolve_right fun h => nomatch h.1)

private theorem namespace_result_lift
    {ν₀ : SymbolicId → SymbolicId} {support : Finset SymbolicId}
    {Out : Set BC.Outcome} {out out' : Outcome}
    (h : Outcome.NamespaceResult ν₀ support Out out) (hl : out.lift = some out') :
    Outcome.NamespaceResult ν₀ support {q | ∃ p ∈ Out, p.lift = some q} out' := by
  cases out with
  | outOfFuel => cases hl; trivial
  | abort => cases hl; trivial
  | state r Ξ Ω =>
      obtain ⟨ν, hν, ha, hm⟩ := h
      cases r with
      | unit => cases hl
      | «return» =>
          cases hl
          exact ⟨ν, hν, ha, _, hm, rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              cases hl
              exact ⟨ν, hν, ha, _, hm, rfl⟩
          | succ n =>
              cases hl
              exact ⟨ν, hν, ha, _, hm, rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases hl
          | succ n =>
              cases hl
              exact ⟨ν, hν, ha, _, hm, rfl⟩

theorem SourceResult.lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω : Env} {Out : Set BC.Outcome} {out out' : Outcome}
    {ν₀ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω Out out)
    (hl : out.lift = some out') :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ξs Ω
      {q | ∃ p ∈ Out, p.lift = some q} out' := by
  obtain ⟨ρ, hρ, ho, hn, hf⟩ := h
  refine ⟨ρ, hρ, outcome_sim_mono (ho.lift hl) ?_,
    namespace_result_mono (namespace_result_lift hn hl) ?_, hf.lift hl⟩
  · intro o ho
    obtain ⟨p, hp, hlift⟩ := ho
    exact source_outcome_lift hp hlift
  · intro o ho
    obtain ⟨p, hp, hlift⟩ := ho
    exact source_outcome_lift hp hlift

theorem source_state_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {Ω : Env} {Ω_s : BC.Env}
    {ν₀ ν ρ : SymbolicId → SymbolicId} {imported protectedSymbols sourceSymbols : Finset SymbolicId}
    {r : BC.Result} {Out : Set BC.Outcome}
    (hρ : PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ)
    (hν : Function.Injective ν)
    (ha : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hp : PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀)
      (Ω_s.substSymbolicIds ρ))
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (hb : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbolicIds ν)
      (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s.substSymbolicIds ρ)))
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hm : BC.Outcome.state r Ξ Ω_s ∈ Out)
    (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols
      (liftContext Γ Ξ σ.applyLft) Ω Out (.state r (liftContext Γ Ξ σ.applyLft) Ω) := by
  have ho : SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
      (imported.image ν₀) (protectedSymbols.image ν₀) Out
      (.state r (liftContext Γ Ξ σ.applyLft) (Ω.toBCWithSymbolicIds ν)) := by
    refine ⟨.state r Ξ Ω_s, hm, ?_, ?_⟩
    · exact ⟨rfl, rfl, .inl hb⟩
    · intro r' Ξ' Ω' hstate
      cases hstate
      exact ⟨hs, hw, hp⟩
  exact ⟨ρ, hρ, ⟨hi, ν, hν, ho⟩, ⟨ν, hν, ha, ho⟩, (FrameTransport.refl _).toOn _, hv,
    OutcomeCarry.refl _ Ω⟩

theorem prepareCheckingMap_prepared {F K : Finset SymbolicId} (h : Disjoint K F) :
    PreparedCheckingMap F K (prepareCheckingMap F K) := by
  have hbound : ∀ s ∈ F ∪ K, s.id ≤ (F ∪ K).sup (fun a => a.id) := by
    intro s hs
    exact Finset.le_sup (f := fun a => a.id) hs
  refine ⟨?_, ?_, ?_⟩
  · intro s t he
    by_cases hs : s ∈ K
    · by_cases ht : t ∈ K
      · simpa only [prepareCheckingMap, if_pos hs, if_pos ht] using he
      · have hb := hbound s (Finset.mem_union_right F hs)
        have heid := congrArg BC.SymbolicId.id he
        simp only [prepareCheckingMap, if_pos hs, if_neg ht] at heid
        omega
    · by_cases ht : t ∈ K
      · have hb := hbound t (Finset.mem_union_right F ht)
        have heid := congrArg BC.SymbolicId.id he
        simp only [prepareCheckingMap, if_pos ht, if_neg hs] at heid
        omega
      · have heid := congrArg BC.SymbolicId.id he
        simp only [prepareCheckingMap, if_neg hs, if_neg ht] at heid
        have hid : s.id = t.id := by omega
        cases s with
        | mk a =>
          cases t with
          | mk b => exact congrArg BC.SymbolicId.mk hid
  · intro s hs
    simp only [prepareCheckingMap, if_pos hs]
  · intro s hs
    by_cases hk : s ∈ K
    · simp only [prepareCheckingMap, if_pos hk] at hs
      exact Finset.disjoint_left.mp h hk hs
    · have hb := hbound (prepareCheckingMap F K s) (Finset.mem_union_left K hs)
      simp only [prepareCheckingMap, if_neg hk] at hb
      omega

theorem preparedCheckingMap_env {F K : Finset SymbolicId} {ρ : SymbolicId → SymbolicId}
    {Ω : BC.Env} (hρ : PreparedCheckingMap F K ρ) (hΩ : Ω.symbolicIds ⊆ K) :
    Ω.substSymbolicIds ρ = Ω := by
  calc
    Ω.substSymbolicIds ρ = Ω.substSymbolicIds id :=
      Ω.substSymbolicIds_congr (fun s hs => hρ.2.1 s (hΩ hs))
    _ = Ω := BC.Env.substSymbolicIds_id Ω

theorem SourceOutcome.sequence_exit {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.RenSubst} {Out : Set BC.Outcome}
    {cont : BC.Outcome → Set BC.Outcome} {o : BC.Outcome}
    (h : SourceOutcome D f_d Γ σ Out o)
    (hn : ∀ Ξ Ω, o ≠ .state .unit Ξ Ω)
    (hstop : ∀ p ∈ Out, (∀ Ξ Ω, p ≠ .state .unit Ξ Ω) → cont p = {p}) :
    SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out, q ∈ cont p} o := by
  obtain ⟨p, hp, he, hw⟩ := h
  refine ⟨p, ⟨p, hp, ?_⟩, he, hw⟩
  rw [hstop p hp (fun Ξ Ω hp => hn _ _ (by simpa only [hp, substOutcome] using he))]
  rfl

end BorrowCheck.LLBCA.Call
