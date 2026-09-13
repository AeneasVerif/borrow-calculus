module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Loop

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Additional evidence about a selected execution, not a changed outcome
simulation contract. Stops carry no residual heap obligation. -/
def OutcomeFrame (Γ₀ : BC.LftCtx) (Ω : Env) (out : Outcome) : Prop :=
  match out with
  | .outOfFuel | .abort => True
  | .state _ _ Ω' =>
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀

def SourceResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : BC.LftCtx)
    (f_d : BC.FunDecl) (σ : BC.Subst) (Ω : Env)
    (Out : Set BC.Outcome) (out : Outcome) : Prop :=
  Outcome.Sim D Δ {o | SourceOutcome D f_d Γ σ Out o} out ∧ OutcomeFrame Γ₀ Ω out

theorem outcome_sim_mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.Sim D Δ Out out) (hs : Out ⊆ Out') :
    Outcome.Sim D Δ Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => exact hs h
  | state r Ξ Ω => exact ⟨h.1, h.2.1, hs h.2.2⟩

theorem SourceResult.of_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.Sim D Δ Out' out)
    (hs : ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o)
    (hf : OutcomeFrame Γ₀ Ω out) :
    SourceResult D Δ Γ₀ Γ f_d σ Ω Out out :=
  ⟨outcome_sim_mono h hs, hf⟩

theorem SourceResult.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : SourceResult D Δ Γ₀ Γ f_d σ Ω Out out) (hs : Out ⊆ Out') :
    SourceResult D Δ Γ₀ Γ f_d σ Ω Out' out :=
  ⟨outcome_sim_mono h.1 (fun _ hm => hm.mono hs), h.2⟩

theorem OutcomeFrame.prepend {Γ₀ : BC.LftCtx} {Ω Ω' : Env} {out : Outcome}
    (h : OutcomeFrame Γ₀ Ω' out) (hf : FrameTransport Ω.outFrames Ω'.outFrames) :
    OutcomeFrame Γ₀ Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨hf.trans h.1, h.2⟩

theorem SourceResult.prepend {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω Ω' : Env} {Out : Set BC.Outcome} {out : Outcome}
    (h : SourceResult D Δ Γ₀ Γ f_d σ Ω' Out out)
    (hf : FrameTransport Ω.outFrames Ω'.outFrames) :
    SourceResult D Δ Γ₀ Γ f_d σ Ω Out out :=
  ⟨h.1, h.2.prepend hf⟩

theorem OutcomeFrame.lift {Γ₀ : BC.LftCtx} {Ω : Env} {out out' : Outcome}
    (h : OutcomeFrame Γ₀ Ω out) (hl : out.lift = some out') :
    OutcomeFrame Γ₀ Ω out' := by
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

theorem SourceResult.lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out : Set BC.Outcome} {out out' : Outcome}
    (h : SourceResult D Δ Γ₀ Γ f_d σ Ω Out out) (hl : out.lift = some out') :
    SourceResult D Δ Γ₀ Γ f_d σ Ω {q | ∃ p ∈ Out, p.lift = some q} out' := by
  refine ⟨outcome_sim_mono (h.1.lift hl) ?_, h.2.lift hl⟩
  intro o ho
  obtain ⟨p, hp, hl⟩ := ho
  exact hp.lift hl

theorem source_state_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Ω_s : BC.Env}
    {r : BC.Result} {Out : Set BC.Outcome}
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (ha : Ω.BorrowDepAcyclic) (hb : Ω.toBC = substEnv σ Ω_s)
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hm : BC.Outcome.state r Ξ Ω_s ∈ Out)
    (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx) :
    SourceResult D Δ Γ₀ Γ f_d σ Ω Out (.state r (liftContext Γ Ξ σ.applyLft) Ω) := by
  refine ⟨⟨hi, ha, ?_⟩, FrameTransport.refl _, hv⟩
  rw [hb]
  exact SourceOutcome.state hm hs hw

theorem SourceOutcome.sequence_exit {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.Subst} {Out : Set BC.Outcome}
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
