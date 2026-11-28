module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallerFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProt


@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Internal composition for symbol-free declaration syntax uses the actual
    checker image, related to the source image only in layout annotations.
    Physical caller-continuation identities are reserved in `imported`. The execution may be
    preceded by a reorganization in the same context (the reveal of Eval-Match-Adt, absorbed by
    the reorganization the enclosing block performs before the statement). -/
def SourceStatementLayoutFor (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (n : Nat) (s : BC.Statement) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    statementSymbolicIds s ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_s) →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ.live saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s (statementWithSymbolicIds ν₀ s) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ E →
    Env.TrackedFree_m312A D (fun _ => Γ.live) Φ E →
    ∃ E₀ out, Reorg D Δ (liftContext Γ Ξ σ.applyLft) E (liftContext Γ Ξ σ.applyLft) E₀ ∧
      (StmtPrefixFree_m106I s → E₀ = E) ∧
      EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E₀ n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ Ξ σ.applyLft) E Out out

def SourceStatementLayoutAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ s, SourceStatementLayoutFor D Δ Γ₀ n s

def SourceBlockLayoutFor (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (n : Nat) (b : BC.Block) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    blockSymbolicIds b ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    (BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_s) ∨
      EnvPendingLayout D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (instantiateEnvWithSymbolicIds ν₀ σ Ω_s)) →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ.live saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s (blockWithSymbolicIds ν₀ b) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ E →
    Env.TrackedFree_m312A D (fun _ => Γ.live) Φ E →
    ∃ out, EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ Ξ σ.applyLft) E Out out

def SourceBlockLayoutAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ b, SourceBlockLayoutFor D Δ Γ₀ n b

def SourceStatementAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    statementSymbolicIds s ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    E.toBCWithSymbolicIds ν = instantiateEnvWithSymbolicIds ν₀ σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ.live saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s (statementWithSymbolicIds ν₀ s) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ E →
    Env.TrackedFree_m312A D (fun _ => Γ.live) Φ E →
    ∃ E₀ out, Reorg D Δ (liftContext Γ Ξ σ.applyLft) E (liftContext Γ Ξ σ.applyLft) E₀ ∧
      (StmtPrefixFree_m106I s → E₀ = E) ∧
      EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E₀ n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ Ξ σ.applyLft) E Out out

/-- Strong induction at actual runtime fuel for symbol-free declaration syntax.
    Checking syntax is namespace-interpreted before type instantiation; runtime
    syntax and lifetime substitution are unchanged. -/
def SourceBlockAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {b : BC.Block} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    blockSymbolicIds b ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    E.toBCWithSymbolicIds ν = instantiateEnvWithSymbolicIds ν₀ σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ.live saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s (blockWithSymbolicIds ν₀ b) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ E →
    Env.TrackedFree_m312A D (fun _ => Γ.live) Φ E →
    ∃ out, EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ Ξ σ.applyLft) E Out out

theorem SourceStatementLayoutAt.exact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {n : Nat} (h : SourceStatementLayoutAt D Δ Γ₀ n) :
    SourceStatementAt D Δ Γ₀ n := by
  intro Γ Ξ Φ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s s Out
    hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hi hb hv hframe he hΦ hP3 hTF
  apply h s hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hi ?_ hv hframe he hΦ hP3 hTF
  rw [hb]
  exact .refl _

theorem SourceBlockLayoutAt.exact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {n : Nat} (h : SourceBlockLayoutAt D Δ Γ₀ n) :
    SourceBlockAt D Δ Γ₀ n := by
  intro Γ Ξ Φ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s b Out
    hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hi hb hv hframe he hΦ hP3 hTF
  apply h b hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hi (.inl ?_) hv hframe he hΦ
    hP3 hTF
  rw [hb]
  exact .refl _

/-- Interface for the actual CALL proof in the strong induction. It may use
source-block realization only at strictly smaller fuel, including for a
different declaration/substitution/saved caller. It assumes no body witness
at the current fuel and no old weak CALL simulation. -/
def CallInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {ν : SymbolicId → SymbolicId} {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbolicIds = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.call p f αs τs ops)) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.frozen) Φ Ω →
    Env.TrackedFree_m312A D (fun _ => Γ.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ.frozen Γ₀ Φ Γ Ω out ∧
      OutcomeCallerFrame Γ.live (CallOutputValue D Δ Γ ν f αs τs) (CallerFacts D Δ Γ Ω) Ω out

/-- The actual nested-call use has the stronger frozen provenance inclusion,
not just liveness: liftContext puts all CALL-base live names in its frozen
set. This is a proof-interface guard, discharged before invoking the handler. -/
def CallFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {ν : SymbolicId → SymbolicId} {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbolicIds = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.call p f αs τs ops)) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.frozen) Φ Ω →
    Env.TrackedFree_m312A D (fun _ => Γ.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ.frozen Γ₀ Φ Γ Ω out ∧
      OutcomeCallerFrame Γ.live (CallOutputValue D Δ Γ ν f αs τs) (CallerFreshFacts D Δ Γ Ω) Ω
        out

/-- `CallFrozenInductionStep` with the G-19 carry (`CallerInitProt`, `reports/bc3-inv-g19.md` §2.2)
    in the caller-frame result: the facts carried at a named binding of the caller's frame are
    `CallerFacts`. -/
def CallFrozenInductionStepProt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {ν : SymbolicId → SymbolicId} {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbolicIds = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.call p f αs τs ops)) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.frozen) Φ Ω →
    Env.TrackedFree_m312A D (fun _ => Γ.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ.frozen Γ₀ Φ Γ Ω out ∧
      OutcomeCallerFrame Γ.live (CallOutputValue D Δ Γ ν f αs τs) (CallerFacts D Δ Γ Ω) Ω out

/-- The caller-frame result of a call with weaker facts carried at the caller's bindings. -/
theorem OutcomeCallerFrame.mono_pb {F : Finset Lifetime} {Pv : Value → Prop}
    {Pb Pb' : Env → Value → Prop} {Ω : Env} {out : Outcome}
    (h : OutcomeCallerFrame F Pv Pb Ω out) (hPb : ∀ Ω' u, Pb Ω' u → Pb' Ω' u) :
    OutcomeCallerFrame F Pv Pb' Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ Ω' =>
      intro x u' hmem
      obtain ⟨u, hu, u_m, ht, hcase⟩ := h hmem
      refine ⟨u, hu, u_m, ht, ?_⟩
      rcases hcase with ⟨hv, hP⟩ | ⟨u_c, P, v, hv, hP, hPv, hvis, hw⟩
      · exact .inl ⟨hv, hPb _ _ hP⟩
      · exact .inr ⟨u_c, P, v, hv, hPb _ _ hP, hPv, hvis, hw⟩

/-- Forgetting the G-19 carry gives the interface without it (`CallFrozenInductionStep`, used by
    the plain Eval-Call simulation, `call_simulation`). -/
theorem CallFrozenInductionStepProt.weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (h : CallFrozenInductionStepProt D Δ Γ₀) : CallFrozenInductionStep D Δ Γ₀ := by
  intro n ih Γ Φ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym ht hf hc hi hold hv hbc hΦ hP3 hTF
  obtain ⟨out, he, hs, hn, hfr, hcf⟩ := h ih hinj hτsym ht hf hc hi hold hv hbc hΦ hP3 hTF
  exact ⟨out, he, hs, hn, hfr, hcf.mono_pb fun _ _ hP => hP.1⟩

theorem CallInductionStep.frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (h : CallInductionStep D Δ Γ₀) : CallFrozenInductionStepProt D Δ Γ₀ := by
  intro n ih Γ Φ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym ht hf hc hi hold hv hbc hΦ hP3 hTF
  exact h ih hinj hτsym ht (fun α hα => Γ.frozenLive (hf hα)) hc hi hold hv hbc hΦ hP3 hTF

end BorrowCheck.LLBCA.Call
