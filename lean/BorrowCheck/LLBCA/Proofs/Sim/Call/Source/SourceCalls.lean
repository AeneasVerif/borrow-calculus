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
  ∀ {Γ_bc Γ_l Γ_rt Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    statementSymbolicIds s ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.live →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_rt (some c.shorter) (some c.longer)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt →
    Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen →
    Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E →
    BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν) →
    Env.SimInvariant D Δ Γ_rt [] E →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_s) →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ_l.live saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s (statementWithSymbolicIds ν₀ s) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ E →
    ∃ Γ_rt₀ E₀ out, Reorg D Δ Γ_rt E Γ_rt₀ E₀ ∧
      (StmtPrefixFree_m106I s → Γ_rt₀ = Γ_rt ∧ E₀ = E) ∧
      EvalStmt D Δ Γ_rt₀ E₀ n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Φ Γ_bc Γ_l f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E Out out

def SourceStatementLayoutAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ s, SourceStatementLayoutFor D Δ Γ₀ n s

def SourceBlockLayoutFor (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (n : Nat) (b : BC.Block) : Prop :=
  ∀ {Γ_bc Γ_l Γ_rt Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    blockSymbolicIds b ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.live →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_rt (some c.shorter) (some c.longer)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt →
    Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen →
    Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E →
    BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν) →
    Env.SimInvariant D Δ Γ_rt [] E →
    (BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_s) ∨
      EnvPendingLayout D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (instantiateEnvWithSymbolicIds ν₀ σ Ω_s)) →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ_l.live saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s (blockWithSymbolicIds ν₀ b) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ E →
    ∃ out, EvalBlock D Δ Γ_rt E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Φ Γ_bc Γ_l f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E Out out

def SourceBlockLayoutAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ b, SourceBlockLayoutFor D Δ Γ₀ n b

def SourceStatementAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ_bc Γ_l Γ_rt Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    statementSymbolicIds s ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.live →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_rt (some c.shorter) (some c.longer)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt →
    Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen →
    Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E →
    BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν) →
    Env.SimInvariant D Δ Γ_rt [] E →
    E.toBCWithSymbolicIds ν = instantiateEnvWithSymbolicIds ν₀ σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ_l.live saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s (statementWithSymbolicIds ν₀ s) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ E →
    ∃ Γ_rt₀ E₀ out, Reorg D Δ Γ_rt E Γ_rt₀ E₀ ∧
      (StmtPrefixFree_m106I s → Γ_rt₀ = Γ_rt ∧ E₀ = E) ∧
      EvalStmt D Δ Γ_rt₀ E₀ n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Φ Γ_bc Γ_l f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E Out out

/-- Strong induction at actual runtime fuel for symbol-free declaration syntax.
    Checking syntax is namespace-interpreted before type instantiation; runtime
    syntax and lifetime substitution are unchanged. -/
def SourceBlockAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ_bc Γ_l Γ_rt Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {Ω_s : BC.Env} {b : BC.Block} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    blockSymbolicIds b ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.live →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_rt (some c.shorter) (some c.longer)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt →
    Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen →
    Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E →
    BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν) →
    Env.SimInvariant D Δ Γ_rt [] E →
    E.toBCWithSymbolicIds ν = instantiateEnvWithSymbolicIds ν₀ σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ_l.live saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s (blockWithSymbolicIds ν₀ b) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ E →
    ∃ out, EvalBlock D Δ Γ_rt E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Φ Γ_bc Γ_l f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E Out out

theorem SourceStatementLayoutAt.exact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {n : Nat} (h : SourceStatementLayoutAt D Δ Γ₀ n) :
    SourceStatementAt D Δ Γ₀ n := by
  intro Γ_bc Γ_l Γ_rt Ξ Φ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s s Out
    hν₀ hν ha him hs hprotectedEmpty hp hcons_c ht hty hf hf_live hc hsig hw hcons hfrz hiso hval hi hb
    hv hframe he hΦ hP3
  apply h s hν₀ hν ha him hs hprotectedEmpty hp hcons_c ht hty hf hf_live hc hsig hw hcons hfrz hiso
    hval hi ?_ hv hframe he hΦ hP3
  rw [hb]
  exact .refl _

theorem SourceBlockLayoutAt.exact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {n : Nat} (h : SourceBlockLayoutAt D Δ Γ₀ n) :
    SourceBlockAt D Δ Γ₀ n := by
  intro Γ_bc Γ_l Γ_rt Ξ Φ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s b Out
    hν₀ hν ha him hs hprotectedEmpty hp hcons_c ht hty hf hf_live hc hsig hw hcons hfrz hiso hval hi hb
    hv hframe he hΦ hP3
  apply h b hν₀ hν ha him hs hprotectedEmpty hp hcons_c ht hty hf hf_live hc hsig hw hcons hfrz hiso
    hval hi (.inl ?_) hv hframe he hΦ hP3
  rw [hb]
  exact .refl _

/-- Interface for the actual CALL proof in the strong induction, decoupled into `(Γ_bc, Γ_l)`. -/
def CallInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ_bc Γ_l : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {ν : SymbolicId → SymbolicId} {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbolicIds = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.live →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l (some c.shorter) (some c.longer)) →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    Env.UpIsolated Γ_bc Γ_l Ω →
    BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν) →
    (∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) →
    Env.SimInvariant D Δ Γ_l [] Ω →
    Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧ Env.CallReady D Γ_l Ω ∧
      Env.RbCallReady Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.call p f αs τs ops)) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ_l Ω n (.call p f αs τs ops) out ∧
      Outcome.CallSimResult D Δ Γ_bc Γ_l ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ_l.frozen Γ₀ Φ Γ_l Ω out ∧
      OutcomeCallerFrame Γ_l.live (CallOutputValue D Δ Γ_l ν f αs τs)
        (CallerFacts D Δ Γ_l Ω) Ω out

/-- The actual nested-call use has the stronger frozen provenance inclusion,
    not just liveness: `Γ_rt.frozen` contains `Γ_l.live ⊇ Γ₀.frozen`. -/
def CallFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ_bc Γ_l : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {ν : SymbolicId → SymbolicId} {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbolicIds = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.frozen →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l (some c.shorter) (some c.longer)) →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    Env.UpIsolated Γ_bc Γ_l Ω →
    BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν) →
    (∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) →
    Env.SimInvariant D Δ Γ_l [] Ω →
    Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧ Env.CallReady D Γ_l Ω ∧
      Env.RbCallReady Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.call p f αs τs ops)) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ_l Ω n (.call p f αs τs ops) out ∧
      Outcome.CallSimResult D Δ Γ_bc Γ_l ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ_l.frozen Γ₀ Φ Γ_l Ω out ∧
      OutcomeCallerFrame Γ_l.live (CallOutputValue D Δ Γ_l ν f αs τs)
        (CallerFreshFacts D Δ Γ_l Ω) Ω out

/-- `CallFrozenInductionStep` with the G-19 carry (`CallerInitProt`) in the caller-frame result. -/
def CallFrozenInductionStepProt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ_bc Γ_l : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {ν : SymbolicId → SymbolicId} {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbolicIds = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.frozen →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l (some c.shorter) (some c.longer)) →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    Env.UpIsolated Γ_bc Γ_l Ω →
    BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν) →
    (∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) →
    Env.SimInvariant D Δ Γ_l [] Ω →
    Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧ Env.CallReady D Γ_l Ω ∧
      Env.RbCallReady Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.call p f αs τs ops)) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ_l Ω n (.call p f αs τs ops) out ∧
      Outcome.CallSimResult D Δ Γ_bc Γ_l ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ_l.frozen Γ₀ Φ Γ_l Ω out ∧
      OutcomeCallerFrame Γ_l.live (CallOutputValue D Δ Γ_l ν f αs τs)
        (CallerFacts D Δ Γ_l Ω) Ω out

/-- The caller-frame result of a call with weaker facts carried at the caller's bindings. -/
theorem OutcomeCallerFrame.mono_pb {F : Finset Lifetime} {Pv : Value → Prop}
    {Pb Pb' : BC.LftCtx → Env → Value → Prop} {Ω : Env} {out : Outcome}
    (h : OutcomeCallerFrame F Pv Pb Ω out) (hPb : ∀ Ξ' Ω' u, Pb Ξ' Ω' u → Pb' Ξ' Ω' u) :
    OutcomeCallerFrame F Pv Pb' Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ Ω' =>
      intro x u' hmem
      obtain ⟨u, hu, u_m, ht, hcase⟩ := h hmem
      refine ⟨u, hu, u_m, ht, ?_⟩
      rcases hcase with ⟨hv, hP⟩ | ⟨u_c, P, v, hv, hP, hPv, hvis, hw⟩
      · exact .inl ⟨hv, hPb _ _ _ hP⟩
      · exact .inr ⟨u_c, P, v, hv, hPb _ _ _ hP, hPv, hvis, hw⟩

/-- Forgetting the G-19 carry gives the interface without it (`CallFrozenInductionStep`, used by
    the plain Eval-Call simulation, `call_simulation`). -/
theorem CallFrozenInductionStepProt.weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (h : CallFrozenInductionStepProt D Δ Γ₀) : CallFrozenInductionStep D Δ Γ₀ := by
  intro n ih Γ_bc Γ_l Φ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym ht hf hf_live hc hcons hiso
    hval hout hi hold hv hbc hΦ hP3
  obtain ⟨out, he, hs, hfr, hcf⟩ :=
    h ih hinj hτsym ht hf hf_live hc hcons hiso hval hout hi hold hv hbc hΦ hP3
  exact ⟨out, he, hs, hfr, hcf.mono_pb fun _ _ _ hP => hP.1⟩

theorem CallInductionStep.frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (h : CallInductionStep D Δ Γ₀) : CallFrozenInductionStepProt D Δ Γ₀ := by
  intro n ih Γ_bc Γ_l Φ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym ht hf hf_live hc hcons hiso
    hval hout hi hold hv hbc hΦ hP3
  exact h ih hinj hτsym ht (fun α hα => Γ_l.frozenLive (hf hα)) hf_live hc hcons hiso hval hout hi hold
    hv hbc hΦ hP3

end BorrowCheck.LLBCA.Call
