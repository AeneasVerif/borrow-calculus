module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallerFrame

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Internal composition for symbol-free declaration syntax uses the actual
    checker image, related to the source image only in layout annotations.
    Physical caller-continuation identities are reserved in `imported`. -/
def SourceStatementLayoutFor (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (n : Nat) (s : BC.Statement) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Γc : LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {ν₀ ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    {Hs : Finset Lifetime}
    {Ω_s : BC.Env} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    statementSymbols s ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) → BC.Env.AllValidLifetimes Ξ Ω_s →
    Env.SimInvariant D Δ Γc [] E → ((∀ b, s ≠ .loop b) → HiddenSaturated Γc E) →
    Γc.toBC = liftContext Γ Ξ σ.applyLft →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (instantiateEnvWithSymbols ν₀ σ Ω_s) →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γc.hidden)) →
    HFrameTransport Hs Γc.hidden saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s (statementWithSymbols ν₀ s) Out →
    ∃ out, EvalStmt D Δ Γc E n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Γc.hidden E Out
        out

def SourceStatementLayoutAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ s, SourceStatementLayoutFor D Δ Γ₀ n s

def SourceBlockLayoutFor (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (n : Nat) (b : BC.Block) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Γc : LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {ν₀ ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    {Hs : Finset Lifetime}
    {Ω_s : BC.Env} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    blockSymbols b ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) → BC.Env.AllValidLifetimes Ξ Ω_s →
    Env.SimInvariant D Δ Γc [] E → Γc.toBC = liftContext Γ Ξ σ.applyLft →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (instantiateEnvWithSymbols ν₀ σ Ω_s) →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γc.hidden)) →
    HFrameTransport Hs Γc.hidden saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s (blockWithSymbols ν₀ b) Out →
    ∃ out, EvalBlock D Δ Γc E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Γc.hidden E Out
        out

def SourceBlockLayoutAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ b, SourceBlockLayoutFor D Δ Γ₀ n b

def SourceStatementAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Γc : LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {ν₀ ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    {Hs : Finset Lifetime}
    {Ω_s : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    statementSymbols s ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) → BC.Env.AllValidLifetimes Ξ Ω_s →
    Env.SimInvariant D Δ Γc [] E → ((∀ b, s ≠ .loop b) → HiddenSaturated Γc E) →
    Γc.toBC = liftContext Γ Ξ σ.applyLft →
    E.toBCWithSymbols ν = instantiateEnvWithSymbols ν₀ σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γc.hidden)) →
    HFrameTransport Hs Γc.hidden saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s (statementWithSymbols ν₀ s) Out →
    ∃ out, EvalStmt D Δ Γc E n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Γc.hidden E Out
        out

/-- Strong induction at actual runtime fuel for symbol-free declaration syntax.
    Checking syntax is namespace-interpreted before type instantiation; runtime
    syntax and lifetime substitution are unchanged. -/
def SourceBlockAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {Γc : LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {ν₀ ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    {Hs : Finset Lifetime}
    {Ω_s : BC.Env} {b : BC.Block} {Out : Set BC.Outcome},
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    blockSymbols b ⊆ protectedSymbols →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) → BC.Env.AllValidLifetimes Ξ Ω_s →
    Env.SimInvariant D Δ Γc [] E → Γc.toBC = liftContext Γ Ξ σ.applyLft →
    E.toBCWithSymbols ν = instantiateEnvWithSymbols ν₀ σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γc.hidden)) →
    HFrameTransport Hs Γc.hidden saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s (blockWithSymbols ν₀ b) Out →
    ∃ out, EvalBlock D Δ Γc E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Γc.hidden E Out
        out

theorem SourceStatementLayoutAt.exact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {n : Nat} (h : SourceStatementLayoutAt D Δ Γ₀ n) :
    SourceStatementAt D Δ Γ₀ n := by
  intro Γ Ξ Γc f_d σ saved E ν₀ ν imported protectedSymbols Hs Ω_s s Out
    hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hvs hi hsat hΓc hb hv hframe he
  apply h s hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hvs hi hsat hΓc ?_ hv hframe
    he
  rw [hb]
  exact .refl _

theorem SourceBlockLayoutAt.exact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {n : Nat} (h : SourceBlockLayoutAt D Δ Γ₀ n) :
    SourceBlockAt D Δ Γ₀ n := by
  intro Γ Ξ Γc f_d σ saved E ν₀ ν imported protectedSymbols Hs Ω_s b Out
    hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hvs hi hΓc hb hv hframe he
  apply h b hν₀ hν ha him hs hprotectedEmpty hp ht hty hf hc hsig hw hvs hi hΓc ?_ hv hframe he
  rw [hb]
  exact .refl _

/-- Interface for the actual CALL proof in the strong induction. It may use
source-block realization only at strictly smaller fuel, including for a
different declaration/substitution/saved caller. It assumes no body witness
at the current fuel and no old weak CALL simulation. -/
def CallInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : LftCtx} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {ν : SymbolId → SymbolId} {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbols = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.toBC.live →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden)) →
    BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (statementWithSymbols ν (.call p f αs τs ops)) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Γ.hidden Ω out ∧
      OutcomeCallerFrame (CallOutputValue D Δ Γ ν f αs τs) Γ.hidden Ω out

/-- The actual nested-call use has the stronger frozen provenance inclusion,
not just liveness: liftContext puts all CALL-base live names in its frozen
set. This is a proof-interface guard, discharged before invoking the handler. -/
def CallFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : LftCtx} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {ν : SymbolId → SymbolId} {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    (∀ τ ∈ τs, τ.symbols = ∅) →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.toBC.constraints →
    Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden)) →
    BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (statementWithSymbols ν (.call p f αs τs ops)) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Γ.hidden Ω out ∧
      OutcomeCallerFrame (CallOutputValue D Δ Γ ν f αs τs) Γ.hidden Ω out

theorem CallInductionStep.frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (h : CallInductionStep D Δ Γ₀) : CallFrozenInductionStep D Δ Γ₀ := by
  intro n ih Γ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym ht hf hc hi hsat hv hbc
  exact h ih hinj hτsym ht (fun α hα => Finset.mem_sdiff.mpr ⟨Γ.frozenLive (hf hα),
    fun hh => by
      have hm := Finset.mem_inter.mpr ⟨hh, hf hα⟩
      rw [Γ.hiddenFrozen] at hm
      exact Finset.notMem_empty _ hm⟩) (fun _ h => (Finset.mem_filter.mp (hc h)).1) hi hsat hv
    hbc

/-- The BC image of an environment satisfying the invariant has lifetimes valid in the
    view `toBC(Γ)`. -/
theorem Env.SimInvariant.image_allValid_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    BC.Env.AllValidLifetimes Γ.toBC (Ω.toBCWithSymbols ν) :=
  hi.image_allValid_toBC_held ν

end BorrowCheck.LLBCA.Call
