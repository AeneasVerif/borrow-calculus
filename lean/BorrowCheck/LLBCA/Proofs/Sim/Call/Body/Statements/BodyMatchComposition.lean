module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem matchAdt_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    {branches : BC.PartialMap Nat BC.Block} {γs? : Nat → List (Option BC.Lifetime)}
    {Ξs : Nat → BC.LftCtx} {Ωs : Nat → BC.Env} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D f_d.tyVarCtx)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hsv : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      ∀ m, BC.PathMode Ξ Ω π m → m.IsShared → T_d.ExistsSharedCovariant D k)
    (hinst : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      BC.InstExists Ξ Ω π (T_d.ctorExists k).length (γs? k) (Ξs k))
    (hwrites : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      BC.EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs (γs? k))) (Ωs k))
    (hbranches : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      (∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D f_d.tyVarCtx) →
      ∃ Out_k, BC.EvalBlock D Δ (liftContext Γ (Ξs k) σ.applyLft) (substEnv σ (Ωs k))
        (BC.Block.subst σ b) Out_k ∧
        ∀ o ∈ Out_k, SourceOutcome D f_d Γ σ Out o) :
    ∃ Out', BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (.match p (BC.Statement.substCtorBranches σ branches)) Out' ∧
      ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  -- TODO(exadt-w3): Eval-Match-Adt now instantiates the existential lifetimes of the
  -- matched constructor (`InstExists`, per branch `γs? k` and context `Ξs k`). Needed:
  -- the substituted instantiation `InstExists (liftContext Γ Ξ σ) (substEnv σ Ω) π n
  -- ((γs? k).map (Option.map σ.applyLft)) (liftContext Γ (Ξs k) σ)` (freshness of the
  -- renamed `γ⃗` against the lifted context and environment, `PathMode` preserved by
  -- the substitution, the constraints `λ ≤ γ` lifted by the morphism), then the old
  -- proof (`.matchAdt` with `fieldTypes_subst` at `γs? k`). The shared-covariance
  -- premise `hsv` needs `PathMode` of the lifted context and substituted environment to
  -- reflect back to `PathMode Ξ Ω π`.
  sorry

end BorrowCheck.LLBCA.Call

end
