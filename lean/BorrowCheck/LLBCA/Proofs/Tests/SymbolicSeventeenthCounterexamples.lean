module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
import BorrowCheck.BC.Proofs.TransFree

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private def collisionBefore : BC.Env :=
  ⟨[("x", .lit .bool), ("y", .symbolic ⟨0⟩ .bool)]⟩

private def collisionAfter : BC.Env :=
  ⟨[("x", .symbolic ⟨0⟩ .bool), ("y", .symbolic ⟨0⟩ .bool)]⟩

private theorem collision_literal_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed)
    (h : BC.Subtype D Δ Γ ∅ (.lit .bool) (.symbolic ⟨0⟩ .bool)) : False := by
  have ht := h.toTransFree hD (by simp)
  cases ht with
  | literalValue hs ht => cases hs
  | refl | symbolicElim | symbolicSubtype | ifThenElse
  | symbolicLeft | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
  | resLoanLeft | resBorrowLeft | resLoanRight | resBorrowRight | shrLoanSubsumed
  | box | tuple | bot | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
  | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons | consAdt
  | adtStruct | adtStructAdt => simp_all only [reduceCtorEq]

private theorem collision_write {π : BC.Path} {new : BC.Value}
    (h : BC.EnvWrite collisionBefore π new collisionAfter) :
    new = .symbolic ⟨0⟩ .bool := by
  obtain ⟨i, P⟩ := π
  cases h with
  | @base root out hl hw he =>
      cases i with
      | zero =>
          have hroot : root = .lit .bool := by
            simpa [collisionBefore, BC.Env.lookup] using hl.symm
          subst root
          cases hw with
          | base hp ho =>
              subst out
              have hx := congrArg (fun Ω : BC.Env => Ω.lookup 0) he
              simpa [collisionBefore, collisionAfter, BC.Env.update, BC.Env.lookup] using hx.symm
          | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | mutLoan hv
          | shrLoan hv | resLoan hv | fieldTuple hv | fieldCons hv => cases hv
      | succ i =>
          cases i with
          | zero =>
              have hx := congrArg (fun Ω : BC.Env => Ω.lookup 0) he
              simp [collisionBefore, collisionAfter, BC.Env.update, BC.Env.lookup] at hx
          | succ i =>
              simp [collisionBefore, BC.Env.lookup] at hl

private theorem collision_no_direct {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ' : BC.LftCtx} (hD : D.WellFormed) :
    ¬ BC.DirectReorg D Δ Γ collisionBefore Γ' collisionAfter := by
  intro h
  cases h with
  | subtype hΓ hs hv =>
      unfold BC.EnvSubtype at hs
      cases hs with
      | cons hh ht => exact collision_literal_subtype hD hh.2
  | equiv hle hge he | freshLifetime hf hΓ he | addConstraint hα hβ hΓ he =>
      have hx := congrArg (fun Ω : BC.Env => Ω.lookup 0) he
      simp [collisionBefore, collisionAfter, BC.Env.lookup] at hx
  | collapseLifetimes hm he hn hf hΓ hΩ | substLifetimes hi hf hΓ hΩ =>
      have hx := congrArg (fun Ω : BC.Env => Ω.lookup 0) hΩ
      simp [collisionBefore, collisionAfter, BC.Env.substLifetimes,
        BC.Value.substLifetimes, BC.Env.lookup] at hx
  | freshSymbolic hf ha hw hΓ =>
      have he := collision_write hw
      have hs := (BC.Value.symbolic.inj he).1
      subst hs
      exact hf (by simp [collisionBefore, BC.Env.symbols, BC.Value.symbols])
  | addIfThenElseTrue hg ha hc hl hw hwrt hΓ
  | addIfThenElseFalse hg ha hc hl hw hwrt hΓ =>
      have he := collision_write hwrt
      cases he
  | endLifetimes hg he hend hΓ =>
      unfold BC.Env.EndLifetimes at hend
      cases hend with
      | cons hh ht =>
          cases hh.2 with
          | lit hs ht => cases ht
          | var hs | tuple hs | mutBorrowDead hs | mutBorrowLive hs
          | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs | mutLoanLive hs
          | shrLoanDead hs | shrLoanLive hs | resLoan hs | resBorrow hs
          | box hs | adt hs | cons hs | bot hs | symbolic hs | ifThenElse hs => cases hs

theorem callee_directReorg_symbolic_counterexample :
    ∃ (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ Ξ Ξ' : BC.LftCtx)
      (f_d : BC.FunDecl) (σ : BC.Subst) (αs : List Lifetime)
      (τs : List BC.Value) (Ω_r : Env) (Ω Ω' : BC.Env),
      D.WellFormed ∧
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      (∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) ∧
      SubstFresh σ f_d Γ αs τs Ω_r ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ τ ∈ τs, τ.WellFormed D Δ) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧
      (∀ τ ∈ τs, τ.Endable D Δ Γ) ∧
      (∀ (j : Nat) τ, τs[j]? = some τ → f_d.forgetClause j = true →
        BC.Forgettable D Δ Γ ∅ false τ) ∧
      (∀ p ∈ Ω.bindings, p.2.ArityOk D) ∧
      BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' ∧
      ¬ BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') := by
  let f : BC.FunDecl := {
    lifetimes := []
    typeVars := ["a"]
    inputs := []
    output := .lit .bool
    locals := []
    body := []
    move := [false]
    forget := [false]
    lifetimeConstraints := ∅ }
  let σ : BC.Subst :=
    ⟨id, fun a => if a = "a" then .symbolic ⟨0⟩ .bool else .var a⟩
  let source : BC.Env := ⟨[("x", .lit .bool), ("y", .var "a")]⟩
  let target : BC.Env := ⟨[("x", .symbolic ⟨0⟩ .bool), ("y", .var "a")]⟩
  have hD : BC.DeclCtx.empty.WellFormed := by
    constructor
    · intro T Td ht
      cases ht
    · intro name fd hf
      cases hf
  refine ⟨.empty, .empty, .empty, .empty, .empty, f, σ, [],
    [.symbolic ⟨0⟩ .bool], ⟨[]⟩, source, target, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i α hi
    simp [f] at hi
  · intro j a hj
    cases j with
    | zero =>
        simp only [f, List.getElem?_cons_zero, Option.some.injEq] at hj
        subst a
        rfl
    | succ j => simp [f] at hj
  · intro a ha
    have hn : a ≠ "a" := by simpa only [f, List.mem_singleton] using ha
    simp only [σ, BC.Subst.applyTy, if_neg hn]
  · constructor
    · intro a b ha hb he
      exact he
    · intro a ha
      simp [σ, BC.Subst.applyLft, BC.LftLive, BC.LftCtx.empty,
        BC.Value.allLifetimes, Env.lifetimeSet, Env.bindings]
  · intro α ha
    simp [f] at ha
  · intro τ ht
    obtain rfl := List.mem_singleton.mp ht
    simp
  · intro τ ht
    obtain rfl := List.mem_singleton.mp ht
    trivial
  · intro τ ht
    obtain rfl := List.mem_singleton.mp ht
    trivial
  · intro j τ ht hf
    cases j with
    | zero => cases hf
    | succ j => simp [f, BC.FunDecl.forgetClause] at hf
  · intro p hp
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · trivial
  · exact .freshSymbolic
      (s := ⟨0⟩) (p := ⟨"x", []⟩) (π := ⟨0, []⟩)
      (by simp [source, BC.Env.symbols, BC.Value.symbols])
      (.base rfl rfl (.base rfl rfl rfl) rfl)
      (.base rfl (.base rfl rfl) rfl) rfl
  · have he₀ : substEnv σ source = collisionBefore := by
      simp [substEnv, σ, source, collisionBefore, BC.Value.subst]
    have he₁ : substEnv σ target = collisionAfter := by
      simp [substEnv, σ, target, collisionAfter, BC.Value.subst]
    rw [he₀, he₁]
    exact collision_no_direct hD

end BorrowCheck.LLBCA.Call

end
