module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
import BorrowCheck.BC.Proofs.TransFree
import all BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement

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
  | refl | symbolicElim | symbolicSubtype | ifThenElse | ifThenElseElim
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

namespace BorrowCheck.LLBCA

open private constructorTag constructorTag_shared
  from BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement

theorem constructor_source_conditional_counterexample :
    ∃ v : Value,
      v.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ false ∧
      v.AllValidLifetimes BC.LftCtx.empty ∧
      (BC.Value.tuple []).AllValidLifetimes BC.LftCtx.empty ∧
      (BC.Value.tuple []).ConstructorHead ∧
      (∀ e child, v.preparationChild ≠ some (e, child)) ∧
      (∀ vis ℓ α future suffix, v ≠ .cyclicMutLoan vis ℓ α future suffix) ∧
      (∀ α p c β f child, v ≠ .activatedResLoan α p c β f child) ∧
      (∀ α p β f child, v ≠ .activatedResBorrow α p β f child) ∧
      SharedSubtypeVT .empty .empty .empty v (.tuple []) ∧
      ¬ ∃ fields, v = .tuple fields := by
  let v : Value := .ifThenElse ⟨0⟩ true (.tuple []) (.tuple [])
  refine ⟨v, ?_, ?_, by trivial, by trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [v, Value.WellFormed]
    refine ⟨?_, ?_, .refl (by simp only [Value.toBC, List.map_nil])⟩
    · trivial
    · simp
  · simp [v, Value.AllValidLifetimes, Values.AllValidLifetimes,
      BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  · intro e child
    simp [v, Value.preparationChild]
  · intro vis ℓ α future suffix
    simp [v]
  · intro α p c β f child
    simp [v]
  · intro α p β f child
    simp [v]
  · exact .ifThenElseElim rfl (.tuple rfl rfl rfl (by intro i hi; simp at hi)) (.refl rfl)
  · rintro ⟨fields, he⟩
    simp [v] at he

private def pullbackCounterDecl : BC.TypeDecl :=
  ⟨[], [], [⟨[]⟩, ⟨[]⟩], none, [], ∅⟩

private def pullbackCounterD : BC.DeclCtx :=
  ⟨fun T => if T = "Two" then some pullbackCounterDecl else none, fun _ => none⟩

private theorem pullbackCounterD_wf : pullbackCounterD.WellFormed := by
  constructor
  · intro T Td hd
    by_cases hT : T = "Two"
    · have he : pullbackCounterDecl = Td := by
        simpa only [BC.DeclCtx.HasTypeDecl, pullbackCounterD, if_pos hT,
          Option.some.injEq] using hd
      subst Td
      simp [BC.TypeDecl.WellFormed, BC.TypeDecl.Consistent,
        BC.TypeDecl.WellFormedCtors, BC.TypeDecl.WfVarianceCond,
        BC.TypeDecl.WfMoveable, BC.TypeDecl.WfForgettable, pullbackCounterDecl]
    · simp [BC.DeclCtx.HasTypeDecl, pullbackCounterD, hT] at hd
  · intro name fd hf
    cases hf

private def pullbackCounterValue : Value :=
  .ifThenElse ⟨0⟩ true (.adt "Two" 0 true none [] []) (.cons "Two" 0 [] [])

private def pullbackCounterEnv : Env :=
  ⟨[.binding (.named "x") pullbackCounterValue]⟩

private theorem pullbackCounter_read {π : Path} {v : Value}
    (hr : EnvRead pullbackCounterEnv π v) :
    v = pullbackCounterValue ∨ v = .adt "Two" 0 true none [] [] := by
  cases hr with
  | @base root hl hr =>
      cases π with
      | mk i P =>
          cases i with
          | succ i => simp [pullbackCounterEnv, Env.lookup, Env.bindings] at hl
          | zero =>
              have he : root = pullbackCounterValue := by
                simpa [pullbackCounterEnv, Env.lookup, Env.bindings] using hl.symm
              subst root
              rcases hr.single_child (Value.single_child_of_equations (e := .ifThenElse)
                (inner := .adt "Two" 0 true none [] [])
                (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
                ⟨hp, he⟩ | ⟨Q, hp, hi⟩
              · exact .inl he.symm
              · cases Q with
                | nil => exact .inr (hi.det (.base rfl rfl))
                | cons e Q =>
                    obtain ⟨child, hg, hrest⟩ := Read.cons_iff.mp hi
                    cases e with
                    | var | deref | loan | cycle | bot | field | ifThenElse =>
                        simp [Value.childAt] at hg

private theorem pullbackCounter_wf :
    Env.WellFormedAndLive pullbackCounterD .empty .empty pullbackCounterEnv := by
  have hchild : (Value.adt "Two" 0 true none [] []).WellFormed
      pullbackCounterD TyVarCtx.empty BC.LftCtx.empty ∅ false := by
    simp [Value.WellFormed, Values.WellFormed, BC.DeclCtx.HasTypeDecl,
      pullbackCounterD, pullbackCounterDecl, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
  have hother : (BC.Value.cons "Two" 0 [] []).WellFormed
      pullbackCounterD TyVarCtx.empty.toBC := by
    simp [BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, pullbackCounterD,
      pullbackCounterDecl, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
  have hv : pullbackCounterValue.WellFormed pullbackCounterD .empty .empty ∅ false := by
    rw [pullbackCounterValue, Value.WellFormed]
    exact ⟨hchild, hother, .refl (by simp [Value.toBC])⟩
  refine {
    declsWf := pullbackCounterD_wf
    tyVarsWf := TyVarCtx.WellFormed.empty _ _
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    allLive := ?_ }
  · intro p hp
    have he : p = (.named "x", pullbackCounterValue) := by
      simpa [pullbackCounterEnv, Env.bindings] using hp
    subst p
    exact hv
  · intro π vis ℓ a₀ a f ts hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π ℓ a₀ a p c hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π vis ℓ a f ts hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π ℓ a p c child hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π res vis ℓ a₀ b₀ b a p f ts c hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π res ℓ a₀ a b₀ b p f ts hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π vis ℓ b₀ b f ts c hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π ℓ b₀ b f p ts hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π π' ℓ v v' hr hr' hi hi'
    rcases pullbackCounter_read hr with rfl | rfl
    · cases hi
    · cases hi
  · intro π π' ℓ v v' hr hr' hi hi'
    rcases pullbackCounter_read hr with rfl | rfl
    · cases hi
    · cases hi
  · intro π ℓ P a₀ t₀ a t hr
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π π' s lv lv' hr hr'
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro π π' s lv b child other hr hr'
    have he := pullbackCounter_read hr
    simp [pullbackCounterValue] at he
  · intro p hp
    have he : p = (.named "x", pullbackCounterValue) := by
      simpa [pullbackCounterEnv, Env.bindings] using hp
    subst p
    simp [pullbackCounterValue, Value.AllValidLifetimes, Values.AllValidLifetimes,
      BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]

theorem constructor_pullback_conditional_counterexample :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (pre : Path)
      (v : Value) (initial base target : BC.Value),
      Env.WellFormedAndLive D Δ Γ S Ω ∧ EnvRead Ω pre v ∧
      initial.WellFormed D Δ.toBC ∧ initial.AllValidLifetimes Γ ∧ base.AllValidLifetimes Γ ∧
      BC.SharedSubtype D Δ.toBC Γ initial base ∧ BC.ConstructorRefines D base target ∧
      SharedSubtypeVT D Δ Γ S v initial ∧ SharedSubtypeVT D Δ Γ S v target ∧
      ¬ ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ S v ζ ∧
        BC.SharedSubtype D Δ.toBC Γ ζ target := by
  let base : BC.Value := .adt "Two" [] []
  let target : BC.Value := .cons "Two" 0 [] []
  let initial : BC.Value := .ifThenElse ⟨0⟩ base base
  have hd : pullbackCounterD.HasTypeDecl "Two" pullbackCounterDecl := by
    simp [BC.DeclCtx.HasTypeDecl, pullbackCounterD]
  have hwBase : base.WellFormed pullbackCounterD TyVarCtx.empty.toBC :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨pullbackCounterDecl, hd, rfl, rfl⟩, by simp⟩
  have hwInitial : initial.WellFormed pullbackCounterD TyVarCtx.empty.toBC :=
    BC.Value.WellFormed.ifThenElse_iff.mpr ⟨.refl rfl, hwBase, hwBase⟩
  have hfold : BC.SharedSubtype pullbackCounterD TyVarCtx.empty.toBC .empty target base := by
    refine .consAdt rfl rfl hd rfl rfl (by intro j hj; simp at hj)
      (by decide) rfl rfl ?_
    intro i hi
    simp at hi
  have hr : EnvRead pullbackCounterEnv ⟨0, []⟩ pullbackCounterValue :=
    .base rfl (.base rfl rfl)
  have hrChild := hr.append (Read.ifThenElse rfl rfl (.base rfl rfl))
  have hwChild := Env.wellFormed_read_at pullbackCounter_wf.bindingsWf hrChild
  have hchild : SharedSubtypeVT pullbackCounterD .empty .empty
      (.adt "Two" 0 true none [] []) target := by
    exact .cons rfl rfl rfl (by intro j hj; simp at hj) rfl (by intro i hi; simp at hi)
  refine ⟨pullbackCounterD, .empty, .empty, pullbackCounterEnv, ⟨0, []⟩,
    pullbackCounterValue, initial, base, target, pullbackCounter_wf, hr, hwInitial,
    ?_, ?_, .ifThenElseElim rfl (.refl rfl) (.refl rfl), ?_, ?_,
    .ifThenElseElim rfl hchild (.refl rfl), ?_⟩
  · simp [initial, base, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  · simp [base, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  · simpa only [base, target, pullbackCounterDecl, BC.TypeDecl.fieldTypes,
      BC.TypeDecl.ctor, List.getElem?_cons_zero, Option.getD_some, List.map_nil] using
      (BC.ConstructorRefines.fold (αs := []) (τs := []) hd (by decide : 0 < pullbackCounterDecl.constructors.length))
  · exact .ifThenElseTrue rfl rfl
      (SharedSubtypeVT.trans pullbackCounterD_wf hwChild hchild hfold) hfold
  · rintro ⟨ζ, hc, hs, ht⟩
    have he : ζ = initial := by simpa only [initial, BC.ConstructorRefines] using hc
    subst ζ
    have htag := constructorTag_shared ht pullbackCounterD_wf hwInitial 0
      (by simp only [target, constructorTag])
    have htwo : ¬ ∃ td, pullbackCounterD.HasTypeDecl "Two" td ∧ td.constructors.length = 1 := by
      rintro ⟨td, htd, hlen⟩
      cases hd.unique htd
      simp [pullbackCounterDecl] at hlen
    simp only [initial, base, constructorTag, if_neg htwo, reduceCtorEq] at htag

end BorrowCheck.LLBCA

end
