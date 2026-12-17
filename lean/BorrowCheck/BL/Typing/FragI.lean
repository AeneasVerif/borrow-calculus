module

public import BorrowCheck.BL.Typing.FragPlaceI
public import BorrowCheck.BL.Typing.RuleCopyI
public import BorrowCheck.BL.Typing.RuleShrI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! The fragment of BC's judgements: each rule with the condition under which its lemma is proved, places in
    `Env.PlaceProjF`; every rule of BC has a constructor (`Rv-FnPtr` is `fnPtr`, `Eval-CallPtr` is `callPtr`). The
    forgetful maps to BC's judgements. -/

namespace BorrowCheck.BC

variable [BorrowCheck.BL.Adts]

open BorrowCheck.BL.RulesI BorrowCheck.BL.RawI BorrowCheck.BL.Clock

/-- BC's operands in the fragment. -/
inductive EvalOpF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Operand → Ty → Env → Prop where
  | move : ∀ {Ω op τ Ω' p π},
      op = .move p →
      Env.PlaceProjF D Γ Ω p .mut τ π →
      τ.Moveable D Δ →
      Env.Write Ω π (.bot τ) Ω' →
      EvalOpF D Δ Γ Ω op τ Ω'
  | copy : ∀ {Ω op τ τ' p π},
      op = .copy p →
      Env.PlaceProjF D Γ Ω p .immut τ π →
      Copy D Δ τ τ' →
      EvalOpF D Δ Γ Ω op τ' Ω
  | literal : ∀ {Ω op τ_lit} {lit : Literal.Val},
      op = .lit lit →
      τ_lit = lit.toType →
      EvalOpF D Δ Γ Ω op τ_lit Ω
  | literalValue : ∀ {Ω op τ} {lit : Literal.Val},
      op = .lit lit →
      τ = .lit (.val lit) →
      EvalOpF D Δ Γ Ω op τ Ω
  | tuple : ∀ {Ω op τ Ω'} {n : Nat} {ops : List Operand} {τs : List Ty}
      {Ωs : List Env},
      op = .tuple ops →
      τ = .tuple τs →
      (hops : ops.length = n) →
      (hτs : τs.length = n) →
      (hΩs : Ωs.length = n + 1) →
      Ωs[0] = Ω →
      Ωs[n] = Ω' →
      (∀ i (hi : i < n), EvalOpF D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1]) →
      EvalOpF D Δ Γ Ω op τ Ω'
  | cons : ∀ {Ω op τ Ω'} {T : String} {n m : Nat} {τs : List Ty}
      {ops : List Operand} {υs : List Ty} {Ωs : List Env} {T_d : TypeDecl}
      {σ : Subst},
      op = .cons T n τs ops →
      τ = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      T_d.typeVars.length = τs.length →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      (hm : m = (T_d.ctor n).fields.length) →
      (hops : ops.length = m) →
      (hυs : υs.length = m) →
      (hΩs : Ωs.length = m + 1) →
      Ωs[0] = Ω →
      Ωs[m] = Ω' →
      (∀ k (hk : k < m), EvalOpF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      σ = T_d.substParams T_d.emptyLftArgs τs →
      (∀ k (hk : k < m), Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs[k]) →
      EvalOpF D Δ Γ Ω op τ Ω'

/-- BC's rvalues in the fragment. -/
inductive EvalRvF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (rv : Rvalue) :
    Ty → Env → Prop where
  | op : ∀ {τ Ω' op},
      rv = .op op →
      EvalOpF D Δ Γ Ω op τ Ω' →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | mutBorrow : ∀ {τ Ω' p τ_c τ_p π} {α β : Lifetime},
      rv = .mutBorrow p →
      Env.PlaceProjF D Γ Ω p .mut τ_c π →
      Compat D τ_p τ_c →
      Ty.ValidLifetimes Γ τ_p →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Env.Write Ω π (.mutLoan (some α) τ_p) Ω' →
      τ = .mutBorrow (some β) τ_p τ_c →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | resBorrow : ∀ {τ Ω' p τ_p τ_c τ_f π} {α β : Lifetime},
      rv = .resBorrow p →
      Env.PlaceProjF D Γ Ω p .mut τ_c π →
      LftLive Γ α →
      LftLe Γ (some α) (some β) →
      Compat D τ_p τ_c →
      Compat D τ_p τ_f →
      τ_p.ValidLifetimes Γ →
      τ_f.ValidLifetimes Γ →
      Env.Write Ω π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω' →
      τ = .resBorrow (some α) τ_p (some β) τ_f →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | shrBorrowFresh : ∀ {τ_rv Ω' p τ π} {α β : Lifetime},
      rv = .shrBorrow p →
      Env.PlaceProjF D Γ Ω p .noDerefShr τ π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Ty.ValidLifetimes Γ τ →
      Env.Write Ω π (.shrLoan (some α) τ) Ω' →
      τ_rv = .shrBorrow (some β) τ →
      EvalRvF D Δ Γ Ω rv τ_rv Ω'
  | shrBorrowBorrow : ∀ {τ_rv p τ_l τ π π' P} {α β : Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      Env.PlaceProjF D Γ Ω p .immut (.shrBorrow (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Ty.PlaceProjF D Γ τ_l P (.deref β) τ π' →
      Ty.ValidLifetimes Γ τ →
      τ_rv = .shrBorrow (some β) τ →
      EvalRvF D Δ Γ Ω rv τ_rv Ω
  | shrBorrowLoan : ∀ {τ_rv p τ_l τ π π' P} {α β : Lifetime},
      rv = .shrBorrow (p ++ P) →
      Env.PlaceProjF D Γ Ω p .noDerefShr (.shrLoan (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Ty.PlaceProjF D Γ τ_l P (.deref β) τ π' →
      Ty.ValidLifetimes Γ τ →
      τ_rv = .shrBorrow (some β) τ →
      EvalRvF D Δ Γ Ω rv τ_rv Ω
  | boolNot : ∀ {τ Ω' op},
      rv = .unOp .not op →
      EvalOpF D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | binOpArith : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_arith» : ArithOp} {τ_int : IntTy},
      rv = .binOp (.arith «⊙_arith») op₁ op₂ →
      EvalOpF D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOpF D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω₂
  | binOpCmp : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_cmp» : CmpOp} {τ_int : IntTy},
      rv = .binOp (.cmp «⊙_cmp») op₁ op₂ →
      EvalOpF D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOpF D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit .bool →
      EvalRvF D Δ Γ Ω rv τ Ω₂
  | binOpBoolCmp : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_cmp» : CmpOp},
      rv = .binOp (.cmp «⊙_cmp») op₁ op₂ →
      EvalOpF D Δ Γ Ω op₁ (.lit .bool) Ω₁ →
      EvalOpF D Δ Γ Ω₁ op₂ (.lit .bool) Ω₂ →
      τ = .lit .bool →
      EvalRvF D Δ Γ Ω rv τ Ω₂
  | intNot : ∀ {τ Ω' op} {τ_int : IntTy},
      rv = .unOp .not op →
      EvalOpF D Δ Γ Ω op (.lit (.int τ_int)) Ω' →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | intNeg : ∀ {τ Ω' op} {τ_int : IntTy},
      rv = .unOp .neg op →
      EvalOpF D Δ Γ Ω op (.lit (.int τ_int)) Ω' →
      τ_int.signed →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | binOpBit : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_bit» : BitOp} {τ_int : IntTy},
      rv = .binOp (.bit «⊙_bit») op₁ op₂ →
      EvalOpF D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOpF D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω₂
  | binOpBoolBit : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_bit» : BitOp},
      rv = .binOp (.bit «⊙_bit») op₁ op₂ →
      EvalOpF D Δ Γ Ω op₁ (.lit .bool) Ω₁ →
      EvalOpF D Δ Γ Ω₁ op₂ (.lit .bool) Ω₂ →
      τ = .lit .bool →
      EvalRvF D Δ Γ Ω rv τ Ω₂
  | binOpShift : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_shift» : ShiftOp} {τ_int τ'_int : IntTy},
      rv = .binOp (.shift «⊙_shift») op₁ op₂ →
      EvalOpF D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOpF D Δ Γ Ω₁ op₂ (.lit (.int τ'_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω₂
  | intCast : ∀ {τ Ω' op} {τ_int τ'_int : IntTy},
      rv = .cast op τ_int →
      EvalOpF D Δ Γ Ω op (.lit (.int τ'_int)) Ω' →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | boolCast : ∀ {τ Ω' op} {τ_int : IntTy},
      rv = .cast op τ_int →
      EvalOpF D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit (.int τ_int) →
      EvalRvF D Δ Γ Ω rv τ Ω'
  | new : ∀ {τ_rv Ω' op τ},
      rv = .new op →
      EvalOpF D Δ Γ Ω op τ Ω' →
      τ_rv = .box τ →
      EvalRvF D Δ Γ Ω rv τ_rv Ω'
  | fnPtr : ∀ {Γ' : LftCtx} {f : String}
      {f_d : FunDecl} {n : Nat} {αs : List LftVar} {τs : List Ty}
      {βs : List Lifetime} {τ_fn : Ty} {C : List LftVarConstraint}
      {C_o : List LftOptConstraint} {τs' : List Ty} {τ' : Ty},
      rv = .fnPtr f n αs τs →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs) →
      τ_fn = D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs →
      D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ' →
      (∀ i (hi : i < αs.length),
        LftLiveOpt (Γ.addLives βs) (LftVar.openFree (βs.map some) αs[i])) →
      LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      Γ' = Γ.extend βs C_o →
      (∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs.length), f_d.varIsMove j = true →
        τs[j].Moveable D Δ) →
      (∀ j (hj : j < τs.length), f_d.varIsCopy j = true →
        Copyable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), f_d.varIsForget j = true →
        Forgettable D Δ Γ' ∅ false τs[j]) →
      (∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅) →
      EvalRvF D Δ Γ Ω rv τ_fn Ω

/-- BC's reorganisations in the fragment: the three rules that read a place take it in `Env.PlaceProjF`. -/
inductive ReorgF (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Env → LftCtx → Env → Prop where
  | refl : ∀ {Γ : LftCtx} {Ω : Env}, ReorgF D Δ Γ Ω Γ Ω
  | trans : ∀ {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env},
      ReorgF D Δ Γ Ω Γ₁ Ω₁ → ReorgF D Δ Γ₁ Ω₁ Γ' Ω' → ReorgF D Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {Α : Finset Lifetime},
      NoOutliveFrozen Γ Α → Env.Endable D Δ (Γ.kill Α) Ω → Env.EndLifetimes D (Γ.kill Α) Ω Ω' →
      Γ' = Γ.kill Α → ReorgF D Δ Γ Ω Γ' Ω'
  | equiv : ∀ {Γ Γ' : LftCtx} {Ω : Env}, LftCtx.Le Γ Γ' → LftCtx.Le Γ' Γ → ReorgF D Δ Γ Ω Γ' Ω
  | freshLifetime : ∀ {Γ : LftCtx} {Ω : Env} {α : Lifetime}, (hfresh : α ∉ Γ) → ReorgF D Δ Γ Ω (Γ.addLive α) Ω
  | addConstraint : ∀ {Γ : LftCtx} {Ω : Env} {α β : Lifetime},
      (hα : LftLive Γ α) → (hβ : LftLive Γ β) → ReorgF D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω
  | collapseLifetimes : ∀ {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime},
      (hmap : σ α = β) → (heq : LftEq Γ (some α) (some β)) → α ∉ Γ.frozen → (hfixed : ∀ α' ≠ α, σ α' = α') →
      ReorgF D Δ Γ Ω (LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω)
  | substLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) → (hfixed : ∀ α ∈ Γ.frozen, σ α = α) → LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' → ReorgF D Δ Γ Ω Γ' Ω'
  | subtype : ∀ {Γ : LftCtx} {Ω Ω' : Env},
      Env.Subtype D Δ Γ Ω Ω' → Env.ValidLifetimes Γ Ω' → ReorgF D Δ Γ Ω Γ Ω'
  | freshSymbolic : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p : Place} {π : Path} {τ_lit : Literal.Ty},
      s ∉ Ω.symbolicIds → Env.PlaceProjF D Γ Ω p .mut (.lit τ_lit) π → Env.Write Ω π (.symbolic s τ_lit) Ω' →
      ReorgF D Δ Γ Ω Γ Ω'
  | addIfThenElseTrue : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : Place} {π π' : Path} {τ τ' : Ty},
      Env.PlaceProjF D Γ Ω p .immut (.symbolic s (.val (.bool true))) π → Env.PlaceProjF D Γ Ω p' .mut τ π' →
      Compat D τ τ' → τ'.ValidLifetimes Γ → τ'.WellFormed D Δ → Env.Write Ω π' (.ifThenElse s τ τ') Ω' →
      ReorgF D Δ Γ Ω Γ Ω'
  | addIfThenElseFalse : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : Place} {π π' : Path} {τ τ' : Ty},
      Env.PlaceProjF D Γ Ω p .immut (.symbolic s (.val (.bool false))) π → Env.PlaceProjF D Γ Ω p' .mut τ π' →
      Compat D τ τ' → τ'.ValidLifetimes Γ → τ'.WellFormed D Δ → Env.Write Ω π' (.ifThenElse s τ' τ) Ω' →
      ReorgF D Δ Γ Ω Γ Ω'

theorem ReorgF.toBC {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : ReorgF D Δ Γ Ω Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | endLifetimes h₁ h₂ h₃ h₄ => exact .endLifetimes h₁ h₂ h₃ h₄
  | equiv h₁ h₂ => exact .equiv h₁ h₂
  | freshLifetime h => exact .freshLifetime h
  | addConstraint h₁ h₂ => exact .addConstraint h₁ h₂
  | collapseLifetimes h₁ h₂ h₃ h₄ => exact .collapseLifetimes h₁ h₂ h₃ h₄
  | substLifetimes h₁ h₂ h₃ h₄ => exact .substLifetimes h₁ h₂ h₃ h₄
  | subtype h₁ h₂ => exact .subtype h₁ h₂
  | freshSymbolic h₁ h₂ h₃ => exact .freshSymbolic h₁ h₂.toBC h₃
  | addIfThenElseTrue h₁ h₂ h₃ h₄ h₅ h₆ => exact .addIfThenElseTrue h₁.toBC h₂.toBC h₃ h₄ h₅ h₆
  | addIfThenElseFalse h₁ h₂ h₃ h₄ h₅ h₆ => exact .addIfThenElseFalse h₁.toBC h₂.toBC h₃ h₄ h₅ h₆

mutual

/-- BC's statements in the fragment. -/
inductive EvalStmtF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → Statement → Set Outcome → Prop where
  | abort : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
      s = .abort →
      Out = ∅ →
      EvalStmtF D Δ Γ Ω s Out
  | nop : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
      s = .nop →
      Out = {.state .unit Γ Ω} →
      EvalStmtF D Δ Γ Ω s Out
  | «return» : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
      s = .return →
      Out = {.state .«return» Γ Ω} →
      EvalStmtF D Δ Γ Ω s Out
  | «break» : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {n : Nat},
      s = .break n →
      Out = {.state (.break n) Γ Ω} →
      EvalStmtF D Δ Γ Ω s Out
  | «continue» : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {n : Nat},
      s = .continue n →
      Out = {.state (.continue n) Γ Ω} →
      EvalStmtF D Δ Γ Ω s Out
  | assign : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p rv τ_rv Ω₁ τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRvF D Δ Γ Ω rv τ_rv Ω₁ →
      Env.PlaceProjF D Γ Ω₁ p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_rv τ_dest →
      Env.Write Ω₁ π_dest τ_rv Ω₂ →
      Out = {.state .unit Γ Ω₂} →
      EvalStmtF D Δ Γ Ω s Out
  | free : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p τ π τ_b Ω'},
      s = .free p →
      Env.PlaceProjF D Γ Ω p .mut (.box τ) π →
      Forgettable D Δ Γ ∅ false τ →
      Compat D τ_b (.box τ) →
      Env.Write Ω π (.bot τ_b) Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmtF D Δ Γ Ω s Out
  | switch : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π τ_lit branches} {b_other : Option Block}
      {Outs : (lit : Literal.Val) → lit ∈ branches → Set Outcome}
      {Out_other : Set Outcome},
      s = .switch p branches b_other →
      Env.PlaceProjF D Γ Ω p .immut τ_lit π →
      τ_lit.IsLitType →
      (b_other = none →
        ∀ v_lit : Literal.Val, v_lit.HasType τ_lit → v_lit ∈ branches) →
      (∀ lit (hlit : lit ∈ branches), EvalBlockF D Δ Γ Ω branches[lit] (Outs lit hlit)) →
      (∀ lit (hlit : lit ∈ branches), Outs lit hlit ⊆ Out) →
      (∀ b, b_other = some b → EvalBlockF D Δ Γ Ω b Out_other) →
      (∀ b, b_other = some b → Out_other ⊆ Out) →
      EvalStmtF D Δ Γ Ω s Out
  | matchCons : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T n τs υs branches b_l} {Out_l : Set Outcome},
      s = .match p branches →
      Env.PlaceProjF D Γ Ω p .immut (.cons T n τs υs) π →
      (hn : n ∈ branches) →
      branches[n] = b_l →
      EvalBlockF D Δ Γ Ω b_l Out_l →
      Out_l ⊆ Out →
      EvalStmtF D Δ Γ Ω s Out
  /-- `Eval-Match` at a declared type. -/
  | matchAdt : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T τs T_d branches} {αs : List (Option Lifetime)} {σ : Subst}
      {Ωs : (k : Nat) → k ∈ branches → Env}
      {Outs : (k : Nat) → k ∈ branches → Set Outcome},
      s = .match p branches →
      Env.PlaceProjF D Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      (∀ k ∈ branches, k < T_d.constructors.length) →
      (∀ n < T_d.constructors.length, n ∈ branches) →
      σ = T_d.substParams αs τs →
      (∀ k (hk : k ∈ branches),
        Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst σ))) (Ωs k hk)) →
      (∀ k (hk : k ∈ branches), EvalBlockF D Δ Γ (Ωs k hk) branches[k] (Outs k hk)) →
      (∀ k (hk : k ∈ branches), Outs k hk ⊆ Out) →
      EvalStmtF D Δ Γ Ω s Out
  | loop : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out' : Set Outcome}
      {b Γ_f Ω_f} {Out : Set Outcome},
      s = .loop b →
      Γ.Le Γ_f →
      Env.Subtype D Δ Γ Ω Ω_f →
      Env.ValidLifetimes Γ_f Ω_f →
      EvalBlockF D Δ Γ_f Ω_f b Out →
      (∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out →
        r' ≠ .unit ∧
          (r' = .continue 0 → Γ'.Le Γ_f ∧ Env.Subtype D Δ Γ' Ω' Ω_f)) →
      Out' = {o' | ∃ o ∈ Out, o.lift = some o'} →
      EvalStmtF D Δ Γ Ω s Out'
  | call : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p f αs τs ops f_d m τ_out τ_dest π_dest Ω'} {σ : Subst}
      {Ωs : List Env} {υs : List Ty},
      s = .call p f αs τs ops →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      (hm : m = ops.length) →
      (hinputs : ops.length = f_d.inputs.length) →
      σ = f_d.substParams (αs.map some) τs →
      (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
      (∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      (∀ c ∈ f_d.lifetimeConstraints, LftLe Γ (σ.lftVars c.shorter) (σ.lftVars c.longer)) →
      (∀ j (hj : j < τs.length), f_d.varIsMove j = true →
        τs[j].Moveable D Δ) →
      (∀ j (hj : j < τs.length), f_d.varIsCopy j = true →
        Copyable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), f_d.varIsForget j = true →
        Forgettable D Δ Γ ∅ false τs[j]) →
      (hΩs : Ωs.length = m + 1) →
      Ωs[0] = Ω →
      (hυs : υs.length = m) →
      (∀ k (hk : k < ops.length), EvalOpF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      (∀ k (hk : k < ops.length),
        Subtype D Δ Γ ∅ υs[k] (Ty.subst σ f_d.inputs[k].2)) →
      τ_out = Ty.subst σ f_d.output →
      Env.PlaceProjF D Γ Ωs[m] p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_out τ_dest →
      Env.Write Ωs[m] π_dest τ_out Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmtF D Δ Γ Ω s Out
  | callPtr : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p op_f ops m τ_out τ'_out τ_dest π_dest Ω'} {n : Nat}
      {C : List LftVarConstraint} {C_o : List LftOptConstraint} {αs : List Lifetime}
      {τs τs' : List Ty} {Ωs : List Env} {υs : List Ty},
      s = .callPtr p op_f αs ops →
      (hΩs : Ωs.length = m + 1) →
      EvalOpF D Δ Γ Ω op_f (.fnPtr n C τs τ_out) Ωs[0] →
      αs.length = n →
      (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
      (∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some))) →
      τ'_out = τ_out.open (αs.map some) →
      LftVarConstraint.open (αs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      Γ.SatisfiesList C_o →
      (∀ k (hk : k < τs'.length), Ty.LiveLifetimes Γ τs'[k]) →
      Ty.LiveLifetimes Γ τ'_out →
      (hm : m = ops.length) →
      (hτs : ops.length = τs.length) →
      (hτs' : τs.length = τs'.length) →
      (hυs : υs.length = m) →
      (∀ k (hk : k < ops.length), EvalOpF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      (∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ υs[k] τs'[k]) →
      Env.PlaceProjF D Γ Ωs[m] p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ'_out τ_dest →
      Env.Write Ωs[m] π_dest τ'_out Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmtF D Δ Γ Ω s Out
  | switchSymbolic : ∀ {Γ : LftCtx} {Ω : Env} {stmt : Statement} {Out : Set Outcome}
      {p : Place} {π : Path} {s : SymbolicId}
      {branches : PartialMap Literal.Val Block}
      {b_true b_false : Block} {Ω_true Ω_false : Env} {Out_true Out_false : Set Outcome},
      stmt = .switch p branches none →
      branches.dom = {.bool true, .bool false} →
      branches[Literal.Val.bool true]? = some b_true →
      branches[Literal.Val.bool false]? = some b_false →
      Env.PlaceProjF D Γ Ω p .immut (.symbolic s .bool) π →
      Env.Expand s true Ω Ω_true →
      EvalBlockF D Δ Γ Ω_true b_true Out_true →
      Env.Expand s false Ω Ω_false →
      EvalBlockF D Δ Γ Ω_false b_false Out_false →
      Out_true ∪ Out_false ⊆ Out →
      EvalStmtF D Δ Γ Ω stmt Out

/-- BC's blocks in the fragment. -/
inductive EvalBlockF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → Block → Set Outcome → Prop where
  | empty : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome} {Γ' Ω'},
      b = [] →
      ReorgF D Δ Γ Ω Γ' Ω' →
      Out = {.state .unit Γ' Ω'} →
      EvalBlockF D Δ Γ Ω b Out
  | seq : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out' : Set Outcome}
      {s b_tail Γ' Ω'} {Out : Set Outcome} {cont : (o : Outcome) → o ∈ Out → Set Outcome},
      b = s :: b_tail →
      ReorgF D Δ Γ Ω Γ' Ω' →
      EvalStmtF D Δ Γ' Ω' s Out →
      (∀ o (ho : o ∈ Out), ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o →
        EvalBlockF D Δ Γ_o Ω_o b_tail (cont o ho)) →
      (∀ o (ho : o ∈ Out), (∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) →
        cont o ho = {o}) →
      Out' = ⋃ (o) (ho : o ∈ Out), cont o ho →
      EvalBlockF D Δ Γ Ω b Out'

end

theorem EvalOpF.toBC {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty}
    (h : EvalOpF D Δ Γ Ω op τ Ω') : EvalOp D Δ Γ Ω op τ Ω' := by
  induction h with
  | move h₁ hp hm hw => exact .move h₁ hp.toBC hm hw
  | copy h₁ hp hc => exact .copy h₁ hp.toBC hc
  | literal h₁ h₂ => exact .literal h₁ h₂
  | literalValue h₁ h₂ => exact .literalValue h₁ h₂
  | tuple h₁ h₂ hops hτs hΩs h0 hn _ ih => exact .tuple h₁ h₂ hops hτs hΩs h0 hn ih
  | cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' _ hσ hc ih =>
    exact .cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' ih hσ hc

theorem EvalRvF.toBC {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (h : EvalRvF D Δ Γ Ω rv τ Ω') : EvalRv D Δ Γ Ω rv τ Ω' := by
  cases h with
  | op h₁ h => exact .op h₁ h.toBC
  | mutBorrow h₁ hp hc hv hβ hl hw e => exact .mutBorrow h₁ hp.toBC hc hv hβ hl hw e
  | resBorrow h₁ hp hα hl hc hcf hvp hvf hw e => exact .resBorrow h₁ hp.toBC hα hl hc hcf hvp hvf hw e
  | shrBorrowFresh h₁ hp hβ hl hv hw e => exact .shrBorrowFresh h₁ hp.toBC hβ hl hv hw e
  | shrBorrowBorrow h₁ hp hβ hl hτ hv e => exact .shrBorrowBorrow h₁ hp.toBC hβ hl hτ.toBC hv e
  | shrBorrowLoan h₁ hp hβ hl hτ hv e => exact .shrBorrowLoan h₁ hp.toBC hβ hl hτ.toBC hv e
  | boolNot h₁ h e => exact .boolNot h₁ h.toBC e
  | binOpArith h₁ h h' e => exact .binOpArith h₁ h.toBC h'.toBC e
  | binOpCmp h₁ h h' e => exact .binOpCmp h₁ h.toBC h'.toBC e
  | binOpBoolCmp h₁ h h' e => exact .binOpBoolCmp h₁ h.toBC h'.toBC e
  | intNot h₁ h e => exact .intNot h₁ h.toBC e
  | intNeg h₁ h hs e => exact .intNeg h₁ h.toBC hs e
  | binOpBit h₁ h h' e => exact .binOpBit h₁ h.toBC h'.toBC e
  | binOpBoolBit h₁ h h' e => exact .binOpBoolBit h₁ h.toBC h'.toBC e
  | binOpShift h₁ h h' e => exact .binOpShift h₁ h.toBC h'.toBC e
  | intCast h₁ h e => exact .intCast h₁ h.toBC e
  | boolCast h₁ h e => exact .boolCast h₁ h.toBC e
  | new h₁ h e => exact .new h₁ h.toBC e
  | fnPtr a b c d e f g h i j k l m n o p => exact .fnPtr a b c d e f g h i j k l m n o p

mutual

theorem EvalStmtF.toBC {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} :
    EvalStmtF D Δ Γ Ω s Out → EvalStmt D Δ Γ Ω s Out
  | .abort h₁ h₂ => .abort h₁ h₂
  | .nop h₁ h₂ => .nop h₁ h₂
  | .return h₁ h₂ => .return h₁ h₂
  | .break h₁ h₂ => .break h₁ h₂
  | .continue h₁ h₂ => .continue h₁ h₂
  | .assign h₁ hrv hp hf hc hw hO => .assign h₁ hrv.toBC hp.toBC hf hc hw hO
  | .free h₁ hp hf hc hw hO => .free h₁ hp.toBC hf hc hw hO
  | .switch h₁ hp hlt hcov hb hsub hbo hsubo =>
    .switch h₁ hp.toBC hlt hcov (fun lit hlit => (hb lit hlit).toBC) hsub (fun b e => (hbo b e).toBC) hsubo
  | .matchCons h₁ hp hn hbl hb hsub => .matchCons h₁ hp.toBC hn hbl hb.toBC hsub
  | .matchAdt h₁ hp hT hk hcov hσ hw hb hsub =>
    .matchAdt h₁ hp.toBC hT hk hcov hσ hw (fun k hk => (hb k hk).toBC) hsub
  | .loop h₁ hle hsub hv hb hout hO => .loop h₁ hle hsub hv hb.toBC hout hO
  | .call h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd hcd hw hO =>
    .call h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs (fun k hk => (hev k hk).toBC) hsub hout
      hp.toBC hfd hcd hw hO
  | .callPtr h₁ hΩs hop c d e f g h i j hm hτs hτs' hυs hev hsub hp hfd hcd hw hO =>
    .callPtr h₁ hΩs hop.toBC c d e f g h i j hm hτs hτs' hυs (fun k hk => (hev k hk).toBC) hsub hp.toBC hfd hcd hw hO
  | .switchSymbolic h₁ hdom ht hf hp het hbt hef hbf hsub =>
    .switchSymbolic h₁ hdom ht hf hp.toBC het hbt.toBC hef hbf.toBC hsub

theorem EvalBlockF.toBC {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome} :
    EvalBlockF D Δ Γ Ω b Out → EvalBlock D Δ Γ Ω b Out
  | .empty h₁ hr hO => .empty h₁ hr.toBC hO
  | .seq h₁ hr hs hb hc hO => .seq h₁ hr.toBC hs.toBC (fun o ho Γ_o Ω_o e => (hb o ho Γ_o Ω_o e).toBC) hc hO

end

/-- BC's borrow check of a function, its body in the fragment: `FunDecl.BorrowChecks` on `EvalBlockF`. -/
def FunDecl.FragChecks (D : DeclCtx) (f_d : FunDecl) (hwf : f_d.WellFormed D) : Prop :=
  ∃ Out : Set Outcome,
    EvalBlockF D f_d.tyVarCtx (f_d.lftCtx hwf.validLftCtx) f_d.env f_d.body Out ∧
    ∀ o ∈ Out,
      ∃ Γ' Ω',
        o = .state .«return» Γ' Ω' ∧
        (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals → ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
        (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧ Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
        Γ'.Le (f_d.lftCtx hwf.validLftCtx)

/-- `FunDecl.FragChecks` with the names of the returned environments those of the declaration: the form the
    soundness proof consumes. The clause is free (`FunDecl.FragChecks.named`, `Typing/FragNamesI.lean`). -/
def FunDecl.BorrowChecksF (D : DeclCtx) (f_d : FunDecl) (hwf : f_d.WellFormed D) : Prop :=
  ∃ Out : Set Outcome,
    EvalBlockF D f_d.tyVarCtx (f_d.lftCtx hwf.validLftCtx) f_d.env f_d.body Out ∧
    ∀ o ∈ Out,
      ∃ Γ' Ω',
        o = .state .«return» Γ' Ω' ∧
        (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals → ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
        (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧ Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
        Γ'.Le (f_d.lftCtx hwf.validLftCtx) ∧ Ω'.bindings.map Prod.fst = f_d.env.bindings.map Prod.fst

/-- Every function of `D` borrow-checks in the fragment. -/
def DeclCtx.FragChecks (D : DeclCtx) : Prop :=
  ∃ hD : D.WellFormed, ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.FragChecks D (hD.funDecl hf)

theorem FunDecl.BorrowChecksF.plain {D : DeclCtx} {f_d : FunDecl} {hwf : f_d.WellFormed D}
    (h : f_d.BorrowChecksF D hwf) : f_d.FragChecks D hwf :=
  let ⟨Out, hb, ho⟩ := h
  ⟨Out, hb, fun o h => let ⟨Γ', Ω', e, h₁, h₂, h₃, _⟩ := ho o h; ⟨Γ', Ω', e, h₁, h₂, h₃⟩⟩

theorem FunDecl.FragChecks.toBC {D : DeclCtx} {f_d : FunDecl} {hwf : f_d.WellFormed D}
    (h : f_d.FragChecks D hwf) : f_d.BorrowChecks D hwf :=
  let ⟨Out, hb, ho⟩ := h
  ⟨Out, hb.toBC, ho⟩

theorem DeclCtx.FragChecks.toBC {D : DeclCtx} (h : D.FragChecks) : D.BorrowChecks :=
  let ⟨hD, hf⟩ := h
  ⟨hD, fun f f_d hfd => (hf f f_d hfd).toBC⟩

end BorrowCheck.BC
