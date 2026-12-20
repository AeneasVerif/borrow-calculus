module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBC.EvalStatement
public import BorrowCheck.BC.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-- `τ` with every lifetime erased (replaced by `∅`): two types are equal
    *up to lifetimes* when their erasures are equal. -/
@[typst "terase" [true] false]
def Ty.eraseLifetimes (τ : Ty) : Ty :=
  τ.mapOptLifetimes (fun _ => none)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Concrete conversion preserves data and permits compatible layout witnesses. -/
@[rules "Conversion from LLBCα values to LLBC", "ToLLBC",
  typst "jtollbc" [true, true, true, true] false]
inductive ToLLBC (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → LLBC.Value → Prop where
  | lit : ∀ {v : Value} {w : LLBC.Value} {q : Option (SymbolicId × Bool)}
      {transparent : Bool} {lit : BC.Literal.Val},
      v = .lit q ⟨transparent, lit⟩ →
      w = .lit lit →
      ToLLBC D Δ v w
  | var : ∀ {v v₀ : Value} {w : LLBC.Value} {a : String},
      v = .var a v₀ → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | tuple : ∀ {v : Value} {w : LLBC.Value} {vs : List Value} {ws : List LLBC.Value},
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), ToLLBC D Δ vs[i] ws[i]) →
      ToLLBC D Δ v w
  | mutLoan : ∀ {v : Value} {w : LLBC.Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ : BC.Ty} {τ_s : List BC.Ty},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      BC.Compat D (τ_f.subst Δ.layoutSubst) τ →
      w = .mutLoan ℓ τ →
      ToLLBC D Δ v w
  | mutBorrow : ∀ {v v_c : Value} {w w_c : LLBC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      ToLLBC D Δ v_c w_c →
      w = .mutBorrow ℓ w_c →
      ToLLBC D Δ v w
  | pinnedMutBorrow : ∀ {v v_c : Value} {w w_c : LLBC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      ToLLBC D Δ v_c w_c →
      w = .mutBorrow ℓ w_c →
      ToLLBC D Δ v w
  | deadMutBorrowNone : ∀ {v : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none →
      BC.Compat D ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) τ →
      w = .bot τ →
      ToLLBC D Δ v w
  | deadMutBorrowSome : ∀ {v v₀ : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀) → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | cyclicMutLoan : ∀ {v : Value} {w : LLBC.Value} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f τ : BC.Ty} {τ_s : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s →
      BC.Compat D (τ_f.subst Δ.layoutSubst) τ →
      w = .cyclicMutLoan ℓ τ →
      ToLLBC D Δ v w
  | cyclicMutBorrow : ∀ {v v_c : Value} {w w_c : LLBC.Value} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ : BC.Ty},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      BC.Compat D ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) τ →
      ToLLBC D Δ v_c w_c →
      w = .cyclicMutBorrow ℓ τ w_c →
      ToLLBC D Δ v w
  | virtualMutLoan : ∀ {v v₀ : Value} {w : LLBC.Value} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τ_s : List BC.Ty},
      v = .virtualMutLoan α₀ α v₀ τ_f τ_s →
      ToLLBC D Δ v₀ w →
      ToLLBC D Δ v w
  | fakeMutLoan : ∀ {v v₀ : Value} {w : LLBC.Value} {α : Option Lifetime},
      v = .fakeMutLoan α v₀ → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | shrLoan : ∀ {v v₀ : Value} {w w₀ : LLBC.Value} {vis : Bool}
      {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      ToLLBC D Δ v₀ w₀ →
      w = .shrLoan ℓ w₀ →
      ToLLBC D Δ v w
  | shrBorrow : ∀ {v : Value} {w : LLBC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      BC.Compat D (τ.subst Δ.layoutSubst) τ' →
      w = .shrBorrow ℓ τ' →
      ToLLBC D Δ v w
  | deadShrBorrowNone : ∀ {v : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ₀ τ τ' : BC.Ty},
      v = .deadShrBorrow α τ₀ τ none →
      BC.Compat D ((BC.Ty.shrBorrow α τ).subst Δ.layoutSubst) τ' →
      w = .bot τ' →
      ToLLBC D Δ v w
  | deadShrBorrowSome : ∀ {v v₀ : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ₀ τ : BC.Ty},
      v = .deadShrBorrow α τ₀ τ (some v₀) → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | resBorrow : ∀ {v : Value} {w : LLBC.Value} {res : Bool} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f τ : BC.Ty} {τs : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      BC.Compat D (τ_p.subst Δ.layoutSubst) τ →
      w = .resBorrow ℓ τ → ToLLBC D Δ v w
  | activatedResBorrow : ∀ {v v_b : Value} {w : LLBC.Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      ToLLBC D Δ v_b w → ToLLBC D Δ v w
  | cyclicResBorrow : ∀ {v : Value} {w : LLBC.Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p τ : BC.Ty} {τs : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      BC.Compat D (τ_p.subst Δ.layoutSubst) τ →
      w = .cyclicResBorrow ℓ τ → ToLLBC D Δ v w
  | resLoan : ∀ {v v_c : Value} {w w_c : LLBC.Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f τ : BC.Ty} {τs : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      ToLLBC D Δ v_c w_c → BC.Compat D (τ_f.subst Δ.layoutSubst) τ →
      w = .resLoan ℓ w_c τ →
      ToLLBC D Δ v w
  | activatedResLoan : ∀ {v v_l : Value} {w : LLBC.Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      ToLLBC D Δ v_l w → ToLLBC D Δ v w
  | cyclicResLoan : ∀ {v v_c : Value} {w w_c : LLBC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f τ : BC.Ty}
      {τs : List BC.Ty},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      ToLLBC D Δ v_c w_c → BC.Compat D (τ_f.subst Δ.layoutSubst) τ →
      w = .cyclicResLoan ℓ τ w_c → ToLLBC D Δ v w
  | box : ∀ {v v₀ : Value} {w w₀ : LLBC.Value} {id_box : LLBC.BoxId},
      v = .box v₀ → ToLLBC D Δ v₀ w₀ →
      w = .box id_box w₀ → ToLLBC D Δ v w
  | adt : ∀ {v : Value} {w : LLBC.Value} {T : String} {n : Nat}
      {cons : Bool} {αs? : Option AdtHeader} {τs τs' : List BC.Ty}
      {vs : List Value} {ws : List LLBC.Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool},
      v = .adt T n cons αs? τs vs ηs ζ φ →
      (htypes : τs.length = τs'.length) →
      (hvalues : vs.length = ws.length) →
      (∀ j (hj : j < τs.length), BC.Compat D (τs[j].subst Δ.layoutSubst) τs'[j]) →
      (∀ k (hk : k < vs.length), ToLLBC D Δ vs[k] ws[k]) →
      w = .adt T n τs' ws →
      ToLLBC D Δ v w
  /-- ToLLBC-Variants: a set of variants is an ADT value of its actual
      constructor in LLBC. -/
  | variants : ∀ {v : Value} {w : LLBC.Value} {T : String} {n : Nat}
      {τs τs' : List BC.Ty} {vs : List Value} {ws : List LLBC.Value}
      {V : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      (htypes : τs.length = τs'.length) →
      (hvalues : vs.length = ws.length) →
      (∀ j (hj : j < τs.length), BC.Compat D (τs[j].subst Δ.layoutSubst) τs'[j]) →
      (∀ k (hk : k < vs.length), ToLLBC D Δ vs[k] ws[k]) →
      w = .adt T n τs' ws →
      ToLLBC D Δ v w
  | botNone : ∀ {v : Value} {w : LLBC.Value} {τ τ' : BC.Ty},
      v = .bot none τ →
      BC.Compat D (τ.subst Δ.layoutSubst) τ' →
      w = .bot τ' →
      ToLLBC D Δ v w
  | botSome : ∀ {v v₀ : Value} {w : LLBC.Value} {τ : BC.Ty},
      v = .bot (some v₀) τ → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | ifThenElse : ∀ {source v : Value} {w : LLBC.Value}
      {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      ToLLBC D Δ v w →
      ToLLBC D Δ source w
  /-- ToLLBC-FnPtr: the type arguments are converted up to lifetimes (not up to
      compatibility, as for ADTs), because they are substituted in the body of
      the function when calling it. -/
  | fnPtr : ∀ {v : Value} {w : LLBC.Value} {f : String}
      {τs τs' : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τs'.map BC.Ty.eraseLifetimes =
        τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes) →
      w = .fnPtr f τs' →
      ToLLBC D Δ v w

/-- Pointwise conversion preserves named/anonymous binders and every frame. -/
@[rules "Conversion from LLBCα environments to LLBC", "ToLLBC-Env",
  typst "jtollbc" [true, true, true, true] false]
inductive EnvToLLBC (D : BC.DeclCtx) (Δ : TyVarCtx) : Env → LLBC.Env → Prop where
  | empty : ∀ {Ω_r : Env} {Ω_l : LLBC.Env} {U : Finset BC.LftConstraint},
      Ω_r = ⟨[], U⟩ → Ω_l = LLBC.Env.empty →
      EnvToLLBC D Δ Ω_r Ω_l
  | frame : ∀ {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env},
      Ω_r = Ω'_r.pushFrame → Ω_l = Ω'_l.pushFrame →
      EnvToLLBC D Δ Ω'_r Ω'_l →
      EnvToLLBC D Δ Ω_r Ω_l
  | binding : ∀ {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env}
      {b : Binder} {v : Value} {w : LLBC.Value},
      Ω_r = ⟨EnvElem.binding b v :: Ω'_r.elems, Ω'_r.upConstraints⟩ →
      Ω_l = Ω'_l.cons b w →
      ToLLBC D Δ v w →
      EnvToLLBC D Δ Ω'_r Ω'_l →
      EnvToLLBC D Δ Ω_r Ω_l

@[rules "Conversion from LLBCα outcomes to LLBC", "ToLLBC-Outcome",
  typst "jtollbc" [true, true, true, true] false]
inductive OutcomeToLLBC (D : BC.DeclCtx) (Δ : TyVarCtx) :
    Outcome → LLBC.Outcome → Prop where
  | abort : ∀ {o_r : Outcome} {o_l : LLBC.Outcome},
      o_r = .abort → o_l = .abort → OutcomeToLLBC D Δ o_r o_l
  | outOfFuel : ∀ {o_r : Outcome} {o_l : LLBC.Outcome},
      o_r = .outOfFuel → o_l = .outOfFuel → OutcomeToLLBC D Δ o_r o_l
  | state : ∀ {o_r : Outcome} {o_l : LLBC.Outcome} {r : BC.Result}
      {Γ : BC.LftCtx} {Ω_r : Env} {Ω_l : LLBC.Env},
      o_r = .state r Γ Ω_r → o_l = .state r Ω_l →
      EnvToLLBC D Δ Ω_r Ω_l →
      OutcomeToLLBC D Δ o_r o_l

attribute [docRule "Literal"] ToLLBC.lit
attribute [docRule "Var"] ToLLBC.var
attribute [docRule "Tuple"] ToLLBC.tuple
attribute [docRule "MutableLoan"] ToLLBC.mutLoan
attribute [docRule "MutableBorrow"] ToLLBC.mutBorrow
attribute [docRule "PinnedMutableBorrow"] ToLLBC.pinnedMutBorrow
attribute [docRule "DeadMutableBorrow-None"] ToLLBC.deadMutBorrowNone
attribute [docRule "DeadMutableBorrow-Some"] ToLLBC.deadMutBorrowSome
attribute [docRule "CyclicMutableLoan"] ToLLBC.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] ToLLBC.cyclicMutBorrow
attribute [docRule "VirtualMutableLoan"] ToLLBC.virtualMutLoan
attribute [docRule "FakeMutableLoan"] ToLLBC.fakeMutLoan
attribute [docRule "SharedLoan"] ToLLBC.shrLoan
attribute [docRule "SharedBorrow"] ToLLBC.shrBorrow
attribute [docRule "DeadSharedBorrow-None"] ToLLBC.deadShrBorrowNone
attribute [docRule "DeadSharedBorrow-Some"] ToLLBC.deadShrBorrowSome
attribute [docRule "ReservedBorrow"] ToLLBC.resBorrow
attribute [docRule "ActivatedReservedBorrow"] ToLLBC.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] ToLLBC.cyclicResBorrow
attribute [docRule "ReservedLoan"] ToLLBC.resLoan
attribute [docRule "ActivatedReservedLoan"] ToLLBC.activatedResLoan
attribute [docRule "CyclicReservedLoan"] ToLLBC.cyclicResLoan
attribute [docRule "Box"] ToLLBC.box
attribute [docRule "Adt"] ToLLBC.adt
attribute [docRule "Variants"] ToLLBC.variants
attribute [docRule "Bottom-None"] ToLLBC.botNone
attribute [docRule "Bottom-Some"] ToLLBC.botSome
attribute [docRule "IfThenElse"] ToLLBC.ifThenElse
attribute [docRule "FnPtr"] ToLLBC.fnPtr
attribute [docRule "Empty"] EnvToLLBC.empty
attribute [docRule "Frame"] EnvToLLBC.frame
attribute [docRule "Binding"] EnvToLLBC.binding
attribute [docRule "Abort"] OutcomeToLLBC.abort
attribute [docRule "OutOfFuel"] OutcomeToLLBC.outOfFuel
attribute [docRule "State"] OutcomeToLLBC.state

end BorrowCheck.LLBCA

end
