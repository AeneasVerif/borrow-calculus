module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.RenSubst
public import BorrowCheck.BC.Proofs.StatementRank
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Interpret semantic operand annotations in the simulation namespace. -/
def operandWithSymbolicIds (ν : SymbolicId → SymbolicId) : BC.Operand → BC.Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (operandWithSymbolicIds ν))
  | .cons T n τs ops =>
      .cons T n τs (ops.map (operandWithSymbolicIds ν))

def rvalueWithSymbolicIds (ν : SymbolicId → SymbolicId) : BC.Rvalue → BC.Rvalue
  | .op op => .op (operandWithSymbolicIds ν op)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp op a b => .binOp op (operandWithSymbolicIds ν a) (operandWithSymbolicIds ν b)
  | .unOp op a => .unOp op (operandWithSymbolicIds ν a)
  | .cast a τ => .cast (operandWithSymbolicIds ν a) τ
  | .new a => .new (operandWithSymbolicIds ν a)
  -- The type arguments of a function pointer are source syntax: their symbolic ids are
  -- interface symbolic ids (`rvalueSymbolicIds`), which the namespace maps fix.
  | .fnPtr f n κs τs => .fnPtr f n κs τs

mutual
/-- Proof-interface interpretation, not an operational renaming rule. -/
def statementWithSymbolicIds (ν : SymbolicId → SymbolicId) : BC.Statement → BC.Statement
  | .assign p rv => .assign p (rvalueWithSymbolicIds ν rv)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f αs (τs.map (BC.Ty.substSymbolicIds ν)) (ops.map (operandWithSymbolicIds ν))
  | .callPtr p op αs ops =>
      .callPtr p (operandWithSymbolicIds ν op) αs (ops.map (operandWithSymbolicIds ν))
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p bs fallback =>
      .switch p (literalBranchesWithSymbolicIds ν bs) (fallbackWithSymbolicIds ν fallback)
  | .match p bs => .match p (constructorBranchesWithSymbolicIds ν bs)
  | .loop b => .loop (blockWithSymbolicIds ν b)

def blockWithSymbolicIds (ν : SymbolicId → SymbolicId) : BC.Block → BC.Block
  | [] => []
  | s :: b => statementWithSymbolicIds ν s :: blockWithSymbolicIds ν b

def literalBranchesWithSymbolicIds (ν : SymbolicId → SymbolicId) :
    BC.PartialMap BC.Literal.Val BC.Block → BC.PartialMap BC.Literal.Val BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun l h => blockWithSymbolicIds ν (get l h)⟩

def constructorBranchesWithSymbolicIds (ν : SymbolicId → SymbolicId) :
    BC.PartialMap Nat BC.Block → BC.PartialMap Nat BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun n h => blockWithSymbolicIds ν (get n h)⟩

def fallbackWithSymbolicIds (ν : SymbolicId → SymbolicId) : Option BC.Block → Option BC.Block
  | none => none
  | some b => some (blockWithSymbolicIds ν b)
end

def operandSymbolicIds : BC.Operand → Finset SymbolicId
  | .move _ | .copy _ | .lit _ => ∅
  | .tuple ops => ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅
  | .cons _ _ _ ops => ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅

def rvalueSymbolicIds : BC.Rvalue → Finset SymbolicId
  | .op op | .unOp _ op | .new op | .cast op _ => operandSymbolicIds op
  | .mutBorrow _ | .shrBorrow _ | .resBorrow _ => ∅
  | .binOp _ a b => operandSymbolicIds a ∪ operandSymbolicIds b
  | .fnPtr _ _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅

mutual
/-- Source interface identities that a fresh checking-derivation map must fix. -/
def statementSymbolicIds : BC.Statement → Finset SymbolicId
  | .assign _ rv => rvalueSymbolicIds rv
  | .abort | .free _ | .return | .break _ | .continue _ | .nop => ∅
  | .call _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ ∪
        ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅
  | .callPtr _ op _ ops =>
      operandSymbolicIds op ∪ ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅
  | .switch _ bs fallback => literalBranchSymbolicIds bs ∪ fallbackSymbolicIds fallback
  | .match _ bs => constructorBranchSymbolicIds bs
  | .loop b => blockSymbolicIds b

def blockSymbolicIds : BC.Block → Finset SymbolicId
  | [] => ∅
  | s :: b => statementSymbolicIds s ∪ blockSymbolicIds b

def literalBranchSymbolicIds : BC.PartialMap BC.Literal.Val BC.Block → Finset SymbolicId
  | ⟨dom, get⟩ => dom.attach.sup fun k => blockSymbolicIds (get k.1 k.2)

def constructorBranchSymbolicIds : BC.PartialMap Nat BC.Block → Finset SymbolicId
  | ⟨dom, get⟩ => dom.attach.sup fun k => blockSymbolicIds (get k.1 k.2)

def fallbackSymbolicIds : Option BC.Block → Finset SymbolicId
  | none => ∅
  | some b => blockSymbolicIds b
end

def outcomeWithSymbolicIds (ρ : SymbolicId → SymbolicId) : BC.Outcome → BC.Outcome
  | .state r Γ Ω => .state r Γ (Ω.substSymbolicIds ρ)

/-- Raw caller identities, including hidden saved payloads and semantic type images. -/
def sourceCallerSymbolicIds (f_d : BC.FunDecl) (σ : BC.RenSubst) (saved : Env) :
    Finset SymbolicId :=
  saved.symbolicIds ∪ f_d.typeVars.foldl (fun acc a => acc ∪ (σ.applyTy a).symbolicIds) ∅

/-- Entry support also reserves argument payloads and the enclosing continuation. -/
def sourceEntryImportedSymbolicIds (f_d : BC.FunDecl) (σ : BC.RenSubst)
    (saved entry : Env) (continuation : Finset SymbolicId) : Finset SymbolicId :=
  sourceCallerSymbolicIds f_d σ saved ∪ entry.symbolicIds ∪ continuation

/-- A proof-construction domain, not a runtime/global well-formedness condition. -/
def PreparedSourceNamespace (forbidden protectedSymbols : Finset SymbolicId) (Ω : BC.Env) : Prop :=
  Disjoint (Ω.symbolicIds ∪ protectedSymbols) forbidden

/-- Physical result maps retain the fixed interpretation of imported/interface identities. -/
def NamespaceAgrees (support : Finset SymbolicId) (ν₀ ν : SymbolicId → SymbolicId) : Prop :=
  ∀ s ∈ support, ν s = ν₀ s

/-- Existing source/interface identities are fixed; fresh choices avoid caller identities. -/
def PreparedCheckingMap (forbidden fixed : Finset SymbolicId)
    (ρ : SymbolicId → SymbolicId) : Prop :=
  Function.Injective ρ ∧ (∀ s ∈ fixed, ρ s = s) ∧ ∀ s, ρ s ∉ forbidden

/-- A concrete map candidate for disjoint fixed/forbidden supports.
    Non-fixed names move above both finite supports. -/
def prepareCheckingMap (forbidden fixed : Finset SymbolicId) (s : SymbolicId) : SymbolicId :=
  if s ∈ fixed then s else
    ⟨(forbidden ∪ fixed).sup (fun a => a.id) + 1 + s.id⟩

/-- Returning outcomes expose a selectable physical map preserving imported/interface names. -/
def Outcome.NamespaceResult (ν₀ : SymbolicId → SymbolicId) (support : Finset SymbolicId)
    (Out : Set BC.Outcome) : Outcome → Prop
  | .outOfFuel => True
  | .abort => True
  | .state r Γ Ω =>
      ∃ ν : SymbolicId → SymbolicId, Function.Injective ν ∧ NamespaceAgrees support ν₀ ν ∧
        BC.Outcome.state r Γ (Ω.toBCWithSymbolicIds ν) ∈ Out

/-- Instantiate already-interpreted checking types. Only inserted semantic
    type-variable images receive `ν`; existing source identities are unchanged.
    Bottom and constructor layout annotations use ordinary substitution. -/
def instantiateValueWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.Ty → BC.Ty
  | .lit l => .lit l
  | .var a => (σ.applyTy a).substSymbolicIds ν
  | .tuple τs => .tuple (τs.map (instantiateValueWithSymbolicIds ν σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (BC.LftVar.rename σ.applyLft))
        (instantiateValueWithSymbolicIds ν σ τ_p) (instantiateValueWithSymbolicIds ν σ τ_c)
  | .shrBorrow α τ => .shrBorrow (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbolicIds ν σ τ)
  | .mutLoan α τ => .mutLoan (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbolicIds ν σ τ)
  | .shrLoan α τ => .shrLoan (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbolicIds ν σ τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbolicIds ν σ τ_p)
        (β.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbolicIds ν σ τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbolicIds ν σ τ_p)
        (instantiateValueWithSymbolicIds ν σ τ_c) (β.map (BC.LftVar.rename σ.applyLft))
        (instantiateValueWithSymbolicIds ν σ τ_f)
  | .box τ => .box (instantiateValueWithSymbolicIds ν σ τ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (BC.LftVar.rename σ.applyLft)))
        (τs.map (instantiateValueWithSymbolicIds ν σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (BC.Ty.subst σ)) (υs.map (instantiateValueWithSymbolicIds ν σ))
  | .bot τ => .bot (τ.subst σ)
  | .fnPtr n C τs τ =>
      .fnPtr n
        (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.applyLft),
          c.longer.map (BC.LftVar.rename σ.applyLft)⟩))
        (τs.map (instantiateValueWithSymbolicIds ν σ.shift))
        (instantiateValueWithSymbolicIds ν σ.shift τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (instantiateValueWithSymbolicIds ν σ τ₀) (instantiateValueWithSymbolicIds ν σ τ₁)
  | .variants T τs V =>
      .variants T (τs.map (BC.Ty.subst σ))
        (V.map fun υs? => match _ : υs? with
          | none => none
          | some υs => some (υs.map (instantiateValueWithSymbolicIds ν σ)))

def instantiateEnvWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst)
    (Ω : BC.Env) : BC.Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, instantiateValueWithSymbolicIds ν σ τ)⟩

def instantiateOperandWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.Operand → BC.Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (instantiateOperandWithSymbolicIds ν σ))
  | .cons T n τs ops =>
      .cons T n (τs.map (BC.Ty.subst σ)) (ops.map (instantiateOperandWithSymbolicIds ν σ))

def instantiateRvalueWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.Rvalue → BC.Rvalue
  | .op op => .op (instantiateOperandWithSymbolicIds ν σ op)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp op a b =>
      .binOp op (instantiateOperandWithSymbolicIds ν σ a) (instantiateOperandWithSymbolicIds ν σ b)
  | .unOp op a => .unOp op (instantiateOperandWithSymbolicIds ν σ a)
  | .cast a τ => .cast (instantiateOperandWithSymbolicIds ν σ a) τ
  | .new a => .new (instantiateOperandWithSymbolicIds ν σ a)
  | .fnPtr f n κs τs =>
      .fnPtr f n (κs.map (BC.LftVar.rename σ.applyLft)) (τs.map (BC.Ty.subst σ))

mutual
/-- Context-sensitive instantiation preserves operand layouts while interpreting
    semantic CALL arguments; it does not rename the checking syntax again. -/
def instantiateStatementWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.Statement → BC.Statement
  | .assign p rv => .assign p (instantiateRvalueWithSymbolicIds ν σ rv)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map σ.applyLft) (τs.map (instantiateValueWithSymbolicIds ν σ))
        (ops.map (instantiateOperandWithSymbolicIds ν σ))
  | .callPtr p op αs ops =>
      .callPtr p (instantiateOperandWithSymbolicIds ν σ op) (αs.map σ.applyLft)
        (ops.map (instantiateOperandWithSymbolicIds ν σ))
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p bs fallback =>
      .switch p (instantiateLiteralBranchesWithSymbolicIds ν σ bs)
        (instantiateFallbackWithSymbolicIds ν σ fallback)
  | .match p bs => .match p (instantiateConstructorBranchesWithSymbolicIds ν σ bs)
  | .loop b => .loop (instantiateBlockWithSymbolicIds ν σ b)

def instantiateBlockWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.Block → BC.Block
  | [] => []
  | s :: b => instantiateStatementWithSymbolicIds ν σ s :: instantiateBlockWithSymbolicIds ν σ b

def instantiateLiteralBranchesWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.PartialMap BC.Literal.Val BC.Block → BC.PartialMap BC.Literal.Val BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun l h => instantiateBlockWithSymbolicIds ν σ (get l h)⟩

def instantiateConstructorBranchesWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    BC.PartialMap Nat BC.Block → BC.PartialMap Nat BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun n h => instantiateBlockWithSymbolicIds ν σ (get n h)⟩

def instantiateFallbackWithSymbolicIds (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) :
    Option BC.Block → Option BC.Block
  | none => none
  | some b => some (instantiateBlockWithSymbolicIds ν σ b)
end

end BorrowCheck.LLBCA

end
