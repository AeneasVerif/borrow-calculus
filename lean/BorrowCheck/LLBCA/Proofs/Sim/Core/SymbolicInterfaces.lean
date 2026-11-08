module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.RenSubst
public import BorrowCheck.BC.Proofs.StatementRank
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Interpret semantic operand annotations in the simulation namespace. -/
def operandWithSymbols (ν : SymbolId → SymbolId) : BC.Operand → BC.Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (operandWithSymbols ν))
  | .cons T n τs ops =>
      .cons T n τs (ops.map (operandWithSymbols ν))

def rvalueWithSymbols (ν : SymbolId → SymbolId) : BC.Rvalue → BC.Rvalue
  | .op op => .op (operandWithSymbols ν op)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp op a b => .binOp op (operandWithSymbols ν a) (operandWithSymbols ν b)
  | .unOp op a => .unOp op (operandWithSymbols ν a)
  | .cast a τ => .cast (operandWithSymbols ν a) τ
  | .new a => .new (operandWithSymbols ν a)
  -- The type arguments of a function pointer are source syntax: their symbols are
  -- interface symbols (`rvalueSymbols`), which the namespace maps fix.
  | .fnPtr f n κs τs => .fnPtr f n κs τs

mutual
/-- Proof-interface interpretation, not an operational renaming rule. -/
def statementWithSymbols (ν : SymbolId → SymbolId) : BC.Statement → BC.Statement
  | .assign p rv => .assign p (rvalueWithSymbols ν rv)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f αs (τs.map (BC.Value.substSymbols ν)) (ops.map (operandWithSymbols ν))
  | .callPtr p op αs ops =>
      .callPtr p (operandWithSymbols ν op) αs (ops.map (operandWithSymbols ν))
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p bs fallback =>
      .switch p (literalBranchesWithSymbols ν bs) (fallbackWithSymbols ν fallback)
  | .match p bs => .match p (constructorBranchesWithSymbols ν bs)
  | .loop b => .loop (blockWithSymbols ν b)

def blockWithSymbols (ν : SymbolId → SymbolId) : BC.Block → BC.Block
  | [] => []
  | s :: b => statementWithSymbols ν s :: blockWithSymbols ν b

def literalBranchesWithSymbols (ν : SymbolId → SymbolId) :
    BC.PartialMap BC.Literal.Val BC.Block → BC.PartialMap BC.Literal.Val BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun l h => blockWithSymbols ν (get l h)⟩

def constructorBranchesWithSymbols (ν : SymbolId → SymbolId) :
    BC.PartialMap Nat BC.Block → BC.PartialMap Nat BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun n h => blockWithSymbols ν (get n h)⟩

def fallbackWithSymbols (ν : SymbolId → SymbolId) : Option BC.Block → Option BC.Block
  | none => none
  | some b => some (blockWithSymbols ν b)
end

def operandSymbols : BC.Operand → Finset SymbolId
  | .move _ | .copy _ | .lit _ => ∅
  | .tuple ops => ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅
  | .cons _ _ _ ops => ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅

def rvalueSymbols : BC.Rvalue → Finset SymbolId
  | .op op | .unOp _ op | .new op | .cast op _ => operandSymbols op
  | .mutBorrow _ | .shrBorrow _ | .resBorrow _ => ∅
  | .binOp _ a b => operandSymbols a ∪ operandSymbols b
  | .fnPtr _ _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅

mutual
/-- Source interface identities that a fresh checking-derivation map must fix. -/
def statementSymbols : BC.Statement → Finset SymbolId
  | .assign _ rv => rvalueSymbols rv
  | .abort | .free _ | .return | .break _ | .continue _ | .nop => ∅
  | .call _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ ∪
        ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅
  | .callPtr _ op _ ops =>
      operandSymbols op ∪ ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅
  | .switch _ bs fallback => literalBranchSymbols bs ∪ fallbackSymbols fallback
  | .match _ bs => constructorBranchSymbols bs
  | .loop b => blockSymbols b

def blockSymbols : BC.Block → Finset SymbolId
  | [] => ∅
  | s :: b => statementSymbols s ∪ blockSymbols b

def literalBranchSymbols : BC.PartialMap BC.Literal.Val BC.Block → Finset SymbolId
  | ⟨dom, get⟩ => dom.attach.sup fun k => blockSymbols (get k.1 k.2)

def constructorBranchSymbols : BC.PartialMap Nat BC.Block → Finset SymbolId
  | ⟨dom, get⟩ => dom.attach.sup fun k => blockSymbols (get k.1 k.2)

def fallbackSymbols : Option BC.Block → Finset SymbolId
  | none => ∅
  | some b => blockSymbols b
end

def outcomeWithSymbols (ρ : SymbolId → SymbolId) : BC.Outcome → BC.Outcome
  | .state r Γ Ω => .state r Γ (Ω.substSymbols ρ)

/-- Raw caller identities, including hidden saved payloads and semantic type images. -/
def sourceCallerSymbols (f_d : BC.FunDecl) (σ : BC.RenSubst) (saved : Env) :
    Finset SymbolId :=
  saved.symbols ∪ f_d.typeVars.foldl (fun acc a => acc ∪ (σ.applyTy a).symbols) ∅

/-- Entry support also reserves argument payloads and the enclosing continuation. -/
def sourceEntryImportedSymbols (f_d : BC.FunDecl) (σ : BC.RenSubst)
    (saved entry : Env) (continuation : Finset SymbolId) : Finset SymbolId :=
  sourceCallerSymbols f_d σ saved ∪ entry.symbols ∪ continuation

/-- A proof-construction domain, not a runtime/global well-formedness condition. -/
def PreparedSourceNamespace (forbidden protectedSymbols : Finset SymbolId) (Ω : BC.Env) : Prop :=
  Disjoint (Ω.symbols ∪ protectedSymbols) forbidden

/-- Physical result maps retain the fixed interpretation of imported/interface identities. -/
def NamespaceAgrees (support : Finset SymbolId) (ν₀ ν : SymbolId → SymbolId) : Prop :=
  ∀ s ∈ support, ν s = ν₀ s

/-- Existing source/interface identities are fixed; fresh choices avoid caller identities. -/
def PreparedCheckingMap (forbidden fixed : Finset SymbolId)
    (ρ : SymbolId → SymbolId) : Prop :=
  Function.Injective ρ ∧ (∀ s ∈ fixed, ρ s = s) ∧ ∀ s, ρ s ∉ forbidden

/-- A concrete map candidate for disjoint fixed/forbidden supports.
    Non-fixed names move above both finite supports. -/
def prepareCheckingMap (forbidden fixed : Finset SymbolId) (s : SymbolId) : SymbolId :=
  if s ∈ fixed then s else
    ⟨(forbidden ∪ fixed).sup (fun a => a.id) + 1 + s.id⟩

/-- Returning outcomes expose a selectable physical map preserving imported/interface names. -/
def Outcome.NamespaceResult (ν₀ : SymbolId → SymbolId) (support : Finset SymbolId)
    (Out : Set BC.Outcome) : Outcome → Prop
  | .outOfFuel => True
  | .abort => True
  | .state r Γ Ω =>
      ∃ ν : SymbolId → SymbolId, Function.Injective ν ∧ NamespaceAgrees support ν₀ ν ∧
        BC.Outcome.state r Γ (Ω.toBCWithSymbols ν) ∈ Out

/-- Instantiate already-interpreted checking types. Only inserted semantic
    type-variable images receive `ν`; existing source identities are unchanged.
    Bottom and constructor layout annotations use ordinary substitution. -/
def instantiateValueWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.Value → BC.Value
  | .lit l => .lit l
  | .var a => (σ.applyTy a).substSymbols ν
  | .tuple τs => .tuple (τs.map (instantiateValueWithSymbols ν σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (BC.LftVar.rename σ.applyLft))
        (instantiateValueWithSymbols ν σ τ_p) (instantiateValueWithSymbols ν σ τ_c)
  | .shrBorrow α τ => .shrBorrow (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbols ν σ τ)
  | .mutLoan α τ => .mutLoan (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbols ν σ τ)
  | .shrLoan α τ => .shrLoan (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbols ν σ τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbols ν σ τ_p)
        (β.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbols ν σ τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (BC.LftVar.rename σ.applyLft)) (instantiateValueWithSymbols ν σ τ_p)
        (instantiateValueWithSymbols ν σ τ_c) (β.map (BC.LftVar.rename σ.applyLft))
        (instantiateValueWithSymbols ν σ τ_f)
  | .box τ => .box (instantiateValueWithSymbols ν σ τ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (BC.LftVar.rename σ.applyLft)))
        (τs.map (instantiateValueWithSymbols ν σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (BC.Value.subst σ)) (υs.map (instantiateValueWithSymbols ν σ))
  | .bot τ => .bot (τ.subst σ)
  | .fnPtr n C τs τ =>
      .fnPtr n
        (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.applyLft),
          c.longer.map (BC.LftVar.rename σ.applyLft)⟩))
        (τs.map (instantiateValueWithSymbols ν σ.shift))
        (instantiateValueWithSymbols ν σ.shift τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (instantiateValueWithSymbols ν σ τ₀) (instantiateValueWithSymbols ν σ τ₁)

def instantiateEnvWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst)
    (Ω : BC.Env) : BC.Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, instantiateValueWithSymbols ν σ τ)⟩

def instantiateOperandWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.Operand → BC.Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (instantiateOperandWithSymbols ν σ))
  | .cons T n τs ops =>
      .cons T n (τs.map (BC.Value.subst σ)) (ops.map (instantiateOperandWithSymbols ν σ))

def instantiateRvalueWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.Rvalue → BC.Rvalue
  | .op op => .op (instantiateOperandWithSymbols ν σ op)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp op a b =>
      .binOp op (instantiateOperandWithSymbols ν σ a) (instantiateOperandWithSymbols ν σ b)
  | .unOp op a => .unOp op (instantiateOperandWithSymbols ν σ a)
  | .cast a τ => .cast (instantiateOperandWithSymbols ν σ a) τ
  | .new a => .new (instantiateOperandWithSymbols ν σ a)
  | .fnPtr f n κs τs =>
      .fnPtr f n (κs.map (BC.LftVar.rename σ.applyLft)) (τs.map (BC.Value.subst σ))

mutual
/-- Context-sensitive instantiation preserves operand layouts while interpreting
    semantic CALL arguments; it does not rename the checking syntax again. -/
def instantiateStatementWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.Statement → BC.Statement
  | .assign p rv => .assign p (instantiateRvalueWithSymbols ν σ rv)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map σ.applyLft) (τs.map (instantiateValueWithSymbols ν σ))
        (ops.map (instantiateOperandWithSymbols ν σ))
  | .callPtr p op αs ops =>
      .callPtr p (instantiateOperandWithSymbols ν σ op) (αs.map σ.applyLft)
        (ops.map (instantiateOperandWithSymbols ν σ))
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p bs fallback =>
      .switch p (instantiateLiteralBranchesWithSymbols ν σ bs)
        (instantiateFallbackWithSymbols ν σ fallback)
  | .match p bs => .match p (instantiateConstructorBranchesWithSymbols ν σ bs)
  | .loop b => .loop (instantiateBlockWithSymbols ν σ b)

def instantiateBlockWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.Block → BC.Block
  | [] => []
  | s :: b => instantiateStatementWithSymbols ν σ s :: instantiateBlockWithSymbols ν σ b

def instantiateLiteralBranchesWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.PartialMap BC.Literal.Val BC.Block → BC.PartialMap BC.Literal.Val BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun l h => instantiateBlockWithSymbols ν σ (get l h)⟩

def instantiateConstructorBranchesWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    BC.PartialMap Nat BC.Block → BC.PartialMap Nat BC.Block
  | ⟨dom, get⟩ => ⟨dom, fun n h => instantiateBlockWithSymbols ν σ (get n h)⟩

def instantiateFallbackWithSymbols (ν : SymbolId → SymbolId) (σ : BC.RenSubst) :
    Option BC.Block → Option BC.Block
  | none => none
  | some b => some (instantiateBlockWithSymbols ν σ b)
end

end BorrowCheck.LLBCA

end
