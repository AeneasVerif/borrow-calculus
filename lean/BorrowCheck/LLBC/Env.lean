/-
  LLBC values and environments.
  See doc/Proofs/llbc.typ, Values and environments.
-/
module

public import BorrowCheck.BC.Rvalue
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A variable binder for the pointer languages (LLBC / LLBCA): either a named variable
    or an anonymous temporary. The Borrow Calculus itself only uses named bindings — its
    environments map variable names (`String`) directly — so `BC.Env` does not use this
    type. It is kept here as the shared binder definition aliased by `LLBC` and `LLBCA`. -/
inductive Binder where
  | named : String → Binder
  | anon : Binder
  deriving DecidableEq, Inhabited

end BorrowCheck.BC

namespace BorrowCheck.LLBC

structure LoanId where
  id : Nat
  deriving DecidableEq, Inhabited

structure BoxId where
  id : Nat
  deriving DecidableEq, Inhabited

def digitToSubscript (c : Char) : Char :=
  match c with
  | '0' => '₀' | '1' => '₁' | '2' => '₂' | '3' => '₃' | '4' => '₄'
  | '5' => '₅' | '6' => '₆' | '7' => '₇' | '8' => '₈' | '9' => '₉'
  | c => c

def toSubscript (n : Nat) : String :=
  (toString n).map digitToSubscript

instance : Repr LoanId where
  reprPrec ℓ _ := s!"ℓ{toSubscript ℓ.id}"

instance : ToString LoanId where
  toString ℓ := s!"ℓ{toSubscript ℓ.id}"

instance : Repr BoxId where
  reprPrec id_box _ := s!"id_box{toSubscript id_box.id}"

instance : ToString BoxId where
  toString id_box := s!"id_box{toSubscript id_box.id}"

abbrev Binder := BC.Binder
abbrev Literal := BC.Literal.Val
abbrev Projs := BC.Projs

/-- Stored BC types describe layout only. Shared borrows store the borrowed
    value's layout; cyclic mutable borrows store the full borrow's layout. -/
inductive Value where
  | lit : Literal → Value
  | tuple : List Value → Value
  | mutLoan : LoanId → BC.Value → Value
  | mutBorrow : LoanId → Value → Value
  | cyclicMutLoan : LoanId → BC.Value → Value
  | cyclicMutBorrow : LoanId → BC.Value → Value → Value
  | resBorrow : LoanId → BC.Value → Value
  | cyclicResBorrow : LoanId → BC.Value → Value
  | resLoan : LoanId → Value → BC.Value → Value
  | cyclicResLoan : LoanId → BC.Value → Value → Value
  | shrLoan : LoanId → Value → Value
  | shrBorrow : LoanId → BC.Value → Value
  | box : BoxId → Value → Value
  | adt : String → Nat → List BC.Value → List Value → Value
  | bot : BC.Value → Value
  /-- `FnPtr f ⟨τ⃗⟩`: a pointer to the function `f`, with its type arguments
      (but no lifetime arguments). -/
  | fnPtr : String → List BC.Value → Value
  deriving Inhabited

mutual
/-- All loan and borrow identifiers, including identifiers in nested values. -/
def Value.loans : Value → List LoanId
  | .lit _ | .bot _ | .fnPtr .. => []
  | .tuple vs | .adt _ _ _ vs => Values.loans vs
  | .mutLoan ℓ _ | .cyclicMutLoan ℓ _ | .shrBorrow ℓ _ => [ℓ]
  | .mutBorrow ℓ v | .cyclicMutBorrow ℓ _ v | .shrLoan ℓ v => ℓ :: v.loans
  | .resBorrow ℓ _ | .cyclicResBorrow ℓ _ => [ℓ]
  | .resLoan ℓ v _ | .cyclicResLoan ℓ _ v => ℓ :: v.loans
  | .box _ v => v.loans

def Values.loans : List Value → List LoanId
  | [] => []
  | v :: vs => v.loans ++ Values.loans vs
end

@[typst "loansOf" [true] false]
def Value.loanSet (v : Value) : Finset LoanId :=
  v.loans.toFinset

mutual
/-- Box identifiers in every nested value, independently of loan identifiers. -/
def Value.boxes : Value → List BoxId
  | .lit _ | .bot _ | .fnPtr .. | .mutLoan .. | .cyclicMutLoan ..
  | .shrBorrow .. | .resBorrow .. | .cyclicResBorrow .. => []
  | .tuple vs | .adt _ _ _ vs => Values.boxes vs
  | .mutBorrow _ v | .cyclicMutBorrow _ _ v | .shrLoan _ v
  | .resLoan _ v _ | .cyclicResLoan _ _ v => v.boxes
  | .box id_box v => id_box :: v.boxes

def Values.boxes : List Value → List BoxId
  | [] => []
  | v :: vs => v.boxes ++ Values.boxes vs
end

@[typst "boxesOf" [true] false]
def Value.boxSet (v : Value) : Finset BoxId :=
  v.boxes.toFinset

inductive EnvElem where
  | binding : Binder → Value → EnvElem
  | frame : EnvElem
  deriving Inhabited

structure Env where
  elems : List EnvElem
  deriving Inhabited

@[typst "bnil"]
def Env.empty : Env := ⟨[]⟩

@[typst "llbcCons" [true, true, true] false]
def Env.cons (b : Binder) (v : Value) (Ω : Env) : Env :=
  ⟨.binding b v :: Ω.elems⟩

@[typst "ebindings" [true] false]
def Env.bindings (Ω : Env) : List (Binder × Value) :=
  Ω.elems.filterMap fun e =>
    match e with
    | .binding b v => some (b, v)
    | .frame => none

@[typst "ecurframe" [true] false]
def Env.curFrame (Ω : Env) : Env :=
  ⟨Ω.elems.takeWhile (fun e => match e with | .frame => false | _ => true)⟩

@[typst "eoutframes" [true] false]
def Env.outFrames (Ω : Env) : Env :=
  ⟨(Ω.elems.dropWhile (fun e => match e with | .frame => false | _ => true)).drop 1⟩

/-- Positions count all elements, including frames. A frame has no value. -/
@[typst "elookup" [true, true] false]
def Env.lookup (Ω : Env) (i : Nat) : Option Value :=
  (Ω.elems[i]?).bind fun e =>
    match e with
    | .binding _ v => some v
    | .frame => none

/-- Only a binding at the specified element position is updated. -/
@[typst "eupdate" [true, true, true] false]
def Env.update (Ω : Env) (i : Nat) (v : Value) : Env :=
  match Ω.elems[i]? with
  | some (.binding b _) => ⟨Ω.elems.set i (.binding b v)⟩
  | _ => Ω

@[typst "ecurfindpos" [true, true] false]
def Env.findVarPos (Ω : Env) (x : String) : Option Nat :=
  Ω.curFrame.elems.findIdx? fun e =>
    match e with
    | .binding b _ => b == .named x
    | .frame => false

def Env.lookupVar (Ω : Env) (x : String) : Option Value :=
  (Ω.findVarPos x).bind Ω.lookup

def Env.loans (Ω : Env) : List LoanId :=
  Ω.bindings.flatMap fun (_, v) => v.loans

@[typst "loansOf" [true] false]
def Env.loanSet (Ω : Env) : Finset LoanId :=
  Ω.loans.toFinset

@[typst "boxesOf" [true] false]
def Env.boxSet (Ω : Env) : Finset BoxId :=
  (Ω.bindings.flatMap fun (_, v) => v.boxes).toFinset

@[typst "efresh" [true, true] false]
def Env.FreshLoan (Ω : Env) (ℓ : LoanId) : Prop :=
  ℓ ∉ Ω.loans

@[typst "epushanon" [true, true] false]
def Env.pushAnon (Ω : Env) (v : Value) : Env :=
  Ω.cons .anon v

@[typst "econsanon" [true, true] false]
def Env.consAnon (v : Value) (Ω : Env) : Env :=
  Ω.cons .anon v

@[typst "llbcConsAnonList" [true, true] false]
def Env.consAnonList : List Value → Env → Env
  | [], Ω => Ω
  | v :: vs, Ω => Env.consAnon v (Env.consAnonList vs Ω)

@[typst "epushframe" [true] false]
def Env.pushFrame (Ω : Env) : Env :=
  ⟨.frame :: Ω.elems⟩

@[typst "epushcallframe" [true, true] false]
def Env.pushCallFrame (Ω_c Ω : Env) : Env :=
  ⟨Ω_c.elems ++ .frame :: Ω.elems⟩

def Env.popFrameElems : List EnvElem → List EnvElem
  | [] => []
  | .frame :: es => es
  | .binding _ v :: es => .binding .anon v :: Env.popFrameElems es

@[typst "epopframe" [true] false]
def Env.popFrame (Ω : Env) : Env :=
  ⟨Env.popFrameElems Ω.elems⟩

attribute [typst "avlit" [true] false] Value.lit
attribute [typst "ttuple" [true] false] Value.tuple
attribute [typst "vml" [true, true]] Value.mutLoan
attribute [typst "vmb" [true, false]] Value.mutBorrow
attribute [typst "vcml" [true, true]] Value.cyclicMutLoan
attribute [typst "vcmb" [true, true, false]] Value.cyclicMutBorrow
attribute [typst "vrb" [true, true]] Value.resBorrow
attribute [typst "vcrb" [true, true]] Value.cyclicResBorrow
attribute [typst "vrl" [true, false, true]] Value.resLoan
attribute [typst "vcrl" [true, true, false]] Value.cyclicResLoan
attribute [typst "vsl" [true, false]] Value.shrLoan
attribute [typst "vsb" [true, true]] Value.shrBorrow
attribute [typst "vbox" [true, false]] Value.box
attribute [typst "vadt" [true, true, true, true]] Value.adt
attribute [typst "vbot" [true] false] Value.bot
attribute [typst "vfnptr" [true, true] false] Value.fnPtr
attribute [typst "ebinding" [true, true]] EnvElem.binding
attribute [typst "eframe"] EnvElem.frame
attribute [typst "llbcEnv" [true] false] Env.mk

end BorrowCheck.LLBC

end
