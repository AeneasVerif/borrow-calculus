/-
  BorrowCheck.BC.FunDeclWellFormed — Well-formedness of function declarations, and borrow-checking

  See `doc/BC/16-functions.typ`.
-/
module

public import BorrowCheck.BC.TypeDeclWellFormed
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `Δ(f_d)`: the type-variable context of a function declaration — its bound
    type variables, with the `Move` constraints of its move clause, the `Copy`
    constraints of its copy clause and the `Forget` constraints of its forget
    clause (`doc/BC/16-functions.typ`). -/
@[typst "dtyvarctx" [true] false]
def FunDecl.tyVarCtx (f_d : FunDecl) : TyVarCtx :=
  { names := { a | a ∈ f_d.typeVars }
    constraints :=
      { c |
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.moveClause i = true ∧ c = ⟨f_d.typeVars[i], .move⟩) ∨
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.copyClause i = true ∧ c = ⟨f_d.typeVars[i], .copy⟩) ∨
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.forgetClause i = true ∧
            c = ⟨f_d.typeVars[i], .forget⟩) } }

/-- Type variables in constructor type arguments and nested operands. -/
def Operand.typeVars : Operand → Finset String
  | .move _ | .copy _ | .lit _ => ∅
  | .tuple ops => ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .cons _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅

def Rvalue.typeVars : Rvalue → Finset String
  | .op o | .unOp _ o | .cast o _ | .new o => o.typeVars
  | .mutBorrow _ | .shrBorrow _ | .resBorrow _ => ∅
  | .binOp _ op₀ op₁ => op₀.typeVars ∪ op₁.typeVars
  | .fnPtr _ _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅

/-- Symbolic ids in the type arguments of an rvalue, ignoring constructor operand
    layout arguments: only a function pointer creation carries type arguments
    that are not layout annotations. -/
def Rvalue.symbols : Rvalue → Finset SymbolId
  | .fnPtr _ _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .op _ | .mutBorrow _ | .shrBorrow _ | .resBorrow _ | .binOp .. | .unOp .. | .cast ..
  | .new _ => ∅

mutual
/-- Type variables in all type arguments and nested blocks of a statement. -/
def Statement.typeVars : Statement → Finset String
  | .assign _ rv => rv.typeVars
  | .abort | .free _ | .return | .break _ | .continue _ | .nop => ∅
  | .call _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .callPtr _ op _ ops =>
      op.typeVars ∪ ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .switch _ branches fallback =>
      Statement.typeVarsLitBranches branches ∪
        Statement.typeVarsFallback fallback
  | .match _ branches => Statement.typeVarsCtorBranches branches
  | .loop b => Block.typeVars b

def Statement.typeVarsLitBranches : PartialMap Literal.Val (List Statement) → Finset String
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.typeVars (get k.1 k.2)

def Statement.typeVarsCtorBranches : PartialMap Nat (List Statement) → Finset String
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.typeVars (get k.1 k.2)

def Statement.typeVarsFallback : Option (List Statement) → Finset String
  | none => ∅
  | some b => Block.typeVars b

def Block.typeVars : List Statement → Finset String
  | [] => ∅
  | s :: b => Statement.typeVars s ∪ Block.typeVars b
end

mutual
/-- Symbolic ids in source syntax, ignoring constructor operand layout arguments. -/
def Statement.symbols : Statement → Finset SymbolId
  | .assign _ rv => rv.symbols
  | .abort | .free _ | .return | .break _ | .continue _ | .nop | .callPtr .. => ∅
  | .call _ _ _ τs _ => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .switch _ branches fallback =>
      Statement.symbolsLitBranches branches ∪ Statement.symbolsFallback fallback
  | .match _ branches => Statement.symbolsCtorBranches branches
  | .loop b => Block.symbols b

def Statement.symbolsLitBranches : PartialMap Literal.Val (List Statement) → Finset SymbolId
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.symbols (get k.1 k.2)

def Statement.symbolsCtorBranches : PartialMap Nat (List Statement) → Finset SymbolId
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.symbols (get k.1 k.2)

def Statement.symbolsFallback : Option (List Statement) → Finset SymbolId
  | none => ∅
  | some b => Block.symbols b

def Block.symbols : List Statement → Finset SymbolId
  | [] => ∅
  | s :: b => Statement.symbols s ∪ Block.symbols b
end

/-! ### Well-formed function declarations

See `doc/BC/16-functions.typ` (§ Well-formed function declarations). -/

/-- A function declaration is *well formed* when its binders are pairwise
    distinct, its variables are pairwise distinct and distinct from `outVar`,
    its signature lifetimes and all type variables in its signature, locals
    and body are bound, no symbolic id occurs in its signature or body, its
    lifetime constraints and clauses only name bound lifetimes and type
    variables, every input, local and output type is well formed, no empty
    lifetime occurs in the signature, and the declared output type is
    moveable (in the order of `doc/BC/16-functions.typ`).

    The empty-lifetime condition is stated on the inputs and the output only:
    together they form the signature of the function. The declared type of a
    local is only ever used to build the `⊥` the local starts at
    (`FunDecl.env`), and no lifetime-sensitive judgement descends under a `⊥`. -/
@[typst "pwffundecl" [true, true] false]
def FunDecl.WellFormed (D : DeclCtx) (f_d : FunDecl) : Prop :=
  -- the binders are pairwise distinct
  f_d.lifetimes.Nodup ∧
  f_d.typeVars.Nodup ∧
  -- the variables are pairwise distinct, and none of them has the same name as the output variable
  ((f_d.inputs ++ f_d.locals).map Prod.fst).Nodup ∧
  (∀ p ∈ f_d.inputs ++ f_d.locals, p.1 ≠ outVar) ∧
  -- everything the *signature* refers to is bound
  (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.lifetimes ⊆ f_d.lifetimes.toFinset ∧
      τ.typeVars ⊆ f_d.typeVars.toFinset) ∧
  -- a local type is layout information only, so its *lifetimes* are left
  -- unconstrained; its type variables must still be bound
  (∀ τ ∈ f_d.locals.map Prod.snd, τ.typeVars ⊆ f_d.typeVars.toFinset) ∧
  -- the type variables of the body are bound
  Block.typeVars f_d.body ⊆ f_d.typeVars.toFinset ∧
  -- no symbolic id occurs in the signature or in the body
  (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbols = ∅) ∧
  Block.symbols f_d.body = ∅ ∧
  -- the declared lifetime constraints only relate bound lifetimes
  (∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes.toFinset ∧ c.longer ∈ f_d.lifetimes.toFinset) ∧
  -- the clauses only name bound type variables
  (∀ a ∈ f_d.move, a ∈ f_d.typeVars.toFinset) ∧
  (∀ a ∈ f_d.copy, a ∈ f_d.typeVars.toFinset) ∧
  (∀ a ∈ f_d.forget, a ∈ f_d.typeVars.toFinset) ∧
  -- every input, local and output type is well formed
  (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals → τ.WellFormed D f_d.tyVarCtx) ∧
  f_d.output.WellFormed D f_d.tyVarCtx ∧
  -- no empty lifetime occurs in the signature
  (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.noEmptyLifetime) ∧
  -- the output type is moveable: the caller *moves* the value held by `outVar`
  -- out of the callee frame (`doc/Proofs/llbca.typ`, `Eval-Call-Body-Return`),
  -- so the output type must be one a value can be moved at
  f_d.output.isMoveable D f_d.tyVarCtx

/-- Both lifetimes of every constraint of a well-formed function are bound. -/
@[grind →]
theorem FunDecl.WellFormed.validLftCtx {D : DeclCtx} {f_d : FunDecl}
    (hwf : f_d.WellFormed D) :
    ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes := by
  intro c hc
  simp only [FunDecl.WellFormed] at hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, hbound, _⟩
  simpa using hbound c hc

/-- Every type declaration *and* every function declaration of a declaration
    context is well formed, its type declarations have pairwise distinct names,
    and its function declarations have pairwise distinct names. -/
def DeclCtx.WellFormed (D : DeclCtx) : Prop :=
  (∀ T_d ∈ D.types, T_d.WellFormed D) ∧
  (∀ f_d ∈ D.funs, f_d.WellFormed D) ∧
  (D.types.map TypeDecl.name).Nodup ∧
  (D.funs.map FunDecl.name).Nodup

/-! ### Borrow-checking a function

See `doc/BC/16-functions.typ` (§ Borrow-checking a function). -/

/-- `Γ_(f_d)`: the lifetime context a function body is checked under. All the
    signature lifetimes are live *and frozen*: they must outlive the body.
    Both lifetimes of every exact declared constraint must be bound. -/
@[typst "dlftctx" [true, false] false]
def FunDecl.lftCtx (f_d : FunDecl)
    (hliveValid : ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes := by grind) : LftCtx :=
  { live := f_d.lifetimes.toFinset
    frozen := f_d.lifetimes.toFinset
    constraints := f_d.lifetimeConstraints.toFinset
    frozenLive := by grind
    liveValid := by grind }

/-- `Ω_(f_d)`: the environment a function body starts from — the inputs at their
    declared types, the locals uninitialized, and the output variable
    uninitialized.

    The variables are pushed in declaration order — first `outVar`, then the
    inputs, then the locals — and a binding is pushed at the *head* of
    `Env.bindings`, so the list runs locals-last-declared first and `outVar`
    last. -/
@[typst "denv" [true] false]
def FunDecl.env (f_d : FunDecl) : Env :=
  { bindings :=
      f_d.locals.reverse.map (fun p => (p.1, Value.bot p.2)) ++
        f_d.inputs.reverse ++
        [(outVar, Value.bot f_d.output)] }

/-- `𝒟 ⊢ f_d ✓`: the well-formed function declaration `f_d` *borrow-checks*
    under `𝒟`. Its well-formedness supplies the signature context's validity.

    Its body is evaluated in the contexts induced by its signature, and every
    outcome must be a proper return: every input and every local has
    been given back, the output variable holds a value of the declared output
    type, and the final lifetime context is included back in the signature
    context. -/
@[typst "jborrowchecks" [true, true, false] false]
def FunDecl.BorrowChecks (D : DeclCtx) (f_d : FunDecl)
    (hwf : f_d.WellFormed D) : Prop :=
  ∃ Out : Set Outcome,
    EvalBlock D f_d.tyVarCtx (f_d.lftCtx hwf.validLftCtx)
      f_d.env f_d.body Out ∧
    ∀ o ∈ Out,
      ∃ Γ' Ω',
        o = .state .«return» Γ' Ω' ∧
        (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
          ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
        (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧
          Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
        Γ'.Le (f_d.lftCtx hwf.validLftCtx)

/-- `⊢ 𝒟`: every function declaration of `𝒟` borrow-checks. The quantification
    over `hwf` is a Lean-only artefact: `𝒟 ⊢ f_d` is only stated for
    well-formed declarations, whose well-formedness supplies its contexts. -/
@[typst "jdeclsborrowcheck" [true] false]
def DeclCtx.BorrowChecks (D : DeclCtx) : Prop :=
  ∀ f f_d, D.HasFunDecl f f_d → ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf

end BorrowCheck.BC

end
