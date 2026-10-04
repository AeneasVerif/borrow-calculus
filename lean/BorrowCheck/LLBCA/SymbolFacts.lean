/-
  BorrowCheck.LLBCA.SymbolFacts — Symbol facts and type-guard resolution

  See `doc/Proofs/llbca.typ` (§ Symbol facts).
-/
module

public import Mathlib.Data.Finmap
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Symbol facts `S`: a finite partial map from symbols to literal values.
    Only Boolean entries resolve conditionals. -/
abbrev SymbolFacts := Finmap (fun _ : BC.SymbolId => BC.Literal.Val)

/-- `dom(S)`: the symbols for which `S` records a fact. -/
@[typst "sdom" [true] false]
def SymbolFacts.dom (S : SymbolFacts) : Finset BC.SymbolId := S.keys

/-- `guard_S(s) = b`: the symbol facts record the Boolean literal `b` for `s`.
    Unknown symbols and non-Boolean entries give no guard. -/
@[typst "pguard" [true, true] false]
def SymbolFacts.guard (S : SymbolFacts) (s : BC.SymbolId) : Option Bool :=
  match S.lookup s with
  | some (.bool b) => some b
  | _ => none

/-- `⌊τ⌋_S`: resolve the conditional types of `τ` whose guard is known in `S`.
    Literal, variable and symbolic types and bottom layouts are unchanged; the
    type arguments of an unfolded constructor are layouts and are unchanged,
    while its fields are resolved. All other constructors are homomorphic. -/
@[typst "presolve" [true, true] false]
def SymbolFacts.resolve (S : SymbolFacts) : BC.Value → BC.Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (resolve S))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (resolve S τ_p) (resolve S τ_c)
  | .shrBorrow α τ => .shrBorrow α (resolve S τ)
  | .mutLoan α τ => .mutLoan α (resolve S τ)
  | .shrLoan α τ => .shrLoan α (resolve S τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (resolve S τ_p) β (resolve S τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (resolve S τ_p) (resolve S τ_c) β (resolve S τ_f)
  | .box τ => .box (resolve S τ)
  | .adt T αs τs => .adt T αs (τs.map (resolve S))
  | .cons T n τs υs => .cons T n τs (υs.map (resolve S))
  | .bot τ => .bot τ
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      match SymbolFacts.guard S s with
      | some true => resolve S τ₀
      | some false => resolve S τ₁
      | none => .ifThenElse s (resolve S τ₀) (resolve S τ₁)

/-- Resolved shared comparison `𝒟, Δ, Γ ⊢_S τ ⊑ τ'`: BC shared subtyping
    between both sides resolved by `S`. -/
@[typst "jrssubtype" [true, true, true, true, true, true] false]
def ResolvedSharedSubtype (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (S : SymbolFacts) (τ τ' : BC.Value) : Prop :=
  BC.SharedSubtype D Δ Γ (SymbolFacts.resolve S τ) (SymbolFacts.resolve S τ')

end BorrowCheck.LLBCA

end
