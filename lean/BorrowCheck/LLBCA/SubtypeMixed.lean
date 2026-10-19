module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.LLBCA.SharedSubtypeMixed
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.DocGen.Attr

@[expose] public section

/-!
# Mixed subtyping, mixed forgettability and mixed typing

`doc/Proofs/llbca.typ`, § Lifetime contexts and ghost lifetimes, *Mixed judgements*
(`fig-llbca-mixed-sub`, `fig-llbca-mixed-forget`): for a set `G` of lifetimes (in practice
`G ⊆ Γ.ghosts`), the mixed subtyping `𝒟, Δ, Γ, Α ⊢_G τ ≤ τ'` and the mixed forgettability
`𝒟, Δ, Γ, Α ⊢_G^inside τ ≤ ⊥` of an LLBCα lifetime context `Γ`, mutually recursive as in BC.
Their rules are those of BC's subtyping and forgettability (`BC.Subtype`, `BC.Forgettable`),
with the same premises in the same order: the lifetime premises (orderings, deadness, the
filters `filter(Γ, α^?, Α)`, the lifetime comparisons of `SubtypeMixed-Adt`, and in
forgettability `inside = true ∨ Γ ⊢ dead(β^?)`, the subsumption `∃ γ^? ∈ Α, Γ ⊢ β^? ≤ γ^?`
and `adt_lft_forgettable`) are read in `Γ` (in its underlying BC context); every premise
comparing types in the mixed subtyping or shared subtyping at the same `G` (in
`SubtypeMixed-MutableLoan-Right` and in the give-back of `ForgettableMixed-MutableBorrow`, in
the lifted `kill(Γ, α^?)` or `kill(Γ, β^?)`, which keeps the live ghosts), and every
forgettability premise in the mixed forgettability at the same `G`; except
`SubtypeMixed-FnPtr`, which compares two function-pointer types by BC's subtyping in
`kill(Γ, G)` (`Γ.toLftCtx.killSet G`) (`ForgettableMixed-FnPtr` has no premise, as in BC).

`⊢_ghost` is the instance at `G = Γ.ghosts` (`SubtypeGhost`, `ForgettableGhost`,
`SharedSubtypeGhost`, `HasTypeGhost`), whose function-pointer comparisons are read in the
typing context `Γ^ghost`. The mixed typing of an LLBCα value (`HasTypeMixed`, § Compatibility and typing)
is the member of the family for the typing of values.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp)

mutual

/-- Mixed subtyping `𝒟, Δ, Γ, Α ⊢_G τ ≤ τ'`: its lifetime skeleton is read in `Γ`, its
    forgettability premises in the mixed forgettability at the same `G`, and
    function-pointer types are compared in `kill(Γ, G)`. -/
@[rules "Mixed subtyping rules", "SubtypeMixed",
  typst "jsubmixed" [true, true, true, true, true, true, true]]
inductive SubtypeMixed :
    BC.DeclCtx → TyVarCtx → LftCtx → Finset BC.Lifetime → BC.LftSet → BC.Value → BC.Value →
      Prop where
  /-- SubtypeMixed-Refl -/
  | refl : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ τ : BC.Value},
      v₀ = τ →
      SubtypeMixed D Δ Γ G Α v₀ τ
  /-- SubtypeMixed-Trans -/
  | transRule : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {τ₀ τ₁ τ₂ : BC.Value},
      SubtypeMixed D Δ Γ G Α τ₀ τ₁ →
      SubtypeMixed D Δ Γ G Α τ₁ τ₂ →
      SubtypeMixed D Δ Γ G Α τ₀ τ₂
  /-- SubtypeMixed-Literal-Value -/
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value} {lit : BC.Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeMixed D Δ Γ G ∅ τ'_p τ_p →
      SubtypeMixed D Δ Γ G (BC.LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtypeMixed D Δ Γ G τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeMixed D Δ Γ G Α τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-ReservedBorrow -/
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α α' β β' : Option BC.Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeMixed D Δ Γ G (BC.LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeMixed D Δ Γ G ∅ τ'_f τ_f →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_f : BC.Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      LftDead Γ α →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_f : BC.Value},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-ReservedLoan -/
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α α' β β' : Option BC.Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeMixed D Δ Γ G ∅ τ'_p τ_p →
      SubtypeMixed D Δ Γ G (BC.LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeMixed D Δ Γ G Α τ_f τ'_f →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-ReservedLoan-Activate: the forgettability premise is the mixed one at
      the same `G`. -/
  | resLoanActivate : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_c τ_f : BC.Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      LftDead Γ α →
      BC.Compat D τ_c τ_f →
      ForgettableMixed D Δ Γ G ∅ false (.mutBorrow α τ_p τ_c) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_c τ_f : BC.Value},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeMixed D Δ Γ G (insert β Α) τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeMixed D Δ Γ G Α τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeMixed D Δ Γ G Α τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Bot: the forgettability premise is the mixed one at the same `G`. -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ τ τ_b : BC.Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ForgettableMixed D Δ Γ G Α false τ →
      BC.Compat D τ_b τ →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeMixed D Δ Γ G Α τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeMixed D Δ Γ G Α τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-MutableLoan-Right: the subtyping premise is read in the lifted
      `kill(Γ, α^?)`, which keeps the live ghosts, at the same `G`; the forgettability
      premise is the mixed one at the same `G`. -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeMixed D Δ (Γ.kill α) G Α τ τ' →
      ForgettableMixed D Δ Γ G Α true τ →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-MutableLoan-Same -/
  | mutLoanSame : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeMixed D Δ Γ G Α τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeMixed D Δ Γ G (insert α Α) τ τ' →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value} {τs τs' : List BC.Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeMixed D Δ Γ G Α τs[i] τs'[i]) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Adt: the lifetime comparisons are read in `Γ`. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {T : String} {T_d : BC.TypeDecl}
      {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value},
      v₀ = .adt T (αs.map BC.LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (hlenτ : τs.length = τs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (∀ j (hj : j < τs.length),
        SubtypeMixedV D Δ Γ G (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Cons -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List BC.Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeMixed D Δ Γ G Α υs[k] υs'[k]) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Cons-Adt -/
  | consAdt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {αs' : List (Option BC.Lifetime)} {τs τs' υs τf : List BC.Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeMixed D Δ Γ G Α υs[k] τf[k]) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-Adt-Struct -/
  | adtStruct : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value}
      {T : String} {T_d : BC.TypeDecl}
      {αs : List (Option BC.Lifetime)} {τs τs' υs τf : List BC.Value},
      v₀ = .adt T (αs.map BC.LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      -- the source is unfolded at its *own* arguments
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeMixed D Δ Γ G Α τf[k] υs[k]) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-FnPtr: two function-pointer types are compared by BC's subtyping in
      `kill(Γ, G)` (the whole instance of `Subtype-FnPtr`). -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {τ_fn τ'_fn : BC.Value}
      {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value},
      τ_fn = .fnPtr n C τs τ →
      τ'_fn = .fnPtr n C' τs' τ' →
      BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G) Α τ_fn τ'_fn →
      SubtypeMixed D Δ Γ G Α τ_fn τ'_fn
  /-- SubtypeMixed-Symbolic-Elim -/
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value} {s : BC.SymbolId} {τ_lit : BC.Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-SymbolicSubtype -/
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ : BC.Value} {s : BC.SymbolId} {τ_lit τ'_lit : BC.Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      SubtypeMixed D Δ Γ G Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeMixed D Δ Γ G Α v₀ v₁
  /-- SubtypeMixed-IfThenElse -/
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : BC.Value} {s : BC.SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeMixed D Δ Γ G Α τ₀ τ'₀ →
      SubtypeMixed D Δ Γ G Α τ₁ τ'₁ →
      SubtypeMixed D Δ Γ G Α v₀ v₁

/-- `subtype_G(𝒟, Δ, Γ, variance, τ, τ')`: mixed subtyping indexed by a variance, at
    `Α = ∅`. Invariance is mixed *equivalence*.

    Deliberately absent from `documentSections` (`DocGen/Sections.lean`): the
    reference only introduces it as an abbreviation, not as a rule figure. -/
@[rules "Variance-indexed mixed subtyping", "SubtypeMixedV",
  typst "vsubmixed" [true, true, true, true, true, true, true]]
inductive SubtypeMixedV :
    BC.DeclCtx → TyVarCtx → LftCtx → Finset BC.Lifetime → BC.Variance → BC.Value → BC.Value →
      Prop where
  /-- SubtypeMixedV-Covariant -/
  | covariant : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ∅ τ τ' →
      SubtypeMixedV D Δ Γ G .covariant τ τ'
  /-- SubtypeMixedV-Contravariant -/
  | contravariant : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ∅ τ' τ →
      SubtypeMixedV D Δ Γ G .contravariant τ τ'
  /-- SubtypeMixedV-Invariant -/
  | invariant : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ∅ τ τ' →
      SubtypeMixed D Δ Γ G ∅ τ' τ →
      SubtypeMixedV D Δ Γ G .invariant τ τ'

/-- Mixed forgettability `𝒟, Δ, Γ, Α ⊢_G^inside τ ≤ ⊥` of a BC type (`fig-llbca-mixed-forget`):
    the rules of BC's forgettability (`BC.Forgettable`), same premises in the same order. The
    lifetime premises (`inside = true ∨ Γ ⊢ dead(β^?)`, the subsumption
    `∃ γ^? ∈ Α, Γ ⊢ β^? ≤ γ^?`, `adt_lft_forgettable`) are read in `Γ`, the give-back of
    `ForgettableMixed-MutableBorrow` in the mixed subtyping at the lifted `kill(Γ, β^?)` and the
    same `G`, and the recursive premises at the same `G`. -/
@[rules "Mixed forgettability rules", "ForgettableMixed",
  typst "jforgetmixed" [true, true, true, true, true, true, true]]
inductive ForgettableMixed :
    BC.DeclCtx → TyVarCtx → LftCtx → Finset BC.Lifetime → BC.LftSet → Bool → BC.Value →
      Prop where
  /-- ForgettableMixed-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {name : String},
      v = .var name →
      TyVarForget Δ name →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v τ : BC.Value},
      v = .box τ →
      ForgettableMixed D Δ Γ G Α true τ →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {τ_lit : BC.Literal.Ty},
      v = .lit τ_lit →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {β : Option BC.Lifetime} {τ : BC.Value},
      v = .shrBorrow β τ →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v τ : BC.Value},
      v = .bot τ →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-FnPtr: no premise, as in BC. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {n : Nat} {C : List BC.LftVarConstraint}
      {τs : List BC.Value} {τ : BC.Value},
      v = .fnPtr n C τs τ →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {τs : List BC.Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length),
        ForgettableMixed D Δ Γ G Α inside τs[i]) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {β : Option BC.Lifetime} {τ : BC.Value},
      v = .mutLoan β τ →
      ForgettableMixed D Δ Γ G Α inside τ →
      (inside = true ∨ LftDead Γ β) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {β : Option BC.Lifetime} {τ : BC.Value},
      v = .shrLoan β τ →
      ForgettableMixed D Δ Γ G Α inside τ →
      (inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-MutableBorrow: the give-back is read in the mixed subtyping at the
      lifted `kill(Γ, β^?)`, which keeps the live ghosts, at the same `G`. -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {β : Option BC.Lifetime} {τ_p τ_c : BC.Value},
      v = .mutBorrow β τ_p τ_c →
      SubtypeMixed D Δ (Γ.kill β) G ∅ τ_c τ_p →
      ForgettableMixed D Δ Γ G ∅ true τ_c →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-ReservedBorrow -/
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {α β : Option BC.Lifetime} {τ_p τ_f : BC.Value},
      v = .resBorrow α τ_p β τ_f →
      ForgettableMixed D Δ Γ G Α inside (.mutBorrow β τ_f τ_p) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-ReservedLoan -/
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {α β : Option BC.Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ForgettableMixed D Δ Γ G Α inside (.mutBorrow α τ_p τ_c) →
      ForgettableMixed D Δ Γ G Α inside (.mutLoan β τ_f) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Adt: `adt_lft_forgettable` is read in `Γ`. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : BC.TypeDecl}
      {αs : List (Option BC.Lifetime)} {τs : List BC.Value},
      v = .adt T (αs.map BC.LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      BC.AdtLftForgettable D Γ T αs →
      (∀ j (hj : j < τs.length),
        T_d.forget[j]? = some true →
        ForgettableMixed D Δ Γ G ∅ false τs[j]) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Cons -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {τs υs : List BC.Value},
      v = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < υs.length), ForgettableMixed D Δ Γ G Α inside υs[k]) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Struct -/
  | struct : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : BC.TypeDecl}
      {αs : List (Option BC.Lifetime)} {τs τf : List BC.Value},
      v = .adt T (αs.map BC.LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      T_d.constructors.length = 1 →
      T_d.fieldTypes 0 αs τs = τf →
      (∀ k (hk : k < τf.length), ForgettableMixed D Δ Γ G Α inside τf[k]) →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-Symbolic -/
  | symbolic : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v : BC.Value} {s : BC.SymbolId} {τ_lit : BC.Literal.Ty},
      v = .symbolic s τ_lit →
      ForgettableMixed D Δ Γ G Α inside v
  /-- ForgettableMixed-IfThenElse -/
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
      {Α : BC.LftSet} {inside : Bool} {v τ₀ τ₁ : BC.Value} {s : BC.SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      ForgettableMixed D Δ Γ G Α inside τ₀ →
      ForgettableMixed D Δ Γ G Α inside τ₁ →
      ForgettableMixed D Δ Γ G Α inside v

end

attribute [docRule "Refl"] SubtypeMixed.refl
attribute [docRule "Trans"] SubtypeMixed.transRule
attribute [docRule "Literal-Value"] SubtypeMixed.literalValue
attribute [docRule "MutableBorrow"] SubtypeMixed.mutBorrow
attribute [docRule "SharedBorrow"] SubtypeMixed.shrBorrow
attribute [docRule "MutableLoan"] SubtypeMixed.mutLoan
attribute [docRule "ReservedBorrow"] SubtypeMixed.resBorrow
attribute [docRule "ReservedBorrow-Activate"] SubtypeMixed.resBorrowActivate
attribute [docRule "ReservedBorrow-Right"] SubtypeMixed.resBorrowRight
attribute [docRule "ReservedLoan"] SubtypeMixed.resLoan
attribute [docRule "ReservedLoan-Activate"] SubtypeMixed.resLoanActivate
attribute [docRule "ReservedLoan-Dead-Right"] SubtypeMixed.resLoanDeadRight
attribute [docRule "SharedLoan"] SubtypeMixed.shrLoan
attribute [docRule "SharedLoan-Subsumed"] SubtypeMixed.shrLoanSubsumed
attribute [docRule "Box"] SubtypeMixed.box
attribute [docRule "Bot"] SubtypeMixed.bot
attribute [docRule "MutableLoan-Dead-Left"] SubtypeMixed.mutLoanDeadLeft
attribute [docRule "SharedLoan-Dead-Left"] SubtypeMixed.shrLoanDeadLeft
attribute [docRule "MutableLoan-Right"] SubtypeMixed.mutLoanRight
attribute [docRule "MutableLoan-Same"] SubtypeMixed.mutLoanSame
attribute [docRule "SharedLoan-Right"] SubtypeMixed.shrLoanRight
attribute [docRule "Tuple"] SubtypeMixed.tuple
attribute [docRule "Adt"] SubtypeMixed.adt
attribute [docRule "Cons"] SubtypeMixed.cons
attribute [docRule "Cons-Adt"] SubtypeMixed.consAdt
attribute [docRule "Adt-Struct"] SubtypeMixed.adtStruct
attribute [docRule "FnPtr"] SubtypeMixed.fnPtr
attribute [docRule "Symbolic-Elim"] SubtypeMixed.symbolicElim
attribute [docRule "SymbolicSubtype"] SubtypeMixed.symbolicSubtype
attribute [docRule "IfThenElse"] SubtypeMixed.ifThenElse
attribute [docRule "Covariant"] SubtypeMixedV.covariant
attribute [docRule "Contravariant"] SubtypeMixedV.contravariant
attribute [docRule "Invariant"] SubtypeMixedV.invariant
attribute [docRule "Var"] ForgettableMixed.var
attribute [docRule "Box"] ForgettableMixed.box
attribute [docRule "Literal"] ForgettableMixed.lit
attribute [docRule "SharedBorrow"] ForgettableMixed.shrBorrow
attribute [docRule "Bot"] ForgettableMixed.bot
attribute [docRule "FnPtr"] ForgettableMixed.fnPtr
attribute [docRule "Tuple"] ForgettableMixed.tuple
attribute [docRule "MutableLoan"] ForgettableMixed.mutLoan
attribute [docRule "SharedLoan"] ForgettableMixed.shrLoan
attribute [docRule "MutableBorrow"] ForgettableMixed.mutBorrow
attribute [docRule "ReservedBorrow"] ForgettableMixed.resBorrow
attribute [docRule "ReservedLoan"] ForgettableMixed.resLoan
attribute [docRule "Adt"] ForgettableMixed.adt
attribute [docRule "Cons"] ForgettableMixed.cons
attribute [docRule "Struct"] ForgettableMixed.struct
attribute [docRule "Symbolic"] ForgettableMixed.symbolic
attribute [docRule "IfThenElse"] ForgettableMixed.ifThenElse

/-- `𝒟, Δ, Γ, Α ⊢_ghost τ ≤ τ'`: the mixed subtyping at `G = Γ.ghosts`, whose
    function-pointer comparisons are read in the typing context `Γ^ghost`. -/
@[typst "jsubmixed" [true, true, true, true, true, true]]
abbrev SubtypeGhost (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (τ τ' : BC.Value) : Prop :=
  SubtypeMixed D Δ Γ Γ.ghosts Α τ τ'

/-- `𝒟, Δ, Γ, Α ⊢_ghost^inside τ ≤ ⊥`: the mixed forgettability at `G = Γ.ghosts`. -/
@[typst "jforgetmixed" [true, true, true, true, true, true]]
abbrev ForgettableGhost (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (inside : Bool) (τ : BC.Value) : Prop :=
  ForgettableMixed D Δ Γ Γ.ghosts Α inside τ

/-- Mixed typing of an LLBCα value as a BC type, `𝒟, Δ, Γ, Α ⊢_G v ≤ τ`
    (§ Compatibility and typing): the value is converted exactly, then its BC type may be
    widened by the mixed subtyping at `G`. -/
@[typst "phas_type_mixed" [true, true, true, true, true, true, true]]
def HasTypeMixed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (G : Finset BC.Lifetime)
    (Α : BC.LftSet) (v : Value) (τ : BC.Value) : Prop :=
  SubtypeMixed D Δ Γ G Α v.toBC τ

/-- `𝒟, Δ, Γ, Α ⊢_ghost v ≤ τ`: the mixed typing at `G = Γ.ghosts`. Every typing of a value
    in the rules and in the invariant of LLBCα is read in it. -/
@[typst "phas_type_mixed" [true, true, true, true, true, true]]
abbrev HasTypeGhost (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Value) : Prop :=
  HasTypeMixed D Δ Γ Γ.ghosts Α v τ

end BorrowCheck.LLBCA

end
