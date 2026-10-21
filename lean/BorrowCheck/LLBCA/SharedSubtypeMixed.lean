module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.LLBCA.Polarity
public import BorrowCheck.DocGen.Attr

@[expose] public section

/-!
# Mixed shared subtyping

`doc/Proofs/llbca.typ`, § Lifetime contexts and ghost lifetimes, *Mixed judgements*
(`fig-llbca-mixed-ssub`): for a set `G` of lifetimes (in practice `G ⊆ Γ.ghosts`), the
mixed shared subtyping `𝒟, Δ, Γ ⊢_G τ ≤ˢ τ'` of an LLBCα lifetime context `Γ`. Its rules
are those of BC's shared subtyping (`BC.SharedSubtype`), with the same premises in the
same order (and, in `SharedSubtypeMixed-Adt` at `ε ≠ ∘`, BC's shared subtyping in `Γ` of the
guarded type arguments, RC-18b): the lifetime premises are read in `Γ` (in its underlying BC
context), and
every shared-subtyping premise in the mixed judgement at the same `G` (in
`SharedSubtypeMixed-MutableLoan-Right`, in the lifted `kill(Γ, α^?)`, which keeps the live
ghosts), except `SharedSubtypeMixed-FnPtr`, which compares two function-pointer types by
BC's shared subtyping in `kill(Γ, G)` (`Γ.toLftCtx.killSet G`). The judgement also carries
the polarity `ε` (`Polarity`, paragraph *Polarity*), passed unchanged to every type premise
of the rules other than the rules for function pointers; `SharedSubtypeMixed-FnPtr` is the
rule at `∘`, and `-FnPtr-Pos`, `-FnPtr-Link`, `-FnPtr-Neg-Kill`, `-FnPtr-Neg-Local` the rules
at `+`/`±`, `±` and `−Γ_b`. `⊢_ghost` (`SharedSubtypeGhost`) is the instance at
`G = Γ.ghosts` and `ε = ∘`, whose function-pointer comparisons are read in the typing context
`Γ^ghost`; `SharedSubtypeGhostPol` is the instance at `G = Γ.ghosts` and any `ε`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp)

mutual

/-- Mixed shared subtyping `𝒟, Δ, Γ ⊢_G τ ≤ˢ τ'`: its lifetime skeleton is read in `Γ`,
    and function-pointer types are compared in `kill(Γ, G)`. -/
@[rules "Mixed shared subtyping rules", "SharedSubtypeMixed",
  typst "jssubmixed" [true, true, true, true, true, true, true]]
inductive SharedSubtypeMixed :
    BC.DeclCtx → TyVarCtx → LftCtx → Finset BC.Lifetime → Polarity → BC.Value → BC.Value → Prop where
  /-- SharedSubtypeMixed-Refl -/
  | refl : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ τ : BC.Value},
      v₀ = τ →
      SharedSubtypeMixed D Δ Γ G ε v₀ τ
  /-- SharedSubtypeMixed-Trans -/
  | transRule : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ₀ τ₁ τ₂ : BC.Value},
      SharedSubtypeMixed D Δ Γ G ε τ₀ τ₁ →
      SharedSubtypeMixed D Δ Γ G ε τ₁ τ₂ →
      SharedSubtypeMixed D Δ Γ G ε τ₀ τ₂
  /-- SharedSubtypeMixed-Literal-Value -/
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity}
      {v₀ v₁ : BC.Value} {lit : BC.Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SharedSubtypeMixed D Δ Γ G ε τ'_p τ_p →
      SharedSubtypeMixed D Δ Γ G ε τ_c τ'_c →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-SharedLoan (the lifetimes of the shared loans are
      unconstrained) -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-ReservedBorrow -/
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α α' β β' : Option BC.Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SharedSubtypeMixed D Δ Γ G ε τ_p τ'_p →
      SharedSubtypeMixed D Δ Γ G ε τ'_f τ_f →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_f : BC.Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      LftDead Γ α →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_f : BC.Value},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-ReservedLoan -/
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α α' β β' : Option BC.Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeMixed D Δ Γ G ε τ_c τ'_c →
      SharedSubtypeMixed D Δ Γ G ε τ_f τ'_f →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_c τ_f : BC.Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α β : Option BC.Lifetime} {τ_p τ_c τ_f : BC.Value},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ τ τ_p : BC.Value},
      v₀ = τ →
      v₁ = .bot τ_p →
      BC.Compat D τ τ_p →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-SharedLoan-Left (no dead premise) -/
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-MutableLoan-Right: the premise is read in the lifted
      `kill(Γ, α^?)`, which keeps the live ghosts, at the same `G`. -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SharedSubtypeMixed D Δ (Γ.kill α) G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {α : Option BC.Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {τs τs' : List BC.Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SharedSubtypeMixed D Δ Γ G ε τs[i] τs'[i]) →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Adt: at `ε ≠ ∘` the type arguments at the guarded positions of the
      declaration (`Guarded`) are also compared in `Γ` by BC's shared subtyping (RC-18b). -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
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
        SharedSubtypeMixedV D Δ Γ G ε (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), ε ≠ .circ → Guarded D T_d j →
        BC.SharedSubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Cons -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List BC.Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SharedSubtypeMixed D Δ Γ G ε υs[k] υs'[k]) →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Cons-Adt -/
  | consAdt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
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
      (∀ k (hk : k < υs.length), SharedSubtypeMixed D Δ Γ G ε υs[k] τf[k]) →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-Adt-Struct -/
  | adtStruct : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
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
      (∀ k (hk : k < τf.length), SharedSubtypeMixed D Δ Γ G ε τf[k] υs[k]) →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-FnPtr: at the polarity `∘`, two function-pointer types are compared
      by BC's shared subtyping in `kill(Γ, G)` (the whole instance of `SharedSubtype-FnPtr`). -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ_fn τ'_fn : BC.Value}
      {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value},
      ε = .circ →
      τ_fn = .fnPtr n C τs τ →
      τ'_fn = .fnPtr n C' τs' τ' →
      BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G) τ_fn τ'_fn →
      SharedSubtypeMixed D Δ Γ G ε τ_fn τ'_fn
  /-- SharedSubtypeMixed-FnPtr-Pos: at the polarity `+Γ_b` or `±Γ_b`, the binders are opened as in
      BC (`Γ' = Γ ∪ {β⃗, open(β⃗, C')}`), the parameters are compared at `−Γ_b` and the output
      at `+Γ_b` (the inherited protection context `Γ_b`, never `Γ'`), in `Γ'`. The premises `closed(open(β⃗, C'))` and `closed(open(β⃗, C))` are Lean-only
      artefacts, as in BC's `SharedSubtype-FnPtr`. -/
  | fnPtrPos : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ_b : LftCtx} {G : Finset BC.Lifetime}
      {ε : Polarity} {τ_fn τ'_fn : BC.Value}
      {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value} {βs : List BC.Lifetime},
      ε ∈ ({.pos Γ_b, .pm Γ_b} : Set Polarity) →
      τ_fn = .fnPtr n C τs τ →
      τ'_fn = .fnPtr n C' τs' τ' →
      (hlen : τs.length = τs'.length) →
      BC.Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ G ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C') →
      Γ' = Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C') →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C) →
      Γ'.toLftCtx.SatisfiesList (BC.LftVarConstraint.openFree (βs.map some) C) →
      (∀ k (hk : k < τs.length),
        SharedSubtypeMixed D Δ Γ' G (.neg Γ_b)
          (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some))) →
      SharedSubtypeMixed D Δ Γ' G (.pos Γ_b) (τ.openBody (βs.map some)) (τ'.openBody (βs.map some)) →
      SharedSubtypeMixed D Δ Γ G ε τ_fn τ'_fn
  /-- SharedSubtypeMixed-FnPtr-Link: at the polarity `±Γ_b`, a function-pointer comparison may
      be read as a negative leaf protected in `Γ_b`. -/
  | fnPtrLink : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime}
      {τ_fn τ'_fn : BC.Value}
      {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value},
      τ_fn = .fnPtr n C τs τ →
      τ'_fn = .fnPtr n C' τs' τ' →
      SharedSubtypeMixed D Δ Γ G (.neg Γ_b) τ_fn τ'_fn →
      SharedSubtypeMixed D Δ Γ G (.pm Γ_b) τ_fn τ'_fn
  /-- SharedSubtypeMixed-FnPtr-Neg-Kill: a negative leaf read in `kill(Γ, G')` for a subset `G' ⊆ G` (RC-22), whose right-hand side
      is pure, `pure_type(τ'_fn)` (RC-14: no loan, reservation, `⊥`, symbolic value or
      conditional type hides an output occurrence), under the protection of its output
      occurrences against `G'`, `protected_{Γ_b,G'}(𝒟, Γ, τ'_fn)` (every live output occurrence, free or
      bound, is safe). -/
  | fnPtrNegKill : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {G G' : Finset BC.Lifetime}
      {τ_fn τ'_fn : BC.Value}
      {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value},
      τ_fn = .fnPtr n C τs τ →
      τ'_fn = .fnPtr n C' τs' τ' →
      G' ⊆ G →
      BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G') τ_fn τ'_fn →
      PureType τ'_fn →
      Protected Γ_b G' D Γ τ'_fn →
      SharedSubtypeMixed D Δ Γ G (.neg Γ_b) τ_fn τ'_fn
  /-- SharedSubtypeMixed-FnPtr-Neg-Local: a negative leaf read in `Γ`. -/
  | fnPtrNegLocal : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime}
      {τ_fn τ'_fn : BC.Value}
      {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value},
      τ_fn = .fnPtr n C τs τ →
      τ'_fn = .fnPtr n C' τs' τ' →
      BC.SharedSubtype D Δ.toBC Γ.toLftCtx τ_fn τ'_fn →
      SharedSubtypeMixed D Δ Γ G (.neg Γ_b) τ_fn τ'_fn
  /-- SharedSubtypeMixed-Symbolic-Elim -/
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity}
      {v₀ v₁ : BC.Value} {s : BC.SymbolId} {τ_lit : BC.Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-SymbolicSubtype -/
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity}
      {v₀ v₁ : BC.Value} {s : BC.SymbolId} {τ_lit τ'_lit : BC.Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      SharedSubtypeMixed D Δ Γ G ε (.lit τ_lit) (.lit τ'_lit) →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁
  /-- SharedSubtypeMixed-IfThenElse -/
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity}
      {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : BC.Value} {s : BC.SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeMixed D Δ Γ G ε τ₀ τ'₀ →
      SharedSubtypeMixed D Δ Γ G ε τ₁ τ'₁ →
      SharedSubtypeMixed D Δ Γ G ε v₀ v₁

/-- `shared_subtype_G(𝒟, Δ, Γ, variance, τ, τ')`: mixed shared subtyping indexed by a
    variance. Invariance is mixed shared *equivalence*.

    Deliberately absent from `documentSections` (`DocGen/Sections.lean`): the
    reference only introduces it as an abbreviation, not as a rule figure. -/
@[rules "Variance-indexed mixed shared subtyping", "SharedSubtypeMixedV",
  typst "vssubmixed" [true, true, true, true, true, true, true, true]]
inductive SharedSubtypeMixedV :
    BC.DeclCtx → TyVarCtx → LftCtx → Finset BC.Lifetime → Polarity → BC.Variance → BC.Value → BC.Value →
      Prop where
  /-- SharedSubtypeMixedV-Covariant -/
  | covariant : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value},
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixedV D Δ Γ G ε .covariant τ τ'
  /-- SharedSubtypeMixedV-Contravariant -/
  | contravariant : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value},
      SharedSubtypeMixed D Δ Γ G ε τ' τ →
      SharedSubtypeMixedV D Δ Γ G ε .contravariant τ τ'
  /-- SharedSubtypeMixedV-Invariant -/
  | invariant : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value},
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SharedSubtypeMixed D Δ Γ G ε τ' τ →
      SharedSubtypeMixedV D Δ Γ G ε .invariant τ τ'

end

attribute [docRule "Refl"] SharedSubtypeMixed.refl
attribute [docRule "Trans"] SharedSubtypeMixed.transRule
attribute [docRule "Literal-Value"] SharedSubtypeMixed.literalValue
attribute [docRule "MutableBorrow"] SharedSubtypeMixed.mutBorrow
attribute [docRule "SharedBorrow"] SharedSubtypeMixed.shrBorrow
attribute [docRule "MutableLoan"] SharedSubtypeMixed.mutLoan
attribute [docRule "SharedLoan"] SharedSubtypeMixed.shrLoan
attribute [docRule "ReservedBorrow"] SharedSubtypeMixed.resBorrow
attribute [docRule "ReservedBorrow-Activate"] SharedSubtypeMixed.resBorrowActivate
attribute [docRule "ReservedBorrow-Right"] SharedSubtypeMixed.resBorrowRight
attribute [docRule "ReservedLoan"] SharedSubtypeMixed.resLoan
attribute [docRule "ReservedLoan-Activate"] SharedSubtypeMixed.resLoanActivate
attribute [docRule "ReservedLoan-Dead-Right"] SharedSubtypeMixed.resLoanDeadRight
attribute [docRule "Box"] SharedSubtypeMixed.box
attribute [docRule "Bot"] SharedSubtypeMixed.bot
attribute [docRule "MutableLoan-Dead-Left"] SharedSubtypeMixed.mutLoanDeadLeft
attribute [docRule "SharedLoan-Left"] SharedSubtypeMixed.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtypeMixed.mutLoanRight
attribute [docRule "SharedLoan-Right"] SharedSubtypeMixed.shrLoanRight
attribute [docRule "Tuple"] SharedSubtypeMixed.tuple
attribute [docRule "Adt"] SharedSubtypeMixed.adt
attribute [docRule "Cons"] SharedSubtypeMixed.cons
attribute [docRule "Cons-Adt"] SharedSubtypeMixed.consAdt
attribute [docRule "Adt-Struct"] SharedSubtypeMixed.adtStruct
attribute [docRule "FnPtr"] SharedSubtypeMixed.fnPtr
attribute [docRule "FnPtr-Pos"] SharedSubtypeMixed.fnPtrPos
attribute [docRule "FnPtr-Link"] SharedSubtypeMixed.fnPtrLink
attribute [docRule "FnPtr-Neg-Kill"] SharedSubtypeMixed.fnPtrNegKill
attribute [docRule "FnPtr-Neg-Local"] SharedSubtypeMixed.fnPtrNegLocal
attribute [docRule "Symbolic-Elim"] SharedSubtypeMixed.symbolicElim
attribute [docRule "SymbolicSubtype"] SharedSubtypeMixed.symbolicSubtype
attribute [docRule "IfThenElse"] SharedSubtypeMixed.ifThenElse
attribute [docRule "Covariant"] SharedSubtypeMixedV.covariant
attribute [docRule "Contravariant"] SharedSubtypeMixedV.contravariant
attribute [docRule "Invariant"] SharedSubtypeMixedV.invariant

/-- `𝒟, Δ, Γ ⊢_ghost τ ≤ˢ τ'`: the mixed shared subtyping at `G = Γ.ghosts` and at the
    polarity `∘`, whose function-pointer comparisons are read in the typing context
    `Γ^ghost`. -/
@[typst "jssubmixed" [true, true, true, true, true]]
abbrev SharedSubtypeGhost (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : BC.Value) :
    Prop :=
  SharedSubtypeMixed D Δ Γ Γ.ghosts .circ τ τ'

/-- `𝒟, Δ, Γ ⊢_ghost^ε τ ≤ˢ τ'`: the mixed shared subtyping at `G = Γ.ghosts` and at the
    polarity `ε` (the pins are read at `±`). -/
@[typst "jssubmixed" [true, true, true, true, true, true]]
abbrev SharedSubtypeGhostPol (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ε : Polarity)
    (τ τ' : BC.Value) : Prop :=
  SharedSubtypeMixed D Δ Γ Γ.ghosts ε τ τ'

/-- `⌊τ⌋_fn`: `τ` with every function-pointer type replaced by the placeholder
    `for⟨0⟩ fn() → () where ∅`, the map being applied to the component types under every
    other type constructor, except the layout annotations (the type carried by a bottom and
    the type arguments of a constructor application), which are kept (RC-20). See `doc/Proofs/llbca.typ` (§ Conversion from LLBCα to BC,
    Definition (core comparison)). -/
@[typst "pfnerase" [true] false]
def fnErase : BC.Value → BC.Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map fnErase)
  | .mutBorrow α τ_p τ_c => .mutBorrow α (fnErase τ_p) (fnErase τ_c)
  | .shrBorrow α τ => .shrBorrow α (fnErase τ)
  | .mutLoan α τ => .mutLoan α (fnErase τ)
  | .shrLoan α τ => .shrLoan α (fnErase τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (fnErase τ_p) β (fnErase τ_f)
  | .resLoan α τ_p τ_c β τ_f => .resLoan α (fnErase τ_p) (fnErase τ_c) β (fnErase τ_f)
  | .box τ => .box (fnErase τ)
  | .adt T αs τs => .adt T αs (τs.map fnErase)
  | .cons T n τs υs => .cons T n τs (υs.map fnErase)
  | .bot τ => .bot τ
  | .fnPtr _ _ _ _ => .fnPtr 0 [] [] (.tuple [])
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (fnErase τ₀) (fnErase τ₁)

/-- `𝒟, Δ, Γ ⊢_ghost τ₀ ≤ˢ^fn τ`: the core comparison (RC-20). `τ₀` is a shared subtype of
    `τ` in `⊢_ghost` up to its function-pointer types, which are only required to be
    compatible: some well-formed `τ_m` agreeing with `τ₀` outside the function-pointer types is
    below `τ`.
    It compares the pinned initial current view of a dead or cyclic mutable borrow (the shared
    core of the borrowed value, whose function pointers are read at their own pins) with the
    current views. See `doc/Proofs/llbca.typ` (Definition (core comparison)). -/
@[typst "jssubcore" [true, true, true, true, true]]
def SharedSubtypeCore (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ₀ τ : BC.Value) : Prop :=
  ∃ τ_m, fnErase τ₀ = fnErase τ_m ∧ BC.Compat D τ₀ τ_m ∧ BC.Value.WellFormed D Δ.toBC τ_m ∧
    SharedSubtypeGhost D Δ Γ τ_m τ

end BorrowCheck.LLBCA

end
