module

public import BorrowCheck.BC.Proofs.ExtForgetBackward
public import BorrowCheck.BC.Proofs.Moveable

@[expose] public section

/-!
# Relaxed moveability, transported backwards along extended subtyping

`Value.isMoveable` does not travel backwards along subtyping: ExtSubtype-Bot puts every
forgettable type below a moveable `⊥`, ExtSubtype-Mutable-Loan-Dead-Left only makes a loan
lifetime *dead*, and ExtSubtype-Adt-Struct unfolds a folded ADT (move-clause based) into a
constructor application (field based). `Value.MoveableD` is the relaxed predicate which does:
every loan reachable outside a borrow or a box has a dead lifetime, and a type variable is
`Move` or `Forget`. Its ADT case only looks at the positions of the declared fields which
are *relevant* to it (`Value.MoveOccurs`): the type parameters and loan lifetimes reachable
outside a borrow or a box, through the relevant parameters of nested ADTs. This makes it
independent of the instantiation of existential lifetimes and stable under unfolding.
-/

namespace BorrowCheck.BC

/-- A position inside a declared type that relaxed moveability inspects: a type variable,
    the lifetime of a loan, or an ill-formed position (`bad`). -/
inductive MoveOcc where
  | ty (a : String)
  | lft (α : Option LftVar)
  | bad

/-- The lifetime of a loan in a field of the `n`-th constructor of `T_d` that relaxed
    moveability can account for: no bound lifetime, and an existential lifetime of the
    constructor only when it is also a parameter. -/
def MoveOcc.LftShape (T_d : TypeDecl) (n : Nat) : Option LftVar → Prop
  | none => True
  | some (.bound _) => False
  | some (.free ℓ) => ℓ ∉ T_d.boundLifetimes → ℓ ∉ T_d.ctorExists n

/-- `MoveOccurs D σ o`: the position `o` occurs in `σ` outside every borrow, box, bottom
    and function pointer, entering a nested ADT `U` only through the arguments which are
    themselves relevant in a declared field of `U`. -/
inductive Value.MoveOccurs (D : DeclCtx) : Value → MoveOcc → Prop where
  | var : ∀ {σ : Value} {a : String}, σ = .var a → MoveOccurs D σ (.ty a)
  | tuple : ∀ {σ : Value} {σs : List Value} {i : Nat} {o : MoveOcc},
      σ = .tuple σs → (hi : i < σs.length) → MoveOccurs D σs[i] o → MoveOccurs D σ o
  | cons : ∀ {σ : Value} {U : String} {n : Nat} {σs ws : List Value} {k : Nat} {o : MoveOcc},
      σ = .cons U n σs ws → (hk : k < ws.length) → MoveOccurs D ws[k] o → MoveOccurs D σ o
  | ifThenElse₀ : ∀ {σ τ₀ τ₁ : Value} {s : SymbolId} {o : MoveOcc},
      σ = .ifThenElse s τ₀ τ₁ → MoveOccurs D τ₀ o → MoveOccurs D σ o
  | ifThenElse₁ : ∀ {σ τ₀ τ₁ : Value} {s : SymbolId} {o : MoveOcc},
      σ = .ifThenElse s τ₀ τ₁ → MoveOccurs D τ₁ o → MoveOccurs D σ o
  | mutLoanLft : ∀ {σ τ : Value} {α : Option LftVar},
      σ = .mutLoan α τ → MoveOccurs D σ (.lft α)
  | mutLoan : ∀ {σ τ : Value} {α : Option LftVar} {o : MoveOcc},
      σ = .mutLoan α τ → MoveOccurs D τ o → MoveOccurs D σ o
  | shrLoanLft : ∀ {σ τ : Value} {α : Option LftVar},
      σ = .shrLoan α τ → MoveOccurs D σ (.lft α)
  | shrLoan : ∀ {σ τ : Value} {α : Option LftVar} {o : MoveOcc},
      σ = .shrLoan α τ → MoveOccurs D τ o → MoveOccurs D σ o
  | resLoanLft : ∀ {σ p c f : Value} {α β : Option LftVar},
      σ = .resLoan α p c β f → MoveOccurs D σ (.lft β)
  | resLoan : ∀ {σ p c f : Value} {α β : Option LftVar} {o : MoveOcc},
      σ = .resLoan α p c β f → MoveOccurs D f o → MoveOccurs D σ o
  | adtTy : ∀ {σ : Value} {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)}
      {σs : List Value} {n k : Nat} {a : String} {σ' : Value} {o : MoveOcc},
      σ = .adt U βs σs → D.HasTypeDecl U U_d →
      (hk : k < (U_d.ctor n).fields.length) →
      MoveOccurs D (U_d.ctor n).fields[k] (.ty a) →
      U_d.tyArg σs a = some σ' → MoveOccurs D σ' o → MoveOccurs D σ o
  | adtLft : ∀ {σ : Value} {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)}
      {σs : List Value} {n k : Nat} {ℓ : Lifetime},
      σ = .adt U βs σs → D.HasTypeDecl U U_d →
      (hk : k < (U_d.ctor n).fields.length) →
      MoveOccurs D (U_d.ctor n).fields[k] (.lft (some (.free ℓ))) →
      MoveOccurs D σ (.lft (U_d.lftArg βs ℓ))
  | adtLftBad : ∀ {σ : Value} {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)}
      {σs : List Value} {n k : Nat} {α : Option LftVar},
      σ = .adt U βs σs → D.HasTypeDecl U U_d →
      (hk : k < (U_d.ctor n).fields.length) →
      MoveOccurs D (U_d.ctor n).fields[k] (.lft α) →
      ¬ MoveOcc.LftShape U_d n α → MoveOccurs D σ .bad
  | adtBad : ∀ {σ : Value} {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)}
      {σs : List Value} {n k : Nat},
      σ = .adt U βs σs → D.HasTypeDecl U U_d →
      (hk : k < (U_d.ctor n).fields.length) →
      MoveOccurs D (U_d.ctor n).fields[k] .bad → MoveOccurs D σ .bad

/-- An optional lifetime of a type which is a dead (free or empty) lifetime. -/
def LftVar.DeadIn (Γ : LftCtx) (α : Option LftVar) : Prop :=
  ∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a

/-- **Relaxed moveability** (`Value.MoveableD D Δ Γ τ`): every loan of `τ` reachable outside
    a borrow, a box, a bottom or a function pointer has a dead lifetime, every type variable
    is `Move` or `Forget`, and an ADT is moveable when its relevant declared positions
    (`Value.MoveOccurs`) are, at its arguments. -/
inductive Value.MoveableD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty}, v = .lit τ_lit → MoveableD D Δ Γ v
  | var : ∀ {v : Value} {a : String}, v = .var a → (TyVarMove Δ a ∨ TyVarForget Δ a) →
      MoveableD D Δ Γ v
  | mutBorrow : ∀ {v : Value} {α : Option LftVar} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c → MoveableD D Δ Γ v
  | shrBorrow : ∀ {v : Value} {α : Option LftVar} {τ : Value},
      v = .shrBorrow α τ → MoveableD D Δ Γ v
  | resBorrow : ∀ {v : Value} {α β : Option LftVar} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f → MoveableD D Δ Γ v
  | box : ∀ {v τ : Value}, v = .box τ → MoveableD D Δ Γ v
  | bot : ∀ {v τ : Value}, v = .bot τ → MoveableD D Δ Γ v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ → MoveableD D Δ Γ v
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit → MoveableD D Δ Γ v
  | tuple : ∀ {v : Value} {τs : List Value}, v = .tuple τs →
      (∀ i (hi : i < τs.length), MoveableD D Δ Γ τs[i]) → MoveableD D Δ Γ v
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value}, v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), MoveableD D Δ Γ υs[k]) → MoveableD D Δ Γ v
  | ifThenElse : ∀ {v τ₀ τ₁ : Value} {s : SymbolId}, v = .ifThenElse s τ₀ τ₁ →
      MoveableD D Δ Γ τ₀ → MoveableD D Δ Γ τ₁ → MoveableD D Δ Γ v
  | mutLoan : ∀ {v τ : Value} {α : Option LftVar}, v = .mutLoan α τ →
      LftVar.DeadIn Γ α → MoveableD D Δ Γ τ → MoveableD D Δ Γ v
  | shrLoan : ∀ {v τ : Value} {α : Option LftVar}, v = .shrLoan α τ →
      LftVar.DeadIn Γ α → MoveableD D Δ Γ τ → MoveableD D Δ Γ v
  | resLoan : ∀ {v p c f : Value} {α β : Option LftVar}, v = .resLoan α p c β f →
      LftVar.DeadIn Γ β → MoveableD D Δ Γ f → MoveableD D Δ Γ v
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d →
      (∀ n k (hk : k < (T_d.ctor n).fields.length) a,
        Value.MoveOccurs D (T_d.ctor n).fields[k] (.ty a) →
        MoveableD D Δ Γ ((T_d.tyArg τs a).getD (.var a))) →
      (∀ n k (hk : k < (T_d.ctor n).fields.length) α,
        Value.MoveOccurs D (T_d.ctor n).fields[k] (.lft α) →
        MoveOcc.LftShape T_d n α ∧
          LftVar.DeadIn Γ (T_d.substLftVar (αs.map LftVar.ofOpt) α)) →
      (∀ n k (hk : k < (T_d.ctor n).fields.length),
        ¬ Value.MoveOccurs D (T_d.ctor n).fields[k] .bad) →
      MoveableD D Δ Γ v

/-! ### Declarations -/

theorem TypeDecl.ctor_mem_of_field {T_d : TypeDecl} {n k : Nat}
    (hk : k < (T_d.ctor n).fields.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor] at hk ⊢
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hk; simp at hk
  | some C => simpa using List.mem_of_getElem? hn

/-- A name constrained `Move` in the type-variable context of a declaration is a parameter
    selected by its move clause. -/
theorem TypeDecl.tyVarCtx_move {T_d : TypeDecl} {a : String}
    (h : TyVarMove T_d.tyVarCtx a) :
    ∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C, T_d.move = some C ∧ C[i]? = some true ∧
      (T_d.typeVars[i]).name = a := by
  simp only [TyVarMove, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, C, hmove, hC, heq⟩ | ⟨_, _, _, heq⟩
  · injection heq with hname _
    exact ⟨i, hi, C, hmove, hC, hname.symm⟩
  · injection heq with _ hc
    cases hc

/-- A name constrained `Forget` in the type-variable context of a declaration is a
    parameter selected by its forget clause. -/
theorem TypeDecl.tyVarCtx_forget {T_d : TypeDecl} {a : String}
    (h : TyVarForget T_d.tyVarCtx a) :
    ∃ i, ∃ _ : i < T_d.typeVars.length, T_d.forget[i]? = some true ∧
      (T_d.typeVars[i]).name = a := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨_, _, _, _, _, heq⟩ | ⟨i, hi, hF, heq⟩
  · injection heq with _ hc
    cases hc
  · injection heq with hname _
    exact ⟨i, hi, hF, hname.symm⟩

/-! ### Relevant positions of a moveable declared type -/

/-- What a moveable declared type says about one of its relevant positions. -/
def MoveOcc.MovOK (Δ : TyVarCtx) : MoveOcc → Prop
  | .ty a => TyVarMove Δ a
  | .lft α => α = none
  | .bad => False

/-- **The relevant positions of a moveable type**: type variables constrained `Move`, loans
    at the empty lifetime, and no ill-formed position. A nested ADT is moveable through
    its move clause, which selects (by the declaration's well-formedness) every parameter
    relevant in its fields. -/
theorem Value.MoveOccurs.isMoveable {D : DeclCtx} (hD : D.WellFormed) {σ : Value}
    {o : MoveOcc} (h : σ.MoveOccurs D o) :
    ∀ {Δ : TyVarCtx}, σ.isMoveable D Δ → o.MovOK Δ := by
  induction h with
  | var he =>
      intro Δ hm
      subst he
      exact Value.isMoveable_var.mp hm
  | tuple he hi _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_tuple.mp hm _ (List.getElem_mem hi))
  | cons he hk _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_cons.mp hm _ (List.getElem_mem hk))
  | ifThenElse₀ he _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_ifThenElse.mp hm).1
  | ifThenElse₁ he _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_ifThenElse.mp hm).2
  | mutLoanLft he =>
      intro Δ hm
      subst he
      exact (Value.isMoveable_mutLoan.mp hm).1
  | mutLoan he _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_mutLoan.mp hm).2
  | shrLoanLft he =>
      intro Δ hm
      subst he
      exact (Value.isMoveable_shrLoan.mp hm).1
  | shrLoan he _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_shrLoan.mp hm).2
  | resLoanLft he =>
      intro Δ hm
      subst he
      exact (Value.isMoveable_resLoan.mp hm).2.1
  | resLoan he _ ih =>
      intro Δ hm
      subst he
      exact ih (Value.isMoveable_resLoan.mp hm).2.2
  | @adtTy σ U U_d βs σs n k a σ' o he hd hk _ harg _ ihU ih =>
      intro Δ hm
      subst he
      obtain ⟨_, U_d', C, hd', hmove, hsel⟩ := Value.isMoveable_adt.mp hm
      obtain rfl := hd.unique hd'
      have hfield : (U_d.ctor n).fields[k].isMoveable D U_d.tyVarCtx :=
        (hD.1 U U_d hd).2.2.2.1.1 C hmove _ (TypeDecl.ctor_mem_of_field hk) _
          (List.getElem_mem hk)
      obtain ⟨i, hi, C', hmove', hC, rfl⟩ := TypeDecl.tyVarCtx_move (ihU hfield)
      rw [hmove] at hmove'
      cases hmove'
      rw [TypeDecl.tyArg_getElem (hD.lookup_nodup hd).2 hi] at harg
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp harg
      exact ih (hsel i hi' hC)
  | @adtLft σ U U_d βs σs n k ℓ he hd hk _ ihU =>
      intro Δ hm
      subst he
      obtain ⟨_, U_d', C, hd', hmove, _⟩ := Value.isMoveable_adt.mp hm
      obtain rfl := hd.unique hd'
      have hfield : (U_d.ctor n).fields[k].isMoveable D U_d.tyVarCtx :=
        (hD.1 U U_d hd).2.2.2.1.1 C hmove _ (TypeDecl.ctor_mem_of_field hk) _
          (List.getElem_mem hk)
      cases ihU hfield
  | @adtLftBad σ U U_d βs σs n k α he hd hk _ hns ihU =>
      intro Δ hm
      subst he
      obtain ⟨_, U_d', C, hd', hmove, _⟩ := Value.isMoveable_adt.mp hm
      obtain rfl := hd.unique hd'
      have hfield : (U_d.ctor n).fields[k].isMoveable D U_d.tyVarCtx :=
        (hD.1 U U_d hd).2.2.2.1.1 C hmove _ (TypeDecl.ctor_mem_of_field hk) _
          (List.getElem_mem hk)
      have hnone : α = none := ihU hfield
      subst hnone
      exact hns trivial
  | @adtBad σ U U_d βs σs n k he hd hk _ ihU =>
      intro Δ hm
      subst he
      obtain ⟨_, U_d', C, hd', hmove, _⟩ := Value.isMoveable_adt.mp hm
      obtain rfl := hd.unique hd'
      exact ihU (Δ := U_d.tyVarCtx) ((hD.1 U U_d hd).2.2.2.1.1 C hmove _ (TypeDecl.ctor_mem_of_field hk) _
        (List.getElem_mem hk))

theorem LftVar.DeadIn.empty {Γ : LftCtx} : LftVar.DeadIn Γ Option.none :=
  ⟨Option.none, rfl, .empty⟩

/-- A lifted optional lifetime which is empty is dead. -/
theorem LftVar.DeadIn.of_monadLift_none {Γ : LftCtx} {a : Option Lifetime}
    (h : LftVar.ofOpt a = Option.none) :
    LftVar.DeadIn Γ (a >>= fun α => pure (LftVar.free α)) := by
  rw [LftVar.monadLift_eq_ofOpt, h]
  exact LftVar.DeadIn.empty

theorem LftVar.DeadIn.ofOpt {Γ : LftCtx} {α : Option Lifetime} (h : LftDead Γ α) :
    LftVar.DeadIn Γ (LftVar.ofOpt α) := ⟨α, rfl, h⟩

/-- **Moveability implies relaxed moveability** (at the declared arities). -/
theorem Value.isMoveable.moveableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : Value} (h : τ.isMoveable D Δ) (har : τ.ArityOk D) :
    τ.MoveableD D Δ Γ := by
  induction h with
  | lit he => exact .lit he
  | var he hm => exact .var he (Or.inl hm)
  | mutBorrow he => exact .mutBorrow he
  | shrBorrow he => exact .shrBorrow he
  | resBorrow he => exact .resBorrow he
  | box he => exact .box he
  | bot he => exact .bot he
  | fnPtr he => exact .fnPtr he
  | symbolic he => exact .symbolic he
  | tuple he _ ih =>
      subst he
      exact .tuple rfl fun i hi => ih i hi (Values.ArityOk.get har i hi)
  | cons he _ ih =>
      subst he
      obtain ⟨_, _, _, _, harυ⟩ := har
      exact .cons rfl fun k hk => ih k hk (Values.ArityOk.get harυ k hk)
  | ifThenElse he _ _ ih₀ ih₁ =>
      subst he
      exact .ifThenElse rfl (ih₀ har.1) (ih₁ har.2)
  | mutLoan he hα _ ih =>
      subst he
      exact .mutLoan rfl (LftVar.DeadIn.of_monadLift_none hα) (ih har)
  | shrLoan he hα _ ih =>
      subst he
      exact .shrLoan rfl (LftVar.DeadIn.of_monadLift_none hα) (ih har)
  | resLoan he _ hβ _ ih =>
      subst he
      exact .resLoan rfl (LftVar.DeadIn.of_monadLift_none hβ) (ih har.2.2)
  | @adt v T T_d C αs τs he hd hmove _ ih =>
      subst he
      obtain ⟨T_d', hd', harity, harτ⟩ := har
      obtain rfl := hd.unique hd'
      have hfield : ∀ n k (hk : k < (T_d.ctor n).fields.length),
          (T_d.ctor n).fields[k].isMoveable D T_d.tyVarCtx := fun n k hk =>
        (hD.1 T T_d hd).2.2.2.1.1 C hmove _ (TypeDecl.ctor_mem_of_field hk) _
          (List.getElem_mem hk)
      refine .adt rfl hd ?_ ?_ ?_
      · intro n k hk a hocc
        obtain ⟨i, hi, C', hmove', hC, rfl⟩ :=
          TypeDecl.tyVarCtx_move (hocc.isMoveable hD (hfield n k hk))
        rw [hmove] at hmove'
        cases hmove'
        have hi' : i < τs.length := harity ▸ hi
        rw [TypeDecl.tyArg_getElem (hD.lookup_nodup hd).2 hi, List.getElem?_eq_getElem hi',
          Option.getD_some]
        exact ih i hi' hC (Values.ArityOk.get harτ i hi')
      · intro n k hk α hocc
        have hnone : α = none := hocc.isMoveable hD (hfield n k hk)
        subst hnone
        exact ⟨trivial, LftVar.DeadIn.empty⟩
      · intro n k hk hocc
        exact hocc.isMoveable hD (hfield n k hk)

/-! ### Relevant positions of a forgettable declared type -/

private theorem TypeDecl.tyArg_mapD {T_d : TypeDecl} {τs : List Value} {e : Value → Value}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

theorem TypeDecl.lt_of_field {T_d : TypeDecl} {n k : Nat}
    (hk : k < (T_d.ctor n).fields.length) : n < T_d.constructors.length := by
  simp only [TypeDecl.ctor] at hk
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hk; simp at hk
  | some C => exact (List.getElem?_eq_some_iff.mp hn).1

private theorem Forgettable.tuple_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {ins : Bool} {τs : List Value} (h : Forgettable D Δ Γ Α ins (.tuple τs)) :
    ∀ i (hi : i < τs.length), Forgettable D Δ Γ Α ins τs[i] := by
  cases h with
  | tuple hv h => cases hv; exact h
  | _ => cases ‹_ = _›

private theorem Forgettable.cons_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {ins : Bool} {T : String} {n : Nat} {τs υs : List Value}
    (h : Forgettable D Δ Γ Α ins (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), Forgettable D Δ Γ Α ins υs[k] := by
  cases h with
  | cons hv _ _ _ _ h => cases hv; exact h
  | _ => cases ‹_ = _›

private theorem Forgettable.ite_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {ins : Bool} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : Forgettable D Δ Γ Α ins (.ifThenElse s τ₀ τ₁)) :
    Forgettable D Δ Γ Α ins τ₀ ∧ Forgettable D Δ Γ Α ins τ₁ := by
  cases h with
  | ifThenElse hv h₀ h₁ => cases hv; exact ⟨h₀, h₁⟩
  | _ => cases ‹_ = _›

private theorem Forgettable.var_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {ins : Bool} {a : String} (h : Forgettable D Δ Γ Α ins (.var a)) : TyVarForget Δ a := by
  cases h with
  | var hv h => cases hv; exact h
  | _ => cases ‹_ = _›

private theorem Forgettable.mutLoan_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option LftVar} {τ : Value}
    (h : Forgettable D Δ Γ Α false (.mutLoan α τ)) :
    LftVar.DeadIn Γ α ∧ Forgettable D Δ Γ Α false τ := by
  cases h with
  | mutLoan hv hτ hd =>
      rename_i β _
      injection hv with hα hτ'
      subst hα hτ'
      rcases hd with hd | hd
      · cases hd
      · exact ⟨⟨β, LftVar.monadLift_eq_ofOpt β, hd⟩, hτ⟩
  | _ => cases ‹_ = _›

private theorem Forgettable.shrLoan_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option LftVar} {τ : Value}
    (h : Forgettable D Δ Γ Α false (.shrLoan α τ)) (hΑ : ∀ γ ∈ Α, LftDead Γ γ) :
    ∃ β, α = LftVar.ofOpt β ∧ LftDead Γ β ∧ Forgettable D Δ Γ (insert β Α) false τ := by
  cases h with
  | shrLoan hv hτ hd =>
      rename_i β _
      injection hv with hα hτ'
      subst hα hτ'
      refine ⟨β, LftVar.monadLift_eq_ofOpt β, ?_, hτ⟩
      rcases hd with hd | hd | ⟨γ, hγ, hle⟩
      · cases hd
      · exact hd
      · exact (hΑ γ hγ).leDead hle
  | _ => cases ‹_ = _›

private theorem Forgettable.resLoan_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α β : Option LftVar} {p c f : Value}
    (h : Forgettable D Δ Γ Α false (.resLoan α p c β f)) :
    Forgettable D Δ Γ Α false (.mutLoan β f) := by
  cases h with
  | resLoan hv _ hf =>
      injection hv with hα hp hc hβ hf'
      subst hβ hf'
      exact hf
  | _ => cases ‹_ = _›

/-- Inverting the forgettability of a folded ADT: Forgettable-Adt or Forgettable-Struct. -/
private theorem Forgettable.adt_invD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)} {σs : List Value}
    (hd : D.HasTypeDecl U U_d) (h : Forgettable D Δ Γ Α false (.adt U βs σs)) :
    (U_d.typeVars.length = σs.length ∧
      ∀ j (hj : j < σs.length), U_d.forget[j]? = some true →
        Forgettable D Δ Γ ∅ false σs[j]) ∨
    (∃ αs : List (Option Lifetime), βs = αs.map LftVar.ofOpt ∧
      U_d.constructors.length = 1 ∧ U_d.ctorExists 0 = [] ∧
      ∀ k (hk : k < (U_d.fieldTypes 0 αs σs []).length),
        Forgettable D Δ Γ Α false (U_d.fieldTypes 0 αs σs [])[k]) := by
  cases h with
  | adt hv hd' _ hlenτ _ h =>
      injection hv with hU hβ hσ
      subst hU hβ hσ
      obtain rfl := hd.unique hd'
      exact Or.inl ⟨hlenτ, h⟩
  | struct hv hd' _ _ h1 hex hτf h =>
      injection hv with hU hβ hσ
      subst hU hβ hσ hτf
      obtain rfl := hd.unique hd'
      exact Or.inr ⟨_, rfl, h1, hex, h⟩
  | _ => cases ‹_ = _›

/-- What a forgettable declared type says about one of its relevant positions. -/
def MoveOcc.FgD (Δ : TyVarCtx) (Γ : LftCtx) : MoveOcc → Prop
  | .ty a => TyVarForget Δ a
  | .lft α => LftVar.DeadIn Γ α
  | .bad => False

/-- What a forgettable instantiated type says about one of the relevant positions of the
    declared type. -/
def MoveOcc.FgS (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (B : TypeDecl)
    (Ls : List (Option LftVar)) (τs : List Value) : MoveOcc → Prop
  | .ty a => ∃ Α : LftSet, (∀ γ ∈ Α, LftDead Γ γ) ∧
      Forgettable D Δ Γ Α false ((B.tyArg τs a).getD (.var a))
  | .lft α => LftVar.DeadIn Γ (B.substLftVar Ls α)
  | .bad => False

/-- A lifetime which is dead in the lifetime context of a constructor is not a lifetime
    of the declaration nor an existential lifetime of the constructor. -/
private theorem ctorLftCtx_dead {T_d : TypeDecl} {n : Nat} {hc : T_d.Consistent}
    {ℓ : Lifetime} (h : LftVar.DeadIn (T_d.ctorLftCtx n hc) (some (.free ℓ))) :
    ℓ ∉ T_d.boundLifetimes ∧ ℓ ∉ T_d.ctorExists n := by
  obtain ⟨a, ha, hd⟩ := h
  cases a with
  | none => cases ha
  | some a =>
      simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq, LftVar.free.injEq] at ha
      subst ha
      cases hd with
      | mem hn =>
          simp only [TypeDecl.ctorLftCtx, Finset.mem_union, List.mem_toFinset, not_or] at hn
          exact hn

/-- The lifetime arguments of a folded ADT after the instantiation of a declaration, read
    through the binders of a constructor without existential lifetimes. -/
private theorem lftArg_struct_inst {B U_d : TypeDecl} {Ls : List (Option LftVar)}
    {βs : List (Option LftVar)} {αs : List (Option Lifetime)}
    (hβ : βs.map (B.substLftVar Ls) = αs.map LftVar.ofOpt) {ℓ : Lifetime}
    (hℓ : ℓ ∈ U_d.boundLifetimes) :
    (U_d.ctorBinders 0).substLftVar
        ((U_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ []).map LftVar.ofOpt)
        (some (.free ℓ)) =
      B.substLftVar Ls (U_d.lftArg βs ℓ) := by
  rw [show ∀ x, (U_d.ctorBinders 0).substLftVar x (some (.free ℓ)) =
      (U_d.ctorBinders 0).lftArg x ℓ from fun _ => rfl,
    ← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl,
    TypeDecl.lftArg_ctorBinders_of_bound hℓ, TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl, ← hβ,
    ← TypeDecl.lftArg_map (f := B.substLftVar Ls) rfl]

theorem LftVar.DeadIn.not_bound {Γ : LftCtx} {b : BoundLft} : ¬ LftVar.DeadIn Γ (some (.bound b)) := by
  rintro ⟨a, ha, -⟩
  cases a with
  | none => cases ha
  | some a => cases ha

/-- The binders of a constructor read at the lifetime arguments of a folded ADT. -/
private theorem lftArg_ctorBinders_base {U_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {ℓ : Lifetime} (hℓ : ℓ ∈ U_d.boundLifetimes) :
    (U_d.ctorBinders n).substLftVar
        ((U_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt)
        (some (.free ℓ)) =
      U_d.lftArg (αs.map LftVar.ofOpt) ℓ := by
  rw [show ∀ x, (U_d.ctorBinders n).substLftVar x (some (.free ℓ)) =
      (U_d.ctorBinders n).lftArg x ℓ from fun _ => rfl,
    ← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl,
    TypeDecl.lftArg_ctorBinders_of_bound hℓ, TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl]

theorem TypeDecl.fieldTypes_getElemD {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List Value} {γs : List (Option Lifetime)} {k : Nat}
    (hk : k < (T_d.ctor n).fields.length) :
    ∃ hk' : k < (T_d.fieldTypes n αs τs γs).length,
      (T_d.fieldTypes n αs τs γs)[k] = (T_d.ctor n).fields[k].substDecl (T_d.ctorBinders n)
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) τs :=
  ⟨by simpa [TypeDecl.fieldTypes] using hk, by simp [TypeDecl.fieldTypes]⟩

private theorem wfForget_field {D : DeclCtx} (hD : D.WellFormed) {U : String} {U_d : TypeDecl}
    (hd : D.HasTypeDecl U U_d) {n k : Nat} (hk : k < (U_d.ctor n).fields.length) :
    ∃ hc, Forgettable D U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ false (U_d.ctor n).fields[k] :=
  ⟨_, (hD.1 U U_d hd).2.2.2.2.2.1.1 n (TypeDecl.lt_of_field hk) _ (List.getElem_mem hk)⟩

private theorem struct_ctor_zero {U_d : TypeDecl} {n k : Nat}
    (hk : k < (U_d.ctor n).fields.length) (h1 : U_d.constructors.length = 1) : n = 0 := by
  have := TypeDecl.lt_of_field hk
  omega

/-- **The relevant positions of a forgettable type**, declared or instantiated: a relevant
    type variable is `Forget` (resp. instantiated by a forgettable type), a relevant loan has
    a dead lifetime, and there is no ill-formed relevant position. A nested ADT is forgettable
    through its forget clause, which selects every parameter relevant in its fields (by the
    well-formedness of the declaration), or by Forgettable-Struct, whose fields are the
    instantiated declared fields. -/
theorem Value.MoveOccurs.forgettable {D : DeclCtx} (hD : D.WellFormed) {σ : Value}
    {o : MoveOcc} (h : σ.MoveOccurs D o) :
    (∀ Δ Γ Α, Forgettable D Δ Γ Α false σ → (∀ γ ∈ Α, LftDead Γ γ) → o.FgD Δ Γ) ∧
    (∀ Δ Γ Α B Ls τs, Forgettable D Δ Γ Α false (σ.substDecl B Ls τs) →
      (∀ γ ∈ Α, LftDead Γ γ) → o.FgS D Δ Γ B Ls τs) := by
  induction h with
  | var he =>
      subst he
      refine ⟨fun Δ Γ Α hf _ => hf.var_invD, fun Δ Γ Α B Ls τs hf hΑ => ⟨Α, hΑ, ?_⟩⟩
      simpa only [Value.substDecl] using hf
  | tuple he hi _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ih.1 Δ Γ Α (hf.tuple_invD _ hi) hΑ,
        fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      simp only [Value.substDecl] at hf
      have := hf.tuple_invD _ (by simpa using hi)
      simp only [List.getElem_map] at this
      exact ih.2 Δ Γ Α B Ls τs this hΑ
  | cons he hk _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ih.1 Δ Γ Α (hf.cons_invD _ hk) hΑ,
        fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      simp only [Value.substDecl] at hf
      have := hf.cons_invD _ (by simpa using hk)
      simp only [List.getElem_map] at this
      exact ih.2 Δ Γ Α B Ls τs this hΑ
  | ifThenElse₀ he _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ih.1 Δ Γ Α hf.ite_invD.1 hΑ,
        fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      simp only [Value.substDecl] at hf
      exact ih.2 Δ Γ Α B Ls τs hf.ite_invD.1 hΑ
  | ifThenElse₁ he _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ih.1 Δ Γ Α hf.ite_invD.2 hΑ,
        fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      simp only [Value.substDecl] at hf
      exact ih.2 Δ Γ Α B Ls τs hf.ite_invD.2 hΑ
  | mutLoanLft he =>
      subst he
      refine ⟨fun Δ Γ Α hf _ => hf.mutLoan_invD.1, fun Δ Γ Α B Ls τs hf _ => ?_⟩
      simp only [Value.substDecl] at hf
      exact hf.mutLoan_invD.1
  | mutLoan he _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ih.1 Δ Γ Α hf.mutLoan_invD.2 hΑ,
        fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      simp only [Value.substDecl] at hf
      exact ih.2 Δ Γ Α B Ls τs hf.mutLoan_invD.2 hΑ
  | shrLoanLft he =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ?_, fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      · obtain ⟨β, rfl, hd, -⟩ := hf.shrLoan_invD hΑ
        exact LftVar.DeadIn.ofOpt hd
      · simp only [Value.substDecl] at hf
        obtain ⟨β, hβ, hd, -⟩ := hf.shrLoan_invD hΑ
        simp only [MoveOcc.FgS]
        rw [hβ]
        exact LftVar.DeadIn.ofOpt hd
  | shrLoan he _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ?_, fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      · obtain ⟨β, rfl, hd, hτ⟩ := hf.shrLoan_invD hΑ
        refine ih.1 Δ Γ _ hτ fun γ hγ => ?_
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact hd
        · exact hΑ γ hγ
      · simp only [Value.substDecl] at hf
        obtain ⟨β, -, hd, hτ⟩ := hf.shrLoan_invD hΑ
        refine ih.2 Δ Γ _ B Ls τs hτ fun γ hγ => ?_
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact hd
        · exact hΑ γ hγ
  | resLoanLft he =>
      subst he
      refine ⟨fun Δ Γ Α hf _ => hf.resLoan_invD.mutLoan_invD.1,
        fun Δ Γ Α B Ls τs hf _ => ?_⟩
      simp only [Value.substDecl] at hf
      exact hf.resLoan_invD.mutLoan_invD.1
  | resLoan he _ ih =>
      subst he
      refine ⟨fun Δ Γ Α hf hΑ => ih.1 Δ Γ Α hf.resLoan_invD.mutLoan_invD.2 hΑ,
        fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      simp only [Value.substDecl] at hf
      exact ih.2 Δ Γ Α B Ls τs hf.resLoan_invD.mutLoan_invD.2 hΑ
  | @adtTy σ U U_d βs σs n k a σ' o he hd hk _ harg _ ihU ih =>
      subst he
      obtain ⟨hc, hFU⟩ := wfForget_field hD hd hk
      have hparam : ∀ {Δ : TyVarCtx}, TyVarForget U_d.tyVarCtx a →
          ∃ i, ∃ _ : i < σs.length, U_d.forget[i]? = some true ∧ σs[i] = σ' := by
        intro Δ hF
        obtain ⟨i, hi, hFi, rfl⟩ := TypeDecl.tyVarCtx_forget hF
        rw [TypeDecl.tyArg_getElem (hD.lookup_nodup hd).2 hi] at harg
        obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp harg
        exact ⟨i, hi', hFi, rfl⟩
      refine ⟨fun Δ Γ Α hf hΑ => ?_, fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      · rcases Forgettable.adt_invD hd hf with ⟨_, hsel⟩ | ⟨αs, rfl, h1, _, hfs⟩
        · obtain ⟨i, hi, hFi, rfl⟩ :=
            hparam (Δ := Δ) (ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _)))
          exact ih.1 Δ Γ ∅ (hsel i hi hFi) (fun _ h => absurd h (Finset.notMem_empty _))
        · obtain rfl := struct_ctor_zero hk h1
          obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs) (τs := σs) (γs := []) hk
          have hfk := hfs k hk'
          rw [heq] at hfk
          obtain ⟨Α', hΑ', hf'⟩ := ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ σs hfk hΑ
          have htyA : (U_d.ctorBinders 0).tyArg σs a = U_d.tyArg σs a := rfl
          rw [htyA, harg, Option.getD_some] at hf'
          exact ih.1 Δ Γ Α' hf' hΑ'
      · simp only [Value.substDecl] at hf
        rcases Forgettable.adt_invD hd hf with ⟨_, hsel⟩ | ⟨αs, hβ, h1, _, hfs⟩
        · obtain ⟨i, hi, hFi, rfl⟩ :=
            hparam (Δ := Δ) (ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _)))
          have := hsel i (by simpa using hi) hFi
          simp only [List.getElem_map] at this
          exact ih.2 Δ Γ ∅ B Ls τs this (fun _ h => absurd h (Finset.notMem_empty _))
        · obtain rfl := struct_ctor_zero hk h1
          obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs)
            (τs := σs.map (Value.substDecl B Ls τs)) (γs := []) hk
          have hfk := hfs k hk'
          rw [heq] at hfk
          obtain ⟨Α', hΑ', hf'⟩ := ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ (σs.map (Value.substDecl B Ls τs)) hfk hΑ
          have htyA : (U_d.ctorBinders 0).tyArg (σs.map (Value.substDecl B Ls τs)) a =
              U_d.tyArg (σs.map (Value.substDecl B Ls τs)) a := rfl
          rw [htyA, TypeDecl.tyArg_mapD, harg, Option.map_some, Option.getD_some] at hf'
          exact ih.2 Δ Γ Α' B Ls τs hf' hΑ'
  | @adtLft σ U U_d βs σs n k ℓ he hd hk _ ihU =>
      subst he
      obtain ⟨hc, hFU⟩ := wfForget_field hD hd hk
      have hnb : ℓ ∈ U_d.boundLifetimes → ¬ LftVar.DeadIn (U_d.ctorLftCtx n hc) (some (.free ℓ)) :=
        fun hℓ hdead => (ctorLftCtx_dead hdead).1 hℓ
      refine ⟨fun Δ Γ Α hf hΑ => ?_, fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      · by_cases hℓ : ℓ ∈ U_d.boundLifetimes
        case neg =>
          simp only [MoveOcc.FgD]
          rw [TypeDecl.lftArg_none_of_not_bound hℓ]
          exact LftVar.DeadIn.empty
        case pos =>
          rcases Forgettable.adt_invD hd hf with ⟨_, _⟩ | ⟨αs, rfl, h1, _, hfs⟩
          · exact absurd (ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _)))
              (hnb hℓ)
          · obtain rfl := struct_ctor_zero hk h1
            obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs) (τs := σs) (γs := []) hk
            have hfk := hfs k hk'
            rw [heq] at hfk
            have := ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ σs hfk hΑ
            simp only [MoveOcc.FgS] at this
            rw [lftArg_ctorBinders_base hℓ] at this
            exact this
      · simp only [Value.substDecl] at hf
        by_cases hℓ : ℓ ∈ U_d.boundLifetimes
        case neg =>
          simp only [MoveOcc.FgS]
          rw [TypeDecl.lftArg_none_of_not_bound hℓ]
          exact LftVar.DeadIn.empty
        case pos =>
          rcases Forgettable.adt_invD hd hf with ⟨_, _⟩ | ⟨αs, hβ, h1, _, hfs⟩
          · exact absurd (ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _)))
              (hnb hℓ)
          · obtain rfl := struct_ctor_zero hk h1
            obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs)
              (τs := σs.map (Value.substDecl B Ls τs)) (γs := []) hk
            have hfk := hfs k hk'
            rw [heq] at hfk
            have := ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ (σs.map (Value.substDecl B Ls τs)) hfk hΑ
            simp only [MoveOcc.FgS] at this
            rw [lftArg_ctorBinders_base hℓ, ← hβ,
              ← TypeDecl.lftArg_map (f := B.substLftVar Ls) rfl] at this
            exact this
  | @adtLftBad σ U U_d βs σs n k α he hd hk _ hns ihU =>
      subst he
      obtain ⟨hc, hFU⟩ := wfForget_field hD hd hk
      have hU : ¬ MoveOcc.FgD U_d.tyVarCtx (U_d.ctorLftCtx n hc) (.lft α) := by
        intro hdead
        cases α with
        | none => exact hns trivial
        | some α =>
            cases α with
            | bound b => exact LftVar.DeadIn.not_bound hdead
            | free ℓ =>
                obtain ⟨hnb, hne⟩ := ctorLftCtx_dead hdead
                exact hns fun _ => hne
      refine ⟨fun Δ Γ Α hf hΑ => ?_, fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      · rcases Forgettable.adt_invD hd hf with ⟨_, _⟩ | ⟨αs, rfl, h1, hex, hfs⟩
        · exact hU (ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _)))
        · obtain rfl := struct_ctor_zero hk h1
          obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs) (τs := σs) (γs := []) hk
          have hfk := hfs k hk'
          rw [heq] at hfk
          have := ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ σs hfk hΑ
          cases α with
          | none => exact hns trivial
          | some α =>
              cases α with
              | bound b => exact LftVar.DeadIn.not_bound this
              | free ℓ => exact hns fun _ => by rw [hex]; exact List.not_mem_nil
      · simp only [Value.substDecl] at hf
        rcases Forgettable.adt_invD hd hf with ⟨_, _⟩ | ⟨αs, _, h1, hex, hfs⟩
        · exact hU (ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _)))
        · obtain rfl := struct_ctor_zero hk h1
          obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs)
            (τs := σs.map (Value.substDecl B Ls τs)) (γs := []) hk
          have hfk := hfs k hk'
          rw [heq] at hfk
          have := ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ (σs.map (Value.substDecl B Ls τs)) hfk hΑ
          cases α with
          | none => exact hns trivial
          | some α =>
              cases α with
              | bound b => exact LftVar.DeadIn.not_bound this
              | free ℓ => exact hns fun _ => by rw [hex]; exact List.not_mem_nil
  | @adtBad σ U U_d βs σs n k he hd hk _ ihU =>
      subst he
      obtain ⟨hc, hFU⟩ := wfForget_field hD hd hk
      refine ⟨fun Δ Γ Α hf hΑ => ?_, fun Δ Γ Α B Ls τs hf hΑ => ?_⟩
      · rcases Forgettable.adt_invD hd hf with ⟨_, _⟩ | ⟨αs, rfl, h1, _, hfs⟩
        · exact ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _))
        · obtain rfl := struct_ctor_zero hk h1
          obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs) (τs := σs) (γs := []) hk
          have hfk := hfs k hk'
          rw [heq] at hfk
          exact ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ σs hfk hΑ
      · simp only [Value.substDecl] at hf
        rcases Forgettable.adt_invD hd hf with ⟨_, _⟩ | ⟨αs, _, h1, _, hfs⟩
        · exact ihU.1 U_d.tyVarCtx (U_d.ctorLftCtx n hc) ∅ hFU (fun _ h => absurd h (Finset.notMem_empty _))
        · obtain rfl := struct_ctor_zero hk h1
          obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs)
            (τs := σs.map (Value.substDecl B Ls τs)) (γs := []) hk
          have hfk := hfs k hk'
          rw [heq] at hfk
          exact ihU.2 Δ Γ Α (U_d.ctorBinders 0) _ (σs.map (Value.substDecl B Ls τs)) hfk hΑ

/-! ### Basic properties of relaxed moveability -/

theorem LftDead.of_live_eq {Γ Γ' : LftCtx} (hl : Γ.live = Γ'.live) {α : Option Lifetime}
    (h : LftDead Γ α) : LftDead Γ' α := by
  cases h with
  | mem hn => exact .mem (hl ▸ hn)
  | empty => exact .empty

theorem LftVar.DeadIn.of_live_eq {Γ Γ' : LftCtx} (hl : Γ.live = Γ'.live) {α : Option LftVar}
    (h : LftVar.DeadIn Γ α) : LftVar.DeadIn Γ' α :=
  let ⟨a, ha, hd⟩ := h
  ⟨a, ha, hd.of_live_eq hl⟩

/-- Relaxed moveability only depends on the live lifetimes. -/
theorem Value.MoveableD.of_live_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hl : Γ.live = Γ'.live) {τ : Value} (h : τ.MoveableD D Δ Γ) : τ.MoveableD D Δ Γ' := by
  induction h with
  | lit he => exact .lit he
  | var he hv => exact .var he hv
  | mutBorrow he => exact .mutBorrow he
  | shrBorrow he => exact .shrBorrow he
  | resBorrow he => exact .resBorrow he
  | box he => exact .box he
  | bot he => exact .bot he
  | fnPtr he => exact .fnPtr he
  | symbolic he => exact .symbolic he
  | tuple he _ ih => exact .tuple he ih
  | cons he _ ih => exact .cons he ih
  | ifThenElse he _ _ ih₀ ih₁ => exact .ifThenElse he ih₀ ih₁
  | mutLoan he hd _ ih => exact .mutLoan he (hd.of_live_eq hl) ih
  | shrLoan he hd _ ih => exact .shrLoan he (hd.of_live_eq hl) ih
  | resLoan he hd _ ih => exact .resLoan he (hd.of_live_eq hl) ih
  | adt he hd _ hlft hbad ih =>
      exact .adt he hd ih (fun n k hk α hocc =>
        ⟨(hlft n k hk α hocc).1, (hlft n k hk α hocc).2.of_live_eq hl⟩) hbad

theorem Value.MoveableD.tuple_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} (h : (Value.tuple τs).MoveableD D Δ Γ) :
    ∀ i (hi : i < τs.length), τs[i].MoveableD D Δ Γ := by
  cases h with
  | tuple he h => cases he; exact h
  | _ => cases ‹_ = _›

theorem Value.MoveableD.cons_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {n : Nat} {τs υs : List Value} (h : (Value.cons T n τs υs).MoveableD D Δ Γ) :
    ∀ k (hk : k < υs.length), υs[k].MoveableD D Δ Γ := by
  cases h with
  | cons he h => cases he; exact h
  | _ => cases ‹_ = _›

theorem Value.MoveableD.ite_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : (Value.ifThenElse s τ₀ τ₁).MoveableD D Δ Γ) :
    τ₀.MoveableD D Δ Γ ∧ τ₁.MoveableD D Δ Γ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | _ => cases ‹_ = _›

theorem Value.MoveableD.mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ : Value} (h : (Value.mutLoan α τ).MoveableD D Δ Γ) :
    LftVar.DeadIn Γ α ∧ τ.MoveableD D Δ Γ := by
  cases h with
  | mutLoan he hd h => cases he; exact ⟨hd, h⟩
  | _ => cases ‹_ = _›

theorem Value.MoveableD.shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ : Value} (h : (Value.shrLoan α τ).MoveableD D Δ Γ) :
    LftVar.DeadIn Γ α ∧ τ.MoveableD D Δ Γ := by
  cases h with
  | shrLoan he hd h => cases he; exact ⟨hd, h⟩
  | _ => cases ‹_ = _›

theorem Value.MoveableD.resLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option LftVar} {p c f : Value} (h : (Value.resLoan α p c β f).MoveableD D Δ Γ) :
    LftVar.DeadIn Γ β ∧ f.MoveableD D Δ Γ := by
  cases h with
  | resLoan he hd h => cases he; exact ⟨hd, h⟩
  | _ => cases ‹_ = _›

theorem Value.MoveableD.var_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : String}
    (h : (Value.var a).MoveableD D Δ Γ) : TyVarMove Δ a ∨ TyVarForget Δ a := by
  cases h with
  | var he h => cases he; exact h
  | _ => cases ‹_ = _›

theorem Value.MoveableD.adt_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {βs : List (Option LftVar)} {τs : List Value}
    (h : (Value.adt T βs τs).MoveableD D Δ Γ) :
    ∃ αs : List (Option Lifetime), βs = αs.map LftVar.ofOpt ∧
      (∀ n k (hk : k < (T_d.ctor n).fields.length) a,
        Value.MoveOccurs D (T_d.ctor n).fields[k] (.ty a) →
        ((T_d.tyArg τs a).getD (.var a)).MoveableD D Δ Γ) ∧
      (∀ n k (hk : k < (T_d.ctor n).fields.length) α,
        Value.MoveOccurs D (T_d.ctor n).fields[k] (.lft α) →
        MoveOcc.LftShape T_d n α ∧
          LftVar.DeadIn Γ (T_d.substLftVar (αs.map LftVar.ofOpt) α)) ∧
      (∀ n k (hk : k < (T_d.ctor n).fields.length),
        ¬ Value.MoveOccurs D (T_d.ctor n).fields[k] .bad) := by
  cases h with
  | adt he hd' hty hlft hbad =>
      injection he with hT hβ hτ
      subst hT hβ hτ
      obtain rfl := hd.unique hd'
      exact ⟨_, rfl, hty, hlft, hbad⟩
  | _ => cases ‹_ = _›

/-! ### Reflection: from the fields of a structure to the structure -/

/-- What a relaxed-moveable instantiated type says about one of the relevant positions of
    the declared type. -/
def MoveOcc.RfOK (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (B : TypeDecl)
    (Ls : List (Option LftVar)) (τs : List Value) : MoveOcc → Prop
  | .ty a => ((B.tyArg τs a).getD (.var a)).MoveableD D Δ Γ
  | .lft α => LftVar.DeadIn Γ (B.substLftVar Ls α)
  | .bad => False

theorem Value.MoveOccurs.reflect {D : DeclCtx} {σ : Value} {o : MoveOcc}
    (h : σ.MoveOccurs D o) :
    ∀ {Δ Γ B Ls τs}, (σ.substDecl B Ls τs).MoveableD D Δ Γ → o.RfOK D Δ Γ B Ls τs := by
  induction h with
  | var he =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact hm
  | tuple he hi _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      have := hm.tuple_inv _ (by simpa using hi)
      simp only [List.getElem_map] at this
      exact ih this
  | cons he hk _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      have := hm.cons_inv _ (by simpa using hk)
      simp only [List.getElem_map] at this
      exact ih this
  | ifThenElse₀ he _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact ih hm.ite_inv.1
  | ifThenElse₁ he _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact ih hm.ite_inv.2
  | mutLoanLft he =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact hm.mutLoan_inv.1
  | mutLoan he _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact ih hm.mutLoan_inv.2
  | shrLoanLft he =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact hm.shrLoan_inv.1
  | shrLoan he _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact ih hm.shrLoan_inv.2
  | resLoanLft he =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact hm.resLoan_inv.1
  | resLoan he _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      exact ih hm.resLoan_inv.2
  | @adtTy σ U U_d βs σs n k a σ' o he hd hk hoccU harg _ _ ih =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      obtain ⟨_, _, hty, _, _⟩ := hm.adt_inv hd
      have := hty n k hk a hoccU
      rw [TypeDecl.tyArg_mapD, harg, Option.map_some, Option.getD_some] at this
      exact ih this
  | @adtLft σ U U_d βs σs n k ℓ he hd hk hoccU _ =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      obtain ⟨αs, hβ, _, hlft, _⟩ := hm.adt_inv hd
      have := (hlft n k hk _ hoccU).2
      simp only [MoveOcc.RfOK]
      rw [show U_d.substLftVar (αs.map LftVar.ofOpt) (some (.free ℓ)) =
          U_d.lftArg (αs.map LftVar.ofOpt) ℓ from rfl, ← hβ,
        ← TypeDecl.lftArg_map (f := B.substLftVar Ls) rfl] at this
      exact this
  | @adtLftBad σ U U_d βs σs n k α he hd hk hoccU hns _ =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      obtain ⟨_, _, _, hlft, _⟩ := hm.adt_inv hd
      exact hns (hlft n k hk _ hoccU).1
  | @adtBad σ U U_d βs σs n k he hd hk hoccU _ =>
      intro Δ Γ B Ls τs hm
      subst he
      simp only [Value.substDecl] at hm
      obtain ⟨_, _, _, _, hbad⟩ := hm.adt_inv hd
      exact hbad n k hk hoccU

/-- An existential lifetime of a constructor (not a parameter) is read, through the binders
    of the constructor, at its instantiation. -/
private theorem lftArg_ctorBinders_exists {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {gs : List Lifetime} {ℓ : Lifetime}
    (hb : ℓ ∉ T_d.boundLifetimes) (he : ℓ ∈ T_d.ctorExists n)
    (hlen : gs.length = (T_d.ctorExists n).length) :
    ∃ g ∈ gs, (T_d.ctorBinders n).substLftVar
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ gs.map some).map LftVar.ofOpt)
        (some (.free ℓ)) = some (.free g) := by
  have hnone : T_d.lifetimes.findIdx? (fun b => b.name = ℓ) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro b hbm
    simp only [decide_eq_false_iff_not]
    intro hbn
    exact hb (by simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
                 exact ⟨b, hbm, hbn⟩)
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem he
  obtain ⟨l', hl'lt, hl'⟩ : ∃ l', ∃ _ : l' < (T_d.ctorExists n).length,
      ((T_d.ctorExists n).map (fun γ => (⟨γ, .invariant⟩ : LftBinder))).findIdx?
        (fun b => b.name = (T_d.ctorExists n)[l]) = some l' := by
    have hsome : (((T_d.ctorExists n).map (fun γ => (⟨γ, .invariant⟩ : LftBinder))).findIdx?
        (fun b => b.name = (T_d.ctorExists n)[l])).isSome := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨⟨(T_d.ctorExists n)[l], .invariant⟩, List.mem_map.mpr ⟨_, List.getElem_mem hl, rfl⟩,
        by simp⟩
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hsome
    have := (List.findIdx?_eq_some_iff_getElem.mp hl').1
    exact ⟨l', by simpa using this, hl'⟩
  have hl'g : l' < gs.length := hlen ▸ hl'lt
  refine ⟨gs[l'], List.getElem_mem hl'g, ?_⟩
  simp only [TypeDecl.substLftVar, TypeDecl.lftArg, TypeDecl.ctorBinders, List.findIdx?_append,
    hnone, Option.none_or, hl', Option.map_some]
  rw [List.getElem?_map, List.getElem?_append_right (by simp)]
  simp [hl'g]

/-- **Reflection**: a structure whose instantiated fields are relaxed-moveable, at an
    instantiation of the existential lifetimes by live lifetimes, is relaxed-moveable. -/
theorem Value.MoveableD.of_struct_fields {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    (h1 : T_d.constructors.length = 1) {αs : List (Option Lifetime)} {τs : List Value}
    {gs : List Lifetime} (hlen : gs.length = (T_d.ctorExists 0).length)
    (hlive : ∀ g ∈ gs, g ∈ Γ.live)
    (hf : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs (gs.map some)).length),
      (T_d.fieldTypes 0 αs τs (gs.map some))[k].MoveableD D Δ Γ) :
    (Value.adt T (αs.map LftVar.ofOpt) τs).MoveableD D Δ Γ := by
  have hfield : ∀ n k (hk : k < (T_d.ctor n).fields.length),
      ((T_d.ctor n).fields[k].substDecl (T_d.ctorBinders n)
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ gs.map some).map
          LftVar.ofOpt) τs).MoveableD D Δ Γ ∧ n = 0 := by
    intro n k hk
    obtain rfl := struct_ctor_zero hk h1
    obtain ⟨hk', heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs) (τs := τs)
      (γs := gs.map some) hk
    exact ⟨heq ▸ hf k hk', rfl⟩
  refine .adt rfl hd ?_ ?_ ?_
  · intro n k hk a hocc
    have := hocc.reflect (hfield n k hk).1
    exact this
  · intro n k hk α hocc
    obtain ⟨hm, rfl⟩ := hfield n k hk
    have hdead : LftVar.DeadIn Γ _ := hocc.reflect hm
    cases α with
    | none => exact ⟨trivial, LftVar.DeadIn.empty⟩
    | some α =>
        cases α with
        | bound b => exact absurd hdead LftVar.DeadIn.not_bound
        | free ℓ =>
            by_cases hb : ℓ ∈ T_d.boundLifetimes
            case pos =>
              refine ⟨fun h => absurd hb h, ?_⟩
              rw [lftArg_ctorBinders_base hb] at hdead
              exact hdead
            case neg =>
              by_cases he : ℓ ∈ T_d.ctorExists 0
              case pos =>
                obtain ⟨g, hg, heq⟩ := lftArg_ctorBinders_exists (αs := αs) hb he hlen
                rw [heq] at hdead
                obtain ⟨a, ha, hda⟩ := hdead
                cases a with
                | none => cases ha
                | some a =>
                    simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq,
                      LftVar.free.injEq] at ha
                    subst ha
                    exact absurd (hlive _ hg) hda.not_live
              case neg =>
                refine ⟨fun _ => he, ?_⟩
                rw [show T_d.substLftVar (αs.map LftVar.ofOpt) (some (.free ℓ)) =
                    T_d.lftArg (αs.map LftVar.ofOpt) ℓ from rfl,
                  TypeDecl.lftArg_none_of_not_bound hb]
                exact LftVar.DeadIn.empty
  · intro n k hk hocc
    have := hocc.reflect (hfield n k hk).1
    exact this

/-! ### Extended forgettability implies relaxed moveability -/

/-- **An extended-forgettable type (outside every borrow) is relaxed-moveable**, when the
    lifetimes of the enclosing target-side shared loans are dead. -/
theorem ExtForgettable.moveableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {τ : Value}
    (h : ExtForgettable D Δ Γ none Α false τ) (hΑ : ∀ γ ∈ Α, LftDead Γ.ctx γ) :
    τ.MoveableD D Δ Γ.ctx := by
  suffices H : none = (none : Option Lifetime) → false = false →
      (∀ γ ∈ Α, LftDead Γ.ctx γ) → τ.MoveableD D Δ Γ.ctx from H rfl rfl hΑ
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ Α ins τ _ => μ = none → ins = false →
      (∀ γ ∈ Α, LftDead Γ.ctx γ) → τ.MoveableD D Δ Γ.ctx)
    (t := h)
  case var =>
    intro _ _ _ _ _ _ hv htv _ _ _
    exact .var hv (Or.inr htv)
  case box =>
    intro _ _ _ _ _ _ hv _ _ _ _ _
    exact .box hv
  case lit =>
    intro _ _ _ _ _ _ hv _ _ _
    exact .lit hv
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv _ _ _ _
    exact .shrBorrow hv
  case bot =>
    intro _ _ _ _ _ _ hv _ _ _
    exact .bot hv
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ _ _
    exact .fnPtr hv
  case tuple =>
    intro Γ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih hμ hins hΑ
    refine .tuple hv fun i hi => ?_
    have hc := hsplit.ctx_eq i (by omega)
    have := ih i hi hμ hins (by rw [hc]; exact hΑ)
    rw [hc] at this
    exact this
  case mutLoan =>
    intro Γ _ _ _ _ β _ hv _ _ hor ih hμ hins hΑ
    subst hins
    rcases hor with hor | hor
    · cases hor
    · exact .mutLoan hv ⟨β, LftVar.monadLift_eq_ofOpt β, hor⟩ (ih hμ rfl hΑ)
  case shrLoan =>
    intro Γ _ Α _ _ β _ hv _ _ hor ih hμ hins hΑ
    subst hins
    have hd : LftDead Γ.ctx β := by
      rcases hor with hor | hor | ⟨γ, hγ, _, hle⟩
      · cases hor
      · exact hor
      · exact (hΑ γ hγ).leDead hle
    refine .shrLoan hv ⟨β, LftVar.monadLift_eq_ofOpt β, hd⟩ (ih hμ rfl fun γ hγ => ?_)
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact hd
    · exact hΑ γ hγ
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv _ _ _ _ _ _ _
    exact .mutBorrow hv
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ _ _ _
    exact .resBorrow hv
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ _ ih₂ hμ hins hΑ
    obtain ⟨hd, hf⟩ := (ih₂ hμ hins hΑ).mutLoan_inv
    exact .resLoan hv hd hf
  case adt =>
    intro Γ _ _ _ _ T T_d αs' τs hv hd _ hlenτ _ _ _ _ ih _ _ _
    subst hv
    have hfield : ∀ n k (hk : k < (T_d.ctor n).fields.length),
        ∃ hc, Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hc) ∅ false (T_d.ctor n).fields[k] :=
      fun n k hk => wfForget_field hD hd hk
    have hempty : ∀ {Γ' : LftCtx}, ∀ γ ∈ (∅ : LftSet), LftDead Γ' γ :=
      fun _ h => absurd h (Finset.notMem_empty _)
    refine .adt rfl hd ?_ ?_ ?_
    · intro n k hk a hocc
      obtain ⟨hc, hF⟩ := hfield n k hk
      have hFa : TyVarForget T_d.tyVarCtx a := (hocc.forgettable hD).1 _ _ _ hF hempty
      obtain ⟨i, hi, hFi, rfl⟩ := TypeDecl.tyVarCtx_forget hFa
      have hi' : i < τs.length := hlenτ ▸ hi
      rw [TypeDecl.tyArg_getElem (hD.lookup_nodup hd).2 hi, List.getElem?_eq_getElem hi',
        Option.getD_some]
      exact ih i hi' hFi rfl rfl hempty
    · intro n k hk α hocc
      obtain ⟨hc, hF⟩ := hfield n k hk
      have hdead : LftVar.DeadIn (T_d.ctorLftCtx n hc) α :=
        (hocc.forgettable hD).1 _ _ _ hF hempty
      cases α with
      | none => exact ⟨trivial, LftVar.DeadIn.empty⟩
      | some α =>
          cases α with
          | bound b => exact absurd hdead LftVar.DeadIn.not_bound
          | free ℓ =>
              obtain ⟨hnb, hne⟩ := ctorLftCtx_dead hdead
              refine ⟨fun _ => hne, ?_⟩
              rw [show T_d.substLftVar (αs'.map LftVar.ofOpt) (some (.free ℓ)) =
                  T_d.lftArg (αs'.map LftVar.ofOpt) ℓ from rfl,
                TypeDecl.lftArg_none_of_not_bound hnb]
              exact LftVar.DeadIn.empty
    · intro n k hk hocc
      obtain ⟨hc, hF⟩ := hfield n k hk
      exact (hocc.forgettable hD).1 _ _ _ hF hempty
  case cons =>
    intro Γ _ _ _ _ _ _ _ _ _ Γs hv _ _ _ _ hsplit hlenΓ _ ih hμ hins hΑ
    refine .cons hv fun k hk => ?_
    have hc := hsplit.ctx_eq k (by omega)
    have := ih k hk hμ hins (by rw [hc]; exact hΑ)
    rw [hc] at this
    exact this
  case consExists =>
    intro Γ _ μ _ _ _ _ _ _ _ _ γs Γs hv _ _ _ _ _ _ _ hΓ' hsplit hlenΓ _ ih hμ hins hΑ
    subst hμ hΓ'
    refine .cons hv fun k hk => ?_
    have hc : Γs[k].ctx = Γ.ctx := by
      rw [hsplit.ctx_eq k (by omega)]
      simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
        LftCtx.extend_nil_leEach_none]
    have := ih k hk rfl hins (by rw [hc]; exact hΑ)
    rw [hc] at this
    exact this
  case struct =>
    intro Γ _ _ _ _ T T_d αs' τs τf Γs hv hd _ hlenτ hone hnoex _ _ hτf hsplit hlenΓ _ ih
      hμ hins hΑ
    subst hv hτf
    refine Value.MoveableD.of_struct_fields (gs := []) hd hone (by simp [hnoex])
      (fun _ h => absurd h List.not_mem_nil) fun k hk => ?_
    have hkΓ : k < Γs.length := by
      rw [hlenΓ]
      simpa [TypeDecl.fieldTypes] using hk
    have hc := hsplit.ctx_eq k hkΓ
    have := ih k hkΓ (by simpa using hk) hμ hins (by rw [hc]; exact hΑ)
    rw [hc] at this
    simpa using this
  case symbolic =>
    intro _ _ _ _ _ _ _ hv _ _ _
    exact .symbolic hv
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hμ hins hΑ
    exact .ifThenElse hv (ih₀ hμ hins hΑ) (ih₁ hμ hins hΑ)

/-! ### Variance of the relevant positions -/

private theorem vle_ne_contra {p q : Variance} (hp : p ≠ .contravariant) (h : p ≤ q) :
    q ≠ .contravariant := by
  intro hq
  subst hq
  exact hp h

private theorem vle_ne_cov {p q : Variance} (hp : p ≠ .covariant) (h : p ≤ q) :
    q ≠ .covariant := by
  intro hq
  subst hq
  exact hp h

private theorem reverse_ne_cov {p : Variance} (hp : p ≠ .contravariant) :
    p.reverse ≠ .covariant := by
  cases p with
  | covariant => exact nofun
  | contravariant => exact absurd rfl hp
  | invariant => exact nofun

private theorem compose_ne_contra {p q : Variance} (hp : p ≠ .contravariant)
    (hq : q ≠ .contravariant) : p.compose q ≠ .contravariant := by
  cases p with
  | covariant => exact hq
  | contravariant => exact absurd rfl hp
  | invariant => exact nofun

private theorem compose_ne_cov {p q : Variance} (hp : p ≠ .contravariant)
    (hq : q ≠ .covariant) : p.compose q ≠ .covariant := by
  cases p with
  | covariant => exact hq
  | contravariant => exact absurd rfl hp
  | invariant => exact nofun

/-- The variance condition a relevant position imposes on the declaration. -/
def MoveOcc.VarOK (T_d : TypeDecl) : MoveOcc → Prop
  | .ty a => ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name = a →
      T_d.tyVarVariance j ≠ .contravariant
  | .lft (some (.free ℓ)) => ∀ i (hi : i < T_d.lifetimes.length), (T_d.lifetimes[i]).name = ℓ →
      T_d.lftVariance i ≠ .covariant
  | .lft _ => True
  | .bad => True

private theorem name_inj_ty {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {i j : Nat} (hi : i < T_d.typeVars.length) (hj : j < T_d.typeVars.length)
    (h : (T_d.typeVars[i]).name = (T_d.typeVars[j]).name) : i = j := by
  have hmap : (T_d.typeVars.map TyVarBinder.name)[i]'(by simpa using hi) =
      (T_d.typeVars.map TyVarBinder.name)[j]'(by simpa using hj) := by
    simpa using h
  exact hnd.getElem_inj_iff.mp hmap

private theorem name_inj_lft {T_d : TypeDecl} (hnd : (T_d.lifetimes.map LftBinder.name).Nodup)
    {i j : Nat} (hi : i < T_d.lifetimes.length) (hj : j < T_d.lifetimes.length)
    (h : (T_d.lifetimes[i]).name = (T_d.lifetimes[j]).name) : i = j := by
  have hmap : (T_d.lifetimes.map LftBinder.name)[i]'(by simpa using hi) =
      (T_d.lifetimes.map LftBinder.name)[j]'(by simpa using hj) := by
    simpa using h
  exact hnd.getElem_inj_iff.mp hmap

private theorem wfVarLft_varOK {T_d : TypeDecl} (hnd : (T_d.lifetimes.map LftBinder.name).Nodup)
    {α : Option Lifetime} {q : Variance} (hw : WfVarLft T_d α q) (hq : q ≠ .covariant) :
    MoveOcc.VarOK T_d (.lft (LftVar.ofOpt α)) := by
  cases α with
  | none => trivial
  | some ℓ =>
      intro i hi hname
      rcases hw with hnb | ⟨i', hi', hname', hle⟩
      · exact absurd (by simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
                         exact ⟨_, List.getElem_mem hi, hname⟩) hnb
      · obtain rfl := name_inj_lft hnd hi hi' (hname.trans hname'.symm)
        simp only [TypeDecl.lftVariance, List.getElem?_eq_getElem hi, Option.map_some,
          Option.getD_some]
        exact vle_ne_cov hq hle

private theorem tyArg_some_name {T_d : TypeDecl} {τs : List Value} {a : String} {τ : Value}
    (h : T_d.tyArg τs a = some τ) :
    ∃ j, ∃ hj : j < T_d.typeVars.length, ∃ hj' : j < τs.length,
      (T_d.typeVars[j]).name = a ∧ τs[j] = τ := by
  unfold TypeDecl.tyArg at h
  split at h
  · rename_i j hfind
    obtain ⟨hj, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
    obtain ⟨hj', he⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨j, hj, hj', by simpa using hname, he⟩
  · cases h

private theorem lftArg_name {L : Type} {T_d : TypeDecl} {αs : List (Option L)} {ℓ : Lifetime} :
    T_d.lftArg αs ℓ = none ∨ ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ hi' : i < αs.length,
      (T_d.lifetimes[i]).name = ℓ ∧ T_d.lftArg αs ℓ = αs[i] := by
  unfold TypeDecl.lftArg
  split
  · rename_i i hfind
    obtain ⟨hi, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
    by_cases hi' : i < αs.length
    · exact Or.inr ⟨i, hi, hi', by simpa using hname, by simp [hi']⟩
    · exact Or.inl (by simp [hi'])
  · exact Or.inl rfl

private theorem WfVariance.not_ite {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {s : SymbolId} {τ₀ τ₁ : Value} : ¬ WfVariance D p T_d (.ifThenElse s τ₀ τ₁) := by
  intro h
  cases h with
  | _ => cases ‹_ = _›

/-- **Relevant positions are covariant**: a relevant type parameter of a well-varianced
    declared type is not contravariant, and the lifetime of a relevant loan is not a
    covariant lifetime parameter. -/
theorem Value.MoveOccurs.varOK {D : DeclCtx} (hD : D.WellFormed) {σ : Value} {o : MoveOcc}
    (h : σ.MoveOccurs D o) :
    ∀ {T_d : TypeDecl} {p : Variance}, (T_d.lifetimes.map LftBinder.name).Nodup →
      (T_d.typeVars.map TyVarBinder.name).Nodup → WfVariance D p T_d σ →
      p ≠ .contravariant → o.VarOK T_d := by
  induction h with
  | var he =>
      intro T_d p _ hndt hw hp
      subst he
      cases hw with
      | var hi hv hname hle =>
          cases hv
          intro j hj hname'
          obtain rfl := name_inj_ty hndt hj hi (hname'.trans hname.symm)
          simp only [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hj, Option.map_some,
            Option.getD_some]
          exact vle_ne_contra hp hle
      | _ => cases ‹_ = _›
  | tuple he hi _ ih =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | tuple hv h => cases hv; exact ih hndl hndt (h _ hi) hp
      | _ => cases ‹_ = _›
  | cons he hk _ ih =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | cons hv h => cases hv; exact ih hndl hndt (h _ hk) hp
      | _ => cases ‹_ = _›
  | ifThenElse₀ he _ _ =>
      intro T_d p _ _ hw _
      subst he
      exact absurd hw WfVariance.not_ite
  | ifThenElse₁ he _ _ =>
      intro T_d p _ _ hw _
      subst he
      exact absurd hw WfVariance.not_ite
  | mutLoanLft he =>
      intro T_d p hndl _ hw hp
      subst he
      cases hw with
      | mutLoan hv hl _ =>
          injection hv with hα _
          subst hα
          rw [LftVar.monadLift_eq_ofOpt]
          exact wfVarLft_varOK hndl hl (reverse_ne_cov hp)
      | _ => cases ‹_ = _›
  | mutLoan he _ ih =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | mutLoan hv _ h =>
          injection hv with _ hτ
          subst hτ
          exact ih hndl hndt h hp
      | _ => cases ‹_ = _›
  | shrLoanLft he =>
      intro T_d p hndl _ hw hp
      subst he
      cases hw with
      | shrLoan hv hl _ =>
          injection hv with hα _
          subst hα
          rw [LftVar.monadLift_eq_ofOpt]
          exact wfVarLft_varOK hndl hl (reverse_ne_cov hp)
      | _ => cases ‹_ = _›
  | shrLoan he _ ih =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | shrLoan hv _ h =>
          injection hv with _ hτ
          subst hτ
          exact ih hndl hndt h hp
      | _ => cases ‹_ = _›
  | resLoanLft he =>
      intro T_d p hndl _ hw hp
      subst he
      cases hw with
      | resLoan hv _ hl _ _ _ =>
          injection hv with _ _ _ hβ _
          subst hβ
          rw [LftVar.monadLift_eq_ofOpt]
          exact wfVarLft_varOK hndl hl (reverse_ne_cov hp)
      | _ => cases ‹_ = _›
  | resLoan he _ ih =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | resLoan hv _ _ _ _ h =>
          injection hv with _ _ _ _ hf
          subst hf
          exact ih hndl hndt h hp
      | _ => cases ‹_ = _›
  | @adtTy σ U U_d βs σs n k a σ' o he hd hk hoccU harg _ ihU ih =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | adt hv hd' _ _ _ hargs =>
          injection hv with hU _ hσ
          subst hU hσ
          obtain rfl := hd.unique hd'
          have hU := ihU (hD.lookup_nodup hd).1 (hD.lookup_nodup hd).2
            (hD.ctor_wfVariance hd n (List.getElem_mem hk)) nofun
          obtain ⟨j, hj, hj', hname, rfl⟩ := tyArg_some_name harg
          exact ih hndl hndt (hargs j hj') (compose_ne_contra hp (hU j hj hname))
      | _ => cases ‹_ = _›
  | @adtLft σ U U_d βs σs n k ℓ he hd hk hoccU ihU =>
      intro T_d p hndl hndt hw hp
      subst he
      cases hw with
      | adt hv hd' hlenα hlenτ hlft hargs =>
          rename_i U' U_d' αs τs'
          injection hv with hU hβ _
          subst hU hβ
          obtain rfl := hd.unique hd'
          have hU := ihU (hD.lookup_nodup hd).1 (hD.lookup_nodup hd).2
            (hD.ctor_wfVariance hd n (List.getElem_mem hk)) nofun
          rcases lftArg_name (T_d := U_d) (αs := αs.map LftVar.ofOpt) (ℓ := ℓ) with
            hnone | ⟨i, hi, hi', hname, heq⟩
          · rw [hnone]
            trivial
          · rw [heq, List.getElem_map]
            have hi'' : i < αs.length := by simpa using hi'
            exact wfVarLft_varOK hndl (hlft i hi'') (compose_ne_cov hp (hU i hi hname))
      | _ => cases ‹_ = _›
  | adtLftBad _ _ _ _ _ _ =>
      intros
      trivial
  | adtBad _ _ _ _ _ =>
      intros
      trivial

/-! ### From a relaxed-moveable ADT to its instantiated fields -/

/-- A relevant type variable of a well-formed type is bound by its type-variable context. -/
theorem Value.MoveOccurs.ty_mem_names {D : DeclCtx} {σ : Value} {o : MoveOcc}
    (h : σ.MoveOccurs D o) :
    ∀ {Δ : TyVarCtx} {a : String}, o = .ty a → σ.WellFormed D Δ → a ∈ Δ.names := by
  induction h with
  | var he =>
      intro Δ a ho hw
      cases ho
      subst he
      cases hw with
      | var hv hm => cases hv; exact hm
      | _ => cases ‹_ = _›
  | tuple he hi _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | tuple hv h => cases hv; exact ih ho (h _ (List.getElem_mem hi))
      | _ => cases ‹_ = _›
  | cons he hk _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | cons hv _ _ _ _ _ _ h => cases hv; exact ih ho (h _ (List.getElem_mem hk))
      | _ => cases ‹_ = _›
  | ifThenElse₀ he _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | ifThenElse hv _ h _ => cases hv; exact ih ho h
      | _ => cases ‹_ = _›
  | ifThenElse₁ he _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | ifThenElse hv _ _ h => cases hv; exact ih ho h
      | _ => cases ‹_ = _›
  | mutLoanLft _ =>
      intro Δ a ho _
      cases ho
  | mutLoan he _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | mutLoan hv h => injection hv with _ hτ; subst hτ; exact ih ho h
      | _ => cases ‹_ = _›
  | shrLoanLft _ =>
      intro Δ a ho _
      cases ho
  | shrLoan he _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | shrLoan hv h => injection hv with _ hτ; subst hτ; exact ih ho h
      | _ => cases ‹_ = _›
  | resLoanLft _ =>
      intro Δ a ho _
      cases ho
  | resLoan he _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | resLoan hv _ _ _ _ h =>
          injection hv with _ _ _ _ hf
          subst hf
          exact ih ho h
      | _ => cases ‹_ = _›
  | adtTy he _ _ _ harg _ _ ih =>
      intro Δ a ho hw
      subst he
      cases hw with
      | adt hv _ _ _ h =>
          injection hv with _ _ hσ
          subst hσ
          exact ih ho (h _ (TypeDecl.tyArg_mem harg))
      | _ => cases ‹_ = _›
  | adtLft _ _ _ _ _ =>
      intro Δ a ho _
      cases ho
  | adtLftBad _ _ _ _ _ _ =>
      intro Δ a ho _
      cases ho
  | adtBad _ _ _ _ _ =>
      intro Δ a ho _
      cases ho

/-- The lifetime of a relevant loan of a constructor field, read through the binders of the
    constructor, is dead when its reading at the ADT's arguments is. -/
private theorem ctorBinders_deadIn {T_d : TypeDecl} {n : Nat} {Γ : LftCtx}
    {αs : List (Option Lifetime)} {γs : List (Option Lifetime)} {α : Option LftVar}
    (h : MoveOcc.LftShape T_d n α ∧
      LftVar.DeadIn Γ (T_d.substLftVar (αs.map LftVar.ofOpt) α)) :
    LftVar.DeadIn Γ ((T_d.ctorBinders n).substLftVar
      ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) α) := by
  obtain ⟨hs, hdead⟩ := h
  cases α with
  | none => exact LftVar.DeadIn.empty
  | some α =>
      cases α with
      | bound b => exact absurd hdead LftVar.DeadIn.not_bound
      | free ℓ =>
          by_cases hb : ℓ ∈ T_d.boundLifetimes
          case pos =>
            rw [lftArg_ctorBinders_base hb]
            exact hdead
          case neg =>
            have he := hs hb
            have hnb : ℓ ∉ (T_d.ctorBinders n).boundLifetimes := by
              simp only [TypeDecl.boundLifetimes, TypeDecl.ctorBinders, List.map_append,
                List.map_map, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
                not_or] at hb ⊢
              refine ⟨hb, ?_⟩
              simpa [TypeDecl.ctorExists, Function.comp_def] using he
            rw [show (T_d.ctorBinders n).substLftVar _ (some (.free ℓ)) =
                (T_d.ctorBinders n).lftArg _ ℓ from rfl,
              TypeDecl.lftArg_none_of_not_bound hnb]
            exact LftVar.DeadIn.empty

/-- The relaxed moveability of an instantiated declared type, from the relaxed moveability
    of what its relevant positions are instantiated with. -/
private theorem substDecl_moveableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {n : Nat} {αs γs : List (Option Lifetime)}
    {τs : List Value} :
    ∀ (m : Nat) (σ : Value) {Δ' : TyVarCtx}, sizeOf σ < m → σ.WellFormed D Δ' →
      (∀ a, σ.MoveOccurs D (.ty a) → ((T_d.tyArg τs a).getD (.var a)).MoveableD D Δ Γ) →
      (∀ α, σ.MoveOccurs D (.lft α) → MoveOcc.LftShape T_d n α ∧
        LftVar.DeadIn Γ (T_d.substLftVar (αs.map LftVar.ofOpt) α)) →
      ¬ σ.MoveOccurs D .bad →
      (σ.substDecl (T_d.ctorBinders n)
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt)
        τs).MoveableD D Δ Γ := by
  intro m
  induction m with
  | zero => intro σ _ hs; omega
  | succ m ih =>
      intro σ Δ' hs hw hty hlft hbad
      cases σ with
      | lit l =>
          simp only [Value.substDecl]
          exact .lit rfl
      | var a =>
          simp only [Value.substDecl]
          exact hty a (.var rfl)
      | tuple σs =>
          simp only [Value.substDecl]
          refine .tuple rfl fun i hi => ?_
          have hi' : i < σs.length := by simpa using hi
          have hmem := List.sizeOf_lt_of_mem (List.getElem_mem hi')
          simp only [Value.tuple.sizeOf_spec] at hs
          have hwi : σs[i].WellFormed D Δ' := by
            cases hw with
            | tuple hv h => cases hv; exact h _ (List.getElem_mem hi')
            | _ => cases ‹_ = _›
          simp only [List.getElem_map]
          exact ih σs[i] (by omega) hwi (fun a h => hty a (.tuple rfl hi' h))
            (fun α h => hlft α (.tuple rfl hi' h)) (fun h => hbad (.tuple rfl hi' h))
      | mutBorrow α τ_p τ_c =>
          simp only [Value.substDecl]
          exact .mutBorrow rfl
      | shrBorrow α τ =>
          simp only [Value.substDecl]
          exact .shrBorrow rfl
      | mutLoan α τ =>
          simp only [Value.substDecl]
          have hwτ : τ.WellFormed D Δ' := by
            cases hw with
            | mutLoan hv h => injection hv with _ hτ; subst hτ; exact h
            | _ => cases ‹_ = _›
          simp only [Value.mutLoan.sizeOf_spec] at hs
          exact .mutLoan rfl (ctorBinders_deadIn (hlft α (.mutLoanLft rfl)))
            (ih τ (by omega) hwτ (fun a h => hty a (.mutLoan rfl h))
              (fun α' h => hlft α' (.mutLoan rfl h)) (fun h => hbad (.mutLoan rfl h)))
      | shrLoan α τ =>
          simp only [Value.substDecl]
          have hwτ : τ.WellFormed D Δ' := by
            cases hw with
            | shrLoan hv h => injection hv with _ hτ; subst hτ; exact h
            | _ => cases ‹_ = _›
          simp only [Value.shrLoan.sizeOf_spec] at hs
          exact .shrLoan rfl (ctorBinders_deadIn (hlft α (.shrLoanLft rfl)))
            (ih τ (by omega) hwτ (fun a h => hty a (.shrLoan rfl h))
              (fun α' h => hlft α' (.shrLoan rfl h)) (fun h => hbad (.shrLoan rfl h)))
      | resBorrow α τ_p β τ_f =>
          simp only [Value.substDecl]
          exact .resBorrow rfl
      | resLoan α p c β f =>
          simp only [Value.substDecl]
          have hwf : f.WellFormed D Δ' := by
            cases hw with
            | resLoan hv _ _ _ _ h =>
                injection hv with _ _ _ _ hf
                subst hf
                exact h
            | _ => cases ‹_ = _›
          simp only [Value.resLoan.sizeOf_spec] at hs
          exact .resLoan rfl (ctorBinders_deadIn (hlft β (.resLoanLft rfl)))
            (ih f (by omega) hwf (fun a h => hty a (.resLoan rfl h))
              (fun α' h => hlft α' (.resLoan rfl h)) (fun h => hbad (.resLoan rfl h)))
      | box τ =>
          simp only [Value.substDecl]
          exact .box rfl
      | adt U βs σs =>
          simp only [Value.substDecl]
          obtain ⟨U_d, βs₀, hβs₀, hd, hlenτ, hwσs⟩ :
              ∃ (U_d : TypeDecl) (βs₀ : List (Option Lifetime)), βs = βs₀.map LftVar.ofOpt ∧ D.HasTypeDecl U U_d ∧
                U_d.typeVars.length = σs.length ∧ ∀ σ' ∈ σs, σ'.WellFormed D Δ' := by
            cases hw with
            | adt hv hd _ hlen h =>
                injection hv with hU hβ hσ
                subst hU hβ hσ
                exact ⟨_, _, rfl, hd, hlen, h⟩
            | _ => cases ‹_ = _›
          subst hβs₀
          set g := (T_d.ctorBinders n).substLftVar
            ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt)
            with hg
          have hgform : ∀ a : Option Lifetime, g (LftVar.ofOpt a) =
              LftVar.ofOpt (a.bind fun ℓ => (T_d.ctorBinders n).lftArg
                (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) ℓ) := by
            intro a
            cases a with
            | none => rfl
            | some ℓ =>
                show (T_d.ctorBinders n).lftArg _ ℓ = _
                rw [← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl]
                rfl
          have hβmap : (βs₀.map LftVar.ofOpt).map g =
              (βs₀.map fun a => a.bind fun ℓ => (T_d.ctorBinders n).lftArg
                (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) ℓ).map
                LftVar.ofOpt := by
            simp only [List.map_map]
            exact List.map_congr_left fun a _ => hgform a
          rw [hβmap]
          simp only [Value.adt.sizeOf_spec] at hs
          refine .adt rfl hd ?_ ?_ ?_
          · intro n' k' hk' a hocc
            have hfwf := hD.ctor_wellFormed hd n' (List.getElem_mem hk')
            have hname : a ∈ U_d.tyVarCtx.names := hocc.ty_mem_names rfl hfwf
            simp only [TypeDecl.tyVarCtx, TypeDecl.boundTypeVars, Set.mem_ofPred_eq,
              List.mem_toFinset, List.mem_map] at hname
            obtain ⟨b, hb, rfl⟩ := hname
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
            have hj' : j < σs.length := hlenτ ▸ hj
            have harg : U_d.tyArg σs (U_d.typeVars[j]).name = some σs[j] := by
              rw [TypeDecl.tyArg_getElem (hD.lookup_nodup hd).2 hj, List.getElem?_eq_getElem hj']
            rw [TypeDecl.tyArg_mapD, harg, Option.map_some, Option.getD_some]
            have hmem := List.sizeOf_lt_of_mem (List.getElem_mem hj')
            exact ih σs[j] (by omega) (hwσs _ (List.getElem_mem hj'))
              (fun a h => hty a (.adtTy rfl hd hk' hocc harg h))
              (fun α' h => hlft α' (.adtTy rfl hd hk' hocc harg h))
              (fun h => hbad (.adtTy rfl hd hk' hocc harg h))
          · intro n' k' hk' α' hocc
            have hshape : MoveOcc.LftShape U_d n' α' := by
              by_contra hns
              exact hbad (.adtLftBad rfl hd hk' hocc hns)
            refine ⟨hshape, ?_⟩
            cases α' with
            | none => exact LftVar.DeadIn.empty
            | some α' =>
                cases α' with
                | bound b => exact absurd hshape id
                | free ℓ =>
                    have hgood := ctorBinders_deadIn (γs := γs)
                      (hlft _ (.adtLft rfl hd hk' hocc))
                    rw [show U_d.substLftVar _ (some (.free ℓ)) = U_d.lftArg _ ℓ from rfl,
                      ← hβmap,
                      ← TypeDecl.lftArg_map (f := g) rfl]
                    exact hgood
          · intro n' k' hk' hocc
            exact hbad (.adtBad rfl hd hk' hocc)
      | cons U n' σs ws =>
          simp only [Value.substDecl]
          refine .cons rfl fun k hk => ?_
          have hk' : k < ws.length := by simpa using hk
          have hmem := List.sizeOf_lt_of_mem (List.getElem_mem hk')
          simp only [Value.cons.sizeOf_spec] at hs
          have hwk : ws[k].WellFormed D Δ' := by
            cases hw with
            | cons hv _ _ _ _ _ _ h =>
                injection hv with _ _ _ hw'
                subst hw'
                exact h _ (List.getElem_mem hk')
            | _ => cases ‹_ = _›
          simp only [List.getElem_map]
          exact ih ws[k] (by omega) hwk (fun a h => hty a (.cons rfl hk' h))
            (fun α h => hlft α (.cons rfl hk' h)) (fun h => hbad (.cons rfl hk' h))
      | bot τ =>
          simp only [Value.substDecl]
          exact .bot rfl
      | fnPtr m' C σs τ =>
          simp only [Value.substDecl]
          exact .fnPtr rfl
      | symbolic s l =>
          simp only [Value.substDecl]
          exact .symbolic rfl
      | ifThenElse s τ₀ τ₁ =>
          simp only [Value.substDecl]
          obtain ⟨hw₀, hw₁⟩ : τ₀.WellFormed D Δ' ∧ τ₁.WellFormed D Δ' := by
            cases hw with
            | ifThenElse hv _ h₀ h₁ => cases hv; exact ⟨h₀, h₁⟩
            | _ => cases ‹_ = _›
          simp only [Value.ifThenElse.sizeOf_spec] at hs
          exact .ifThenElse rfl
            (ih τ₀ (by omega) hw₀ (fun a h => hty a (.ifThenElse₀ rfl h))
              (fun α h => hlft α (.ifThenElse₀ rfl h)) (fun h => hbad (.ifThenElse₀ rfl h)))
            (ih τ₁ (by omega) hw₁ (fun a h => hty a (.ifThenElse₁ rfl h))
              (fun α h => hlft α (.ifThenElse₁ rfl h)) (fun h => hbad (.ifThenElse₁ rfl h)))

/-- **The instantiated fields of a relaxed-moveable ADT are relaxed-moveable**, at every
    instantiation of the existential lifetimes. -/
theorem Value.MoveableD.fieldTypes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : (Value.adt T (αs.map LftVar.ofOpt) τs).MoveableD D Δ Γ) (n : Nat)
    (γs : List (Option Lifetime)) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      (T_d.fieldTypes n αs τs γs)[k].MoveableD D Δ Γ := by
  intro k hk
  obtain ⟨αs', hαs, hty, hlft, hbad⟩ := h.adt_inv hd
  have hαs' : αs'.map LftVar.ofOpt = αs.map LftVar.ofOpt := hαs.symm
  have hk' : k < (T_d.ctor n).fields.length := by simpa [TypeDecl.fieldTypes] using hk
  obtain ⟨_, heq⟩ := TypeDecl.fieldTypes_getElemD (αs := αs) (τs := τs) (γs := γs) hk'
  rw [heq]
  exact substDecl_moveableD hD _ _ (Nat.lt_succ_self _)
    (hD.ctor_wellFormed hd n (List.getElem_mem hk'))
    (fun a ho => hty n k hk' a ho)
    (fun α ho => by rw [← hαs']; exact hlft n k hk' α ho)
    (fun ho => hbad n k hk' ho)

/-! ### Backward transport along extended subtyping -/

theorem ExtLftCtx.Split.exists_sub {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (hs : Γ.Split Γs)
    (k : Nat) (hk : k < Γs.length) : Γs[k].exists ⊆ Γ.exists := fun _ hy =>
  hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)

private theorem tyArg_len_cases {T_d : TypeDecl} {τs τs' : List Value}
    (hlen : τs.length = τs'.length) (a : String) :
    (T_d.tyArg τs a = none ∧ T_d.tyArg τs' a = none) ∨
      ∃ j, ∃ hjT : j < T_d.typeVars.length, ∃ hj : j < τs.length, ∃ hj' : j < τs'.length,
        (T_d.typeVars[j]).name = a ∧ T_d.tyArg τs a = some τs[j] ∧
          T_d.tyArg τs' a = some τs'[j] := by
  unfold TypeDecl.tyArg
  cases hf : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some j =>
      obtain ⟨hjT, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      by_cases hj : j < τs.length
      case pos =>
        have hj' : j < τs'.length := hlen ▸ hj
        exact Or.inr ⟨j, hjT, hj, hj', by simpa using hname, by simp [hj], by simp [hj']⟩
      case neg =>
        have hj' : ¬ j < τs'.length := hlen ▸ hj
        exact Or.inl ⟨by simp [hj], by simp [hj']⟩

theorem LftVar.DeadIn.dead {Γ : LftCtx} {β : Option Lifetime}
    (h : LftVar.DeadIn Γ (LftVar.ofOpt β)) : LftDead Γ β := by
  obtain ⟨b, hb, hd⟩ := h
  rw [LftVar.ofOpt_inj] at hb
  subst hb
  exact hd

theorem LftVar.DeadIn.dead_monadLift {Γ : LftCtx} {β : Option Lifetime}
    (h : LftVar.DeadIn Γ (β >>= fun a => pure (LftVar.free a))) : LftDead Γ β := by
  rw [LftVar.monadLift_eq_ofOpt] at h
  exact h.dead

open Classical in
/-- **Relaxed moveability travels backwards along extended subtyping** in the `regular` and
    `fnptr` modes, when the lifetimes of the enclosing target-side shared loans are dead and
    the lifetimes the context may bind are live. -/
theorem ExtSubtype.moveableD_back {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {a b : Value}
    (h : ExtSubtype D Δ Γ Α m a b) :
    (m = .regular ∨ m = .fnptr) → (∀ γ ∈ Α, LftDead Γ.ctx γ) →
      Γ.exists ⊆ Γ.ctx.live → b.MoveableD D Δ Γ.ctx → a.MoveableD D Δ Γ.ctx := by
  have hseal : ∀ Γ' : ExtLftCtx, Γ'.seal.exists ⊆ Γ'.seal.ctx.live :=
    fun _ => Finset.empty_subset _
  have hempty : ∀ {Γ' : LftCtx}, ∀ γ ∈ (∅ : LftSet), LftDead Γ' γ :=
    fun _ h => absurd h (Finset.notMem_empty _)
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m a b _ => (m = .regular ∨ m = .fnptr) →
      (∀ γ ∈ Α, LftDead Γ.ctx γ) → Γ.exists ⊆ Γ.ctx.live →
      b.MoveableD D Δ Γ.ctx → a.MoveableD D Δ Γ.ctx)
    (motive_2 := fun Γ m p τ τ' _ => (m = .regular ∨ m = .fnptr) →
      Γ.exists ⊆ Γ.ctx.live → p ≠ .contravariant →
      τ'.MoveableD D Δ Γ.ctx → τ.MoveableD D Δ Γ.ctx)
    (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _ hb
    subst he₀ he₁
    exact hb
  case literalValue =>
    intro _ _ _ _ _ _ he₀ _ _ _ _ _
    subst he₀
    exact .lit rfl
  case transRule =>
    intro Γ _ _ _ _ _ _ _ ih₀ ih₁ hm hΑ _ hb
    exact ih₀ hm hΑ (hseal Γ) (ih₁ hm hΑ (hseal Γ) hb)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .mutBorrow rfl
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .shrBorrow rfl
  case mutLoan =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hlft _ _ ih hm hΑ _ hb
    subst he₀ he₁
    obtain ⟨hd, hτ⟩ := hb.mutLoan_inv
    exact .mutLoan rfl ⟨α, LftVar.monadLift_eq_ofOpt α, (LftVar.DeadIn.dead_monadLift hd).leDead hlft⟩
      (ih (ExtSubtypeMode.strict_regFn hm) hΑ (hseal Γ) hτ)
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .resBorrow rfl
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .resBorrow rfl
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .mutBorrow rfl
  case resLoan =>
    intro Γ _ m _ _ _ _ β _ _ _ _ _ _ _ he₀ he₁ _ hβ _ _ _ _ _ _ ihf hm hΑ _ hb
    subst he₀ he₁
    obtain ⟨hd, hf⟩ := hb.resLoan_inv
    exact .resLoan rfl ⟨β, LftVar.monadLift_eq_ofOpt β, (LftVar.DeadIn.dead_monadLift hd).leDead hβ⟩
      (ihf (ExtSubtypeMode.strict_regFn hm) hΑ (hseal Γ) hf)
  case resLoanActivate =>
    intro Γ _ m _ _ _ β _ _ _ _ _ he₀ he₁ _ _ hβ _ _ _ _ ihf hm hΑ _ hb
    subst he₀ he₁
    obtain ⟨hd, hf⟩ := hb.mutLoan_inv
    exact .resLoan rfl ⟨β, LftVar.monadLift_eq_ofOpt β, (LftVar.DeadIn.dead_monadLift hd).leDead hβ⟩
      (ihf (ExtSubtypeMode.strict_regFn hm) hΑ (hseal Γ) hf)
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ hb
    subst he₀ he₁
    obtain ⟨hd, hf⟩ := hb.resLoan_inv
    exact .mutLoan rfl hd hf
  case shrLoan =>
    intro Γ _ _ _ _ α β _ _ he₀ he₁ hle _ _ ih hm hΑ hX hb
    subst he₀ he₁
    obtain ⟨hd, hτ⟩ := hb.shrLoan_inv
    have hdβ := LftVar.DeadIn.dead_monadLift hd
    refine .shrLoan rfl ⟨α, LftVar.monadLift_eq_ofOpt α, hdβ.leDead hle⟩ (ih hm ?_ ?_ hτ)
    · intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact hdβ
      · exact hΑ γ hγ
    · exact (Finset.filter_subset _ _).trans hX
  case shrLoanSubsumed =>
    intro Γ _ _ _ _ α β _ _ he₀ he₁ _ hβΑ hle _ _ ih hm hΑ hX hb
    subst he₀ he₁
    exact .shrLoan rfl ⟨α, LftVar.monadLift_eq_ofOpt α, (hΑ β hβΑ).leDead hle⟩
      (ih hm hΑ ((Finset.filter_subset _ _).trans hX) hb)
  case box =>
    intro _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .box rfl
  case bot =>
    intro _ _ _ _ _ _ _ he₀ _ hforg _ _ _ hΑ _ _
    subst he₀
    exact ExtForgettable.moveableD hD hforg hΑ
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ _ hdead _ ih hm hΑ hX hb
    subst he₀ he₁
    exact .mutLoan rfl ⟨α, LftVar.monadLift_eq_ofOpt α, hdead⟩
      (ih (ExtSubtypeMode.strict_regFn hm) hΑ hX hb)
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ _ hdead _ ih hm hΑ hX hb
    subst he₀ he₁
    exact .shrLoan rfl ⟨α, LftVar.monadLift_eq_ofOpt α, hdead⟩
      (ih hm hΑ ((Finset.filter_subset _ _).trans hX) hb)
  case mutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ _ ih hm hΑ _ hb
    subst he₀ he₁
    obtain ⟨hd, hτ⟩ := hb.mutLoan_inv
    have hctx : (Γ.seal.kill α).ctx = Γ.ctx :=
      LftCtx.kill_eq_of_dead (LftVar.DeadIn.dead_monadLift hd)
    have hXk : (Γ.seal.kill α).exists ⊆ (Γ.seal.kill α).ctx.live := by
      simp [ExtLftCtx.kill, ExtLftCtx.seal]
    rw [hctx] at ih hXk
    exact ih (ExtSubtypeMode.strict_regFn hm) hΑ hXk hτ
  case mutLoanSame =>
    intro Γ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hΑ _ hb
    subst he₀ he₁
    exact ih (ExtSubtypeMode.strict_regFn hm) hΑ (hseal Γ) hb.mutLoan_inv.2
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ _ _ ih hm hΑ hX hb
    subst he₀ he₁
    obtain ⟨hd, hτ⟩ := hb.shrLoan_inv
    refine ih hm (fun γ hγ => ?_) ((Finset.filter_subset _ _).trans hX) hτ
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact LftVar.DeadIn.dead_monadLift hd
    · exact hΑ γ hγ
  case tuple =>
    intro Γ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih hm hΑ hX hb
    subst he₀ he₁
    refine .tuple rfl fun i hi => ?_
    have hctx := hsplit.ctx_eq i (by omega)
    have hXi : Γs[i].exists ⊆ Γs[i].ctx.live := by
      rw [hctx]
      exact (hsplit.exists_sub i (by omega)).trans hX
    have ihi := ih i hi
    rw [hctx] at ihi hXi
    exact ihi hm hΑ hXi (hb.tuple_inv i (by omega))
  case adt =>
    intro Γ _ m _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hcomp _ _ _ ih hm _ _ hb
    subst he₀ he₁
    obtain ⟨αs'', hαs'', hty, hlft, hbad⟩ := hb.adt_inv hd
    have hvar : ∀ n k (hk : k < (T_d.ctor n).fields.length) o,
        Value.MoveOccurs D (T_d.ctor n).fields[k] o → o.VarOK T_d := fun n k hk o ho =>
      ho.varOK hD (hD.lookup_nodup hd).1 (hD.lookup_nodup hd).2
        (hD.ctor_wfVariance hd n (List.getElem_mem hk)) nofun
    refine .adt rfl hd ?_ ?_ hbad
    · intro n k hk a hocc
      have hty' := hty n k hk a hocc
      rcases tyArg_len_cases (T_d := T_d) hlenτ a with ⟨hn, hn'⟩ | ⟨j, hjT, hj, hj', hname, hs, hs'⟩
      · rw [hn]
        rw [hn'] at hty'
        exact hty'
      · rw [hs, Option.getD_some]
        rw [hs', Option.getD_some] at hty'
        exact ih j hj (ExtSubtypeMode.extAdtMode_regFn (ExtSubtypeMode.strict_regFn hm) T_d j)
          (hseal Γ) (by
            simpa only [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hjT, Option.map_some,
              Option.getD_some] using hvar n k hk _ hocc j hjT hname) hty'
    · intro n k hk α hocc
      obtain ⟨hshape, hdead⟩ := hlft n k hk α hocc
      refine ⟨hshape, ?_⟩
      cases α with
      | none => exact LftVar.DeadIn.empty
      | some α =>
          cases α with
          | bound b => exact absurd hdead LftVar.DeadIn.not_bound
          | free ℓ =>
              rw [← hαs''] at hdead
              rw [show T_d.substLftVar _ (some (.free ℓ)) = T_d.lftArg _ ℓ from rfl] at hdead ⊢
              rcases lftArg_name (T_d := T_d) (αs := αs.map LftVar.ofOpt) (ℓ := ℓ) with
                hnone | ⟨i, hi, hi', hname, heq⟩
              · rw [hnone]
                exact LftVar.DeadIn.empty
              · have hiα : i < αs.length := by simpa using hi'
                have hiα' : i < αs'.length := hlenα ▸ hiα
                rw [heq, List.getElem_map]
                have heq' : T_d.lftArg (αs'.map LftVar.ofOpt) ℓ = (αs'.map LftVar.ofOpt)[i]'(by
                    simpa using hiα') := by
                  rw [← hname, TypeDecl.lftArg_getElem (hD.lookup_nodup hd).1 hi,
                    List.getElem?_eq_getElem (by simpa using hiα'), Option.getD_some]
                rw [heq', List.getElem_map] at hdead
                obtain ⟨c, hc, hdc⟩ := hdead
                rw [LftVar.ofOpt_inj] at hc
                subst hc
                have hnc : T_d.lftVariance i ≠ .covariant := hvar n k hk _ hocc i hi hname
                have hcomp' := hcomp i hiα
                refine ⟨_, rfl, ?_⟩
                revert hcomp' hnc
                cases T_d.lftVariance i with
                | covariant => exact fun h _ => absurd rfl h
                | contravariant => exact fun _ hle => hdc.leDead hle
                | invariant => exact fun _ hle => hdc.leDead hle.1
  case cons =>
    intro Γ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ _ _ hlenυ hsplit hlenΓ _ ih hm hΑ hX hb
    subst he₀ he₁
    refine .cons rfl fun k hk => ?_
    have hctx := hsplit.ctx_eq k (by omega)
    have hXk : Γs[k].exists ⊆ Γs[k].ctx.live := by
      rw [hctx]
      exact (hsplit.exists_sub k (by omega)).trans hX
    have ihk := ih k hk
    rw [hctx] at ihk hXk
    exact ihk hm hΑ hXk (hb.cons_inv k (by omega))
  case consAdt =>
    intro Γ _ _ _ _ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd _ _ _ _ _ _ _ _ _ hτf hlenυ
      hsplit hlenΓ _ ih hm hΑ hX hb
    subst he₀ he₁ hτf
    have hf := hb.fieldTypes hD hd n (γs.map some)
    refine .cons rfl fun k hk => ?_
    have hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
      simpa [TypeDecl.fieldTypes, hlenυ] using hk
    have hctx : Γs[k].ctx = Γ.ctx := hsplit.ctx_eq k (by omega)
    have hXk : Γs[k].exists ⊆ Γs[k].ctx.live := by
      rw [hctx]
      exact (hsplit.exists_sub k (by omega)).trans (Finset.sdiff_subset.trans hX)
    have ihk := ih k hk hk'
    rw [hctx] at ihk hXk
    exact ihk hm hΑ hXk (hf k hk')
  case adtStruct =>
    intro Γ _ _ _ _ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd _ h1 _ _ hlenγ hγsub _ _ _ hτf hlenυ
      hsplit hlenΓ _ ih hm hΑ hX hb
    subst he₀ he₁ hτf
    refine Value.MoveableD.of_struct_fields hd h1 hlenγ
      (fun g hg => hX (hγsub (List.mem_toFinset.mpr hg))) fun k hk => ?_
    have hkυ : k < υs.length := by simpa [TypeDecl.fieldTypes, hlenυ] using hk
    have hctx : Γs[k].ctx = Γ.ctx := hsplit.ctx_eq k (by omega)
    have hXk : Γs[k].exists ⊆ Γs[k].ctx.live := by
      rw [hctx]
      exact (hsplit.exists_sub k (by omega)).trans (Finset.sdiff_subset.trans hX)
    have ihk := ih k hkυ hk
    rw [hctx] at ihk hXk
    exact ihk hm hΑ hXk (hb.cons_inv k hkυ)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ _
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    exact .fnPtr rfl
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .symbolic rfl
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ _
    intros
    subst he₀
    exact .symbolic rfl
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm hΑ hX hb
    subst he₀ he₁
    exact .ifThenElse rfl (ih₀ hm hΑ hX hb.ite_inv.1) (ih₁ hm hΑ hX hb.ite_inv.2)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ hm _ _ _
    exact (ExtSubtypeMode.not_shared_of_regFn hm hsh).elim
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ hm _ _ _
    exact (ExtSubtypeMode.not_shared_of_regFn hm hsh).elim
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm _ _ _
    exact (ExtSubtypeMode.not_shared_of_regFn hm hsh).elim
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.not_shared_of_regFn hm hsh).elim
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.not_shared_of_regFn hm hsh).elim
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hρ).elim
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hρ).elim
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ _ _ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hρ).elim
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hρ).elim
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ _ _ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hρ).elim
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hρ).elim
  case covariant =>
    intro _ _ _ _ _ ih hm hX _ hb
    exact ih hm hempty hX hb
  case contravariant =>
    intro _ _ _ _ _ _ _ _ hp _
    exact absurd rfl hp
  case invariant =>
    intro _ _ _ _ _ _ ih _ hm hX _ hb
    exact ih hm hempty hX hb

end BorrowCheck.BC

end
