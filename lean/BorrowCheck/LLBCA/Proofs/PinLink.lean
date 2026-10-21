module

public import BorrowCheck.LLBCA.Pin
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedAdtFieldsPm

@[expose] public section

/-!
# Pins are preserved by the links (RC-19)

`doc/Proofs/llbca.typ`, *Definition (pin of a function pointer)*: a pin is read at `±Γ_b`, so a
link at `±Γ_b` from a pinned view gives a pin of its target (`PinProt.link`), by P-sub and
`SharedSubtypeMixed-Trans`. The number of binders of a function-pointer type seen through loans
(`BC.Value.fnArity`) is preserved, from right to left, by the mixed subtyping, so that the pin
re-uses the binder names of the left-hand side.
-/

namespace BorrowCheck.LLBCA

/-- The number of binders of a function-pointer type, seen through the loans that the mixed
    subtyping may introduce or eliminate around it (proof-only). -/
def _root_.BorrowCheck.BC.Value.fnArity : BC.Value → Option Nat
  | .fnPtr n _ _ _ => some n
  | .mutLoan _ τ => τ.fnArity
  | .shrLoan _ τ => τ.fnArity
  | .resLoan _ _ _ _ τ_f => τ_f.fnArity
  | _ => none

/-- The mixed subtyping preserves the arity of a function-pointer type, from right to left. -/
theorem SubtypeMixed.fnArity_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α v₀ v₁) :
    ∀ m, v₁.fnArity = some m → v₀.fnArity = some m := by
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun _ _ _ _ v₀ v₁ _ => ∀ m, v₁.fnArity = some m → v₀.fnArity = some m)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill
    ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h
  case refl => intros; subst_vars; assumption
  case transRule => intro _ _ _ _ _ _ _ _ _ ih₁ ih₂ m h; exact ih₁ m (ih₂ m h)
  case literalValue => intros; subst_vars; simp_all [BC.Value.fnArity, BC.Literal.Val.toType]
  case mutBorrow => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrBorrow => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoan => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resBorrow => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resBorrowActivate => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resBorrowRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resLoan => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resLoanActivate => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resLoanDeadRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoan => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoanSubsumed => intros; subst_vars; simp_all [BC.Value.fnArity]
  case box => intros; subst_vars; simp_all [BC.Value.fnArity]
  case bot => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoanDeadLeft => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoanDeadLeft => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoanRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoanSame => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoanRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case tuple => intros; subst_vars; simp_all [BC.Value.fnArity]
  case adt => intros; subst_vars; simp_all [BC.Value.fnArity]
  case cons => intros; subst_vars; simp_all [BC.Value.fnArity]
  case consAdt => intros; subst_vars; simp_all [BC.Value.fnArity]
  case adtStruct => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtr => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrPos => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrLink => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrNegKill => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrNegLocal => intros; subst_vars; simp_all [BC.Value.fnArity]
  case symbolicElim => intros; subst_vars; simp_all [BC.Value.fnArity]
  case symbolicSubtype => intros; subst_vars; simp_all [BC.Value.fnArity]
  case ifThenElse => intros; subst_vars; simp_all [BC.Value.fnArity]
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- The mixed shared subtyping preserves the arity of a function-pointer type, from right to
    left. -/
theorem SharedSubtypeMixed.fnArity_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v₀ v₁) :
    ∀ m, v₁.fnArity = some m → v₀.fnArity = some m := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun _ _ _ v₀ v₁ _ => ∀ m, v₁.fnArity = some m → v₀.fnArity = some m)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim
    ?symbolicSubtype ?ifThenElse ?covariant ?contravariant ?invariant _ _ _ _ _ h
  case refl => intros; subst_vars; assumption
  case transRule => intro _ _ _ _ _ _ _ _ ih₁ ih₂ m h; exact ih₁ m (ih₂ m h)
  case literalValue => intros; subst_vars; simp_all [BC.Value.fnArity, BC.Literal.Val.toType]
  case mutBorrow => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrBorrow => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoan => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoan => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resBorrow => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resBorrowActivate => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resBorrowRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resLoan => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resLoanActivate => intros; subst_vars; simp_all [BC.Value.fnArity]
  case resLoanDeadRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case box => intros; subst_vars; simp_all [BC.Value.fnArity]
  case bot => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoanDeadLeft => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoanLeft => intros; subst_vars; simp_all [BC.Value.fnArity]
  case mutLoanRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case shrLoanRight => intros; subst_vars; simp_all [BC.Value.fnArity]
  case tuple => intros; subst_vars; simp_all [BC.Value.fnArity]
  case adt => intros; subst_vars; simp_all [BC.Value.fnArity]
  case cons => intros; subst_vars; simp_all [BC.Value.fnArity]
  case consAdt => intros; subst_vars; simp_all [BC.Value.fnArity]
  case adtStruct => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtr => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrPos => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrLink => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrNegKill => intros; subst_vars; simp_all [BC.Value.fnArity]
  case fnPtrNegLocal => intros; subst_vars; simp_all [BC.Value.fnArity]
  case symbolicElim => intros; subst_vars; simp_all [BC.Value.fnArity]
  case symbolicSubtype => intros; subst_vars; simp_all [BC.Value.fnArity]
  case ifThenElse => intros; subst_vars; simp_all [BC.Value.fnArity]
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- **A shared link re-pins** (PS-2, RC-19): a pin at `τ` and a mixed shared subtyping
    `τ ≤^{±Γ_b} τ'` (at `G = Γ.ghosts`) give a pin at `τ'`, with the same re-instantiation. -/
theorem PinProt.linkShared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {f : String} {τs : List BC.Value} {τ τ' : BC.Value} {allowDead : Bool}
    {n' : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_o : BC.Value}
    (hp : PinProt D Δ Γ Γ_b f τs τ allowDead)
    (hs : SharedSubtypeMixed D Δ Γ Γ.ghosts (.pm Γ_b) τ τ') (hτ' : τ' = .fnPtr n' C' τs' τ'_o) :
    PinProt D Δ Γ Γ_b f τs τ' allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs'', hf, hτ, hfr, hκ, hlen, hre, hsub, hcall⟩ := hp
  have hn : n = n' := by
    have h := SharedSubtypeMixed.fnArity_eq hs n' (by subst hτ'; rfl)
    subst hτ
    simpa [BC.Value.fnArity] using h
  subst hn
  exact ⟨f_d, n, C', τs', τ'_o, βs, κs, τs'', hf, hτ', hfr, hκ, hlen, hre, hsub.transRule hs, hcall⟩

/-- **A link re-pins** (PS-1, RC-19): a pin at `τ` and a link `τ ≤^{±Γ_b} τ'` (at
    `G = Γ.ghosts`) give a pin at `τ'`, with the same re-instantiation. -/
theorem PinProt.link {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {f : String} {τs : List BC.Value} {τ τ' : BC.Value} {allowDead : Bool} {Α : BC.LftSet}
    {n' : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_o : BC.Value}
    (hp : PinProt D Δ Γ Γ_b f τs τ allowDead) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (hs : SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ_b) Α τ τ') (hτ' : τ' = .fnPtr n' C' τs' τ'_o) :
    PinProt D Δ Γ Γ_b f τs τ' allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs'', hf, hτ, hfr, hκ, hlen, hre, hsub, hcall⟩ := hp
  have hn : n = n' := by
    have h := SubtypeMixed.fnArity_eq hs n' (by subst hτ'; rfl)
    subst hτ
    simpa [BC.Value.fnArity] using h
  subst hn
  exact ⟨f_d, n, C', τs', τ'_o, βs, κs, τs'', hf, hτ', hfr, hκ, hlen, hre,
    hsub.transRule (hs.toSharedRecPol hD hw hc), hcall⟩

end BorrowCheck.LLBCA

end
