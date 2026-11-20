module

public import BorrowCheck.BC.Proofs.StructPathInvL
public import BorrowCheck.BC.Proofs.AllValid

@[expose] public section

namespace BorrowCheck.BC

/-! # Loan-aware structural paths through reservations and conditionals (proof-only, round m301B)

C-DRL (i) of `reports/bc3-wC-m296.md` (cp. 6–7): `Ty.StructAtL` (round m30) crosses mutable and
shared loans but not a reserved loan's CURRENT type, nor a conditional's branches, so the Dead-Right
node of crate KD7's header `Box<res_loan('a, Tp, &∅ mut (…), 'c, Tp)>` is not on any of its paths
(m296C `header_no_struct_borrow`). `Ty.StructAtR_m301B` adds a `loan` step into a reserved loan's
current (Subtype-ReservedLoan is covariant there, at the index `filterLe Γ α Α`) and the steps
`field 0` / `field 1` into the two branches of a conditional (BC paths have no conditional step;
the field numbering is unambiguous, a conditional is no tuple nor constructor value). No BC rule
changes. The LLBCα lockstep along a value's loan spine is `Value.DrCongrL_m301B`
(`LLBCA/Proofs/Sim/Reorg/FoldDeadRightL.lean`), whose target side follows this relation
(`Value.DrCongrL_m301B.structAtR_target`). -/

/-- `τ` reads `u` at the loan-aware path `P`, through reservations' currents and conditionals'
    branches (proof-only, round m301B). -/
inductive Ty.StructAtR_m301B : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.StructAtR_m301B τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ P u → Ty.StructAtR_m301B (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.StructAtR_m301B τ P u →
      Ty.StructAtR_m301B (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.StructAtR_m301B υ P u →
      Ty.StructAtR_m301B (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ_c P u → Ty.StructAtR_m301B (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ P u → Ty.StructAtR_m301B (.mutLoan α τ) (.loan :: P) u
  | shrLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ P u → Ty.StructAtR_m301B (.shrLoan α τ) (.loan :: P) u
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ_c P u →
      Ty.StructAtR_m301B (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u
  | iteThen {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ₀ P u → Ty.StructAtR_m301B (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u
  | iteElse {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.StructAtR_m301B τ₁ P u → Ty.StructAtR_m301B (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u

/-- A loan-aware structural path (`Ty.StructAtL`) is one through reservations and conditionals. -/
theorem Ty.StructAtL.structAtR_m301B {u m : Ty} {P : PathElems} (h : Ty.StructAtL u P m) :
    Ty.StructAtR_m301B u P m := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih

/-- Well-formedness descends along the paths through reservations and conditionals. -/
theorem Ty.StructAtR_m301B.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Ty.StructAtR_m301B u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | resLoan _ ih => exact fun hw => ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
  | iteThen _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | iteElse _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2

/-- Validity descends along the paths through reservations and conditionals. -/
theorem Ty.StructAtR_m301B.allValid {Γ : LftCtx} {τ u : Ty} {R : PathElems}
    (h : Ty.StructAtR_m301B τ R u) (hv : Ty.ValidLifetimes Γ τ) : Ty.ValidLifetimes Γ u := by
  induction h with
  | nil => exact hv
  | box _ ih => exact ih (Ty.ValidLifetimes_box.mp hv)
  | tuple hget _ ih => exact ih (Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hget))
  | cons hget _ ih => exact ih (Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (Ty.ValidLifetimes_mutBorrow.mp hv).2.2
  | mutLoan _ ih => exact ih (Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan _ ih => exact ih (Ty.ValidLifetimes_shrLoan.mp hv).2
  | resLoan _ ih => exact ih (Ty.ValidLifetimes_resLoan.mp hv).2.2.2.1
  | iteThen _ ih => exact ih (Ty.ValidLifetimes_ifThenElse.mp hv).1
  | iteElse _ ih => exact ih (Ty.ValidLifetimes_ifThenElse.mp hv).2

end BorrowCheck.BC

end
