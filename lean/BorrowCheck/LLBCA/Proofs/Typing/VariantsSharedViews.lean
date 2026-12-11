/-
  Shared views of a set of variants and of its constructor application (proof-only).

  The shared-subtyping rules for a set of variants `.variants T n τs vs V`
  (`variants`, `variantsAdt`, `variantsCons`) have exactly the premises of the rules
  for an ADT value `.adt T n q αs τs vs` (`consVariants`, `adt`, `cons`); the other
  rules either do not apply to these values or are value-generic. Hence both values
  have the same shared views, given a transfer of compatibility.
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility transfers between values with the same BC shape whose BC images are
    well formed and closed. -/
theorem CompatType.of_toBC_shape {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : Value}
    {σ : BC.Ty} (hD : D.WellFormed) (hshape : w.toBC.shape = v.toBC.shape)
    (hv : v.toBC.WellFormedL D Δ) (hvc : v.toBC.Closed)
    (hw : w.toBC.WellFormedL D Δ) (hwc : w.toBC.Closed)
    (hc : CompatType D v σ) : CompatType D w σ := by
  have hold : BC.Compat D v.toBC σ := hc
  have hσ := (BC.Compat.wellFormedL_iff hD hold).mp hv
  have hσc := (BC.Compat.closed_iff hD hold).mp hvc
  exact BC.Compat.ofShapeRec hw hσ hwc hσc (hshape.trans hold.toShape)

/-- A shared view of a set of variants is a shared view of its constructor application
    (`Variants` → `Cons-Variants`, `Variants-Adt` → `Adt`, `Variants-Cons` → `Cons`). -/
theorem SharedSubtypeVT.variants_to_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ)
    {T : String} {n : Nat} {q : Bool} {αs : Option AdtHeader} {φ : Bool}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (hv : v = .variants T n τs vs V)
    (hc : ∀ σ, CompatType D (.variants T n τs vs V) σ →
      CompatType D (.adt T n q αs τs vs [] none φ) σ) :
    SharedSubtypeVT D Δ Γ (.adt T n q αs τs vs [] none φ) τ := by
  induction h with
  | lit he => rw [hv] at he; cases he
  | var he => rw [hv] at he; cases he
  | mutBorrow he => rw [hv] at he; cases he
  | cyclicMutBorrow he => rw [hv] at he; cases he
  | pinnedMutBorrow he => rw [hv] at he; cases he
  | deadMutBorrow he => rw [hv] at he; cases he
  | shrBorrow he => rw [hv] at he; cases he
  | deadShrBorrow he => rw [hv] at he; cases he
  | mutLoan he => rw [hv] at he; cases he
  | virtualMutLoan he => rw [hv] at he; cases he
  | cyclicMutLoan he => rw [hv] at he; cases he
  | fakeMutLoan he => rw [hv] at he; cases he
  | virtualMutLoanSkip he => rw [hv] at he; cases he
  | fakeMutLoanSkip he => rw [hv] at he; cases he
  | shrLoan he => rw [hv] at he; cases he
  | resBorrow he => rw [hv] at he; cases he
  | cyclicResBorrow he => rw [hv] at he; cases he
  | activatedResBorrow he => rw [hv] at he; cases he
  | activatedResBorrowSkip he => rw [hv] at he; cases he
  | resBorrowRight hτ _ ih => exact .resBorrowRight hτ (ih hv)
  | resLoan he => rw [hv] at he; cases he
  | cyclicResLoan he => rw [hv] at he; cases he
  | activatedResLoan he => rw [hv] at he; cases he
  | activatedResLoanSkip he => rw [hv] at he; cases he
  | resLoanDeadRight hτ hd hpc hcf _ ih => exact .resLoanDeadRight hτ hd hpc hcf (ih hv)
  | box he => rw [hv] at he; cases he
  | tuple he => rw [hv] at he; cases he
  | fnPtr he => rw [hv] at he; cases he
  | botBot he => rw [hv] at he; cases he
  | botEnter he => rw [hv] at he; cases he
  | deadMutBorrowEnter he => rw [hv] at he; cases he
  | deadShrBorrowEnter he => rw [hv] at he; cases he
  | mutBorrowDeadRight hτ hd hcomp => subst hv; exact .mutBorrowDeadRight hτ hd (hc _ hcomp)
  | shrBorrowDeadRight hτ hd hcomp => subst hv; exact .shrBorrowDeadRight hτ hd (hc _ hcomp)
  | bot hτ hcomp => subst hv; exact .bot hτ (hc _ hcomp)
  | shrLoanLeft he => rw [hv] at he; cases he
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hv)
  | shrLoanRight hτ _ ih => exact .shrLoanRight hτ (ih hv)
  | adt he => rw [hv] at he; cases he
  | folded he => rw [hv] at he; cases he
  | cons he => rw [hv] at he; cases he
  | variants he hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm =>
      rw [hv] at he
      cases he
      exact .consVariants rfl hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm
  | consVariants he => rw [hv] at he; cases he
  | variantsAdt he hτ hd hlenα hlenτ hcompat hn hex hσ hlen hfields =>
      rw [hv] at he
      cases he
      exact .adt rfl hτ hd hlenα hlenτ hcompat hn hex hσ hlen hfields
  | variantsCons he hτ hlenτ hcompat hlen hfields =>
      rw [hv] at he
      cases he
      exact .cons rfl hτ hlenτ hcompat hlen hfields
  | symbolicElim he => rw [hv] at he; cases he
  | symbolicSubtype he => rw [hv] at he; cases he
  | ifThenElseTrue he => rw [hv] at he; cases he
  | ifThenElseFalse he => rw [hv] at he; cases he

/-- A shared view of a constructor application is a shared view of a set of variants
    with the same actual constructor and fields (converse of `variants_to_adt`). -/
theorem SharedSubtypeVT.adt_to_variants {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ)
    {T : String} {n : Nat} {q : Bool} {αs : Option AdtHeader} {φ : Bool}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (hv : v = .adt T n q αs τs vs [] none φ)
    (hc : ∀ σ, CompatType D (.adt T n q αs τs vs [] none φ) σ →
      CompatType D (.variants T n τs vs V) σ) :
    SharedSubtypeVT D Δ Γ (.variants T n τs vs V) τ := by
  induction h with
  | lit he => rw [hv] at he; cases he
  | var he => rw [hv] at he; cases he
  | mutBorrow he => rw [hv] at he; cases he
  | cyclicMutBorrow he => rw [hv] at he; cases he
  | pinnedMutBorrow he => rw [hv] at he; cases he
  | deadMutBorrow he => rw [hv] at he; cases he
  | shrBorrow he => rw [hv] at he; cases he
  | deadShrBorrow he => rw [hv] at he; cases he
  | mutLoan he => rw [hv] at he; cases he
  | virtualMutLoan he => rw [hv] at he; cases he
  | cyclicMutLoan he => rw [hv] at he; cases he
  | fakeMutLoan he => rw [hv] at he; cases he
  | virtualMutLoanSkip he => rw [hv] at he; cases he
  | fakeMutLoanSkip he => rw [hv] at he; cases he
  | shrLoan he => rw [hv] at he; cases he
  | resBorrow he => rw [hv] at he; cases he
  | cyclicResBorrow he => rw [hv] at he; cases he
  | activatedResBorrow he => rw [hv] at he; cases he
  | activatedResBorrowSkip he => rw [hv] at he; cases he
  | resBorrowRight hτ _ ih => exact .resBorrowRight hτ (ih hv)
  | resLoan he => rw [hv] at he; cases he
  | cyclicResLoan he => rw [hv] at he; cases he
  | activatedResLoan he => rw [hv] at he; cases he
  | activatedResLoanSkip he => rw [hv] at he; cases he
  | resLoanDeadRight hτ hd hpc hcf _ ih => exact .resLoanDeadRight hτ hd hpc hcf (ih hv)
  | box he => rw [hv] at he; cases he
  | tuple he => rw [hv] at he; cases he
  | fnPtr he => rw [hv] at he; cases he
  | botBot he => rw [hv] at he; cases he
  | botEnter he => rw [hv] at he; cases he
  | deadMutBorrowEnter he => rw [hv] at he; cases he
  | deadShrBorrowEnter he => rw [hv] at he; cases he
  | mutBorrowDeadRight hτ hd hcomp => subst hv; exact .mutBorrowDeadRight hτ hd (hc _ hcomp)
  | shrBorrowDeadRight hτ hd hcomp => subst hv; exact .shrBorrowDeadRight hτ hd (hc _ hcomp)
  | bot hτ hcomp => subst hv; exact .bot hτ (hc _ hcomp)
  | shrLoanLeft he => rw [hv] at he; cases he
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hv)
  | shrLoanRight hτ _ ih => exact .shrLoanRight hτ (ih hv)
  | adt he hτ hd hlenα hlenτ hcompat hn hex hσ hlen hfields =>
      rw [hv] at he
      cases he
      exact .variantsAdt rfl hτ hd hlenα hlenτ hcompat hn hex hσ hlen hfields
  | folded he hne =>
      rw [hv] at he
      cases he
      simp at hne
  | cons he hτ hlenτ hcompat hlen hfields =>
      rw [hv] at he
      cases he
      exact .variantsCons rfl hτ hlenτ hcompat hlen hfields
  | variants he => rw [hv] at he; cases he
  | consVariants he hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm =>
      rw [hv] at he
      cases he
      exact .variants rfl hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm
  | variantsAdt he => rw [hv] at he; cases he
  | variantsCons he => rw [hv] at he; cases he
  | symbolicElim he => rw [hv] at he; cases he
  | symbolicSubtype he => rw [hv] at he; cases he
  | ifThenElseTrue he => rw [hv] at he; cases he
  | ifThenElseFalse he => rw [hv] at he; cases he

end BorrowCheck.LLBCA

end
