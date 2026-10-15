/-
  BorrowCheck.BC.Proofs.DeepTF.Cut — cut elimination for the deep trans-free
  forms: `SubtypeDTF` and `SharedDTF` are closed under composition.

  Mutual well-founded recursion on `(focus height, other height)`, mirroring
  `SubtypeTFHeight.cut` (`TransFree.lean`). The certificates include the deep
  premises (`DeepTF/Height.lean`), so the `fnPtr ∘ fnPtr` and `shrBorrow ∘
  shrBorrow` cases recurse on premises at smaller heights (with the focus
  flipped on the contravariant inputs), and the shared half is a mutual
  counterpart of the regular one.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.CutPrelude

@[expose] public section

namespace BorrowCheck.BC

private theorem SharedDTF.wellFormedRec_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedDTF D Δ Γ v₀ v₁) :
    v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ :=
  h.toShared.wellFormedRec_iff hD

private theorem SharedDTF.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedDTF D Δ Γ v₀ v₁)
    (h₀ : v₀.WellFormedRec D Δ) : Compat D v₀ v₁ :=
  h.toShared.toCompatRec hD h₀

private theorem SharedDTF.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedDTF D Δ Γ v₀ v₁)
    (h₁ : v₁.WellFormedRec D Δ) : Compat D v₀ v₁ :=
  h.toShared.toCompatRec_target hD h₁

/-- The arguments of a `SharedSubtype-Adt` comparison are compatible. -/
private theorem SharedDTF.adtArgCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {τs τs' : List Value} (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hw : ∀ v ∈ τs, v.WellFormedRec D Δ) :
    ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j] :=
  fun j hj => (hτ j hj).compat hD (hw _ (List.getElem_mem hj))

set_option maxHeartbeats 4000000 in
mutual

/- Focus selects the original certificate whose height is primary. The `small`
   callbacks compose a strictly smaller distinguished certificate with any
   finite partner. A manufactured field transport may therefore enlarge only
   the secondary component. Swapping mutable promises also flips focus.
   Ordinary wrapper commutations decrease one input and preserve the other. -/
private theorem SubtypeDTFH.cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {a b c : Value}
    (h₀ : SubtypeDTFH D Δ n Γ Α a b) (h₁ : SubtypeDTFH D Δ m Γ Α b c)
    (hw : a.WellFormedRec D Δ) (focus : Bool)
    (hlA : a.LCv [] := by lcv_close) (hlC : c.LCv [] := by lcv_close) :
    SubtypeDTF D Δ Γ Α a c := by
  have small : ∀ k < (if focus then n else m), DTFHComposable D Δ k := by
    intro k hk
    refine ⟨fun {Γ' Α' x y} hx => ⟨fun hwx z hlx hlz hyz => ?_, fun hwy z hlz hly hzx => ?_⟩,
      fun {Γ' x y} hx => ⟨fun hwx z hlx hlz hyz => ?_, fun hwy z hlz hly hzx => ?_⟩⟩
    · obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SubtypeDTFH.cut hD hx hz hwx true hlx hlz
    · obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.wellFormedRec_iff hD).mpr hwy
      have hwz := (hzx.wellFormedRec_iff hD).mpr hwx
      exact SubtypeDTFH.cut hD hz hx hwz false hlz hly
    · obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SharedDTFH.cut hD hx hz hwx true hlx hlz
    · obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.toShared.wellFormedRec_iff hD).mpr hwy
      have hwz := (hzx.toShared.wellFormedRec_iff hD).mpr hwx
      exact SharedDTFH.cut hD hz hx hwz false hlz hly
  have hright := h₁
  cases h₁ with
  | symbolicLeft he h =>
      subst he
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ (SubtypeDTFH.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicElim he₀ he₁ =>
      subst he₀; subst he₁
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ g.erase
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicSubtype he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he g =>
          cases he
          exact .symbolicSubtype he₀ he₁ (SubtypeDTFH.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | literalValue he₀ he₁ =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | literalValue he₀ he =>
          rename_i lit
          cases lit with
          | bool b => simp [Literal.Val.toType, Literal.Val.ty] at he
          | u32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
          | i32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
      | symbolicElim he₀ he =>
          cases he
          exact .symbolicLeft he₀ (.literalValue rfl he₁)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | symbolicSubtype _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | ifThenElse he₀ he₁ h₀' h₁' =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Value.WellFormedRec.ifThenElse_iff.mp hw
          exact .ifThenElse rfl he₁
            (SubtypeDTFH.cut hD g₀ h₀' hr.2.1 focus)
            (SubtypeDTFH.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoanRight he hd hpc hcf g =>
      exact .resLoanRight he hd hpc hcf (SubtypeDTFH.cut hD h₀ g hw focus)
  | resBorrowRight he g =>
      exact .resBorrowRight he (SubtypeDTFH.cut hD h₀ g hw focus)
  | resLoanLeft he hpc₀ hcf₀ hsub hce hguard h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he hα hβ gp gc gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resLoan_iff.mp hw
          have gc' := gc.erase.toSubtype
          refine .resLoanLeft rfl hr.1 (hr.1.symm.trans hr.2.1)
            (Subtype.trans gc' (hsub.retarget_alpha (AlphaRetarget.filterLe_le hα)))
            ((gc'.toCompatRec hD hr.2.2.2.1).trans hce) (hguard.guardPre gp.erase.toSubtype)
            (SubtypeDTFH.cut hD (.mutLoan rfl rfl hβ gf) h
              (Value.WellFormedRec.mutLoan_iff.mpr hr.2.2.2.2) focus)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_vars
          exact SubtypeDTFH.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrowLeft he hd h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he hα hβ gp gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl (LftDead.leDead hd hα)
            (SubtypeDTFH.cut hD
              (.mutBorrow rfl rfl hβ gf gp) h
              (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | resBorrowRight he g =>
          injection he
          subst_vars
          exact SubtypeDTFH.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoan he₀ he₁ hα hβ hp hc hf =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedRec_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he gα gβ gp gc gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resLoan_iff.mp hw
          have hz := Value.WellFormedRec.resLoan_iff.mp hfinal
          exact .resLoan rfl rfl (.trans hα gα) (.trans gβ hβ)
            (SubtypeDTFH.cut hD hp gp hz.2.2.1 (!focus))
            (SubtypeDTFH.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le gα))
              hr.2.2.2.1 focus)
            (SubtypeDTFH.cut hD gf hf hr.2.2.2.2 focus)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_vars
          have hz := Value.WellFormedRec.resLoan_iff.mp hfinal
          exact .resLoanRight rfl (LftDead.leDead hd hα) hz.1 (hz.1.symm.trans hz.2.1)
            (SubtypeDTFH.cut hD g (.mutLoan rfl rfl hβ hf) hw focus)
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrow he₀ he₁ hα hβ hp hf =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedRec_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he gα gβ gp gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          have hz := Value.WellFormedRec.resBorrow_iff.mp hfinal
          exact .resBorrow rfl rfl (.trans gα hα) (.trans hβ gβ)
            (SubtypeDTFH.cut hD gp (hp.retarget (AlphaRetarget.filterLe_le gβ)) hr.2.1 focus)
            (SubtypeDTFH.cut hD hf gf hz.2.2 (!focus))
      | resBorrowRight he g =>
          injection he
          subst_vars
          exact .resBorrowRight rfl
            (SubtypeDTFH.cut hD g (.mutBorrow rfl rfl hβ hf hp) hw focus)
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | refl he =>
      subst he
      exact h₀.erase
  | mutBorrow he₀ he₁ hle hp hc =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      have right : SubtypeDTF D Δ Γ Α b c := .mutBorrow he₀ he₁ hle hp.erase hc.erase
      have hfinal := (right.wellFormedRec_iff hD).mp hmid
      have hcompat := right.toCompat hD hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow he₀ he hl gp gc =>
          cases he
          subst he₀; subst he₁
          exact .mutBorrow rfl rfl (LftLe.trans hle hl)
            (SubtypeDTFH.cut hD hp gp (Value.WellFormedRec.mutBorrow_iff.mp hfinal).2.1 (!focus))
            (SubtypeDTFH.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le hl))
              (Value.WellFormedRec.mutBorrow_iff.mp hw).2.2 focus)
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrBorrow he₀ he₁ hle hs =>
      have right : SubtypeDTF D Δ Γ Α b c := hright.erase
      have hcompat := right.toCompat hD ((h₀.erase.wellFormedRec_iff hD).mp hw)
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow he₀ he hl g =>
          cases he
          subst he₀
          exact .shrBorrow rfl he₁ (LftLe.trans hle hl)
            (SharedDTFH.cut hD g hs (Value.WellFormedRec.shrBorrow_iff.mp hw) focus)
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .mutLoan rfl he₁ (LftLe.trans hl hle)
            (SubtypeDTFH.cut hD g h (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          cases he
          subst he₀
          exact .mutLoanRight rfl he₁
            (SubtypeDTFH.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.kill_le hle) AlphaRetarget.same)
              (h.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _) AlphaRetarget.same)
              hw focus) hf
      | mutLoanSame he₀ he g =>
          cases he
          subst he₀
          exact .mutLoanSame rfl he₁ (SubtypeDTFH.cut hD g h hw focus)
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .shrLoan rfl he₁ (LftLe.trans hl hle)
            (SubtypeDTFH.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_le hle))
              h (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀
          exact .shrLoanRight rfl he₁
            (SubtypeDTFH.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_le hle))
              h hw focus)
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanSubsumed he₀ he₁ hm hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanSubsumed rfl he₁ hm hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .shrLoanSubsumed rfl he₁ hm (LftLe.trans hl hle)
            (SubtypeDTFH.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ)
                (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
              h (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm' hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm' hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SubtypeDTFH.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ)
              (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | box he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .box rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeDTFH.cut hD g (.box rfl he₁ h)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box he₀ he g =>
          cases he
          subst he₀
          exact .box rfl he₁
            (SubtypeDTFH.cut hD g h (Value.WellFormedRec.box_iff.mp hw) focus)
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g (.box rfl he₁ h)
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g (.box rfl he₁ h)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | tuple he₀ he₁ hlen h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .tuple rfl he₁ hlen (fun i hi => (h i hi).erase)
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple he₀ he hn g =>
          cases he
          subst he₀
          exact .tuple rfl he₁ (hn.trans hlen) (fun i hi =>
            SubtypeDTFH.cut hD (g i hi) (h i (by omega))
              (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi)) focus)
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | fnPtr he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hsub hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hsub hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr he₀ he h' =>
          cases he
          subst he₀; subst he₁
          exact .fnPtr rfl rfl (Subtype.transRule h' h)
  | bot he₀ he₁ hf hc =>
      subst he₀
      exact .bot rfl he₁ (Forgettable.of_subtypeRecV hD hw hlA h₀.erase.toSubtype hf)
        (hc.trans (h₀.erase.toCompat hD hw).symm)
  | mutLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .mutLoanDeadLeft rfl he₁ (LftDead.leDead hd hl)
            (SubtypeDTFH.cut hD g h (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          cases he
          subst he₀; subst he₁
          exact SubtypeDTFH.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.kill_dead hd) AlphaRetarget.same) h hw focus
      | mutLoanSame he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SubtypeDTFH.cut hD g h hw focus
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .shrLoanDeadLeft rfl he₁ (LftDead.leDead hd hl)
            (SubtypeDTFH.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_dead hd))
              h (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SubtypeDTFH.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_dead hd))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoanRight he₀ he₁ h hf =>
      subst he₀
      exact .mutLoanRight rfl he₁
        (SubtypeDTFH.cut hD
          (h₀.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _) AlphaRetarget.same)
          h hw focus)
        (Forgettable.of_subtypeRecV hD hw hlA h₀.erase.toSubtype hf)
  | mutLoanSame he₀ he₁ h =>
      subst he₀
      exact .mutLoanSame rfl he₁ (SubtypeDTFH.cut hD h₀ h hw focus)
  | shrLoanRight he₀ he₁ h =>
      subst he₀
      exact .shrLoanRight rfl he₁
        (SubtypeDTFH.cut hD
          (h₀.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_right _))
          h hw focus)
  | adt he₀ he₁ hd hnα hl hnτ hτ =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      subst he₀; subst he₁
      cases focus with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at small
          have hc := SubtypeDTF.adt_comp_of_smaller hD small (by omega)
            hd hmid hnα hl hnτ hτ
          exact hc.2.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_close) (by lcv_close) h₀.erase
      | true =>
          simp only [↓reduceIte] at small
          have hargs := (Value.WellFormedRec.adt_iff.mp hmid).2
          cases h₀ with
          | symbolicLeft he g =>
              subst he
              exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) true)
          | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
          | ifThenElse _ he => cases he
          | resLoan _ he _ _ _ _ _ => cases he
          | resBorrow _ he _ _ _ _ => cases he
          | resLoanRight he _ _ _ _ => cases he
          | resBorrowRight he _ => cases he
          | fnPtr _ he _ => cases he
          | resLoanLeft he hpc hcf hs hce hf g =>
              subst he
              exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
                (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) true)
          | resBorrowLeft he hd g =>
              subst he
              have hr := Value.WellFormedRec.resBorrow_iff.mp hw
              exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
                (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) true)
          | refl he => subst he; exact hright.erase
          | mutBorrow _ he _ _ _ => cases he
          | shrBorrow _ he _ _ => cases he
          | mutLoan _ he _ _ => cases he
          | shrLoan _ he _ _ => cases he
          | shrLoanSubsumed he₀ he hm hl' g =>
              subst he₀; subst he
              exact .shrLoanSubsumed rfl rfl hm hl'
                (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) true)
          | box _ he _ => cases he
          | tuple _ he _ _ => cases he
          | bot _ he _ _ => cases he
          | mutLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .mutLoanDeadLeft rfl rfl hd'
                (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) true)
          | shrLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .shrLoanDeadLeft rfl rfl hd'
                (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) true)
          | mutLoanRight _ he _ _ => cases he
          | mutLoanSame _ he _ => cases he
          | shrLoanRight _ he _ => cases he
          | adt he₀ he hd' hnα' hl' hnσ g =>
              cases he
              subst he₀
              have hc := SubtypeDTF.adt_comp_of_smaller hD small (by omega)
                hd' hw hnα' hl' hnσ g
              exact hc.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_close) (by lcv_close) hright.erase
          | cons _ he _ _ _ _ => cases he
          | consAdt he₀ he hd' hnα' hnσ hc hi hf hnυ g =>
              cases he
              obtain rfl := hd'.unique hd
              subst he₀; subst hf
              refine .consAdt rfl rfl hd (by omega) (hnσ.trans hnτ) ?_ hi rfl ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                exact ((small _ (by omega)).1 (g k hk)).1
                  ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) (by lcv_close) (by lcv_close)
                  (SubtypeDTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) (.inr hlC.adt_lft) _ k (by omega))
          | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
          | adtStructAdt he₀ he hd' hone hnα₀ hnα₁ hnσ hc g =>
              cases he
              obtain rfl := hd'.unique hd
              subst he₀
              refine .adtStructAdt rfl rfl hd hone hnα₀ (by omega) (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · intro k hk
                exact ((small _ (by omega)).1 (g k hk)).1
                  (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) (by lcv_close) (by lcv_close)
                  (SubtypeDTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) (.inr hlC.adt_lft) 0 k (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
  | cons he₀ he₁ hnτ hc hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd hnα hone hnσ hg htf hnᵥ g =>
          cases he
          subst he₀; subst htf
          exact .adtStruct rfl he₁ hd hnα hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl (hnᵥ.trans hnυ)
            (fun k hk => SubtypeDTFH.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .consAdt rfl he₁ hd hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hi hf (hnᵥ.trans hnυ)
            (fun k hk => SubtypeDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd' hnα' hone hnσ hg htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀; subst htf; subst hf
          exact .adtStructAdt rfl he₁ hd hone hnα' hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SubtypeDTFH.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ hυ =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      subst he₀; subst hf
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα' hl hnσ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeDTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα' hl hnσ g).1 Variance.le_refl (Ctx.Le.refl Γ)
                  (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStruct rfl he₁ hd (by omega) hone (hnσ.trans hnτ) ?_ rfl ?_ ?_
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedRec_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedRec hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact ((small _ (by omega)).1 hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SubtypeDTF.adt_fields hD hd hw hnα' hl hnσ
                    (fun j hj => (g j hj).erase) (.inl hlA.adt_lft) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα' hnσ hg hi htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          subst he₀; subst htf
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          refine .adtStruct rfl he₁ hd hnα₀ hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SubtypeDTFH.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus
  | adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc hυ =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα₀ hl hnσ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeDTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα₀ hl hnσ g).1 Variance.le_refl (Ctx.Le.refl Γ)
                  (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStructAdt rfl he₁ hd hone (by omega) hnα' (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedRec_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedRec hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact ((small _ (by omega)).1 hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SubtypeDTF.adt_fields hD hd hw hnα₀ hl hnσ
                    (fun j hj => (g j hj).erase) (.inl hlA.adt_lft) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα₀ hnσ hg hi htf hnυ g =>
          cases he
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          subst he₀; subst htf
          refine .consAdt rfl he₁ hd hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (by omega) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SubtypeDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          exact .adtStructAdt rfl he₁ hd hone hnα₀ hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SubtypeDTFH.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus)
termination_by (if focus then n else m, if focus then m else n)
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf
    first
    | exact Prod.Lex.left _ _ hk
    | cases focus
      · simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
          first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega
      · simp only [Bool.true_eq_false, ↓reduceIte] at *
        first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega

private theorem SharedDTFH.cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {n m : Nat} {Γ : LftCtx} {a b c : Value}
    (h₀ : SharedDTFH D Δ n Γ a b) (h₁ : SharedDTFH D Δ m Γ b c)
    (hw : a.WellFormedRec D Δ) (focus : Bool)
    (hlA : a.LCv [] := by lcv_close) (hlC : c.LCv [] := by lcv_close) :
    SharedDTF D Δ Γ a c := by
  have small : ∀ k < (if focus then n else m), DTFHComposable D Δ k := by
    intro k hk
    refine ⟨fun {Γ' Α' x y} hx => ⟨fun hwx z hlx hlz hyz => ?_, fun hwy z hlz hly hzx => ?_⟩,
      fun {Γ' x y} hx => ⟨fun hwx z hlx hlz hyz => ?_, fun hwy z hlz hly hzx => ?_⟩⟩
    · obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SubtypeDTFH.cut hD hx hz hwx true hlx hlz
    · obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.wellFormedRec_iff hD).mpr hwy
      have hwz := (hzx.wellFormedRec_iff hD).mpr hwx
      exact SubtypeDTFH.cut hD hz hx hwz false hlz hly
    · obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SharedDTFH.cut hD hx hz hwx true hlx hlz
    · obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.toShared.wellFormedRec_iff hD).mpr hwy
      have hwz := (hzx.toShared.wellFormedRec_iff hD).mpr hwx
      exact SharedDTFH.cut hD hz hx hwz false hlz hly
  have hright := h₁
  cases h₁ with
  | symbolicLeft he h =>
      subst he
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ (SharedDTFH.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc g =>
          subst he
          exact .resLoanLeft rfl hp hc (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he₁ g =>
          subst he₀; subst he₁
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRightF he | resBorrowRightF he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicElim he₀ he₁ =>
      subst he₀; subst he₁
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ g.erase
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc g =>
          subst he
          exact .resLoanLeft rfl hp hc (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he₁ g =>
          subst he₀; subst he₁
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRightF he | resBorrowRightF he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicSubtype he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he g =>
          cases he
          exact .symbolicSubtype he₀ he₁ (SharedDTFH.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc g =>
          subst he
          exact .resLoanLeft rfl hp hc (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRightF he | resBorrowRightF he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | literalValue he₀ he₁ =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | literalValue he₀ he =>
          rename_i lit
          cases lit with
          | bool b => simp [Literal.Val.toType, Literal.Val.ty] at he
          | u32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
          | i32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
      | symbolicElim he₀ he =>
          cases he
          exact .symbolicLeft he₀ (.literalValue rfl he₁)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc g =>
          subst he
          exact .resLoanLeft rfl hp hc (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | symbolicSubtype _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRightF he | resBorrowRightF he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | ifThenElse he₀ he₁ h₀' h₁' =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Value.WellFormedRec.ifThenElse_iff.mp hw
          exact .ifThenElse rfl he₁
            (SharedDTFH.cut hD g₀ h₀' hr.2.1 focus)
            (SharedDTFH.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc g =>
          subst he
          exact .resLoanLeft rfl hp hc (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRightF he | resBorrowRightF he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoanRightF he hd hpc hcf g =>
      exact .resLoanRightF he hd hpc hcf (SharedDTFH.cut hD h₀ g hw focus)
  | resBorrowRightF he g =>
      exact .resBorrowRightF he (SharedDTFH.cut hD h₀ g hw focus)
  | resLoanLeft he hpc₀ hcf₀ h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he _ hβ _ _ gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resLoan_iff.mp hw
          exact .resLoanLeft rfl hr.1 (hr.1.symm.trans hr.2.1)
            (SharedDTFH.cut hD (.mutLoan rfl rfl hβ gf) h
              (Value.WellFormedRec.mutLoan_iff.mpr hr.2.2.2.2) focus)
      | resLoanRightF he hd hpc hcf g =>
          injection he
          subst_vars
          exact SharedDTFH.cut hD g h hw focus
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRightF he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrowLeft he hd h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he hα hβ gp gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl (LftDead.leDead hd hα)
            (SharedDTFH.cut hD
              (.mutBorrow rfl rfl hβ gf gp) h
              (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | resBorrowRightF he g =>
          injection he
          subst_vars
          exact SharedDTFH.cut hD g h hw focus
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRightF he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoan he₀ he₁ hα hβ hp hc hf =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedRec_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he gα gβ gp gc gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resLoan_iff.mp hw
          exact .resLoan rfl rfl (.trans hα gα) (.trans gβ hβ)
            (gp.trans hp)
            (SharedDTFH.cut hD gc hc hr.2.2.2.1 focus)
            (SharedDTFH.cut hD gf hf hr.2.2.2.2 focus)
      | resLoanRightF he hd hpc hcf g =>
          injection he
          subst_vars
          have hz := Value.WellFormedRec.resLoan_iff.mp hfinal
          exact .resLoanRightF rfl (LftDead.leDead hd hα) hz.1 (hz.1.symm.trans hz.2.1)
            (SharedDTFH.cut hD g (.mutLoan rfl rfl hβ hf) hw focus)
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRightF he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrow he₀ he₁ hα hβ hp hf =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedRec_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he gα gβ gp gf =>
          injection he
          subst_vars
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          have hz := Value.WellFormedRec.resBorrow_iff.mp hfinal
          exact .resBorrow rfl rfl (.trans gα hα) (.trans hβ gβ)
            (SharedDTFH.cut hD gp hp hr.2.1 focus)
            (SharedDTFH.cut hD hf gf hz.2.2 (!focus))
      | resBorrowRightF he g =>
          injection he
          subst_vars
          exact .resBorrowRightF rfl
            (SharedDTFH.cut hD g (.mutBorrow rfl rfl hβ hf hp) hw focus)
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRightF he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | refl he =>
      subst he
      exact h₀.erase
  | mutBorrow he₀ he₁ hle hp hc =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      have right : SharedDTF D Δ Γ b c := .mutBorrow he₀ he₁ hle hp.erase hc.erase
      have hfinal := (right.wellFormedRec_iff hD).mp hmid
      have hcompat := right.toCompat hD hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow he₀ he hl gp gc =>
          cases he
          subst he₀; subst he₁
          exact .mutBorrow rfl rfl (LftLe.trans hle hl)
            (SharedDTFH.cut hD hp gp (Value.WellFormedRec.mutBorrow_iff.mp hfinal).2.1 (!focus))
            (SharedDTFH.cut hD gc hc (Value.WellFormedRec.mutBorrow_iff.mp hw).2.2 focus)
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrBorrow he₀ he₁ hle hs =>
      have right : SharedDTF D Δ Γ b c := hright.erase
      have hcompat := right.toCompat hD ((h₀.erase.wellFormedRec_iff hD).mp hw)
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow he₀ he hl g =>
          cases he
          subst he₀
          exact .shrBorrow rfl he₁ (LftLe.trans hle hl)
            (SharedDTFH.cut hD g hs (Value.WellFormedRec.shrBorrow_iff.mp hw) focus)
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .mutLoan rfl he₁ (LftLe.trans hl hle)
            (SharedDTFH.cut hD g h (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g =>
          cases he
          subst he₀
          exact .mutLoanRight rfl he₁
            (SharedDTFH.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.kill_le hle))
              (h.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _))
              hw focus)
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoan he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoan rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he g =>
          cases he
          subst he₀
          exact .shrLoan rfl he₁
            (SharedDTFH.cut hD g h (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀
          exact .shrLoanRight rfl he₁ (SharedDTFH.cut hD g h hw focus)
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | box he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .box rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box he₀ he g =>
          cases he
          subst he₀
          exact .box rfl he₁
            (SharedDTFH.cut hD g h (Value.WellFormedRec.box_iff.mp hw) focus)
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g (.box rfl he₁ h)
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g (.box rfl he₁ h)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | tuple he₀ he₁ hlen h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .tuple rfl he₁ hlen (fun i hi => (h i hi).erase)
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple he₀ he hn g =>
          cases he
          subst he₀
          exact .tuple rfl he₁ (hn.trans hlen) (fun i hi =>
            SharedDTFH.cut hD (g i hi) (h i (by omega))
              (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi)) focus)
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | fnPtr he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr he₀ he h' =>
          cases he
          subst he₀; subst he₁
          exact .fnPtr rfl rfl (SharedSubtype.transRule h' h)
  | bot he₀ he₁ hc =>
      subst he₀
      exact .bot rfl he₁ ((h₀.erase.toCompat hD hw).trans hc)
  | mutLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .mutLoanDeadLeft rfl he₁ (LftDead.leDead hd hl)
            (SharedDTFH.cut hD g h (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SharedDTFH.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.kill_dead hd)) h hw focus
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanLeft he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanLeft rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he g =>
          cases he
          subst he₀
          exact .shrLoanLeft rfl he₁
            (SharedDTFH.cut hD g h (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SharedDTFH.cut hD g h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoanRight he₀ he₁ h =>
      subst he₀
      exact .mutLoanRight rfl he₁
        (SharedDTFH.cut hD (h₀.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _)) h hw focus)
  | shrLoanRight he₀ he₁ h =>
      subst he₀
      exact .shrLoanRight rfl he₁
        (SharedDTFH.cut hD h₀ h hw focus)
  | adt he₀ he₁ hd hnα hl hnτ hτs =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      subst he₀; subst he₁
      cases focus with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at small
          have hc := SharedDTF.adt_comp_of_smaller hD small (by omega)
            hd hmid hnα hl hnτ hτs
          exact hc.2.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_close) (by lcv_close) h₀.erase
      | true =>
          simp only [↓reduceIte] at small
          have hargs := (Value.WellFormedRec.adt_iff.mp hmid).2
          cases h₀ with
          | symbolicLeft he g =>
              subst he
              exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) true)
          | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
          | ifThenElse _ he => cases he
          | resLoan _ he _ _ _ _ _ => cases he
          | resBorrow _ he _ _ _ _ => cases he
          | resLoanRightF he _ _ _ _ => cases he
          | resBorrowRightF he _ => cases he
          | fnPtr _ he _ => cases he
          | resLoanLeft he hpc hcf g =>
              subst he
              exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
                (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) true)
          | resBorrowLeft he hd g =>
              subst he
              have hr := Value.WellFormedRec.resBorrow_iff.mp hw
              exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
                (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) true)
          | refl he => subst he; exact hright.erase
          | mutBorrow _ he _ _ _ => cases he
          | shrBorrow _ he _ _ => cases he
          | mutLoan _ he _ _ => cases he
          | shrLoan _ he _ => cases he
          | box _ he _ => cases he
          | tuple _ he _ _ => cases he
          | bot _ he _ => cases he
          | mutLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .mutLoanDeadLeft rfl rfl hd'
                (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) true)
          | shrLoanLeft he₀ he g =>
              subst he₀; subst he
              exact .shrLoanLeft rfl rfl
                (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) true)
          | mutLoanRight _ he _ => cases he
          | shrLoanRight _ he _ => cases he
          | adt he₀ he hd' hnα' hl' hnσ gs =>
              cases he
              subst he₀
              have hc := SharedDTF.adt_comp_of_smaller hD small (by omega)
                hd' hw hnα' hl' hnσ gs
              exact hc.1 Variance.le_refl (Ctx.Le.refl Γ)
                (by lcv_close) (by lcv_close) hright.erase
          | cons _ he _ _ _ _ => cases he
          | consAdt he₀ he hd' hnα' hnσ hc hi hf hnυ g =>
              cases he
              obtain rfl := hd'.unique hd
              subst he₀; subst hf
              refine .consAdt rfl rfl hd (by omega) (hnσ.trans hnτ) ?_ hi rfl ?_ ?_
              · intro j hj
                exact (hc j hj).trans (SharedDTF.adtArgCompat hD hnτ (fun j hj => (hτs j hj).erase) hargs j (by omega))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                exact ((small _ (by omega)).2 (g k hk)).1
                  ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
                  (by lcv_close) (by lcv_close)
                  (SharedDTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτs j hj).erase) (.inr hlC.adt_lft) _ k (by omega))
          | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
          | adtStructAdt he₀ he hd' hone hnα₀ hnα₁ hnσ hc g =>
              cases he
              obtain rfl := hd'.unique hd
              subst he₀
              refine .adtStructAdt rfl rfl hd hone hnα₀ (by omega) (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact (hc j hj).trans (SharedDTF.adtArgCompat hD hnτ (fun j hj => (hτs j hj).erase) hargs j (by omega))
              · intro k hk
                exact ((small _ (by omega)).2 (g k hk)).1
                  (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) (by lcv_close) (by lcv_close)
                  (SharedDTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτs j hj).erase) (.inr hlC.adt_lft) 0 k (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
  | cons he₀ he₁ hnτ hc hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SharedDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd hnα hone hnσ hg htf hnᵥ g =>
          cases he
          subst he₀; subst htf
          exact .adtStruct rfl he₁ hd hnα hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl (hnᵥ.trans hnυ)
            (fun k hk => SharedDTFH.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .consAdt rfl he₁ hd hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hi hf (hnᵥ.trans hnυ)
            (fun k hk => SharedDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd' hnα' hone hnσ hg htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀; subst htf; subst hf
          exact .adtStructAdt rfl he₁ hd hone hnα' hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SharedDTFH.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ hυ =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      subst he₀; subst hf
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα' hl hnσ gs =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SharedDTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα' hl hnσ gs).1 Variance.le_refl (Ctx.Le.refl Γ)
                (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStruct rfl he₁ hd (by omega) hone (hnσ.trans hnτ) ?_ rfl ?_ ?_
              · intro j hj
                exact (SharedDTF.adtArgCompat hD hnσ (fun j hj => (gs j hj).erase)
                  (Value.WellFormedRec.adt_iff.mp hw).2 j hj).trans (hc j (by omega))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedRec_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedRec hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact ((small _ (by omega)).2 hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SharedDTF.adt_fields hD hd hw hnα' hl hnσ
                    (fun j hj => (gs j hj).erase) (.inl hlA.adt_lft) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα' hnσ hg hi htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          subst he₀; subst htf
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SharedDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          refine .adtStruct rfl he₁ hd hnα₀ hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SharedDTFH.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus
  | adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc hυ =>
      have hmid := (h₀.erase.wellFormedRec_iff hD).mp hw
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SharedDTFH.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRightF he _ _ _ _ => cases he
      | resBorrowRightF he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutLoan_iff.mpr (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedRec.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SharedDTFH.cut hD g hright
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.mutLoan_iff.mp hw) focus)
      | shrLoanLeft he₀ he g =>
          subst he₀; subst he
          exact .shrLoanLeft rfl rfl
            (SharedDTFH.cut hD g hright (Value.WellFormedRec.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα₀ hl hnσ gs =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SharedDTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα₀ hl hnσ gs).1 Variance.le_refl (Ctx.Le.refl Γ)
                (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStructAdt rfl he₁ hd hone (by omega) hnα' (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact (SharedDTF.adtArgCompat hD hnσ (fun j hj => (gs j hj).erase)
                  (Value.WellFormedRec.adt_iff.mp hw).2 j hj).trans (hc j (by omega))
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedRec_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedRec hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact ((small _ (by omega)).2 hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SharedDTF.adt_fields hD hd hw hnα₀ hl hnσ
                    (fun j hj => (gs j hj).erase) (.inl hlA.adt_lft) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα₀ hnσ hg hi htf hnυ g =>
          cases he
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          subst he₀; subst htf
          refine .consAdt rfl he₁ hd hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (by omega) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SharedDTFH.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          exact .adtStructAdt rfl he₁ hd hone hnα₀ hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SharedDTFH.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk) focus)
termination_by (if focus then n else m, if focus then m else n)
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf
    first
    | exact Prod.Lex.left _ _ hk
    | cases focus
      · simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
          first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega
      · simp only [Bool.true_eq_false, ↓reduceIte] at *
        first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega

end

/-- Cut elimination for `SubtypeDTF`. -/
theorem SubtypeDTF.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormedRec D Δ)
    (hl₀ : v₀.LCv []) (hl₂ : v₂.LCv [])
    (h₀ : SubtypeDTF D Δ Γ Α v₀ v₁) (h₁ : SubtypeDTF D Δ Γ Α v₁ v₂) :
    SubtypeDTF D Δ Γ Α v₀ v₂ := by
  obtain ⟨n, h₀⟩ := h₀.hasHeight
  obtain ⟨m, h₁⟩ := h₁.hasHeight
  exact SubtypeDTFH.cut hD h₀ h₁ hw₀ true hl₀ hl₂

/-- Cut elimination for `SharedDTF`. -/
theorem SharedDTF.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormedRec D Δ)
    (hl₀ : v₀.LCv []) (hl₂ : v₂.LCv [])
    (h₀ : SharedDTF D Δ Γ v₀ v₁) (h₁ : SharedDTF D Δ Γ v₁ v₂) :
    SharedDTF D Δ Γ v₀ v₂ := by
  obtain ⟨n, h₀⟩ := h₀.hasHeight
  obtain ⟨m, h₁⟩ := h₁.hasHeight
  exact SharedDTFH.cut hD h₀ h₁ hw₀ true hl₀ hl₂

end BorrowCheck.BC

end
