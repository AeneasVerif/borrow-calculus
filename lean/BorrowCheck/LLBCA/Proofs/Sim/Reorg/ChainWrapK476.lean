module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DescTrack457

/-!
# WRAP-K and WRAP-BOX in the loan-spine chain; the index-free forgettability of non-struct ADTs (round m476A)

`reports/bc3-wA-m476.md`; the (S1) leftover of the loan-spine chain walks (`Env.ChainLeftLS_m468A`,
`ExitLive.lean`): the field descent ends by Subtype-Bot / Dead-Right at a node `N` above the
nested fold `K`, with no mutable borrow on `N`'s segment to `K`, `N` forgettable only at the
descent's index. m464I's WRAP-K wraps `K` itself; its LLBCα premise is `K`'s forgettability at
`K`'s OWN index, which the descent does not give. It holds when `K`'s declaration is not a
one-constructor existential-free struct (`BC.Forgettable.adtIndexFree_m464I`: Forgettable-Struct
is the only ADT rule reading the index), provided the descent reaches `K` outside an indirection
(no box on the segment). A box on the segment is wrapped instead (WRAP-BOX: a box is forgettable
at any index outside an indirection once its content is forgettable inside one).

Contents:
* `BC.AdtIF_m476A`, `BC.adtIF_block_m476A`, **`BC.Forgettable.adtIndexFree_m464I`**.
* `BC.Ty.LoanAtFP.forgettableND_m476A` (a descent crossing no `deref` keeps the `inside` flag).
* `Value.SLPathFP.firstDeref_m476A` (the first box / mutable borrow of an `SLPathFP` path).
* **`Env.wrapIdxCore_m476A`** (WRAP-MB's core `Env.wrapViaMB_coreJ_m410I` for any node `C` whose
  view is forgettable at its own LLBCα index, below `N` along a segment crossing no `deref`), and
  **`Env.wrapKCand_m476A`** (the (S1) data to an (R) candidate `Env.FoldWrapCandR_m230I`: WRAP-K
  or WRAP-BOX).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m476A): **the index-free part of a forgettable type**, read hereditarily
    through loans: an ADT whose declaration is not a one-constructor existential-free struct is
    forgettable outside an indirection at the empty index. -/
def AdtIF_m476A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Ty → Prop
  | .adt T αs τs => ∀ T_d, D.HasTypeDecl T T_d →
      ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []) →
      Forgettable D Δ Γ ∅ false (.adt T αs τs)
  | .mutLoan _ τ => AdtIF_m476A D Δ Γ τ
  | .shrLoan _ τ => AdtIF_m476A D Δ Γ τ
  | .resLoan _ _ _ _ f => AdtIF_m476A D Δ Γ f
  | .var _ => True
  | .tuple _ => True
  | .box _ => True
  | .mutBorrow _ _ _ => True
  | .resBorrow _ _ _ _ => True
  | .ifThenElse _ _ _ => True
  | .cons _ _ _ _ => True
  | .lit _ => True
  | .shrBorrow _ _ => True
  | .bot _ => True
  | .fnPtr _ _ _ _ => True
  | .symbolic _ _ => True
  | .variants _ _ _ => True

/-- **The index-free part is transported backward along regular subtyping and read off a
    forgettability derivation outside an indirection** (round m476A; the `forgetHead_block`
    pattern). The only ADT rule reading the index is Forgettable-Struct; Forgettable-Adt and
    Subtype-Adt read the arguments at `∅`; the rules whose premise is the forgettability of the
    source (Bot, the Dead-Right rules) carry it by induction. -/
theorem adtIF_block_m476A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {a b : Ty}
      (h : SubtypeM D Δ Γ Α m a b),
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ →
        Forgettable D Δ Γ Α false b → AdtIF_m476A D Δ Γ b → AdtIF_m476A D Δ Γ a)
        Γ Α m a b h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ _ inside v _ => v.WellFormed D Δ → inside = false → AdtIF_m476A D Δ Γ v)
        Γ Α inside v h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ →
        Forgettable D Δ Γ Α false b → AdtIF_m476A D Δ Γ b → AdtIF_m476A D Δ Γ a)
      (fun _ _ _ _ _ _ => True)
      (fun Γ Α inside v _ => v.WellFormed D Δ → inside = false → AdtIF_m476A D Δ Γ v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ →
        Forgettable D Δ Γ Α false b → AdtIF_m476A D Δ Γ b → AdtIF_m476A D Δ Γ a)
      (fun _ _ _ _ _ _ => True)
      (fun Γ Α inside v _ => v.WellFormed D Δ → inside = false → AdtIF_m476A D Δ Γ v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants⟩
  case refl =>
    intro Γ Α m v₀ τ he _ _ _ hG
    subst he
    exact hG
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm hw hF hG
    subst hm
    exact ih₀ rfl hw (.subtype h₁ hF) (ih₁ rfl (h₀.wf_fwd hD hw) hF hG)
  case variants =>
    intros
    subst_vars
    trivial
  case consVariants =>
    intros
    subst_vars
    trivial
  case variantsCons =>
    intros
    subst_vars
    trivial
  case variantsAdt =>
    intros
    subst_vars
    trivial
  case fVariants =>
    intros
    subst_vars
    trivial
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A] at hG ⊢
    exact ih rfl (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
      (.subtype (.mutLoanRightOld rfl rfl .refl) hF) hG
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A] at hG ⊢
    exact ih rfl (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
      ((Forgettable.subtype (.shrLoanRightOld rfl rfl .refl) hF).mono_alpha
        (Finset.subset_insert _ _)) hG
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hα hβ hp hc hf _ _ ihf hm
      hw hF hG
    subst he₀ he₁ hm
    have hwb := (SubtypeM.resLoan (m := .regular) (Α := Α) rfl rfl hα hβ hp hc hf).wf_fwd hD hw
    have hH := hF.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH
    simp only [AdtIF_m476A] at hG ⊢
    exact ihf rfl (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hH.2.2.1 hG
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hG
    subst he₀ he₁
    simp only [AdtIF_m476A] at hG ⊢
    exact hG
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ hG
    subst he₀ he₁
    simp only [AdtIF_m476A] at hG ⊢
    exact hG
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A]
    exact ih rfl (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hF hG
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ _ _ _ ihf _ hw _ _
    subst he₀
    exact ihf hw rfl
  case mutBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ_0 τ_p τ_c he₀ _ _ _ _ _ _ ihf _ hw _ _
    subst he₀
    exact ihf hw rfl
  case shrBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ_0 τ he₀ _ _ _ _ _ ihf _ hw _ _
    subst he₀
    exact ihf hw rfl
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A]
    exact ih rfl (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hF hG
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A]
    exact ih rfl (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hF hG
  case mutLoanRightForget =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hs _ ih _ hm hw hF hG
    subst he₀ he₁ hm
    have hwb : (Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ').WellFormed D Δ :=
      Ty.WellFormed.mutLoan_iff.mpr ⟨hs.wf_fwd hD hw, LLBCA.lftVar_LC_bind α []⟩
    have hH := hF.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hH
    rw [LftCtx.kill_eq_of_dead hH.1] at ih
    simp only [AdtIF_m476A] at hG
    exact ih rfl hw hH.2.1 hG
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A] at hG
    exact ih rfl hw (.subtype (.mutLoanRightOld rfl rfl .refl) hF) hG
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw hF hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A] at hG
    exact ih rfl hw ((Forgettable.subtype (.shrLoanRightOld rfl rfl .refl) hF).mono_alpha
      (Finset.subset_insert _ _)) hG
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm _ _ hG
    subst he₀ he₁ hm
    simp only [AdtIF_m476A] at hG ⊢
    intro T_d' hd' hns
    exact .subtype (SubtypeM.adtOld (Α := ∅) rfl rfl hd hlenα hα hlenτ hτ) (hG T_d' hd' hns)
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ _ hd _ hone _ _ _ _ _ _ _ hex _ _ _ _
    subst he₀
    simp only [AdtIF_m476A]
    intro T_d' hd' hns
    obtain rfl := hd.unique hd'
    exact absurd ⟨hone, hex⟩ hns
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
    intros
    unfold Ty.replaceDead at hv₀
    obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
    simp only [AdtIF_m476A]
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀
    intros
    subst he₀
    simp only [AdtIF_m476A]
  case sharedShrLoanLeft =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
    intro _ _ m _ _ _ _ hsh _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ _ hsh _ _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedShrBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype =>
    intro Γ Α inside τ τ' hs hf ihs ihf hw hin
    subst hin
    exact ihs rfl hw hf (ihf (hs.wf_fwd hD hw) rfl)
  case fVar =>
    intro Γ Α inside v name hv _ _ _
    subst hv
    simp only [AdtIF_m476A]
  case fBox =>
    intro Γ Α inside v τ hv _ _ _ _
    subst hv
    simp only [AdtIF_m476A]
  case fTuple =>
    intro Γ Α inside v τs hv _ _ _ _
    subst hv
    simp only [AdtIF_m476A]
  case fLit =>
    intro Γ Α inside v τ_lit hv _ _
    subst hv
    simp only [AdtIF_m476A]
  case fMutBorrow =>
    intro Γ Α inside v β τ_p τ_c hv _ _ _ _ _ _
    subst hv
    simp only [AdtIF_m476A]
  case fShrBorrow =>
    intro Γ Α inside v β τ hv _ _
    subst hv
    simp only [AdtIF_m476A]
  case fMutLoan =>
    intro Γ Α inside v β τ hv _ _ ih hw hin
    subst hv
    simp only [AdtIF_m476A]
    exact ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hin
  case fShrLoan =>
    intro Γ Α inside v β τ hv _ _ ih hw hin
    subst hv
    simp only [AdtIF_m476A]
    exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hin
  case fResBorrow =>
    intro Γ Α inside v α β τ_p τ_f hv _ _ _ _
    subst hv
    simp only [AdtIF_m476A]
  case fResLoan =>
    intro Γ Α inside v α β τ_p τ_c τ_f hv _ _ _ ihl hw hin
    subst hv
    obtain ⟨-, -, -, -, hwf, -, hcβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
    have hl := ihl (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hcβ⟩) hin
    simp only [AdtIF_m476A] at hl ⊢
    exact hl
  case fAdt =>
    intro Γ Α inside v T T_d αs τs hv hd hlenα hlenτ hlft hsel _ _ _
    subst hv
    simp only [AdtIF_m476A]
    intro _ _ _
    exact .adt rfl hd hlenα hlenτ hlft hsel
  case fCons =>
    intro Γ Α inside v T T_d n τs υs hv _ _ _ _ _ _ _ _
    subst hv
    simp only [AdtIF_m476A]
  case fStruct =>
    intro Γ Α inside v T T_d αs τs τf hv hd _ _ hone _ _ _ hex _ _
    subst hv
    simp only [AdtIF_m476A]
    intro T_d' hd' hns
    obtain rfl := hd.unique hd'
    exact absurd ⟨hone, hex⟩ hns
  case fBot =>
    intro Γ Α inside v τ hv _ _
    subst hv
    simp only [AdtIF_m476A]
  case fFnPtr =>
    intro Γ Α inside v n C τs τ hv _ _
    subst hv
    simp only [AdtIF_m476A]
  case fSymbolic =>
    intro Γ Α inside v s τ_lit hv _ _
    subst hv
    simp only [AdtIF_m476A]
  case fIfThenElse =>
    intro Γ Α inside v τ₀ τ₁ s hv _ _ _ _ _ _
    subst hv
    simp only [AdtIF_m476A]

/-- **`Forgettable.adtIndexFree_m464I`** (m464I's owed BC lemma, TRUE-argued by m464I / m467C;
    round m476A): an ADT type whose declaration is NOT a one-constructor existential-free struct is
    forgettable at EVERY index once it is forgettable at one (outside an indirection by
    `BC.adtIF_block_m476A`, which reads the derivation down to a Forgettable-Adt at `∅`; inside one
    the index is inert, `Forgettable.change_alpha_inside`). -/
theorem Forgettable.adtIndexFree_m464I {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {αs : List (Option LftVar)} {τs : List Ty} {T_d : TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hw : (Ty.adt T αs τs).WellFormed D Δ) {Α : LftSet} {inside : Bool}
    (h : Forgettable D Δ Γ Α inside (.adt T αs τs)) (Α' : LftSet) :
    Forgettable D Δ Γ Α' inside (.adt T αs τs) := by
  cases inside with
  | true => exact h.change_alpha_inside
  | false =>
      have hG := (adtIF_block_m476A hD).2 h hw rfl
      simp only [AdtIF_m476A] at hG
      exact (hG T_d hT hns).of_empty_alpha

/-- **Forgettability descends along a loan path crossing no `deref`, keeping the `inside` flag**
    (round m476A; `Ty.LoanAtFP.forgettable_m362B` when the path crosses no box and no mutable
    borrow: the tuple, constructor, loan and conditional steps keep `inside`). -/
theorem Ty.LoanAtFP.forgettableND_m476A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u P m}, Ty.LoanAtFP u P m → PathElem.deref ∉ P → ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool}, u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      ∃ Α' : LftSet, Forgettable D Δ Γ Α' inside m := by
  intro u P m h
  induction h with
  | nil => exact fun _ _ _ _ _ hf => ⟨_, hf⟩
  | box _ _ =>
      intro hnd
      exact absurd (List.mem_cons_self ..) hnd
  | tuple hget _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (fun h => hnd (List.mem_cons_of_mem _ h)) (BC.Ty.WellFormed.tuple_iff.mp hw _ hmem)
        (hh _ hmem)
  | cons hget _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (fun h => hnd (List.mem_cons_of_mem _ h))
        ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ _ =>
      intro hnd
      exact absurd (List.mem_cons_self ..) hnd
  | mutLoan _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h => hnd (List.mem_cons_of_mem _ h)) (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
        hh.2.1
  | shrLoan _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h => hnd (List.mem_cons_of_mem _ h)) (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
        hh.2.1
  | ite0 _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h => hnd (List.mem_cons_of_mem _ h))
        (BC.Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hh.1
  | ite1 _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h => hnd (List.mem_cons_of_mem _ h))
        (BC.Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hh.2
  | variants hl hk _ ih =>
      intro hnd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
      have hw₀ := (BC.Ty.WellFormed.variants_inv hw).2 _ _ hl _ hkl
      rw [e₀] at hw₀
      exact ih (fun h => hnd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hw₀
        (hh _ (Variants.lookup_mem hl) _ (List.mem_of_getElem? hk))

/-- A box type is forgettable outside an indirection at every index once it is at one
    (round m476A, WRAP-BOX: its content is forgettable inside, where the index is inert). -/
theorem Forgettable.box_anyIndex_m476A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {τ : Ty} (hw : (Ty.box τ).WellFormed D Δ) {Α : LftSet}
    (h : Forgettable D Δ Γ Α false (.box τ)) (Α' : LftSet) :
    Forgettable D Δ Γ Α' false (.box τ) := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead] at hh
  exact .box rfl hh.change_alpha_inside

/-- **A folded ADT typed below a constructor application is a one-constructor existential-free
    struct** (round m476A: the only trans-free rule from an ADT to a constructor application is
    Subtype-Adt-Struct). -/
theorem SubtypeTF.adt_cons_struct_m476A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {αs : List (Option Lifetime)} {τs : List Ty} {T' : String} {n : Nat}
    {τs' υs : List Ty} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d)
    (h : SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs) (.cons T' n τs' υs)) :
    T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] := by
  cases h with
  | adtStruct _ h0 _ hd _ hone hex =>
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      cases hd.unique hT
      exact ⟨hone, hex⟩
  | _ => simp_all

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **The first box or mutable borrow of an `SLPathFP` path** (round m476A): the BC image of an
    `SLPathFP` path crosses no `deref`, or its first `deref` is the step below a box or a mutable
    borrow read at a prefix `Rb` whose BC image crosses no `deref`. -/
theorem Value.SLPathFP.firstDeref_m476A {N : Value} {R : PathElems} {P : BC.PathElems}
    (h : N.SLPathFP R P) :
    BC.PathElem.deref ∉ P ∨
      ∃ (Rb Rr : PathElems) (Pb Pr : BC.PathElems) (d : Value),
        R = Rb ++ .deref :: Rr ∧ P = Pb ++ .deref :: Pr ∧ BC.PathElem.deref ∉ Pb ∧
        N.SLPathFP Rb Pb ∧ Read N Rb d ∧
        ((∃ v, d = .box v) ∨ ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), d = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  induction h with
  | nil => exact .inl (by simp)
  | @box v P P' _ _ =>
      exact .inr ⟨[], P, [], P', .box v, rfl, rfl, by simp, .nil, .base rfl rfl, .inl ⟨v, rfl⟩⟩
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' _ _ =>
      exact .inr ⟨[], P, [], P', _, rfl, rfl, by simp, .nil, .base rfl rfl,
        .inr ⟨ℓ, α₀, α, τ_p_0, τ_p, v, rfl⟩⟩
  | @tuple vs i v P P' hget _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.field i :: Rb, Rr, .field i :: Pb, Pr, d, rfl, rfl, by simpa using hnd,
          .tuple hget hs, Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], hr⟩, hd⟩
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.field i :: Rb, Rr, .field i :: Pb, Pr, d, rfl, rfl, by simpa using hnd,
          .adt hget hs, Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], hr⟩, hd⟩
  | @variants T n τs vs V i v P P' hn hget _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.field i :: Rb, Rr, .field n :: .field i :: Pb, Pr, d, rfl, rfl,
          by simpa using hnd, .variants hn hget hs,
          Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], hr⟩, hd⟩
  | @fakeMutLoan α v P P' _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.loan :: Rb, Rr, .loan :: Pb, Pr, d, rfl, rfl, by simpa using hnd,
          .fakeMutLoan hs, Read.cons_iff.mpr ⟨v, rfl, hr⟩, hd⟩
  | @shrLoanVis ℓ α v P P' _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.loan :: Rb, Rr, .loan :: Pb, Pr, d, rfl, rfl, by simpa using hnd,
          .shrLoanVis hs, Read.cons_iff.mpr ⟨v, rfl, hr⟩, hd⟩
  | @shrLoanHid ℓ α v P P' _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl hnd
      · exact .inr ⟨.loan :: Rb, Rr, Pb, Pr, d, rfl, rfl, hnd,
          .shrLoanHid hs, Read.cons_iff.mpr ⟨v, rfl, hr⟩, hd⟩
  | @iteT s v τ_i_0 τ P P' _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.ifThenElse :: Rb, Rr, .field 0 :: Pb, Pr, d, rfl, rfl, by simpa using hnd,
          .iteT hs, Read.cons_iff.mpr ⟨v, rfl, hr⟩, hd⟩
  | @iteF s v τ_i_0 τ P P' _ ih =>
      rcases ih with hnd | ⟨Rb, Rr, Pb, Pr, d, rfl, rfl, hnd, hs, hr, hd⟩
      · exact .inl (by simpa using hnd)
      · exact .inr ⟨.ifThenElse :: Rb, Rr, .field 1 :: Pb, Pr, d, rfl, rfl, by simpa using hnd,
          .iteF hs, Read.cons_iff.mpr ⟨v, rfl, hr⟩, hd⟩

/-- **The fold-field WRAP of an index-free node below a descent node** (round m476A; WRAP-MB's
    core `Env.wrapViaMB_coreJ_m410I` with the mutable borrow `C` generalized to any node whose BC
    view, forgettable outside an indirection at one index, is so at every index — `hIF`): inside
    the field `k` (value `f`) of the unanchored folded value read at `Q₀`, `N` is the node at the
    `SLPathFP` prefix `R₁` (BC image `P₁`), forgettable at the descent's index `Α'`, with the
    descent's rebuild at `N` against `t` and the leaf `hJ`; `C` is read from `N` along the
    `SLPathFP` segment `Rm` whose BC image crosses no `deref` (so the descent reaches `C`
    outside an indirection, `BC.Ty.LoanAtFP.forgettableND_m476A`). Then the `⊥`-wrap of `C` is an
    (R) candidate of the field (`Env.FoldWrapCandR_m230I`). -/
theorem Env.wrapIdxCore_m476A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ Rm : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N C : Value} {P₁ Pm : BC.PathElems} {T_d : BC.TypeDecl}
    {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C) (hnd : BC.PathElem.deref ∉ Pm)
    (hIF : C.toBC.WellFormed D Δ.toBC → ∀ Α'' : BC.LftSet,
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false C.toBC →
      ∀ Α : BC.LftSet, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α false C.toBC)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC)
    (hJ : ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
      BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ f' : Value,
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T n αs τs ηs none k f (R₁ ++ Rm) C C.toBC f' := by
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  -- the path to `C`
  have hsC : vs[k].SLPathFP (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m361I hrN hsm
  have hrCf : Read vs[k] (R₁ ++ Rm) C := hrN.append hrC
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  -- `C`'s forgettability outside an indirection, index-free
  obtain ⟨Α'', hfC⟩ := hLC.forgettableND_m476A hD hnd hwN hfN
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: (R₁ ++ Rm)) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine _ hsC.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrCf⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: (R₁ ++ Rm)) C :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrCf)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: (R₁ ++ Rm)⟩ C := .base hl hrAll
  have halN : C.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : C.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: (R₁ ++ Rm) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    have h2 := (Value.LoanSpineAlong.foldedSpine _ hsC.loanSpine).var_bot_not_mem.2
    simp only [List.mem_append, not_or] at h2
    exact ⟨hQ₀.var_bot_not_mem.2, h2⟩
  have hancN : C.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] (R₁ ++ Rm)) false C.toBC :=
    hIF hwC Α'' hfC _
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfC' hHLN hancN
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  obtain ⟨f', hwP⟩ := read_write_exists hrCf (.bot (some C) C.toBC)
  have hrep := hsC.write_toBC hrCf hwP
  refine ⟨f', hsC.loanSpine, hrCf, hwP, hforg, hcompT, hwC, fun T_d' hT' _ => ?_⟩
  cases hT.unique hT'
  -- the re-check, by the rebuild at `N` fed `N.toBC[Pm ↦ ⊥ C.toBC]` and the leaf `hJ`
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceFP.split_m362B hLN hrep
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨hwN', hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw
    (.symm (.bot rfl .refl))
  have hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c) := by
    intro R₁' R₂' a p c hP _
    exact hnd (by rw [hP]; simp)
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false N' :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  simpa [Value.toBC, BC.LftCtx.killOpt] using (hreb N' f'.toBC hrf' (hJ N' hwN' hfN' hcN')).toSubtype

/-- **WRAP-K / WRAP-BOX at an (S1) leftover of the loan-spine chain** (round m476A): the field
    descent of the field `k₀` of the unanchored fold `K₀` (read at `Q₀`) ends by Subtype-Bot or a
    Dead-Right borrow rule at the node `N` (`SLPathFP` prefix `R₁` of the path `R = R₁ ++ R₂` to
    the nested unanchored fold `K`), with no mutable borrow on `N`'s segment `R₂`. If `K`'s
    declaration is not a one-constructor existential-free struct, or the segment crosses a box,
    the `⊥`-wrap of `K` (WRAP-K: `BC.Forgettable.adtIndexFree_m464I`) or of the first box below `N`
    (WRAP-BOX: `BC.Forgettable.box_anyIndex_m476A`) is an (R) candidate of the field
    (`Env.wrapIdxCore_m476A`). -/
theorem Env.wrapKCand_m476A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ R₂ : PathElems} {R' P₁ : BC.PathElems} {k₀ : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T_d₀ : BC.TypeDecl}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {N : Value} {t : BC.Ty}
    {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hR : vs₀[k₀].SLPathFP (R₁ ++ R₂) R')
    (hK : Read vs₀[k₀] (R₁ ++ R₂) (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hs₁ : vs₀[k₀].SLPathFP R₁ P₁) (hrN : Read vs₀[k₀] R₁ N)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP vs₀[k₀].toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀])
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hcase : (∃ T_d, D.HasTypeDecl T T_d ∧
        ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])) ∨
      ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∈ P₂) :
    ∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T₀ n₀ αs₀ τs₀ ηs₀ none k₀ vs₀[k₀] (R₁ ++ Rm) c₀
        τ_b f' := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  have hwfK₀ := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  cases hT₀.unique hT'
  have hfwf : vs₀[k₀].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k₀ hk₀).weak hD).toBCWF
  have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed hfwf
  -- the node's forgettability at the descent's index and the leaf
  obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
      ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
    rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
    · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
    · exfalso
      rcases hsh with ⟨A, hA⟩ | ⟨β, τ'_p, τ'_c, hb | hb⟩
      · cases hA
      · cases hb
      · cases hb
    · exact ⟨hfB, fun N' _ hf' hc' =>
        BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩
  have hkv : vs₀[k₀]? = some vs₀[k₀] := List.getElem?_eq_getElem hk₀
  obtain ⟨P₂, -, hs₂⟩ := hs₁.drop_m362B hR hrN
  obtain ⟨N₁, hrN₁, hrKN⟩ := hK.split
  cases Read.det hrN₁ hrN
  /- the box case (WRAP-BOX), from any `deref` on the segment -/
  have hbox : ∀ P₂', N.SLPathFP R₂ P₂' → BC.PathElem.deref ∈ P₂' →
      ∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
        Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T₀ n₀ αs₀ τs₀ ηs₀ none k₀ vs₀[k₀] (R₁ ++ Rm) c₀
          τ_b f' := by
    intro P₂' hs₂' hd
    rcases hs₂'.firstDeref_m476A with hnd | ⟨Rb, Rr, Pb, Pr, d, hRb, -, hnd, hsb, hrb, hdk⟩
    · exact absurd hd hnd
    rcases hdk with ⟨v, rfl⟩ | ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl⟩
    · obtain ⟨f', hc⟩ := Env.wrapIdxCore_m476A hwf hhw hget hQ₀ hrK₀ hkv hs₁ hrN hsb hrb hnd
        (fun hwC Α'' hf Α => by
          simp only [Value.toBC] at hwC hf ⊢
          exact BC.Forgettable.box_anyIndex_m476A hD hwC hf Α)
        hT₀ hk₀' hfN hJ hreb
      exact ⟨Rb, .deref :: Rr, _, _, f', hRb, hc⟩
    · exact absurd ⟨Rb, .deref :: Rr, Pb, ℓ, α₀, α, τ_p_0, τ_p, w, hRb, hsb, hrb⟩ hno
  rcases hcase with ⟨T_d, hT, hns⟩ | ⟨P₂', hs₂', hd⟩
  · rcases hs₂.firstDeref_m476A with hnd | ⟨Rb, Rr, Pb, Pr, d, -, rfl, -, -, -, -⟩
    · -- WRAP-K: `K` itself, index-free by `BC.Forgettable.adtIndexFree_m464I`
      obtain ⟨f', hc⟩ := Env.wrapIdxCore_m476A hwf hhw hget hQ₀ hrK₀ hkv hs₁ hrN hs₂ hrKN hnd
        (fun hwC Α'' hf Α => by
          rw [Value.toBC_adt_folded_m460A] at hwC hf ⊢
          exact BC.Forgettable.adtIndexFree_m464I hD hT hns hwC hf Α)
        hT₀ hk₀' hfN hJ hreb
      exact ⟨R₂, [], _, _, f', by simp, hc⟩
    · exact hbox _ hs₂ (by simp)
  · exact hbox P₂' hs₂' hd

/-- Proof-only (round m476A): **the BC index of a loan-spine path** — `Value.alphaAt` with the
    current of a mutable borrow filtered by the borrow's VIEW lifetime (as BC's
    Subtype-MutableBorrow congruence does on the BC view), not its initial lifetime (as
    `Value.WellFormed` does). Since the view is shorter than the initial lifetime, this index is
    contained in `Value.alphaAt`'s; the two agree along a path crossing no mutable borrow. -/
noncomputable def Value.alphaAtV_m476A (Γ : BC.LftCtx) : BC.LftSet → Value → PathElems → BC.LftSet
  | Α, _, [] => Α
  | Α, .box v, .deref :: P => Value.alphaAtV_m476A Γ Α v P
  | Α, .ifThenElse _ _ v _ _, .ifThenElse :: P => Value.alphaAtV_m476A Γ Α v P
  | Α, .mutBorrow _ _ α _ _ v, .deref :: P =>
      Value.alphaAtV_m476A Γ (BC.LftSet.filterLe Γ α Α) v P
  | Α, .fakeMutLoan _ v, .loan :: P => Value.alphaAtV_m476A Γ Α v P
  | Α, .shrLoan vis _ α v, .loan :: P =>
      Value.alphaAtV_m476A Γ (if vis then insert α Α else Α) v P
  | Α, .tuple vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAtV_m476A Γ Α v P
      | none => Α
  | Α, .adt _ _ _ _ _ vs _ _ _, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAtV_m476A Γ Α v P
      | none => Α
  /- round m639A: a field of a set-of-variants value (as `Value.alphaAt`) -/
  | Α, .variants _ _ _ vs _, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAtV_m476A Γ Α v P
      | none => Α
  | Α, _, _ => Α

/-- **The BC view of a write along a loan-spine path is below the old view** (round m476A;
    `Value.SLPathFP.toBC_sub_m468A` with mutable borrows allowed): the congruences of boxes,
    tuples, constructed ADT fields, fake mutable loans, conditionals keep the index, a visible
    shared loan inserts its lifetime, a hidden one is transparent, and a mutable borrow's
    current is compared at the index filtered by its VIEW (Subtype-MutableBorrow, the promise
    and the lifetime unchanged) — exactly `Value.alphaAtV_m476A`. So a node relation at that
    index lifts to the root. -/
theorem Value.SLPathFP.toBC_subV_m476A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {c : Value} {R : PathElems} {R' : BC.PathElems} (h : c.SLPathFP R R') :
    ∀ {old new c' : Value} {Α : BC.LftSet}, c.toBC.WellFormed D Δ → Read c R old →
      Write c R new c' → BC.Subtype D Δ Γ (Value.alphaAtV_m476A Γ Α c R) new.toBC old.toBC →
      BC.Subtype D Δ Γ Α c'.toBC c.toBC := by
  induction h with
  | nil =>
      intro old new out Α _ hr hw hs
      cases Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          simpa only [Value.alphaAtV_m476A] using hs
      | _ => simp_all
  | box _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      cases hw with
      | derefBox hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .box rfl rfl (ih (BC.Ty.WellFormed.box_iff.mp hwf) hcr hin
            (by simpa only [Value.alphaAtV_m476A] using hs))
      | _ => simp_all
  | mutBorrow _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      cases hw with
      | derefMutBorrow hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl BC.LftLe.refl .refl
            (ih (BC.Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hcr hin
              (by simpa only [Value.alphaAtV_m476A] using hs))
      | _ => simp_all
  | @tuple vs i v P P' hget _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      have hwv : v.toBC.WellFormed D Δ :=
        BC.Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_map_of_mem (List.mem_of_getElem? hget))
      cases hw with
      | fieldTuple hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          simp only [Value.toBC, List.map_set]
          refine .tuple rfl rfl (by simp) fun j hj => ?_
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self, List.getElem_map]
            have hvj : vs[j] = v := (List.getElem?_eq_some_iff.mp hget).2
            rw [hvj]
            exact ih hwv hcr hin (by simpa only [Value.alphaAtV_m476A, hget] using hs)
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .refl
      | _ => simp_all
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      have hwv : v.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.mem_map_of_mem (List.mem_of_getElem? hget))
      cases hw with
      | fieldAdt hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          simp only [Value.toBC, List.map_set]
          refine .cons rfl rfl rfl (fun j _ => BC.Compat.reflOld rfl) (by simp) fun j hj => ?_
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self, List.getElem_map]
            have hvj : vs[j] = v := (List.getElem?_eq_some_iff.mp hget).2
            rw [hvj]
            exact ih hwv hcr hin (by simpa only [Value.alphaAtV_m476A, hget] using hs)
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .refl
      | _ => simp_all
  | @variants T n τs vs V i v P P' hnV hget _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      obtain ⟨hil, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      have hl₀ : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
          some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
      have hwv : v.toBC.WellFormed D Δ := by
        have h₀ := (BC.Ty.WellFormed.variants_inv hwf).2 n _ hl₀ i (by simpa using hil)
        simpa [e₀] using h₀
      obtain ⟨T_d, hT, hlenτ, hlenV, -⟩ := BC.Ty.WellFormed.variantsDecl_m639 hwf
      cases hw with
      | fieldVariants hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          rename_i v'
          have hrec := ih hwv hcr hin (by simpa only [Value.alphaAtV_m476A, hget] using hs)
          simp only [Value.toBC]
          have hlook : ∀ m, BC.Variants.lookup (V.set n (some ((vs.set i v').map Value.toBC))) m =
              none ↔ BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) m = none := by
            intro m
            by_cases hmn : m = n
            · subst hmn
              rw [BC.Variants.lookup_set_self hnV, BC.Variants.lookup_set_self hnV]
              simp
            · rw [BC.Variants.lookup_set_ne hmn, BC.Variants.lookup_set_ne hmn]
          have hpair : ∀ m υs υs',
              BC.Variants.lookup (V.set n (some ((vs.set i v').map Value.toBC))) m = some υs ∧
                BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) m = some υs' →
              (m = n ∧ υs = (vs.set i v').map Value.toBC ∧ υs' = vs.map Value.toBC) ∨
                (m ≠ n ∧ υs = υs') := by
            intro m υs υs' ⟨h₁, h₂⟩
            by_cases hmn : m = n
            · subst hmn
              rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at h₁ h₂
              exact .inl ⟨rfl, h₁.symm, h₂.symm⟩
            · rw [BC.Variants.lookup_set_ne hmn] at h₁ h₂
              rw [h₁] at h₂
              exact .inr ⟨hmn, Option.some.inj h₂⟩
          refine .variants rfl rfl hT rfl hlenτ.symm (fun j _ => BC.Compat.reflOld rfl)
            (by simp) (by simpa using hlenV.symm) (fun m hm => ?_) (fun m υs υs' hm => ?_)
            (fun m υs υs' hm k hk hk' => ?_) rfl (fun m υs' hm => ?_) (fun m υs' hm => ?_)
          · exact fun h' => hm ((hlook m).mpr h')
          · rcases hpair m υs υs' hm with ⟨-, rfl, rfl⟩ | ⟨-, rfl⟩
            · simp
            · rfl
          · rcases hpair m υs υs' hm with ⟨-, rfl, rfl⟩ | ⟨-, rfl⟩
            · by_cases hki : k = i
              · subst hki
                simp only [List.getElem_map, List.getElem_set_self]
                rw [e₀]
                exact hrec
              · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hki)]
                exact .refl
            · exact .refl
          · exact absurd ((hlook m).mp hm.1) (by rw [hm.2]; simp)
          · exact absurd ((hlook m).mp hm.1) (by rw [hm.2]; simp)
      | _ => simp_all
  | fakeMutLoan _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      cases hw with
      | fakeMutLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .mutLoan rfl rfl .refl (ih (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1 hcr hin
            (by simpa only [Value.alphaAtV_m476A] using hs))
      | _ => simp_all
  | shrLoanVis _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      cases hw with
      | shrLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact BC.SubtypeM.shrLoanOld rfl rfl .refl (ih (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 hcr hin
            (by simpa only [Value.alphaAtV_m476A, if_true] using hs))
      | _ => simp_all
  | shrLoanHid _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC] at hwf
      cases hw with
      | shrLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact ih hwf hcr hin
            (by simpa only [Value.alphaAtV_m476A, Bool.false_eq_true, if_false] using hs)
      | _ => simp_all
  | iteT _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, if_true] at hwf
      cases hw with
      | ifThenElse hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl rfl (ih (BC.Ty.WellFormed.ifThenElse_iff.mp hwf).2.1 hcr hin
            (by simpa only [Value.alphaAtV_m476A] using hs)) .refl
      | _ => simp_all
  | iteF _ ih =>
      intro old new out Α hwf hr hw hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, Bool.false_eq_true, if_false] at hwf
      cases hw with
      | ifThenElse hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl .refl (ih (BC.Ty.WellFormed.ifThenElse_iff.mp hwf).2.2 hcr hin
            (by simpa only [Value.alphaAtV_m476A] using hs))
      | _ => simp_all

end BorrowCheck.LLBCA

end
