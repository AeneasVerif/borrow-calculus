module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97c
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIndex91

@[expose] public section

/-! # The index hypotheses of the realization pass (round m101C)

Proof-only (`reports/bc3-wC-m101.md`). Additive.

* **Enum heads are index-free** (`BC.Forgettable.enum_indexFree_m101C`): the forgettability of a
  folded ADT type that is not a structure (several constructors, or existential lifetimes) holds
  at every index and at every position as soon as it holds at one. The only structural rule for
  such a head is Forgettable-Adt, whose premises do not mention the index; a derivation through
  Forgettable-Subtype ends at Forgettable-Adt of a supertype reached by Subtype-Adt (index-free)
  below target-side loans, which are dropped in the replay. Proved by one mutual induction over
  subtyping and forgettability (the skeleton of `BC.forgetHead_block`) with the head predicate
  `BC.EnumHead_m101C`.
* `BC.forgetReplayAdt_enum_m101C`: the enum instances of `BC.ForgetReplayAdt_m91D`, with no use
  of the index relation nor of `BC.Ty.Unc_m87D`. -/

namespace BorrowCheck.BC

/-- Proof-only (round m101C): **the head predicate of the enum replay**. Read hereditarily
    through mutable loans, shared loans and the future of a reserved loan (the target-side
    layers a subtyping derivation from an ADT can add); at a folded ADT type that is not a
    structure: forgettable at every index and position; nothing elsewhere. -/
def EnumHead_m101C (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Ty → Prop
  | .mutLoan _ τ => EnumHead_m101C D Δ Γ τ
  | .shrLoan _ τ => EnumHead_m101C D Δ Γ τ
  | .resLoan _ _ _ _ f => EnumHead_m101C D Δ Γ f
  | .adt T αs τs =>
      (∀ T_d, D.HasTypeDecl T T_d → ¬ T_d.IsStruct_m87D) →
        ∀ (Α' : LftSet) (ins' : Bool), Forgettable D Δ Γ Α' ins' (.adt T αs τs)
  | .var _ => True
  | .tuple _ => True
  | .box _ => True
  | .mutBorrow _ _ _ => True
  | .resBorrow _ _ _ _ => True
  | .ifThenElse _ _ _ => True
  | .cons _ _ _ _ => True
  | .variants _ _ _ => True
  | .lit _ => True
  | .shrBorrow _ _ => True
  | .bot _ => True
  | .fnPtr _ _ _ _ => True
  | .symbolic _ _ => True

/-- **The enum block** (round m101C): forgettability of a well-formed type gives
    `BC.EnumHead_m101C`; a regular subtyping derivation from a well-formed source transports it
    (together with forgettability) from its target back to its source. -/
theorem enumHead_block_m101C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {a b : Ty}
      (h : SubtypeM D Δ Γ Α m a b),
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ → ∀ inside : Bool,
        Forgettable D Δ Γ Α inside b → EnumHead_m101C D Δ Γ b → EnumHead_m101C D Δ Γ a)
        Γ Α m a b h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ _ _ v _ => v.WellFormed D Δ → EnumHead_m101C D Δ Γ v) Γ Α inside v h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ → ∀ inside : Bool,
        Forgettable D Δ Γ Α inside b → EnumHead_m101C D Δ Γ b → EnumHead_m101C D Δ Γ a)
      (fun _ _ _ _ _ _ => True)
      (fun Γ _ _ v _ => v.WellFormed D Δ → EnumHead_m101C D Δ Γ v)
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
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ → ∀ inside : Bool,
        Forgettable D Δ Γ Α inside b → EnumHead_m101C D Δ Γ b → EnumHead_m101C D Δ Γ a)
      (fun _ _ _ _ _ _ => True)
      (fun Γ _ _ v _ => v.WellFormed D Δ → EnumHead_m101C D Δ Γ v)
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
    intro Γ Α m v₀ τ he _ _ _ _ hH
    subst he
    exact hH
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm hw inside hfb hH
    subst hm
    exact ih₀ rfl hw inside (.subtype h₁ hfb)
      (ih₁ rfl (h₀.wf_fwd hD hw) inside hfb hH)
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    have hwb := (SubtypeM.mutLoan (Α := Α) rfl rfl hle hs).wf_fwd hD hw
    have hh := hfb.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    simp only [EnumHead_m101C] at hH ⊢
    exact ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 inside hh.2.1 hH
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    have hwb := (SubtypeM.shrLoanOld (Α := Α) rfl rfl hle hs).wf_fwd hD hw
    have hh := hfb.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    simp only [EnumHead_m101C] at hH ⊢
    exact ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 inside hh.2.1 hH
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hα hβ hp hc hf _ _ ihf hm
      hw inside hfb hH
    subst he₀ he₁ hm
    have hwb := (SubtypeM.resLoan (Α := Α) rfl rfl hα hβ hp hc hf).wf_fwd hD hw
    have hh := hfb.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    simp only [EnumHead_m101C] at hH ⊢
    exact ihf rfl (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 inside hh.2.2.1 hH
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ hH
    subst he₀ he₁
    simp only [EnumHead_m101C] at hH ⊢
    exact hH
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hH
    subst he₀ he₁
    simp only [EnumHead_m101C] at hH ⊢
    exact hH
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hmem hle hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    simp only [EnumHead_m101C]
    exact ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 inside hfb hH
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ _ _ _ ihf _ hw _ _ _
    subst he₀
    exact ihf hw
  case mutBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ_0 τ_p τ_c he₀ _ _ _ _ _ _ ihf _ hw _ _ _
    subst he₀
    exact ihf hw
  case shrBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ_0 τ he₀ _ _ _ _ _ ihf _ hw _ _ _
    subst he₀
    exact ihf hw
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    simp only [EnumHead_m101C]
    exact ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 inside hfb hH
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    simp only [EnumHead_m101C]
    exact ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 inside hfb hH
  case mutLoanRightForget =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih ihf hm hw inside _ hH
    subst he₀ he₁ hm
    exact ihf hw
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    have hwb := (SubtypeM.mutLoanRight (Α := Α) (α := α) rfl hs).wf_fwd hD hw
    have hh := hfb.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    simp only [EnumHead_m101C] at hH
    exact ih rfl hw inside hh.2.1 hH
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    have hwb := (SubtypeM.shrLoanRightOld (Α := Α) (α := α) rfl rfl hs).wf_fwd hD hw
    have hh := hfb.forgetHead hD hwb
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    simp only [EnumHead_m101C] at hH
    exact ih rfl hw inside hh.2.1 hH
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm hw _ _ hH
    subst he₀ he₁ hm
    simp only [EnumHead_m101C] at hH ⊢
    intro hns Α' ins'
    exact .subtype (SubtypeM.adtOld (Α := Α') rfl rfl hd hlenα hα hlenτ hτ) (hH hns Α' ins')
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf hlenυ hυ _ _ hex hm _ _ _ hH
    subst he₀
    simp only [EnumHead_m101C]
    intro hns
    exact absurd ⟨hone, hex⟩ (hns T_d hd)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
    intros
    unfold Ty.replaceDead at hv₀
    obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
    simp only [EnumHead_m101C]
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case variants =>
    intro Γ Α m v₀ v₁ T T_d τs τs' V V' σ he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case consVariants =>
    intro Γ Α m v₀ v₁ T T_d n τs υs V he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case variantsCons =>
    intro Γ Α m v₀ v₁ T T_d n τs τs' υs υs' V he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case variantsAdt =>
    intro Γ Α m v₀ v₁ T T_d αs' τs τs' V σ he₀
    intros
    subst he₀
    simp only [EnumHead_m101C]
  case sharedShrLoanLeft =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
    intro _ _ m _ _ _ _ hsh _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedShrBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype =>
    intro Γ Α inside τ τ' hs hf ihs ihf hw
    exact ihs rfl hw inside hf (ihf (hs.wf_fwd hD hw))
  case fVar =>
    intro Γ Α inside v name hv htv _
    subst hv
    simp only [EnumHead_m101C]
  case fBox =>
    intro Γ Α inside v τ hv hf _ _
    subst hv
    simp only [EnumHead_m101C]
  case fTuple =>
    intro Γ Α inside v τs hv hall _ _
    subst hv
    simp only [EnumHead_m101C]
  case fLit =>
    intro Γ Α inside v τ_lit hv _
    subst hv
    simp only [EnumHead_m101C]
  case fMutBorrow =>
    intro Γ Α inside v β τ_p τ_c hv hs hf _ _ _
    subst hv
    simp only [EnumHead_m101C]
  case fShrBorrow =>
    intro Γ Α inside v β τ hv _
    subst hv
    simp only [EnumHead_m101C]
  case fMutLoan =>
    intro Γ Α inside v β τ hv hf hallow ih hw
    subst hv
    simp only [EnumHead_m101C]
    exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  case fShrLoan =>
    intro Γ Α inside v β τ hv hf hallow ih hw
    subst hv
    simp only [EnumHead_m101C]
    exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  case fResBorrow =>
    intro Γ Α inside v α β τ_p τ_f hv _ ih hw
    subst hv
    simp only [EnumHead_m101C]
  case fResLoan =>
    intro Γ Α inside v α β τ_p τ_c τ_f hv _ _ ihm ihl hw
    subst hv
    obtain ⟨-, -, -, -, hwf, -, hcβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
    have hl := ihl (Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hcβ⟩)
    simp only [EnumHead_m101C] at hl ⊢
    exact hl
  case fAdt =>
    intro Γ Α inside v T T_d αs τs hv hd hlenα hlenτ hlft hsel _ hw
    subst hv
    simp only [EnumHead_m101C]
    intro _ Α' ins'
    exact .adt rfl hd hlenα hlenτ hlft hsel
  case fCons =>
    intro Γ Α inside v T T_d n τs υs hv _ _ _ _ hall _ _
    subst hv
    simp only [EnumHead_m101C]
  case fStruct =>
    intro Γ Α inside v T T_d αs τs τf hv hd _ _ hone hτf hall _ hex _
    subst hv
    simp only [EnumHead_m101C]
    intro hns
    exact absurd ⟨hone, hex⟩ (hns T_d hd)
  case fBot =>
    intro Γ Α inside v τ hv _
    subst hv
    simp only [EnumHead_m101C]
  case fFnPtr =>
    intro Γ Α inside v n C τs τ hv _
    subst hv
    simp only [EnumHead_m101C]
  case fSymbolic =>
    intro Γ Α inside v s τ_lit hv _
    subst hv
    simp only [EnumHead_m101C]
  case fIfThenElse =>
    intro Γ Α inside v τ₀ τ₁ s hv h₀ h₁ _ _ _
    subst hv
    simp only [EnumHead_m101C]
  case fVariants =>
    intro Γ Α inside v T T_d τs V hv
    intros
    subst hv
    simp only [EnumHead_m101C]

/-- **Enum heads are index-free** (round m101C): a well-formed folded ADT type whose declaration
    is not a structure is forgettable at every index and position as soon as it is forgettable
    at one. -/
theorem Forgettable.enum_indexFree_m101C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} (hw : (Ty.adt T αs τs).WellFormed D Δ)
    (hns : ∀ T_d, D.HasTypeDecl T T_d → ¬ T_d.IsStruct_m87D)
    (h : Forgettable D Δ Γ Α inside (.adt T αs τs)) (Α' : LftSet) (ins' : Bool) :
    Forgettable D Δ Γ Α' ins' (.adt T αs τs) := by
  have hE := (enumHead_block_m101C hD).2 h hw
  simp only [EnumHead_m101C] at hE
  exact hE hns Α' ins'

/-- **The enum instances of `BC.ForgetReplayAdt_m91D`** (round m101C): no use of the index
    relation nor of `BC.Ty.Unc_m87D`. -/
theorem forgetReplayAdt_enum_m101C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α Α' : LftSet} {T : String} {αs : List (Option LftVar)} {τs : List Ty}
    (hw : (Ty.adt T αs τs).WellFormed D Δ)
    (hns : ∀ T_d, D.HasTypeDecl T T_d → ¬ T_d.IsStruct_m87D)
    (hf : Forgettable D Δ Γ Α false (.adt T αs τs)) :
    Forgettable D Δ Γ Α' false (.adt T αs τs) :=
  hf.enum_indexFree_m101C hD hw hns Α' false

/-- Proof-only (round m101C): **the structure instances of `BC.ForgetReplayAdt_m91D`** (a
    definition; not proved). The only instances of the replay of a forgettability premise that
    remain open after `BC.forgetReplayAdt_enum_m101C`. Verdict: TRUE-argued (the declared field
    types hold no loan outside an indirection, `BC.TypeDecl.WfForgettable`, so the readers of
    the index are in the type arguments); the induction needs a height on the derivations: the
    nesting of structures without indirection is not well founded (`struct S { f: S }` is a
    well-formed declaration, scratch `Tests/M101CTypeScratch.lean`). -/
def ForgetReplayStruct_m101C (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : LftCtx) (B Α Α' : LftSet) (T : String) (T_d : TypeDecl) (αs : List (Option LftVar))
    (τs : List Ty), D.HasTypeDecl T T_d → T_d.IsStruct_m87D →
    (Ty.adt T αs τs).WellFormed D Δ → Forgettable D Δ Γ Α false (.adt T αs τs) →
    LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B (.adt T αs τs) →
    Forgettable D Δ Γ Α' false (.adt T αs τs)

/-- **`BC.ForgetReplayAdt_m91D` from its structure instances** (round m101C). -/
theorem forgetReplayAdt_of_struct_m101C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hS : ForgetReplayStruct_m101C D Δ) : ForgetReplayAdt_m91D D Δ := by
  intro Γ B Α Α' T αs τs hw hf hI hU
  obtain ⟨⟨T_d, hT, -, -⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
  by_cases hstr : T_d.IsStruct_m87D
  · exact hS Γ B Α Α' T T_d αs τs hT hstr hw hf hI hU
  · refine forgetReplayAdt_enum_m101C hD hw (fun T_d' hT' => ?_) hf
    cases hT.unique hT'
    exact hstr

/-- **The replay of a forgettability premise at well-formed types, from its structure
    instances** (round m101C; `BC.forgetReplayWF_of_adt_m91D` with the enums discharged). -/
theorem forgetReplayWF_of_struct_m101C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hS : ForgetReplayStruct_m101C D Δ) : ForgetReplayWF_m91D D Δ :=
  forgetReplayWF_of_adt_m91D hD (forgetReplayAdt_of_struct_m101C hD hS)

/-- Proof-only (round m101C): **the heads whose forgettability outside an indirection does not
    read the index**: every head but a tuple, a constructor application, a set of variants, a
    conditional, a loan (mutable, shared, reserved) and a folded structure. -/
def Ty.IdxFreeHead_m101C (D : DeclCtx) : Ty → Prop
  | .tuple _ => False
  | .mutLoan _ _ => False
  | .shrLoan _ _ => False
  | .resLoan _ _ _ _ _ => False
  | .ifThenElse _ _ _ => False
  | .cons _ _ _ _ => False
  | .variants _ _ _ => False
  | .adt T _ _ => ∀ T_d, D.HasTypeDecl T T_d → ¬ T_d.IsStruct_m87D
  | .var _ => True
  | .box _ => True
  | .mutBorrow _ _ _ => True
  | .resBorrow _ _ _ _ => True
  | .lit _ => True
  | .shrBorrow _ _ => True
  | .bot _ => True
  | .fnPtr _ _ _ _ => True
  | .symbolic _ _ => True

/-- **Forgettability at an index-free head holds at every index** (round m101C): the
    corrected form of the index fact of the `⊥` row — it is to be asked at the first node of
    the subject's path whose view has such a head (a box, a borrow, a folded enum, …), not at
    the node the derivation types `⊥` (`reports/bc3-wC-m101.md`). -/
theorem Forgettable.idxFreeHead_m101C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {τ : Ty} (hw : τ.WellFormed D Δ) (hh : τ.IdxFreeHead_m101C D)
    (hf : Forgettable D Δ Γ Α false τ) (Α' : LftSet) : Forgettable D Δ Γ Α' false τ := by
  have hH := hf.forgetHead hD hw
  cases τ with
  | lit l => exact .lit rfl
  | symbolic s l => exact .symbolic rfl
  | var a => exact .var rfl hH
  | bot τ₀ => exact .bot rfl
  | fnPtr k C τs τ₀ => exact .fnPtr rfl
  | shrBorrow β τ₀ =>
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists (Ty.WellFormed.shrBorrow_iff.mp hw).2
      exact .shrBorrow (β := β') (by rw [LftVar.monadLift_eq_ofOpt])
  | box τ₀ => exact .box rfl hH.change_alpha_inside
  | mutBorrow β p c =>
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.2
      simp only [ForgetHead, LftVar.toFree?_ofOpt] at hH
      exact .mutBorrow (β := β') (by rw [LftVar.monadLift_eq_ofOpt]) hH.1 hH.2.change_alpha_inside
  | resBorrow α p β f =>
      obtain ⟨-, -, -, hαc, hβc⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hαc
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hβc
      simp only [ForgetHead, LftVar.toFree?_ofOpt] at hH
      exact .resBorrow (α := α') (β := β') (by rw [LftVar.monadLift_eq_ofOpt,
        LftVar.monadLift_eq_ofOpt]) (.mutBorrow rfl hH.1 hH.2.change_alpha_inside)
  | adt T αs τs => exact hf.enum_indexFree_m101C hD hw hh Α' false
  | tuple τs => exact hh.elim
  | mutLoan β τ₀ => exact hh.elim
  | shrLoan β τ₀ => exact hh.elim
  | resLoan α p c β f => exact hh.elim
  | ifThenElse s τ₀ τ₁ => exact hh.elim
  | cons T k τs υs => exact hh.elim
  | variants T τs V => exact hh.elim

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **The index fact of the `⊥` row at nodes with an index-free head** (round m101C, proved):
    `Env.BotIndex_m89A` holds at a fold site and subject as soon as every promise-descent state
    at a `⊥` target has a node whose view has an index-free head (a box, a borrow, a reserved
    borrow, a folded enum, a leaf). At a structural node (tuple, constructor application, loan,
    conditional) the fact is FALSE in the O1 shape (`reports/bc3-wC-m101.md` cp. 3); there the
    `⊥` row is to be taken further down the subject's path. -/
theorem Env.botIndex_of_idxFree_m101C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value}
    (h : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
      N.toBC.IdxFreeHead_m101C D) :
    Env.BotIndex_m89A D Δ Γ Ω i F P a u := by
  intro R R' N Rrest π τ_b Αn Γw hst hf
  have hh := h R R' N Rrest π τ_b Αn Γw hst
  obtain ⟨hpath, hread, -⟩ := hst
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  exact hf.idxFreeHead_m101C hs.1.declsWf hNwf hh _

/-! ## The lengthening of a visible shared loan (the O1 shape) -/

/-- The borrows read in the lengthened loan are read in the original one. -/
theorem Value.lengthenShr_reads_m101C {ℓ : LoanId} {α β : Option Lifetime} {w : Value}
    {R : PathElems} {y : Value} (hr : Read (.shrLoan true ℓ β w) R y) :
    ((∀ ℓ' a₀ a p0 p w', y ≠ .mutBorrow ℓ' a₀ a p0 p w') ∧
      (∀ ℓ' a₀ t₀ a t, y ≠ .shrBorrow ℓ' a₀ t₀ a t)) ∨
      ∃ R', Read (.shrLoan true ℓ α w) R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  | cons e R =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨.loan :: R, Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hrc⟩⟩
      | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **Lengthening a visible shared loan of a current-frame folded field is a neutral step**
    (round m101C, proved): in the field `k` of the folded value `K` read at the folded spine `Q₀`
    of the current binding `i`, the visible shared loan `SL(α){w}` read at the loan spine `P` is
    replaced by `SL(β){w}` with `α ≤ β` — LLBCα's Subtype-SharedLoan, which lets the lifetime of
    a loan grow. The new loan is well formed (the index below gains `β` for `α`:
    `Value.WellFormed.retarget`); the step meets the side conditions of the class `rewriteK` and
    keeps the three counts. The field re-check `hre` is a premise: it holds when `K`'s field
    typing types the loan by Subtype-SharedLoan at `β` (the O1 shape of round m76D), the new
    derivation being the old one with `β ≤ β` at that node. After the step the value index below
    the loan holds `β`, as the derivation's index does. Round m493B: with the field's re-check at
    `∅` under R10.3 (`hre0`; no caller), the step's R10.3 data. -/
theorem Env.realLengthenShr_m101C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {ℓ : LoanId}
    {α β : Option Lifetime} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.shrLoan true ℓ α w))
    (hle : BC.LftLe (Env.hctx Γ Ω) α β)
    (hval : (Value.shrLoan true ℓ β w).AllValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ f', Write vs[k] P (.shrLoan true ℓ β w) f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hre0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω →
      ∀ f', Write vs[k] P (.shrLoan true ℓ β w) f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.NeutralStep_m76D D Δ Γ Ω Ω' ∧
      Env.FoldFieldRewrite D Δ Γ (.shrLoan true ℓ α w) (.shrLoan true ℓ β w) Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: P) (.shrLoan true ℓ β w) := by
  obtain ⟨hNwf, -, hNhl⟩ := Env.spineNode_wf_m81D hs hget hQ₀ hrK hk hP hrN
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.shrLoan true ℓ β w)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hwHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη => hNhl η (by
    simpa [Value.hidden] using hη)
  have huwf : (Value.shrLoan true ℓ β w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
    refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
    have hv : w.WellFormed D Δ (Env.hctx Γ Ω)
        (insert α (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
          vs[k] P)) := by
      simpa only [Value.WellFormed, if_true] using hNwf.2
    simpa only [if_true] using hv.retarget (BC.AlphaRetarget.same.insert_le hle) hwHL
  have hFR : Env.FoldFieldRewrite D Δ Γ (.shrLoan true ℓ α w) (.shrLoan true ℓ β w) Ω
      (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ₀, hrK, hwK,
      hP, hrN, hwP, fun _ => .shrLoan rfl rfl hle (fun hf => Bool.noConfusion hf) (.refl rfl),
      huwf, hval, fun T_d' hT' hk' => hre f' hwP T_d' hT' hk', rfl⟩
  refine ⟨_, hFR.neutral_m76D (fun hr => Value.lengthenShr_reads_m101C hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.MbFoldBack_m119D.shrLoan_m119D
    (by simp [Value.openMbCount]) (by simp [Value.rlTrueCount]) (by simp [Value.openNodes_m72D])
    (fun hff => Env.stepFF_of_write_m493B hk hget hrK hP hrN
      (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK) rfl
      (fun hN => by simpa only [Value.FFAR] using hN) (hre0 hff)),
    hFR, out, ?_, ?_⟩
  · rw [Env.bindings_update Ω i out hget]
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
  · exact (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      hwK).readback

end BorrowCheck.LLBCA

end
