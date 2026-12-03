module

public import BorrowCheck.BC.Proofs.InhabitedHead
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WritePullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.ReservedAccessCoherence
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (BCValueAllFrozenDeep)

open Classical in
noncomputable def accessFields (kind : Nat) (Γ : LftCtx) :
    Ty → Option (Option Lifetime × List Ty)
  | .box v => if kind = 0 then some (none, [v]) else none
  | .tuple vs => if kind = 1 then some (none, vs) else none
  | .mutBorrow α _ v =>
      if kind = 2 then
        if LftDead Γ (LftVar.toFree? α) then none else some (LftVar.toFree? α, [v])
      else none
  | .shrBorrow α v =>
      if kind = 3 then
        if LftDead Γ (LftVar.toFree? α) then none else some (LftVar.toFree? α, [v])
      else none
  | .mutLoan α v => if LftDead Γ (LftVar.toFree? α) then accessFields kind Γ v else none
  | .shrLoan _ v => accessFields kind Γ v
  | .resLoan _ _ _ β f =>
      if LftDead Γ (LftVar.toFree? β) then accessFields kind Γ f else none
  | .resBorrow _ p β _ =>
      if kind = 2 then
        if LftDead Γ (LftVar.toFree? β) then none else some (LftVar.toFree? β, [p])
      else none
  | _ => none

abbrev AccessFieldsBelow (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (xs ys : Option (Option Lifetime × List Ty)) : Prop :=
  ∀ β bs, ys = some (β, bs) →
    ∃ α as, xs = some (α, as) ∧ LftGe Γ α β ∧ List.Forall₂ (SharedSubtype D Δ Γ) as bs

private theorem accessFieldsBelow_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {xs ys : Option (Option Lifetime × List Ty)} (he : ys = none) :
    AccessFieldsBelow D Δ Γ xs ys := by
  intro β bs hb
  rw [he] at hb
  cases hb

private theorem accessFieldsBelow_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (xs : Option (Option Lifetime × List Ty)) : AccessFieldsBelow D Δ Γ xs xs := by
  intro β bs hb
  exact ⟨β, bs, hb, .refl, SharedSubtype.list_refl bs⟩

private theorem accessFieldsBelow_some {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option Lifetime} {as bs : List Ty}
    (hl : LftGe Γ α β) (hs : List.Forall₂ (SharedSubtype D Δ Γ) as bs) :
    AccessFieldsBelow D Δ Γ (some (α, as)) (some (β, bs)) := by
  intro γ cs hc
  cases Option.some.inj hc
  exact ⟨α, as, rfl, hl, hs⟩

private theorem accessFieldsBelow_trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {xs ys zs : Option (Option Lifetime × List Ty)}
    (h : AccessFieldsBelow D Δ Γ xs ys) (h' : AccessFieldsBelow D Δ Γ ys zs) :
    AccessFieldsBelow D Δ Γ xs zs := by
  intro γ cs hc
  obtain ⟨β, bs, hb, hbc, hbs⟩ := h' γ cs hc
  obtain ⟨α, as, ha, hab, has⟩ := h β bs hb
  exact ⟨α, as, ha, LftLe.trans hbc hab, SharedSubtype.list_trans has hbs⟩

theorem SharedSubtype.preserves_accessFields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : SharedSubtype D Δ Γ v w) :
    ∀ kind, AccessFieldsBelow D Δ Γ (accessFields kind Γ v) (accessFields kind Γ w) := by
  classical
  apply SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ _ v w _ =>
      ∀ kind, AccessFieldsBelow D Δ Γ (accessFields kind Γ v) (accessFields kind Γ w))
    (motive_2 := fun _ _ _ _ _ => True)
  case literalValue =>
      intro Γ _ v₀ v₁ lit hv hw kind
      exact accessFieldsBelow_none (by simp [hw, Literal.Val.toType, accessFields])
  case symbolicElim =>
      intro Γ _ v₀ v₁ s τ_lit hv hw kind
      exact accessFieldsBelow_none (by simp only [hw, accessFields])
  case fnPtr =>
      intro Γ Γ_fb Γ' Γ''' _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv hw hlen hfresh hCl'
          hΓ'
        hδ hΓ''' hιlen hιlive hCl hsat hins hout kind
      subst hΓ_fb
      unfold BC.Ty.replaceDead at hv hw
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes hw
      exact accessFieldsBelow_none (by simp only [accessFields])
  case symbolicSubtype =>
      intro Γ _ v₀ v₁ s τ_lit τ'_lit hv hw hs ih kind
      exact accessFieldsBelow_none (by simp only [hw, accessFields])
  case ifThenElse =>
      intro Γ _ v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hv hw h₀ h₁ ih₀ ih₁ kind
      exact accessFieldsBelow_none (by simp only [hw, accessFields])
  case sharedResLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf kind
      subst hv; subst hw
      by_cases hd : LftDead Γ β'
      · have hd₀ := LftDead.leDead hd hb
        simpa only [accessFields, if_pos hd, if_pos hd₀, LftVar.toFree?_monadLift] using ihf kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd, LftVar.toFree?_monadLift])
  case resBorrow =>
      intro Γ _ v w α α' β β' p p' f f' hv hw ha hb hp hf ih ihf kind
      subst hv; subst hw
      by_cases hk : kind = 2
      · subst kind
        by_cases hd : LftDead Γ β'
        · exact accessFieldsBelow_none (by simp only [accessFields, ↓reduceIte, if_pos hd, LftVar.toFree?_monadLift])
        · have hd₀ : ¬ LftDead Γ β := fun h => hd (LftDead.leDead h hb)
          simpa only [accessFields, ↓reduceIte, if_neg hd, if_neg hd₀, LftVar.toFree?_monadLift] using
            accessFieldsBelow_some hb (.cons (hp.shared_change_alpha ∅) .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk, LftVar.toFree?_monadLift])
  case sharedResLoanActivate | resLoanDeadRight | resBorrowActivate | resBorrowRight | resLoanActivate =>
      intros
      subst_vars
      exact accessFieldsBelow_refl _
  case refl =>
      intro Γ _ v w he kind
      subst he
      exact accessFieldsBelow_refl _
  case transRule =>
      intro Γ _ v u w h₀ h₁ ih₀ ih₁ kind
      exact accessFieldsBelow_trans (ih₀ kind) (ih₁ kind)
  case mutBorrow =>
      intro Γ _ v w α β p p' a b he₀ he₁ hl hp hs ihp ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 2
      · subst kind
        by_cases hd : LftDead Γ β
        · exact accessFieldsBelow_none (by simp only [accessFields, ↓reduceIte, if_pos hd, LftVar.toFree?_monadLift])
        · have hdα : ¬ LftDead Γ α := fun h => hd (LftDead.leDead h hl)
          simpa only [accessFields, ↓reduceIte, if_neg hd, if_neg hdα, LftVar.toFree?_monadLift] using
            accessFieldsBelow_some hl (List.Forall₂.cons (hs.shared_change_alpha ∅) .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk, LftVar.toFree?_monadLift])
  case shrBorrow =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 3
      · subst kind
        by_cases hd : LftDead Γ β
        · exact accessFieldsBelow_none (by simp only [accessFields, ↓reduceIte, if_pos hd, LftVar.toFree?_monadLift])
        · have hdα : ¬ LftDead Γ α := fun h => hd (LftDead.leDead h hl)
          simpa only [accessFields, ↓reduceIte, if_neg hd, if_neg hdα, LftVar.toFree?_monadLift] using
            accessFieldsBelow_some hl (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk, LftVar.toFree?_monadLift])
  case mutLoan =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih kind
      subst he₀; subst he₁
      by_cases hd : LftDead Γ β
      · have hdα := LftDead.leDead hd hl
        simpa only [accessFields, if_pos hd, if_pos hdα, LftVar.toFree?_monadLift] using ih kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd, LftVar.toFree?_monadLift])
  case shrLoan =>
      intro Γ _ v w α β a b he₀ he₁ _ hs ih kind
      simpa only [he₀, he₁, accessFields, LftVar.toFree?_monadLift] using ih kind
  case box =>
      intro Γ _ v w a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 0
      · simpa only [accessFields, if_pos hk, LftVar.toFree?_monadLift] using
          accessFieldsBelow_some (α := none) (β := none) (LftLe.refl)
            (List.Forall₂.cons (hs.shared_change_alpha ∅) .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk])
  case tuple =>
      intro Γ _ v w as bs he₀ he₁ hn hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 1
      · simpa only [accessFields, if_pos hk, LftVar.toFree?_monadLift] using
          accessFieldsBelow_some (α := none) (β := none) (LftLe.refl)
            (SharedSubtype.list_of_get hn (fun k hk => (hs k hk).shared_change_alpha ∅))
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk])
  case sharedBot =>
      intro Γ _ v w a b he₀ he₁ hs kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case mutLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ hd hs ih kind
      simpa only [he₀, he₁, accessFields, if_pos hd, LftVar.toFree?_monadLift] using ih kind
  case sharedShrLoanLeft =>
      intro Γ _ v w α a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, accessFields, LftVar.toFree?_monadLift] using ih kind
  case sharedMutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [accessFields, if_pos hd, LftCtx.kill_eq_of_dead hd, LftVar.toFree?_monadLift] using ih kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd, LftVar.toFree?_monadLift])
  case shrLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, accessFields, LftVar.toFree?_monadLift] using ih kind
  case adt =>
      intro Γ _ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case cons =>
      intro Γ _ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case consAdt =>
      intro Γ _ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih harity kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case adtStruct =>
      intro Γ _ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih harity kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case variants | consVariants | variantsCons | variantsAdt =>
      intros
      subst_vars
      exact accessFieldsBelow_none (by simp only [accessFields])
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case shrLoanSubsumed =>
      intro Γ _ v w α _ a b he₀ he₁ hs _ _ ih kind
      simpa only [he₀, he₁, accessFields, LftVar.toFree?_monadLift] using ih kind
  case shrLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ _ hs ih kind
      simpa only [he₀, he₁, accessFields, LftVar.toFree?_monadLift] using ih kind
  case mutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [accessFields, if_pos hd, LftCtx.kill_eq_of_dead hd, LftVar.toFree?_monadLift] using ih kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd, LftVar.toFree?_monadLift])
  case mutLoanRightForget =>
      intro Γ _ v w α a b he₀ he₁ hs _ ih kind
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [accessFields, if_pos hd, LftCtx.kill_eq_of_dead hd, LftVar.toFree?_monadLift] using ih kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd, LftVar.toFree?_monadLift])
  case bot =>
      intro Γ _ v w a b he₀ he₁ _ hs kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case mutBorrowDeadRight =>
      intro Γ _ v w α a p c he₀ he₁ hd _ _ _ kind
      exact accessFieldsBelow_none (by
        simp only [he₁, accessFields, LftVar.toFree?_monadLift, if_pos hd, ite_self])
  case shrBorrowDeadRight =>
      intro Γ _ v w α a p he₀ he₁ hd _ _ kind
      exact accessFieldsBelow_none (by
        simp only [he₁, accessFields, LftVar.toFree?_monadLift, if_pos hd, ite_self])
  case sharedMutBorrowDeadRight =>
      intro Γ v w α a p c hm he₀ he₁ hd _ kind
      exact accessFieldsBelow_none (by
        simp only [he₁, accessFields, LftVar.toFree?_monadLift, if_pos hd, ite_self])
  case sharedShrBorrowDeadRight =>
      intro Γ v w α a p hm he₀ he₁ hd _ kind
      exact accessFieldsBelow_none (by
        simp only [he₁, accessFields, LftVar.toFree?_monadLift, if_pos hd, ite_self])
  case resLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc _ ihf kind
      subst hv; subst hw
      by_cases hd : LftDead Γ β'
      · have hd₀ := LftDead.leDead hd hb
        simpa only [accessFields, if_pos hd, if_pos hd₀, LftVar.toFree?_monadLift] using ihf kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd, LftVar.toFree?_monadLift])
theorem SharedSubtype.mutLoan_dead_of_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β : Option Lifetime}
    {source current : Ty} {kind : Nat} {fields : List Ty}
    (hs : SharedSubtype D Δ Γ (.mutLoan α source) current)
    (ho : accessFields kind Γ current = some (β, fields)) : LftDead Γ α := by
  obtain ⟨γ, fs, hf, _, _⟩ := hs.preserves_accessFields kind β fields ho
  by_cases hd : LftDead Γ α
  · exact hd
  · simp only [accessFields, if_neg hd, reduceCtorEq, LftVar.toFree?_monadLift] at hf

private theorem Ty.PlaceProj.mutLoan_source_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {current inner : Ty} {α : Option Lifetime} {Q : Projs} {Pi : PathElems}
    {T : String} {αs : List (Option LftVar)} {τs : List Ty}
    (ha : Ty.PlaceProj Γ current Q .immut (.adt T αs τs) Pi)
    (hl : current.ValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ (.mutLoan α inner) current) : LftDead Γ α := by
  by_contra hdead
  have hblocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α inner) :=
    fun hd => (hdead (by simpa only [LftVar.toFree?_monadLift] using hd)).elim
  exact (LLBCA.SharedReservedRoot.transport hs hblocked).no_adt_access hl ha

/-- An access through an equivalent expansion of the initial type. Its path
    belongs to that expansion, not to the current type's access. -/
def InitialAccess (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τ₀ current : Ty) (Q : Projs) (Pi_current : PathElems) (target : Ty) : Prop :=
  ∃ expanded leaf Pi,
    SharedSubtype D Δ Γ expanded τ₀ ∧ SharedSubtype D Δ Γ τ₀ expanded ∧
    Ty.PlaceProj Γ expanded Q .immut leaf Pi ∧ SharedSubtype D Δ Γ leaf target ∧
    (∀ Γ', τ₀.ValidLifetimes Γ' → expanded.ValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' expanded) ∧
    WriteRelated D Δ Γ expanded Pi current Pi_current

private theorem InitialAccess.refl
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ target : Ty} {Q : Projs} {Pi : PathElems}
    (hw : σ.WellFormed D Δ)
    (ha : Ty.PlaceProj Γ σ Q .immut target Pi) : InitialAccess D Δ Γ σ σ Q Pi target :=
  ⟨σ, target, Pi, .refl, .refl, ha, .refl,
    fun Γ' h => (show σ.ValidLifetimes Γ' from h),
    fun Γ' h => (show BCValueAllFrozenDeep Γ' σ from h), WriteRelated.refl hw Pi⟩

private theorem InitialAccess.base
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ target : Ty}
    (hs : SharedSubtype D Δ Γ σ target) : InitialAccess D Δ Γ σ target [] [] target :=
  ⟨σ, σ, [], .refl, .refl, .baseOld rfl rfl rfl, hs,
    fun Γ' h => (show σ.ValidLifetimes Γ' from h),
    fun Γ' h => (show BCValueAllFrozenDeep Γ' σ from h), WriteRelated.base σ target⟩

private theorem InitialAccess.box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Ty} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.box σ) (.box current) (.deref :: Q)
      (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  refine ⟨.box e, leaf, .deref :: Pi, .box rfl rfl hb, .box rfl rfl hr,
    .derefBox rfl rfl rfl ha, hs,
    fun Γ' h => BC.Ty.ValidLifetimes.ofUnfoldStep (hl Γ' h.unfoldStep), ?_, hw.box⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact hf Γ' h

private theorem InitialAccess.mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target promise promise' : Ty} {α : Lifetime} {β : Option Lifetime}
    {Q : Projs} {Pi_current : PathElems}
    (hle : LftGe Γ (some α) β) (hc : SharedSubtype D Δ Γ promise' promise)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.mutBorrow (some α) promise σ) (.mutBorrow β promise' current)
      (.deref :: Q) (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  refine ⟨.mutBorrow (some α) promise e, leaf, .deref :: Pi,
    .mutBorrow (α := some α) (β := some α) rfl rfl (.refl) (.refl) hb.of_empty_alpha,
    .mutBorrow (α := some α) (β := some α) rfl rfl (.refl) (.refl) hr.of_empty_alpha,
    .derefMutBorrowOld rfl rfl rfl (.inr (.inl rfl)) ha, hs,
    fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hl Γ'
        h.unfoldStep.2.2⟩), ?_, hw.mutBorrow hle hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, h.2.1, hf Γ' h.2.2⟩

private theorem InitialAccess.shrBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Ty} {α : Lifetime} {β : Option Lifetime}
    {Q : Projs} {Pi_current : PathElems} (hle : LftGe Γ (some α) β)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.shrBorrow (some α) σ) (.shrBorrow β current)
      (.deref :: Q) (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  refine ⟨.shrBorrow (some α) e, leaf, .deref :: Pi,
    .shrBorrow (α := some α) (β := some α) rfl rfl (.refl) hb,
    .shrBorrow (α := some α) (β := some α) rfl rfl (.refl) hr,
    .derefShrBorrowOld rfl rfl rfl (.inl rfl) ha, hs,
    fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ' h.unfoldStep.2⟩), ?_, hw.shrBorrow hle⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Ty} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (hd : LftDead Γ α)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.mutLoan α σ) current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  refine ⟨.mutLoan α e, leaf, .loan :: Pi,
    .mutLoan rfl rfl (.refl) hb, .mutLoan rfl rfl (.refl) hr,
    .enterMutLoanOld rfl hd rfl rfl ha, hs,
    fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ' h.unfoldStep.2⟩), ?_, hw.source_mutLoan hd⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Ty} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.shrLoan α σ) current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  refine ⟨.shrLoan α e, leaf, .loan :: Pi,
    BC.SubtypeM.shrLoan_shared hb, BC.SubtypeM.shrLoan_shared hr,
    .enterShrLoanOld rfl (by decide) rfl rfl ha, hs,
    fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ' h.unfoldStep.2⟩), ?_, hw.source_shrLoan⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.target_mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Ty} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ σ (.mutLoan α current) Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  exact ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw.target_mutLoan⟩

private theorem InitialAccess.target_shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Ty} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ σ (.shrLoan α current) Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  exact ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw.target_shrLoan⟩


private theorem InitialAccess.resLoan_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Lifetime} {α' β β' : Option Lifetime} {p p' source current f f' target : Ty}
    {Q : Projs} {Pi_current : PathElems}
    (hα : LftLive Γ α) (ha : LftGe Γ (some α) α') (hb : LftLe Γ β β')
    (hp : Compat D p p') (hf : SharedSubtype D Δ Γ f f')
    (h : InitialAccess D Δ Γ source current Q Pi_current target) :
    InitialAccess D Δ Γ (.resLoan (some α) p source β f)
      (.resLoan α' p' current β' f') Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hbelow, habove, haccess, hleaf, hlife, hfrozen, hwrite⟩ := h
  refine ⟨.resLoan (some α) p e β f, leaf, .loan :: Pi,
    .resLoan (α := some α) (α' := some α) rfl rfl (.refl) (.refl) (.refl)
        hbelow.of_empty_alpha
      (.refl),
    .resLoan (α := some α) (α' := some α) rfl rfl (.refl) (.refl) (.refl)
        habove.of_empty_alpha
      (.refl),
    .enterResLoanOld (α := some α) rfl hα (.inr (.inl rfl)) rfl rfl haccess, hleaf,
    fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, h.unfoldStep.2.2.1, hlife Γ' h.unfoldStep.2.2.2.1, h.unfoldStep.2.2.2.2⟩), ?_,
    hwrite.resLoan ha hb hp hf⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, hfrozen Γ' h.2.2.2.1, h.2.2.2.2⟩

private theorem live_get {Γ : LftCtx} {vs : List Ty}
    (h : Tys.ValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].ValidLifetimes Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.unfoldStep.1
      | succ i => exact ih h.unfoldStep.2 i (by simpa using hi)

theorem Tys.ValidLifetimes.getElem {Γ : LftCtx} {vs : List Ty}
    (h : Tys.ValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].ValidLifetimes Γ := live_get h i hi


private theorem live_set {Γ : LftCtx} {vs : List Ty} {v : Ty}
    (h : Tys.ValidLifetimes Γ vs) (hv : v.ValidLifetimes Γ) (i : Nat) :
    Tys.ValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨hv, h.unfoldStep.2⟩)
      | succ i => exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, ih h.unfoldStep.2 i⟩)

private theorem frozen_set {Γ : LftCtx} {vs : List Ty} {v : Ty}
    (h : ∀ t ∈ vs, BCValueAllFrozenDeep Γ t) (hv : BCValueAllFrozenDeep Γ v)
    (i : Nat) : ∀ t ∈ vs.set i v, BCValueAllFrozenDeep Γ t := by
  induction vs generalizing i with
  | nil => simp
  | cons w ws ih =>
      cases i with
      | zero =>
          simpa only [List.set_cons_zero, List.forall_mem_cons] using
            And.intro hv (fun t ht => h t (List.mem_cons_of_mem _ ht))
      | succ i =>
          simpa only [List.set_cons_succ, List.forall_mem_cons] using
            And.intro (h w (List.mem_cons_self ..))
              (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) i)

private theorem shared_set
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Ty}
    {i : Nat} {e : Ty} (hi : i < vs.length)
    (hb : SharedSubtype D Δ Γ e vs[i]) (hr : SharedSubtype D Δ Γ vs[i] e) :
    (∀ j (hj : j < (vs.set i e).length),
      SharedSubtype D Δ Γ (vs.set i e)[j] (vs[j]'(by simpa using hj))) ∧
    (∀ j (hj : j < vs.length),
      SharedSubtype D Δ Γ vs[j] ((vs.set i e)[j]'(by simpa using hj))) := by
  constructor
  · intro j hj
    by_cases heq : j = i
    · subst j; simpa only [List.getElem_set_self] using hb
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact .refl
  · intro j hj
    by_cases heq : j = i
    · subst j; simpa only [List.getElem_set_self] using hr
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact .refl


private theorem InitialAccess.tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Ty} {i : Nat} {target : Ty} {Q : Projs} {Pi_current : PathElems}
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : InitialAccess D Δ Γ vs[i] (ws[i]'(by omega)) Q Pi_current target) :
    InitialAccess D Δ Γ (.tuple vs) (.tuple ws) (.tupleField i :: Q)
      (.field i :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  obtain ⟨hb', hr'⟩ := shared_set hi hb hr
  refine ⟨.tuple (vs.set i e), leaf, .field i :: Pi,
    .tuple rfl rfl (by simp) hb', .tuple rfl rfl (by simp) hr',
    .fieldTupleOld rfl (by simp [hi]) rfl rfl ha, hs,
    fun Γ' h => BC.Ty.ValidLifetimes.ofUnfoldStep
      (live_set h.unfoldStep (hl Γ' (live_get h.unfoldStep i hi)) i), ?_,
    hw.replace_tuple hlen hi hfields⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact frozen_set h (hf Γ' (h _ (List.getElem_mem hi))) i

private theorem InitialAccess.cons
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n i : Nat}
    {τs σs vs ws : List Ty} {target : Ty} {Q : Projs} {Pi_current : PathElems}
    (hlenτ : τs.length = σs.length)
    (hcompat : ∀ j (hj : j < τs.length), Compat D τs[j] σs[j])
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : InitialAccess D Δ Γ vs[i] (ws[i]'(by omega)) Q Pi_current target) :
    InitialAccess D Δ Γ (.cons T n τs vs) (.cons T n σs ws)
      (.consField T n i :: Q) (.field i :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw⟩ := h
  obtain ⟨hb', hr'⟩ := shared_set hi hb hr
  refine ⟨.cons T n τs (vs.set i e), leaf, .field i :: Pi,
    .cons rfl rfl rfl (fun _ _ => .refl) (by simp) hb',
    .cons rfl rfl rfl (fun _ _ => .refl) (by simp) hr',
    .fieldConsOld rfl (by simp [hi]) rfl rfl ha, hs,
    fun Γ' h => BC.Ty.ValidLifetimes.ofUnfoldStep
      (live_set h.unfoldStep (hl Γ' (live_get h.unfoldStep i hi)) i), ?_,
    hw.replace_cons hlenτ hcompat hlen hi hfields⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact frozen_set h (hf Γ' (h _ (List.getElem_mem hi))) i

private theorem InitialAccess.equiv_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ source current target : Ty} {Q : Projs} {Pi_current : PathElems}
    (hb : SharedSubtype D Δ Γ σ source) (hr : SharedSubtype D Δ Γ source σ)
    (hl : ∀ Γ', source.ValidLifetimes Γ' → σ.ValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' σ)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ source current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb', hr', ha, hs, hl', hf', hwrite⟩ := h
  exact ⟨e, leaf, Pi, SubtypeM.trans hb' hb, SubtypeM.trans hr hr', ha, hs,
    fun Γ' h => hl' Γ' (hl Γ' h), fun Γ' h => hf' Γ' (hf Γ' h), hwrite⟩

private theorem struct_equiv
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hT : D.HasTypeDecl T T_d) (hn : T_d.constructors.length = 1)
    (hlenα : αs.length = T_d.lifetimes.length)
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) :
    SharedSubtype D Δ Γ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) (.adt T (αs.map LftVar.ofOpt) τs) ∧
    SharedSubtype D Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) := by
  obtain ⟨⟨Td, hd, -, hτlen⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
  obtain rfl := hT.unique hd
  exact ⟨.consAdtOld rfl rfl hT hlenα rfl (fun _ _ => .refl) (by omega) rfl rfl
      (fun i hi => .refl) hτlen.symm,
    .adtStructOld rfl rfl hT hlenα hn rfl (fun _ _ => .refl) rfl rfl
      (fun i hi => .refl) hτlen.symm⟩

private theorem InitialAccess.struct
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs σs ws : List Ty} {i : Nat}
    {target : Ty} {Q : Projs} {Pi_current : PathElems}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hn : T_d.constructors.length = 1)
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hlenτ : τs.length = σs.length)
    (hcompat : ∀ j (hj : j < τs.length), Compat D τs[j] σs[j])
    (hlen : (T_d.fieldTypes 0 αs τs).length = ws.length)
    (hi : i < (T_d.fieldTypes 0 αs τs).length)
    (hfields : ∀ j (hj : j < (T_d.fieldTypes 0 αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes 0 αs τs)[j] ws[j])
    (h : InitialAccess D Δ Γ (T_d.fieldTypes 0 αs τs)[i] (ws[i]'(by omega))
      Q Pi_current target) :
    InitialAccess D Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 σs ws)
      (.consField T 0 i :: Q) (.field i :: Pi_current) target := by
  have hlenα : αs.length = T_d.lifetimes.length := by
    obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := Ty.WellFormedL.adt_iff.mp hw.toL
    obtain rfl := hT.unique hd
    simpa only [List.length_map] using ha.symm
  obtain ⟨hb, hr⟩ := struct_equiv (Δ := Δ) (Γ := Γ) hT hn hlenα hw
  obtain ⟨hb', ht', hl⟩ :=
    SharedSubtype.constructor_common_refinement_of_subtype (.refl)
      (Γ := Γ) (c := 0) hD hT (by omega) hw
  exact (InitialAccess.cons hlenτ hcompat hlen hi hfields h).equiv_source hb hr hl
    (fun Γ' h => h.constructor hD hT (by omega) hw.toL)

private theorem InitialAccess.of_adt
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty}
    {T U : String} {αs βs : List (Option LftVar)} {τs σs : List Ty}
    {Q : Projs} {Pi : PathElems}
    (hs : SharedSubtype D Δ Γ source (.adt T αs τs))
    (ha : Ty.PlaceProj Γ (.adt T αs τs) Q .immut (.adt U βs σs) Pi) :
    InitialAccess D Δ Γ source (.adt T αs τs) Q Pi (.adt U βs σs) := by
  cases ha with
  | enterResLoan hv => cases hv
  | base hQ ht hPi => subst Q; subst Pi; rw [ht]; exact .base hs
  | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
  | derefShrBorrow hv hQ hPi hk ha | enterMutLoan hv hd hQ hPi ha
  | enterShrLoan hv hk hQ hPi ha | fieldTuple hv hi hQ hPi ha
  | fieldCons hv hi hQ hPi ha => cases hv

private theorem box_source_without_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source current : Ty}
    (h : SharedSubtype D Δ Γ source (.box current))
    (hm : ∀ α c, source ≠ .mutLoan α c) (hs : ∀ α c, source ≠ .shrLoan α c)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f)
    (hr : ∀ α p c β f, source = .resLoan α p c β f → ¬ LftDead Γ (LftVar.toFree? β)) :
    ∃ c, source = .box c ∧ SharedSubtype D Δ Γ c current := by
  obtain ⟨α, fs, he, hα, hf⟩ := h.preserves_accessFields 0 none [current] rfl
  cases source with
  | box c =>
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨c, rfl, hf.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α c => exact (hm α c rfl).elim
  | shrLoan α c => exact (hs α c rfl).elim
  | resBorrow α p β f => exact (hb α p β f rfl).elim
  | resLoan α p c β f =>
      simp only [accessFields, if_neg (hr α p c β f rfl), reduceCtorEq] at he
  | lit | var | tuple | mutBorrow | shrBorrow | adt | variants | cons | bot | symbolic
  | ifThenElse| fnPtr =>
      simp [accessFields] at he

private theorem tuple_source_without_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty} {current : List Ty}
    (h : SharedSubtype D Δ Γ source (.tuple current))
    (hm : ∀ α c, source ≠ .mutLoan α c) (hs : ∀ α c, source ≠ .shrLoan α c)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f)
    (hr : ∀ α p c β f, source = .resLoan α p c β f → ¬ LftDead Γ (LftVar.toFree? β)) :
    ∃ vs, source = .tuple vs ∧ List.Forall₂ (SharedSubtype D Δ Γ) vs current := by
  obtain ⟨α, fs, he, hα, hf⟩ := h.preserves_accessFields 1 none current rfl
  cases source with
  | tuple vs =>
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨vs, rfl, hf⟩
  | mutLoan α c => exact (hm α c rfl).elim
  | shrLoan α c => exact (hs α c rfl).elim
  | resBorrow α p β f => exact (hb α p β f rfl).elim
  | resLoan α p c β f =>
      simp only [accessFields, if_neg (hr α p c β f rfl), reduceCtorEq] at he
  | lit | var | box | mutBorrow | shrBorrow | adt | variants | cons | bot | symbolic
  | ifThenElse| fnPtr =>
      simp [accessFields] at he

private theorem mutBorrow_source_without_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Ty} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise current))
    (hcl : source.Closed) (hl : LftLive Γ β)
    (hm : ∀ α c, source ≠ .mutLoan α c) (hs : ∀ α c, source ≠ .shrLoan α c)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f)
    (hr : ∀ α p c β f, source = .resLoan α p c β f → ¬ LftDead Γ (LftVar.toFree? β)) :
    ∃ (α : Lifetime) (p c : Ty), source = .mutBorrow (some α) p c ∧ LftGe Γ (some α) (some β) ∧
      SharedSubtype D Δ Γ promise p ∧ SharedSubtype D Δ Γ c current := by
  have hn : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl
  obtain ⟨a, fs, he, ha, hf⟩ := h.preserves_accessFields 2 (some β) [current]
    (by simp only [accessFields, ↓reduceIte]; exact if_neg hn)
  cases source with
  | mutBorrow α p c =>
      obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      by_cases hd : LftDead Γ α
      · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq, LftVar.toFree?_monadLift] at he
      · cases α with
        | none => exact (hd (.emptyDead rfl)).elim
        | some α =>
            simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq, Prod.mk.injEq,
              LftVar.toFree?_monadLift] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨α, p, c, rfl, ha, (SharedSubtype.mutBorrow_view h hl).2.2.1,
              hf.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α c => exact (hm α c rfl).elim
  | shrLoan α c => exact (hs α c rfl).elim
  | resBorrow α p β f => exact (hb α p β f rfl).elim
  | resLoan α p c β f =>
      simp only [accessFields, if_neg (hr α p c β f rfl), reduceCtorEq] at he
  | lit | var | tuple | box | shrBorrow | adt | variants | cons | bot | symbolic
  | ifThenElse| fnPtr =>
      simp [accessFields] at he

private theorem shrBorrow_source_without_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source current : Ty} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some β) current)) (hcl : source.Closed)
    (hl : LftLive Γ β)
    (hm : ∀ α c, source ≠ .mutLoan α c) (hs : ∀ α c, source ≠ .shrLoan α c)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f)
    (hr : ∀ α p c β f, source = .resLoan α p c β f → ¬ LftDead Γ (LftVar.toFree? β)) :
    ∃ (α : Lifetime) (c : Ty), source = .shrBorrow (some α) c ∧ LftGe Γ (some α) (some β) ∧
      SharedSubtype D Δ Γ c current := by
  have hn : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl
  obtain ⟨a, fs, he, ha, hf⟩ := h.preserves_accessFields 3 (some β) [current]
    (by simp only [accessFields, ↓reduceIte]; exact if_neg hn)
  cases source with
  | shrBorrow α c =>
      obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      by_cases hd : LftDead Γ α
      · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq, LftVar.toFree?_monadLift] at he
      · cases α with
        | none => exact (hd (.emptyDead rfl)).elim
        | some α =>
            simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq, Prod.mk.injEq,
              LftVar.toFree?_monadLift] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨α, c, rfl, ha, hf.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α c => exact (hm α c rfl).elim
  | shrLoan α c => exact (hs α c rfl).elim
  | resBorrow α p β f => exact (hb α p β f rfl).elim
  | resLoan α p c β f =>
      simp only [accessFields, if_neg (hr α p c β f rfl), reduceCtorEq] at he
  | lit | var | tuple | box | mutBorrow | adt | variants | cons | bot | symbolic
  | ifThenElse| fnPtr =>
      simp [accessFields] at he

private theorem initial_access_fuel
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Ty} {Q : Projs} {Pi : PathElems}
    {T : String} {αs : List (Option LftVar)} {τs : List Ty} {n : Nat}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hls : source.ValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (hl : current.ValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source current)
    (ha : LLBCA.AccessFuel Γ n current Q .immut (.adt T αs τs) Pi) :
    InitialAccess D Δ Γ source current Q Pi (.adt T αs τs) := by
  classical
  have hcl := Ty.WellFormed.closed _ hw
  by_cases hm : ∃ α c, source = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    have hd := ha.toAccess.mutLoan_source_dead hl hs
    have he : SharedSubtype D Δ Γ (.mutLoan α c) c :=
      .mutLoanDeadLeftOld rfl rfl (by decide) hd .refl
    have hi : SharedSubtype D Δ Γ c (.mutLoan α c) := .sharedMutLoanRightOld rfl rfl rfl .refl
    exact (initial_access_fuel hD (Ty.WellFormed.mutLoan_iff.mp hw).1
      hls.unfoldStep.2 (hco.mono he) hl (SubtypeM.trans hi hs) ha).mutLoan hd
  have hm : ∀ α c, source ≠ .mutLoan α c := by simpa only [not_exists] using hm
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    have he : SharedSubtype D Δ Γ (.shrLoan α c) c := .sharedShrLoanLeftOld rfl rfl rfl .refl
    have hi : SharedSubtype D Δ Γ c (.shrLoan α c) := .shrLoanRightOld rfl rfl .refl
    exact (initial_access_fuel hD (Ty.WellFormed.shrLoan_iff.mp hw).1
      hls.unfoldStep.2 (hco.mono he) hl (SubtypeM.trans hi hs) ha).shrLoan
  have hsl : ∀ α c, source ≠ .shrLoan α c := by simpa only [not_exists] using hsl
  by_cases hr : ∃ α p c f, source = .resLoan α p c none f
  · obtain ⟨α, p, c, f, rfl⟩ := hr
    obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    obtain rfl : α = none := hco.resLoan_empty_observer hls
    have hrw := Ty.WellFormed.resLoan_iff.mp hw
    have hwf := hrw.2.2.2.2.1
    have hpc := hrw.1
    have hcf := hpc.symm.trans hrw.2.1
    have he : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
      SubtypeM.trans (.sharedResLoanActivate rfl (α := none) (β := none) rfl rfl (.emptyDead rfl) hpc hcf)
        (.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
    have hi : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
      SubtypeM.trans (.sharedMutLoanRightOld rfl (α := none) rfl rfl .refl)
        (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.emptyDead rfl) hpc hcf)
    have ih := initial_access_fuel hD hwf hls.unfoldStep.2.2.2.2 (hco.mono he)
      hl (SubtypeM.trans hi hs) ha
    apply ih.equiv_source hi he (fun Γ' h => h.unfoldStep.2.2.2.2)
    intro Γ' h
    simp only [BCValueAllFrozenDeep] at h
    exact h.2.2.2.2
  have hr : ∀ α p c β f, source = .resLoan α p c β f → ¬ LftDead Γ (LftVar.toFree? β) := by
    intro α p c β f he hd
    subst source
    obtain ⟨β, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
    rw [LftVar.toFree?_monadLift] at hd
    cases β with
    | none => exact hr ⟨α, p, c, f, rfl⟩
    | some β => exact hd.not_live (LftValidV_free.mp hls.unfoldStep.2.1)
  by_cases hb : ∃ α p β f, source = .resBorrow α p β f
  · obtain ⟨α, p, β, f, rfl⟩ := hb
    obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    obtain ⟨β, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.1
    cases α with
    | some α =>
        have hroot := LLBCA.SharedReservedRoot.resBorrow
          (current := Ty.tuple []) (fun hd => hd.not_live (LftValidV_free.mp hls.unfoldStep.1)) hs
        exact (hroot.no_adt_access hl ha.toAccess).elim
    | none =>
        cases β with
        | none =>
            have hroot : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple [])
                (.resBorrow none p none f) := Or.inr (.emptyDead rfl)
            exact ((hroot.transport hs).no_adt_access hl ha.toAccess).elim
        | some β =>
            have he : SharedSubtype D Δ Γ (.resBorrow none p (some β) f)
                (.mutBorrow (some β) f p) :=
              .resBorrowActivate (α := none) (β := some β) rfl rfl (by decide) (.emptyDead rfl)
            have hi : SharedSubtype D Δ Γ (.mutBorrow (some β) f p)
                (.resBorrow none p (some β) f) :=
              .resBorrowRight (α := none) (β := some β) rfl rfl
            have hwe : (Ty.mutBorrow (some β) f p).WellFormed D Δ := by
              obtain ⟨hpf, hp, hf, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
              exact Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hf, hp, hβ⟩
            have hle : ∀ Γ', (Ty.resBorrow none p (some β) f).ValidLifetimes Γ' →
                (Ty.mutBorrow (some β) f p).ValidLifetimes Γ' :=
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.2.1, h.unfoldStep.2.2.2, h.unfoldStep.2.2.1⟩)
            have ih := initial_access_fuel hD hwe (hle Γ hls)
              (hco.mono he) hl (SubtypeM.trans hi hs) ha
            apply ih.equiv_source hi he hle
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩
  have hb : ∀ α p β f, source ≠ .resBorrow α p β f := by simpa only [not_exists] using hb
  cases ha with
  | base hQ ht hPi =>
      subst Q; subst Pi; subst current
      exact .base hs
  | enterMutableLoan hv hd hQ hPi ha =>
      subst current; subst Q; subst Pi
      exact (initial_access_fuel hD hw hls hco hl.unfoldStep.2
        (SubtypeM.trans hs (.mutLoanDeadLeftOld rfl rfl (by decide) hd .refl)) ha).target_mutLoan
  | enterSharedLoan hv hk hQ hPi ha =>
      subst current; subst Q; subst Pi
      exact (initial_access_fuel hD hw hls hco hl.unfoldStep.2
        (SubtypeM.trans hs (.sharedShrLoanLeftOld rfl rfl rfl .refl)) ha).target_shrLoan
  | derefBox hv hQ hPi ha =>
      subst current; subst Q; subst Pi
      obtain ⟨c, rfl, hc⟩ := box_source_without_loans hs hm hsl hb hr
      replace hls := Ty.ValidLifetimes_box.mp hls
      replace hl := Ty.ValidLifetimes_box.mp hl
      exact (initial_access_fuel hD (Ty.WellFormed.box_iff.mp hw) hls hco.box
        hl hc ha).box
  | derefMutBorrow hv hQ hPi hk ha =>
      subst current; subst Q; subst Pi
      obtain ⟨α, p, c, rfl, hα, hp, hc⟩ :=
        mutBorrow_source_without_loans hs hcl (LftValidV_free.mp hl.unfoldStep.1) hm hsl hb hr
      exact (initial_access_fuel hD (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
        hls.unfoldStep.2.2 (hco.mutBorrow hls)
        hl.unfoldStep.2.2 hc ha).mutBorrow hα hp
  | derefSharedBorrow hv hQ hPi hk ha =>
      subst current; subst Q; subst Pi
      obtain ⟨α, c, rfl, hα, hc⟩ :=
        shrBorrow_source_without_loans hs hcl (LftValidV_free.mp hl.unfoldStep.1) hm hsl hb hr
      exact (initial_access_fuel hD (Ty.WellFormed.shrBorrow_iff.mp hw).1
        hls.unfoldStep.2 (hco.shrBorrow hls) hl.unfoldStep.2 hc ha).shrBorrow hα
  | enterReservedLoan hv hα hk hQ hPi ha =>
      subst current; subst Q; subst Pi
      rename_i n p c f α β Q Pi
      obtain ⟨α, rfl⟩ : ∃ a, α = some a := by
        cases α with
        | none => exact hα.elim
        | some a => exact ⟨a, rfl⟩
      replace hα : LftLive Γ α := hα
      rcases hs.live_reserved_source hD hα with ⟨a, p₀, c₀, b, f₀, rfl⟩ | hm' | hsl'
      · obtain ⟨ha₀, hb₀, hp₀, hc₀, hf₀⟩ :=
          hs.live_reserved_current hD hα
            (by simpa only [LftVar.toFree?_monadLift] using hr _ p₀ c₀ _ f₀ rfl)
        cases a with
        | none => exact ((LftDead.leDead (LftDead.emptyDead rfl) ha₀).not_live hα).elim
        | some a =>
            exact (initial_access_fuel hD (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
              hls.unfoldStep.2.2.2.1
              (hco.resLoan_current hls)
              hl.unfoldStep.2.2.2.1
              hc₀ ha).resLoan_current (LftValidV_free.mp hls.unfoldStep.1) ha₀ hb₀
                (hp₀ (Ty.WellFormed.resLoan_iff.mp (hs.wf_fwd hD hw)).2.2.1) hf₀
      · obtain ⟨a, c, he⟩ := hm'
        exact (hm _ c he).elim
      · obtain ⟨a, c, he⟩ := hsl'
        exact (hsl _ c he).elim
  | fieldTuple hv hi hQ hPi ha =>
      subst current; subst Q; subst Pi
      rename_i n c ws i Q Pi
      obtain ⟨vs, rfl, hf⟩ := tuple_source_without_loans hs hm hsl hb hr
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
      have hlen := hf.length_eq
      have hiv : i < vs.length := by omega
      have hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j] :=
        fun j hj => hf.get (i := j) hj (by omega)
      exact (initial_access_fuel hD
        ((Ty.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiv))
        (live_get hls.unfoldStep i hiv) (hco.tuple_field hiv hls.unfoldStep) (live_get hl.unfoldStep i hi')
        (hfields i hiv) ha).tuple hlen hiv hfields
  | fieldCons hv hi hQ hPi ha =>
      subst current; subst Q; subst Pi
      rename_i n c U m args ws i Q Pi
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
      rcases hs.cons_source_head hm hsl with hadt | hcons | hrl | hvar
      · obtain ⟨V, as, ts, rfl⟩ := hadt
        obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
        obtain ⟨rfl, Td, hT, hone, rfl, hargs, hf⟩ := hs.folded_cons_components hD hw
        have hlen := hf.length_eq
        have hiv : i < (Td.fieldTypes 0 as ts).length := by omega
        have hlenα : as.length = Td.lifetimes.length := by
          obtain ⟨⟨Td', hd, ha, _⟩, _⟩ := Ty.WellFormedL.adt_iff.mp hw.toL
          obtain rfl := hT.unique hd
          simpa only [List.length_map] using ha.symm
        obtain ⟨he, he'⟩ := struct_equiv (Δ := Δ) (Γ := Γ) hT hone hlenα hw
        obtain ⟨hbelow, htarget, hlife⟩ :=
          SharedSubtype.constructor_common_refinement_of_subtype (.refl)
            (Γ := Γ) (c := 0) hD hT (by omega) hw
        have hle : Tys.ValidLifetimes Γ (Td.fieldTypes 0 as ts) := (hlife Γ hls).unfoldStep
        have hfields : ∀ j (hj : j < (Td.fieldTypes 0 as ts).length),
            SharedSubtype D Δ Γ (Td.fieldTypes 0 as ts)[j] ws[j] :=
          fun j hj => hf.get (i := j) hj (by omega)
        have hlenτ := hargs.length_eq
        have hcompat : ∀ j (hj : j < ts.length), Compat D ts[j] args[j] :=
          fun j hj => hargs.get (i := j) hj (by omega)
        exact (initial_access_fuel hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw _ hiv)
          (live_get hle i hiv)
          (AccessCoherent.cons_field hiv (hco.mono he') hle)
          (live_get hl.unfoldStep i hi') (hfields i hiv) ha).struct
            hD hT hone hw hlenτ hcompat hlen hiv hfields
      · obtain ⟨V, k, ts, vs, rfl⟩ := hcons
        obtain ⟨rfl, rfl, hargs, hf⟩ := hs.cons_components hD hw
        have hlen := hf.length_eq
        have hiv : i < vs.length := by omega
        have hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j] :=
          fun j hj => hf.get (i := j) hj (by omega)
        have hlenτ := hargs.length_eq
        have hcompat : ∀ j (hj : j < ts.length), Compat D ts[j] args[j] :=
          fun j hj => hargs.get (i := j) hj (by omega)
        exact (initial_access_fuel hD
          ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hiv))
          (live_get hls.unfoldStep i hiv)
          (hco.cons_field hiv hls.unfoldStep)
          (live_get hl.unfoldStep i hi') (hfields i hiv) ha).cons hlenτ hcompat hlen hiv hfields
      · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
        obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
        obtain ⟨β, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
        have hroot := LLBCA.SharedReservedRoot.resLoan
          (by simpa only [LftVar.toFree?_monadLift] using hr _ p c _ f rfl) hs
        exact hroot.elim
      · /- A set of variants below a constructor: through the singleton set's
           equivalent constructor (`Subtype-Variants-Cons`/`Subtype-Cons-Variants`). -/
        obtain ⟨U', τs₀, V, rfl⟩ := hvar
        obtain ⟨rfl, hargs, hothers, hpresent⟩ := hs.variants_cons_components hD hw
        cases hlk : Variants.lookup V m with
        | none =>
            /- An empty set of variants is below no constructor view (non-emptiness
               premises of the variants rules). -/
            obtain ⟨k, hk⟩ := SubtypeM.inhabitedHead_target hs trivial
            by_cases hkm : k = m
            · subst hkm
              exact absurd hlk hk
            · exact absurd (hothers k hkm) hk
        | some vs =>
            have hf := hpresent vs hlk
            have hlen := hf.length_eq
            have hiv : i < vs.length := by omega
            have hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j] :=
              fun j hj => hf.get (i := j) hj (by omega)
            have hlenτ := hargs.length_eq
            have hcompat : ∀ j (hj : j < τs₀.length), Compat D τs₀[j] args[j] :=
              fun j hj => hargs.get (i := j) hj (by omega)
            obtain ⟨hτsW, hVW⟩ := Ty.WellFormed.variants_inv hw
            obtain ⟨-, ⟨Td, hd, hτlen, hlenV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
            have hmem := Variants.lookup_mem hlk
            have hlsC : (Ty.cons U' m τs₀ vs).ValidLifetimes Γ :=
              Ty.ValidLifetimes_cons.mpr (Ty.ValidLifetimes_variants.mp hls vs hmem)
            have hdown : SharedSubtype D Δ Γ (.variants U' τs₀ V) (.cons U' m τs₀ vs) :=
              .variantsCons rfl rfl hd hlenV.symm rfl (fun _ _ => .refl) hlk hothers rfl
                (fun _ _ => .refl)
            have hup : SharedSubtype D Δ Γ (.cons U' m τs₀ vs) (.variants U' τs₀ V) :=
              SubtypeM.cons_to_variants_of hd hτlen.symm hlenV.symm hlk rfl
                (fun k _ hk => by rw [hothers k hk.1] at hk; cases hk.2)
                (fun k _ hk => by rw [hothers k hk.1] at hk; cases hk.2)
            have hcoC : AccessCoherent D Δ Γ (Ty.cons U' m τs₀ vs) :=
              AccessCoherent.mono hco hdown
            refine InitialAccess.equiv_source hup hdown
              (fun Γ' h => Ty.ValidLifetimes_cons.mpr
                (Ty.ValidLifetimes_variants.mp h vs hmem)) ?_
              ((initial_access_fuel hD (hVW m vs hlk i hiv)
                (live_get hlsC.unfoldStep i hiv)
                (hcoC.cons_field hiv hlsC.unfoldStep)
                (live_get hl.unfoldStep i hi') (hfields i hiv) ha).cons hlenτ hcompat hlen hiv
                hfields)
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact h vs hmem
termination_by (n, sizeOf source)

/-- Pull an immutable ADT access back through initial-to-current shared
    subtyping. Folded structs expand at the INITIAL header's own arguments.
    The resulting initial-side path is constructed, not assumed equal to the
    current path; lifetime and deep-frozen support remain initial-relative.
    Paired writes at those two paths preserve every supplied shared bound
    between their replacement leaves. -/
theorem SharedSubtype.initial_access
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Ty} {Q : Projs} {Pi : PathElems}
    {T : String} {αs : List (Option LftVar)} {τs : List Ty}
    (hD : D.WellFormed)
    (hw : source.WellFormed D Δ)
    (hls : source.ValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (hl : current.ValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source current)
    (ha : Ty.PlaceProj Γ current Q .immut (.adt T αs τs) Pi) :
    InitialAccess D Δ Γ source current Q Pi (.adt T αs τs) := by
  obtain ⟨n, ha⟩ := ha.fuel
  exact initial_access_fuel hD hw hls hco hl hs ha

/-- Lift the replacement's initial-relative lifetime and deep-frozen support
    through the selected physical write, independently of the access context. -/
theorem Ty.PlaceProj.write_initial_support
    {Γ : LftCtx} {source old new out : Ty} {Q : Projs} {Pi : PathElems} {k : Capa}
    (ha : Ty.PlaceProj Γ source Q k old Pi) (hw : Ty.Write source Pi new out)
    (hl : ∀ Γ', old.ValidLifetimes Γ' → new.ValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' old → BCValueAllFrozenDeep Γ' new) :
    (∀ Γ', source.ValidLifetimes Γ' → out.ValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' out) := by
  induction ha generalizing out with
  | enterResLoan hv hlive hk hQ hPi ha ih =>
      subst hv; subst hPi
      cases hw with
      | resLoan hv hp ho hw =>
          injection hv with hα hpv hc hβ hf
          rw [LftVar.monadLift_inj] at hα hβ
          subst hα hpv hc hβ hf
          cases hp
          subst ho
          obtain ⟨hl', hf'⟩ := ih hw hl hf
          constructor
          · intro Γ' h
            exact (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, h.unfoldStep.2.2.1, hl' Γ' h.unfoldStep.2.2.2.1, h.unfoldStep.2.2.2.2⟩)
          · intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, hf' Γ' h.2.2.2.1, h.2.2.2.2⟩
      | empty hp ho => cases hp
      | derefBox hv | mutBorrow hv | shrBorrow hv
      | mutLoan hv | shrLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | base hQ ht hPi =>
      subst ht
      subst hPi
      rw [hw.nil_inv]
      exact ⟨hl, hf⟩
  | derefBox hv hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => BC.Ty.ValidLifetimes.ofUnfoldStep (hl' Γ' h.unfoldStep), ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact hf' Γ' h
  | derefMutBorrow hv hQ hPi hk ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hl' Γ' h.unfoldStep.2.2⟩), ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf' Γ' h.2.2⟩
  | derefShrBorrow hv hQ hPi hk ha ih
  | enterMutLoan hv hd hQ hPi ha ih | enterShrLoan hv hk hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl' Γ' h.unfoldStep.2⟩), ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf' Γ' h.2⟩
  | @fieldTuple source old leaf vs i Q P Pi R k hv hget hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨old', inner, hget', rfl, hwrite⟩ := hw.cons_inv
      have heq := Option.some.inj (hget.symm.trans hget')
      subst old'
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      constructor
      · intro Γ' h
        have hchild := live_get h.unfoldStep i hi
        rw [heq] at hchild
        exact BC.Ty.ValidLifetimes.ofUnfoldStep (live_set h.unfoldStep (hl' Γ' hchild) i)
      · intro Γ' h
        simp only [BCValueAllFrozenDeep] at h ⊢
        have hchild := h _ (List.getElem_mem hi)
        rw [heq] at hchild
        exact frozen_set h (hf' Γ' hchild) i
  | @fieldCons source leaf old T n τs vs i Q P Pi R k hv hget hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨old', inner, hget', rfl, hwrite⟩ := hw.cons_inv
      have heq := Option.some.inj (hget.symm.trans hget')
      subst old'
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      constructor
      · intro Γ' h
        have hchild := live_get h.unfoldStep i hi
        rw [heq] at hchild
        exact BC.Ty.ValidLifetimes.ofUnfoldStep (live_set h.unfoldStep (hl' Γ' hchild) i)
      · intro Γ' h
        simp only [BCValueAllFrozenDeep] at h ⊢
        have hchild := h _ (List.getElem_mem hi)
        rw [heq] at hchild
        exact frozen_set h (hf' Γ' hchild) i

/-- Lift the replacement leaf's shared bounds to both the ORIGINAL initial and
    the ORIGINAL chosen current output. Lifetime/frozen obligations are also
    transported; this type-level theorem does not construct a runtime link. -/
theorem InitialAccess.finish_write
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current expanded leaf new new' out out' : Ty}
    {Q : Projs} {Pi Pi_current : PathElems}
    (hl : source.ValidLifetimes Γ)
    (hb : SharedSubtype D Δ Γ expanded source)
    (ha : Ty.PlaceProj Γ expanded Q .immut leaf Pi)
    (hlife : ∀ Γ', source.ValidLifetimes Γ' → expanded.ValidLifetimes Γ')
    (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' expanded)
    (hr : WriteRelated D Δ Γ expanded Pi current Pi_current)
    (hwe : expanded.WellFormed D Δ)
    (hwrite : Ty.Write expanded Pi new out) (hwrite' : Ty.Write current Pi_current new' out')
    (hbelow : SharedSubtype D Δ Γ new leaf) (htarget : SharedSubtype D Δ Γ new new')
    (hlnew : ∀ Γ', leaf.ValidLifetimes Γ' → new.ValidLifetimes Γ')
    (hfnew : ∀ Γ', BCValueAllFrozenDeep Γ' leaf → BCValueAllFrozenDeep Γ' new) :
    SharedSubtype D Δ Γ out source ∧ SharedSubtype D Δ Γ out out' ∧
    (∀ Γ', source.ValidLifetimes Γ' → out.ValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' out) := by
  obtain ⟨hout, houtLive⟩ :=
    ha.write_shared_refinement hbelow (hlnew Γ) hwrite (hlife Γ hl) hwe
  obtain ⟨hlo, hfo⟩ := ha.write_initial_support hwrite hlnew hfnew
  exact ⟨SubtypeM.trans hout hb, hr hwrite hwrite' htarget,
    fun Γ' h => hlo Γ' (hlife Γ' h), fun Γ' h => hfo Γ' (hfrozen Γ' h)⟩

end BorrowCheck.BC

end
