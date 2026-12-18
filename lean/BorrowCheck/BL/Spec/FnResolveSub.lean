module

public import BorrowCheck.BL.Spec.FnCodesOk
public import BorrowCheck.BL.Spec.FnReading
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

set_option linter.unusedSectionVars false

/-! BC's subtyping in mode `fnptr` between well-formed types is carried by resolving the conditionals outside the
    annotations (both sides at once). -/

namespace BorrowCheck.BC

section ResolveSub
variable {D : DeclCtx} {Δ : TyVarCtx} (s : SymbolicId → Literal.Ty → Literal.Val)

theorem Literal.Val.toType_resolveIte (c : Literal.Val) : (c.toType).resolveIte s = c.toType := by
  cases c <;> simp [Literal.Val.toType, Ty.resolveIte]

theorem Ty.mem_foldl_lifetimes_iff {x : Lifetime} :
    ∀ (l : List Ty) (acc : Finset Lifetime),
      x ∈ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ↔ x ∈ acc ∨ ∃ τ ∈ l, x ∈ τ.lifetimes := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih => intro acc; simp [List.foldl_cons, ih, or_assoc]

theorem Ty.lifetimes_resolveIte : ∀ τ : Ty, ∀ x, x ∈ (τ.resolveIte s).lifetimes → x ∈ τ.lifetimes := by
  apply Ty.induct
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ x hx; simp only [Ty.resolveIte] at hx
    simp only [Ty.lifetimes, Finset.mem_union]
    split at hx
    · exact .inl (ih₁ x hx)
    · exact .inr (ih₂ x hx)
  case tuple =>
    intro τs ih x hx
    simp only [Ty.resolveIte, Ty.lifetimes, Ty.mem_foldl_lifetimes_iff, List.mem_map] at hx ⊢
    obtain h | ⟨_, ⟨τ, hτ, rfl⟩, hx⟩ := hx
    · simp at h
    · exact .inr ⟨τ, hτ, ih τ hτ x hx⟩
  case adt =>
    intro _ _ τs ih x hx
    simp only [Ty.resolveIte, Ty.lifetimes, Finset.mem_union, Ty.mem_foldl_lifetimes_iff, List.mem_map] at hx ⊢
    rcases hx with h | h | ⟨_, ⟨τ, hτ, rfl⟩, hx⟩
    · exact .inl h
    · simp at h
    · exact .inr (.inr ⟨τ, hτ, ih τ hτ x hx⟩)
  case cons =>
    intro _ _ _ υs _ ih x hx
    simp only [Ty.resolveIte, Ty.lifetimes, Ty.mem_foldl_lifetimes_iff, List.mem_map] at hx ⊢
    obtain h | ⟨_, ⟨τ, hτ, rfl⟩, hx⟩ := hx
    · simp at h
    · exact .inr ⟨τ, hτ, ih τ hτ x hx⟩
  case fnPtr =>
    intro _ _ τs τ ihs ih x hx
    simp only [Ty.resolveIte, Ty.lifetimes, Finset.mem_union, Ty.mem_foldl_lifetimes_iff, List.mem_map] at hx ⊢
    rcases hx with (h | h | ⟨_, ⟨τ', hτ', rfl⟩, hx⟩) | hx
    · exact .inl (.inl h)
    · simp at h
    · exact .inl (.inr (.inr ⟨τ', hτ', ihs τ' hτ' x hx⟩))
    · exact .inr (ih x hx)
  case variants =>
    intro _ _ V _ ihV x hx
    rw [Ty.resolveIte_variants, Ty.mem_lifetimes_variants] at hx
    obtain ⟨υs', hυs', υ', hυ', hx⟩ := hx
    obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, ihV υs hυs υ hυ x hx⟩
  all_goals (intros; simp only [Ty.resolveIte, Ty.lifetimes, Finset.mem_union] at *; aesop)

theorem Ty.resolveIte_resolveIte : ∀ τ : Ty, (τ.resolveIte s).resolveIte s = τ.resolveIte s := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.resolveIte]; split <;> assumption
  case tuple =>
    intro τs ih; simp only [Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt =>
    intro _ _ τs ih; simp only [Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih
  case cons =>
    intro _ _ τs υs _ ih₂; simp only [Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.resolveIte, List.map_map, ih]; congr 1; exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.resolveIte_variants, Ty.resolveIte_variants, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)
  all_goals intros; simp_all [Ty.resolveIte]

theorem Ty.resolveIte_shiftLft : ∀ (τ : Ty) (c : Nat), (τ.shiftLft c).resolveIte s = (τ.resolveIte s).shiftLft c := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂ c; simp only [Ty.shiftLft, Ty.resolveIte, ih₁, ih₂]; split <;> rfl
  case tuple =>
    intro τs ih c; simp only [Ty.shiftLft, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h c
  case adt =>
    intro _ _ τs ih c; simp only [Ty.shiftLft, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h c
  case cons =>
    intro _ _ τs υs _ ih₂ c; simp only [Ty.shiftLft, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih₂ τ h c
  case fnPtr =>
    intro _ _ τs τ ihs ih c; simp only [Ty.shiftLft, Ty.resolveIte, List.map_map, ih]; congr 1
    exact List.map_congr_left fun τ h => ihs τ h (c + 1)
  case variants =>
    intro _ _ V _ ihV c
    rw [Ty.shiftLft_variants, Ty.resolveIte_variants, Ty.resolveIte_variants, Ty.shiftLft_variants,
      Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ c
  all_goals intros; simp_all [Ty.shiftLft, Ty.resolveIte]

/-- A symbol-free type at images without conditionals has none. -/
theorem Ty.resolveIte_subst_fix : ∀ τ : Ty, ∀ σ : Subst, τ.symbolicIds = ∅ →
    (∀ a, (σ.tyVars a).resolveIte s = σ.tyVars a) → (τ.subst σ).resolveIte s = τ.subst σ := by
  apply Ty.induct
  case lit => intros; simp [Ty.subst, Ty.resolveIte]
  case var => intro a σ _ hσ; simp only [Ty.subst]; exact hσ a
  case symbolic => intros; simp_all [Ty.symbolicIds]
  case ifThenElse => intros; simp_all [Ty.symbolicIds]
  case bot => intros; simp [Ty.subst, Ty.resolveIte]
  case mutBorrow =>
    intro _ _ _ ih₁ ih₂ σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.subst, Ty.resolveIte, ih₁ σ hs.1 hσ, ih₂ σ hs.2 hσ]
  case mutLoan | shrBorrow | shrLoan =>
    intro _ _ ih σ hs hσ; simp only [Ty.symbolicIds] at hs; simp only [Ty.subst, Ty.resolveIte, ih σ hs hσ]
  case box => intro _ ih σ hs hσ; simp only [Ty.symbolicIds] at hs; simp only [Ty.subst, Ty.resolveIte, ih σ hs hσ]
  case resBorrow =>
    intro _ _ _ _ ih₁ ih₂ σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.subst, Ty.resolveIte, ih₁ σ hs.1 hσ, ih₂ σ hs.2 hσ]
  case resLoan =>
    intro _ _ _ _ _ ih₁ ih₂ ih₃ σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.subst, Ty.resolveIte, ih₁ σ hs.1.1 hσ, ih₂ σ hs.1.2 hσ, ih₃ σ hs.2 hσ]
  case tuple =>
    intro τs ih σ hs hσ; simp only [Ty.symbolicIds] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty τs ∅).1 hs).2
    simp only [Ty.subst, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h σ (hs' τ h) hσ
  case adt =>
    intro _ _ τs ih σ hs hσ; simp only [Ty.symbolicIds] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty τs ∅).1 hs).2
    simp only [Ty.subst, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h σ (hs' τ h) hσ
  case cons =>
    intro _ _ τs υs _ ih σ hs hσ; simp only [Ty.symbolicIds] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty υs ∅).1 hs).2
    simp only [Ty.subst, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h σ (hs' τ h) hσ
  case fnPtr =>
    intro _ _ τs τ ihs ih σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty τs ∅).1 hs.1).2
    have hσ' : ∀ a, (σ.shift.tyVars a).resolveIte s = σ.shift.tyVars a := fun a => by
      simp only [Subst.shift, Ty.resolveIte_shiftLft, hσ a]
    simp only [Ty.subst, Ty.resolveIte, List.map_map, ih σ.shift hs.2 hσ']; congr 1
    exact List.map_congr_left fun τ' h => ihs τ' h σ.shift (hs' τ' h) hσ'
  case variants =>
    intro T τs V _ ihV σ hs hσ
    rw [Ty.subst_variants, Ty.resolveIte_variants, Variants.map_optMap_map]
    congr 1
    refine Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ?_
    have hsυ : υ.symbolicIds = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have : x ∈ (Ty.variants T τs V).symbolicIds := Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩
      simp [hs] at this
    exact ihV υs hυs υ hυ σ hsυ hσ

theorem TypeDecl.substParams_map_resolveIte (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty)
    (a : String) : (T_d.substParams αs (τs.map (Ty.resolveIte s))).tyVars a =
      ((T_d.substParams αs τs).tyVars a).resolveIte s := by
  simp only [TypeDecl.substParams, Subst.ofParams]
  split
  · rename_i j _
    by_cases hj : j < τs.length
    · simp [List.getElem?_eq_getElem hj]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj), Ty.resolveIte]
  · simp [Ty.resolveIte]

theorem TypeDecl.Consistent.symbolicIds {T_d : TypeDecl} (h : T_d.Consistent) :
    ∀ C ∈ T_d.constructors, ∀ τ ∈ C.types, τ.symbolicIds = ∅ := h.2.2.2.2.2.2.2.2.2.2

/-- A declared field at arguments and at the arguments without conditionals: layout-equivalent once the
    conditionals of the first are resolved. -/
theorem TypeDecl.field_resolveIte_le (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {n : Nat} (hn : n < T_d.constructors.length) {F : Ty} (hF : F ∈ (T_d.ctor n).types)
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hX : (F.subst (T_d.substParams αs τs)).WellFormed D Δ)
    (hY : (F.subst (T_d.substParams αs (τs.map (Ty.resolveIte s)))).WellFormed D Δ)
    (m : SubtypeMode) (Γ : LftCtx) (Α : LftSet) :
    SubtypeM D Δ Γ Α m ((F.subst (T_d.substParams αs τs)).resolveIte s)
        (F.subst (T_d.substParams αs (τs.map (Ty.resolveIte s)))) ∧
      SubtypeM D Δ Γ Α m (F.subst (T_d.substParams αs (τs.map (Ty.resolveIte s))))
        ((F.subst (T_d.substParams αs τs)).resolveIte s) := by
  obtain ⟨hcons, -⟩ := hD.typeDecl hd
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    rw [← (show T_d.constructors[n] = T_d.ctor n by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn])]
    exact List.getElem_mem hn
  have hsym : F.symbolicIds = ∅ := hcons.symbolicIds _ hmem _ hF
  have hfix : ∀ a, ((T_d.substParams αs (τs.map (Ty.resolveIte s))).tyVars a).resolveIte s =
      (T_d.substParams αs (τs.map (Ty.resolveIte s))).tyVars a := fun a => by
    rw [TypeDecl.substParams_map_resolveIte, Ty.resolveIte_resolveIte]
  have hwX := Ty.WellFormed.resolveIte s hX
  have hLE : Ty.LayoutEquivalent D ((F.subst (T_d.substParams αs τs)).resolveIte s)
      (F.subst (T_d.substParams αs (τs.map (Ty.resolveIte s)))) := by
    refine Ty.layoutEquivalent_of_code (d := s) hD _ _ _ (Nat.lt_succ_self _) hwX hY
      (Ty.resolveIte_resolveIte s _) (Ty.resolveIte_subst_fix s F _ hsym hfix) ?_ ?_
    · rw [Ty.resolve_resolveIte, Ty.resolve_subst, Ty.resolve_subst]
      congr 1
      simp only [Subst.resolve]
      congr 1
      funext a
      rw [TypeDecl.substParams_map_resolveIte, Ty.resolve_resolveIte]
    · rw [hX.formed.shape_resolveIte]
      refine Ty.shape_subst_congr F _ _ fun a => ?_
      rw [TypeDecl.substParams_map_resolveIte]
      simp only [TypeDecl.substParams, Subst.ofParams]
      split
      · rename_i j _
        by_cases hj : j < τs.length
        · simp only [List.getElem?_eq_getElem hj, Option.getD_some]
          exact ((hτs _ (List.getElem_mem hj)).formed.shape_resolveIte s).symm
        · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj), Ty.resolveIte]
      · simp [Ty.resolveIte]
  exact hLE.subtypeRecCS hD m Δ Γ Α hwX.closed hY.closed hwX.toL hY.toL

theorem SubtypeM.resolveIte_fnptr (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {a b : Ty}
    (h : SubtypeM D Δ Γ Α m a b) : m = .fnptr → a.WellFormed D Δ → b.WellFormed D Δ →
      SubtypeM D Δ Γ Α m (a.resolveIte s) (b.resolveIte s) := by
  refine SubtypeM.rec (motive_1 := fun Γ Α m a b _ => m = .fnptr → a.WellFormed D Δ → b.WellFormed D Δ →
      SubtypeM D Δ Γ Α m (a.resolveIte s) (b.resolveIte s))
    (motive_2 := fun Γ m v a b _ => m = .fnptr → a.WellFormed D Δ → b.WellFormed D Δ →
      SubtypeMV D Δ Γ m v (a.resolveIte s) (b.resolveIte s))
    (motive_3 := fun _ _ _ _ _ => True)
    ?s_refl ?s_trans ?s_literalValue ?s_mutBorrow ?s_shrBorrow ?s_resBorrow ?s_resBorrowActivate ?s_resBorrowRight ?s_mutLoan ?s_shrLoan ?s_shrLoanSubsumed ?s_resLoan ?s_resLoanActivate ?s_resLoanDeadRight ?s_box ?s_bot ?s_mutBorrowDeadRight ?s_shrBorrowDeadRight ?s_mutLoanDeadLeft ?s_mutLoanRightForget ?s_mutLoanRight ?s_shrLoanDeadLeft ?s_shrLoanRight ?s_tuple ?s_adt ?s_cons ?s_consAdt ?s_adtStruct ?s_fnPtr ?s_symbolicElim ?s_symbolicSubtype ?s_ifThenElse ?s_variants ?s_consVariants ?s_variantsCons ?s_variantsAdt ?s_sharedBot ?s_sharedMutBorrowDeadRight ?s_sharedShrBorrowDeadRight ?s_sharedMutLoanRight ?s_sharedShrLoanLeft ?s_sharedResLoan ?s_sharedResLoanActivate ?v_covariant ?v_contravariant ?v_invariant ?f_subtype ?f_var ?f_box ?f_lit ?f_bot ?f_fnPtr ?f_tuple ?f_mutBorrow ?f_shrBorrow ?f_resBorrow ?f_mutLoan ?f_shrLoan ?f_resLoan ?f_adt ?f_cons ?f_struct ?f_symbolic ?f_ifThenElse ?f_variants h
  case s_refl => intro _ _ _ _ _ _ _; exact .refl
  case s_trans =>
    intro _ _ _ _ _ _ p0 _ ih0 ih1 hm ha hb
    have h1 := p0.wf_fwd hD ha
    exact .trans (ih0 hm ha h1) (ih1 hm h1 hb)
  case s_literalValue =>
    intro _ _ _ _ _ c p0 p1 _ _ _; subst p0 p1
    simp only [Ty.resolveIte]
    rw [Literal.Val.toType_resolveIte]; exact .literalValue rfl rfl
  case s_mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 _ _ ih3 ih4 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    have ha' := Ty.WellFormed.mutBorrow_iff.1 ha; have hb' := Ty.WellFormed.mutBorrow_iff.1 hb
    exact .mutBorrow rfl rfl p2 (ih3 hm hb'.2.1 ha'.2.1) (ih4 hm ha'.2.2.1 hb'.2.2.1)
  case s_shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 _ ih3 hm ha hb; subst p0 p1 hm
    simp only [Ty.resolveIte]
    exact .shrBorrow rfl rfl p2 (ih3 rfl (Ty.WellFormed.shrBorrow_iff.1 ha).1 (Ty.WellFormed.shrBorrow_iff.1 hb).1)
  case s_resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 _ _ ih4 ih5 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    have ha' := Ty.WellFormed.resBorrow_iff.1 ha; have hb' := Ty.WellFormed.resBorrow_iff.1 hb
    exact .resBorrow rfl rfl p2 p3 (ih4 hm ha'.2.1 hb'.2.1) (ih5 hm hb'.2.2.1 ha'.2.2.1)
  case s_resBorrowActivate => intro _ _ _ _ _ _ _ _ _ _ _ p2 _ hm _ _; exact absurd hm p2
  case s_resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 _ _ _; subst p0 p1; simp only [Ty.resolveIte]; exact .resBorrowRight rfl rfl
  case s_mutLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 _ ih3 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    exact .mutLoan rfl rfl p2 (ih3 hm (Ty.WellFormed.mutLoan_iff.1 ha).1 (Ty.WellFormed.mutLoan_iff.1 hb).1)
  case s_shrLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 _ ih3 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    exact .shrLoan rfl rfl p2 (ih3 hm (Ty.WellFormed.shrLoan_iff.1 ha).1 (Ty.WellFormed.shrLoan_iff.1 hb).1)
  case s_shrLoanSubsumed => intro _ _ _ _ _ _ _ _ _ p1 _ _ _ _ hm _ _; exact absurd hm p1
  case s_resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 _ _ _ ih4 ih5 ih6 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    have ha' := Ty.WellFormed.resLoan_iff.1 ha; have hb' := Ty.WellFormed.resLoan_iff.1 hb
    exact .resLoan rfl rfl p2 p3 (ih4 hm hb'.2.2.1 ha'.2.2.1) (ih5 hm ha'.2.2.2.1 hb'.2.2.2.1)
      (ih6 hm ha'.2.2.2.2.1 hb'.2.2.2.2.1)
  case s_resLoanActivate => intro _ _ _ _ _ _ _ _ _ _ _ _ p2 _ _ _ _ hm _ _; exact absurd hm p2
  case s_resLoanDeadRight => intro _ _ _ _ _ _ _ _ _ _ _ _ p2 _ _ _ hm _ _; exact absurd hm p2
  case s_box =>
    intro _ _ _ _ _ _ _ p0 p1 _ ih2 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    exact .box rfl rfl (ih2 hm (Ty.WellFormed.box_iff.1 ha) (Ty.WellFormed.box_iff.1 hb))
  case s_bot =>
    intro _ _ _ _ _ _ e hfo c hf _ hm _ _
    obtain ⟨τ'', rfl⟩ := hf hm
    subst e
    simp only [Ty.resolveIte]
    exact .bot rfl hfo c fun _ => ⟨_, rfl⟩
  case s_mutBorrowDeadRight => intro _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ hm _ _; exact absurd hm hne
  case s_shrBorrowDeadRight => intro _ _ _ _ _ _ _ _ hne _ _ _ _ hm _ _; exact absurd hm hne
  case s_mutLoanDeadLeft => intro _ _ _ _ _ _ _ _ p1 _ _ _ hm _ _; exact absurd hm p1
  case s_mutLoanRightForget => intro _ _ _ _ _ _ _ _ hne _ _ _ _ hm _ _; exact absurd hm hne
  case s_mutLoanRight =>
    intro _ _ _ _ _ _ _ p0 _ ih1 hm ha hb; subst p0
    simp only [Ty.resolveIte]
    exact .mutLoanRight rfl (ih1 hm ha (Ty.WellFormed.mutLoan_iff.1 hb).1)
  case s_shrLoanDeadLeft => intro _ _ _ _ _ _ _ _ p1 _ _ _ hm _ _; exact absurd hm p1
  case s_shrLoanRight =>
    intro _ _ _ _ _ _ _ p0 _ ih1 hm ha hb; subst p0
    simp only [Ty.resolveIte]
    exact .shrLoanRight rfl (ih1 hm ha (Ty.WellFormed.shrLoan_iff.1 hb).1)
  case s_tuple =>
    intro _ _ _ _ _ τs τs' p0 p1 p2 _ ih3 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    have ha' := Ty.WellFormed.tuple_iff.1 ha; have hb' := Ty.WellFormed.tuple_iff.1 hb
    exact .tuple rfl rfl (by simpa using p2) fun i hi => by
      have hi' : i < τs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih3 i hi' hm (ha' _ (List.getElem_mem _)) (hb' _ (List.getElem_mem _))
  case s_adt =>
    intro _ _ _ _ _ T T_d αs αs' τs τs' p0 p1 p2 p3 p4 p5 _ ih6 hm ha hb; subst p0 p1 hm
    simp only [Ty.resolveIte]
    have ha' := (Ty.WellFormed.adt_iff.1 ha).2.1; have hb' := (Ty.WellFormed.adt_iff.1 hb).2.1
    exact .adt rfl rfl p2 p3 (by simpa using p4) p5 fun j hj => by
      have hj' : j < τs.length := by simpa using hj
      simp only [List.getElem_map]
      exact ih6 j hj' (TypeDecl.adtMode_fnptr _ _) (ha' _ (List.getElem_mem _)) (hb' _ (List.getElem_mem _))
  case s_cons =>
    intro _ _ _ _ _ _ _ τs τs' υs υs' p0 p1 p2 p3 p4 _ ih5 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    have ha' := (Ty.WellFormed.cons_iff.1 ha).2.2; have hb' := (Ty.WellFormed.cons_iff.1 hb).2.2
    exact .cons rfl rfl p2 p3 (by simpa using p4) fun k hk => by
      have hk' : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      exact ih5 k hk' hm (ha' _ (List.getElem_mem _)) (hb' _ (List.getElem_mem _))
  case s_consAdt =>
    intro Γc Αc mc _ _ T T_d n αs' τs τs' υs σ p0 p1 p2 p3 p4 p5 p6 p7 hex p8 p9 p10 ih10 hm ha hb
    subst p0 p1 p8
    have hwυ := (Ty.WellFormed.cons_iff.1 ha).2.2
    have hwτ' := (Ty.WellFormed.adt_iff.1 hb).2.1
    have hbR := Ty.WellFormed.resolveIte s hb
    simp only [Ty.resolveIte] at hbR ⊢
    refine .consAdt rfl rfl p2 p3 (by simpa using p4) (by simpa using p5) (fun j hj => ?_) p7 hex rfl
      (by simpa using p9) (fun k hk => ?_)
    · have hj' : j < τs'.length := p4 ▸ hj
      have hw := hwτ' _ (List.getElem_mem hj')
      simp only [List.getElem_map]
      exact (p6 j hj).trans (Compat.ofShape hw (Ty.WellFormed.resolveIte s hw) (hw.formed.shape_resolveIte s).symm)
    · have hk' : k < υs.length := by simpa using hk
      have hk2 : k < (T_d.ctor n).fields.length := p9 ▸ hk'
      have hwk := hwυ _ (List.getElem_mem hk')
      have hsk := p10 k hk'
      have hwf := hsk.wf_fwd hD hwk
      have hF : ((T_d.ctor n).fields[k] : Ty) ∈ (T_d.ctor n).types := by
        simp only [Constructor.types]; exact List.mem_map_of_mem (List.getElem_mem hk2)
      have hk3 : k < (T_d.fieldTypes n αs' (τs'.map (Ty.resolveIte s))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk2
      have hY := TypeDecl.fieldTypes_wellFormed hD p2 hbR k hk3
      simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hY
      have L := TypeDecl.field_resolveIte_le s hD p2 p7 hF hwτ' hwf hY mc Γc Αc
      simp only [List.getElem_map]
      exact .trans (ih10 k hk' hm hwk hwf) L.1
  case s_adtStruct =>
    intro Γc Αc mc _ _ T T_d αs τs τs' υs σ p0 p1 p2 p3 p4 hex p5 p6 p7 p8 p9 p10 ih10 hm ha hb
    subst p0 p1 p8
    have hwυ := (Ty.WellFormed.cons_iff.1 hb).2.2
    have hwτ := (Ty.WellFormed.adt_iff.1 ha).2.1
    have haR := Ty.WellFormed.resolveIte s ha
    simp only [Ty.resolveIte] at haR ⊢
    have hn : 0 < T_d.constructors.length := by omega
    refine .adtStruct rfl rfl p2 p3 p4 hex (by simpa using p5) p6 (fun j hj => ?_) rfl (by simpa using p9)
      (fun k hk => ?_)
    · have hj' : j < τs.length := by simpa using hj
      have hw := hwτ _ (List.getElem_mem hj')
      simp only [List.getElem_map]
      exact (Compat.ofShape (Ty.WellFormed.resolveIte s hw) hw (hw.formed.shape_resolveIte s)).trans (p7 j hj')
    · have hk' : k < υs.length := by simpa using hk
      have hk2 : k < (T_d.ctor 0).fields.length := p9 ▸ hk'
      have hwk := hwυ _ (List.getElem_mem hk')
      have hsk := p10 k hk'
      have hwf := hsk.wf_bwd hD hwk
      have hF : ((T_d.ctor 0).fields[k] : Ty) ∈ (T_d.ctor 0).types := by
        simp only [Constructor.types]; exact List.mem_map_of_mem (List.getElem_mem hk2)
      have hk3 : k < (T_d.fieldTypes 0 αs (τs.map (Ty.resolveIte s))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk2
      have hY := TypeDecl.fieldTypes_wellFormed hD p2 haR k hk3
      simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hY
      have L := TypeDecl.field_resolveIte_le s hD p2 hn hF hwτ hwf hY mc Γc Αc
      simp only [List.getElem_map]
      exact .trans L.2 (ih10 k hk' hm hwf hwk)
  case s_fnPtr =>
    intro Γ Γ' Γ'' Γ''' Α m τ_fn τ'_fn γ δ n n' C C' C_o C'_o τs τs' τ τ' βs ιs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
      p10 p11 p12 p13 _ _ ih14 ih15 _ ha hb
    have hR := Ty.lifetimes_resolveIte s τ_fn
    have hR' := Ty.lifetimes_resolveIte s τ'_fn
    have sub3 : ∀ X : Finset Lifetime, X ∪ (τ_fn.resolveIte s).lifetimes ∪ (τ'_fn.resolveIte s).lifetimes ⊆
        X ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes := fun X x hx => by
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | h
      exacts [.inl (.inl h), .inl (.inr (hR x h)), .inr (hR' x h)]
    have hrd : Ty.replaceDead Γ γ (τ_fn.resolveIte s) = .fnPtr n C (τs.map (Ty.resolveIte s)) (τ.resolveIte s) := by
      have e := congrArg (Ty.resolveIte s) p2
      simp only [Ty.replaceDead] at e ⊢
      rw [← Ty.resolveIte_mapOptLifetimes, e]; simp only [Ty.resolveIte]
    have hrd' : Ty.replaceDead Γ γ (τ'_fn.resolveIte s) =
        .fnPtr n' C' (τs'.map (Ty.resolveIte s)) (τ'.resolveIte s) := by
      have e := congrArg (Ty.resolveIte s) p3
      simp only [Ty.replaceDead] at e ⊢
      rw [← Ty.resolveIte_mapOptLifetimes, e]; simp only [Ty.resolveIte]
    have hwr : (Ty.fnPtr n C τs τ).WellFormed D Δ := by
      rw [← p2]; exact Ty.wellFormed_mapOptLifetimes hD _ ha
    have hwr' : (Ty.fnPtr n' C' τs' τ').WellFormed D Δ := by
      rw [← p3]; exact Ty.wellFormed_mapOptLifetimes hD _ hb
    have A := Ty.WellFormed.fnPtr_at hD hwr p10
    have B := Ty.WellFormed.fnPtr_at hD hwr' p5.1
    refine .fnPtr (fun h => p0 (sub3 _ h)) p1 hrd hrd' (by simpa using p4)
      ⟨p5.1, p5.2.1, Finset.subset_empty.1 (by rw [← p5.2.2]; exact Finset.inter_subset_inter_left (sub3 _))⟩
      p6 p7 (fun h => p8 (sub3 _ h)) p9 p10 p11 p12 p13 (fun k hk => ?_) ?_
    · have hk' : k < τs.length := by simpa using hk
      have hk'' : k < τs'.length := p4 ▸ hk'
      simp only [List.getElem_map, ← Ty.resolveIte_open]
      exact ih14 k hk' rfl (B.2.1 _ (List.getElem_mem hk'')) (A.2.1 _ (List.getElem_mem hk'))
    · rw [← Ty.resolveIte_open, ← Ty.resolveIte_open]
      exact ih15 rfl A.2.2 B.2.2
  case s_symbolicElim => intro _ _ _ _ _ _ _ _ _ p2 hm _ _; exact absurd hm p2
  case s_symbolicSubtype => intro _ _ _ _ _ _ _ _ _ _ p2 _ _ hm _ _; exact absurd hm p2
  case s_ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ s₀ p0 p1 _ _ ih2 ih3 hm ha hb; subst p0 p1
    simp only [Ty.resolveIte]
    have ha' := Ty.WellFormed.ifThenElse_iff.1 ha; have hb' := Ty.WellFormed.ifThenElse_iff.1 hb
    split
    · exact ih2 hm ha'.2.1 hb'.2.1
    · exact ih3 hm ha'.2.2 hb'.2.2
  case s_variants =>
    intro _ _ _ _ _ T T_d τs τs' V V' σ p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ _ hσ
      hlenυ' hcompυ' ih hm ha hb
    subst p0 p1 hσ
    have hwa : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with
      | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw
      | _ => cases ‹_›
    have hwb : ∀ n υs', Variants.lookup V' n = some υs' → ∀ k (hk : k < υs'.length), υs'[k].WellFormed D Δ := by
      cases hb with
      | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw
      | _ => cases ‹_›
    rw [Ty.resolveIte_variants, Ty.resolveIte_variants]
    refine .variants rfl rfl hd hlenτ harity hcompτ (by simpa using hVlen) (by simpa using hV'len)
      (fun n hn => by
        rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hsub n hn)
      (fun n υs₁ υs₂ ⟨h₁, h₂⟩ => by
        obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
        obtain ⟨υs', hn', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        simpa using hlenυ n υs υs' ⟨hn, hn'⟩)
      (fun n υs₁ υs₂ ⟨h₁, h₂⟩ k hk₁ hk₂ => by
        obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
        obtain ⟨υs', hn', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        have hk : k < υs.length := by simpa using hk₁
        have hk' : k < υs'.length := by simpa using hk₂
        simp only [List.getElem_map]
        exact ih n υs υs' ⟨hn, hn'⟩ k hk hk' hm (hwa n υs hn k hk) (hwb n υs' hn' k hk'))
      rfl
      (fun n υs₂ ⟨h₁, h₂⟩ => by
        obtain ⟨υs', hn', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        simpa using hlenυ' n υs' ⟨Variants.lookup_map_optMap_eq_none.mp h₁, hn'⟩)
      (fun n υs₂ ⟨h₁, h₂⟩ k hk₂ hkf => by
        obtain ⟨υs', hn', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        have hk' : k < υs'.length := by simpa using hk₂
        have hwk := hwb n υs' hn' k hk'
        simp only [List.getElem_map]
        exact (hcompυ' n υs' ⟨Variants.lookup_map_optMap_eq_none.mp h₁, hn'⟩ k hk' hkf).trans
          (Compat.ofShape hwk (Ty.WellFormed.resolveIte s hwk) (hwk.formed.shape_resolveIte s).symm))
  case s_consVariants =>
    intro _ _ _ _ _ T T_d n τs υs V p0 p1 hd hVlen hn hnone _ _ _
    subst p0 p1
    rw [Ty.resolveIte_variants]
    simp only [Ty.resolveIte]
    exact .consVariants rfl rfl hd (by simpa using hVlen)
      (Variants.lookup_map_optMap_eq_some.mpr ⟨υs, hn, rfl⟩)
      (fun n' hne => Variants.lookup_map_optMap_eq_none.mpr (hnone n' hne))
  case s_variantsCons =>
    intro _ _ _ _ _ T T_d n τs τs' υs υs' V p0 p1 hd hVlen hlenτ hcompτ hn hnone hlenυ _ ih hm ha hb
    subst p0 p1
    have hwa : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with
      | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw n υs hn
      | _ => cases ‹_›
    have hwb := (Ty.WellFormed.cons_iff.1 hb).2.2
    rw [Ty.resolveIte_variants]
    simp only [Ty.resolveIte]
    refine .variantsCons rfl rfl hd (by simpa using hVlen) hlenτ hcompτ
      (Variants.lookup_map_optMap_eq_some.mpr ⟨υs, hn, rfl⟩)
      (fun n' hne => Variants.lookup_map_optMap_eq_none.mpr (hnone n' hne))
      (by simpa using hlenυ) (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    have hk' : k < υs'.length := hlenυ ▸ hk₀
    simp only [List.getElem_map]
    exact ih k hk₀ hm (hwa k hk₀) (hwb _ (List.getElem_mem hk'))
  case s_variantsAdt =>
    intro Γc Αc mc _ _ T T_d αs' τs τs' V σ p0 p1 hd hα hlenτ harity hcompτ hVlen hex hσ hlenυ hsubυ ih hm ha hb
    subst p0 p1 hσ
    have hwa : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with
      | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw
      | _ => cases ‹_›
    have hwτ' := (Ty.WellFormed.adt_iff.1 hb).2.1
    have hbR := Ty.WellFormed.resolveIte s hb
    rw [Ty.resolveIte_variants]
    simp only [Ty.resolveIte] at hbR ⊢
    refine .variantsAdt rfl rfl hd hα (by simpa using hlenτ) (by simpa using harity) (fun j hj => ?_)
      (by simpa using hVlen) (fun n υs₁ h₁ => by
        obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
        exact hex n υs hn) rfl (fun n υs₁ h₁ => ?_) (fun n υs₁ h₁ k hk₁ hkf => ?_)
    · have hj' : j < τs'.length := hlenτ ▸ hj
      have hw := hwτ' _ (List.getElem_mem hj')
      simp only [List.getElem_map]
      exact (hcompτ j hj).trans (Compat.ofShape hw (Ty.WellFormed.resolveIte s hw) (hw.formed.shape_resolveIte s).symm)
    · obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
      simpa using hlenυ n υs hn
    · obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
      have hk : k < υs.length := by simpa using hk₁
      have hnlt : n < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hn
      have hwk := hwa n υs hn k hk
      have hsk := hsubυ n υs hn k hk hkf
      have hwf := hsk.wf_fwd hD hwk
      have hF : ((T_d.ctor n).fields[k] : Ty) ∈ (T_d.ctor n).types := by
        simp only [Constructor.types]; exact List.mem_map_of_mem (List.getElem_mem hkf)
      have hk3 : k < (T_d.fieldTypes n αs' (τs'.map (Ty.resolveIte s))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hkf
      have hY := TypeDecl.fieldTypes_wellFormed hD hd hbR k hk3
      simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hY
      have L := TypeDecl.field_resolveIte_le s hD hd hnlt hF hwτ' hwf hY mc Γc Αc
      simp only [List.getElem_map]
      exact .trans (ih n υs hn k hk hkf hm hwk hwf) L.1
  case s_sharedBot => intro _ _ _ _ _ _ p0 _ _ hm _ _; rw [hm] at p0; cases p0
  case s_sharedMutBorrowDeadRight => intro _ _ _ _ _ _ _ _ p0 _ _ _ hm _ _; rw [hm] at p0; cases p0
  case s_sharedShrBorrowDeadRight => intro _ _ _ _ _ _ _ p0 _ _ _ hm _ _; rw [hm] at p0; cases p0
  case s_sharedMutLoanRight => intro _ _ _ _ _ _ _ p0 _ _ _ hm _ _; rw [hm] at p0; cases p0
  case s_sharedShrLoanLeft => intro _ _ _ _ _ _ _ p0 _ _ _ hm _ _; rw [hm] at p0; cases p0
  case s_sharedResLoan => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 _ _ _ _ _ _ _ _ _ hm _ _; rw [hm] at p0; cases p0
  case s_sharedResLoanActivate => intro _ _ _ _ _ _ _ _ _ _ p0 _ _ _ _ _ hm _ _; rw [hm] at p0; cases p0
  case v_covariant => intro _ _ _ _ _ ih0 hm ha hb; exact .covariant (ih0 hm ha hb)
  case v_contravariant => intro _ _ _ _ _ ih0 hm ha hb; exact .contravariant (ih0 hm hb ha)
  case v_invariant => intro _ _ _ _ _ _ ih0 ih1 hm ha hb; exact .invariant (ih0 hm ha hb) (ih1 hm hb ha)
  all_goals intros; trivial

end ResolveSub

end BorrowCheck.BC
