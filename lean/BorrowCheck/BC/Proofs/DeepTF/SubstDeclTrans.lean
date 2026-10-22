/-
  BorrowCheck.BC.Proofs.DeepTF.SubstDeclTrans — composing an ADT header's
  variance transport onto one side of an arbitrary deep trans-free derivation,
  by structural recursion on that derivation (regular and shared, mutually).

  Deep counterpart of `SubtypeTF.substDeclTrans` (`TransFree.lean`): at a
  `Subtype-FnPtr` or `Subtype-SharedBorrow` partner the recursion continues into
  the (now deep) premises instead of appealing to core transitivity. The shared
  half is new: `SharedSubtype` has primitive transitivity, so the core
  `SharedSubtype.substDeclTrans` never needed it.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Header

@[expose] public section

namespace BorrowCheck.BC

/-- Instantiating a free declared lifetime, written with the `Lifetime` coercion. -/
@[simp] theorem TypeDecl.substLftVar_coe (T_d : TypeDecl) (αs : List (Option LftVar))
    (a : Lifetime) :
    T_d.substLftVar αs (do let x ← some a; pure (LftVar.free x)) = T_d.lftArg αs a :=
  rfl

/-! ### Function pointers under a header -/

/-- The header context, with fresh lifetimes made live, is weakened by an opened
    context. -/
theorem fnPtrHdr_ctx {Γ Γ₀ : LftCtx} (hΓ : Ctx.Le Γ Γ₀) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live) (X : List LftOptConstraint) :
    Ctx.Le (Γ.addLives βs) (Γ₀.extend βs X) :=
  (hΓ.extend hβ []).trans (LftCtx.extend_ctxLe_of_satisfies Γ₀ βs (fun c hc => by simp at hc))

/-- Satisfaction of the instantiated constraints at other arguments, endpoint by
    endpoint. -/
theorem fnPtrHdr_sat {Γ₀ : LftCtx} {T_d : TypeDecl} {βs : List Lifetime}
    {C₀ : List LftVarConstraint} {αa αb : List (Option Lifetime)}
    (hlft : ∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
      LftLe (Γ₀.extend βs (fnCx T_d C₀ βs αb))
          (c.shorter.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αa βs)))
          (c.shorter.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αb βs))) ∧
        LftLe (Γ₀.extend βs (fnCx T_d C₀ βs αb))
          (c.longer.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αb βs)))
          (c.longer.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αa βs)))) :
    (Γ₀.extend βs (fnCx T_d C₀ βs αb)).SatisfiesList (fnCx T_d C₀ βs αa) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  have hsat := LftCtx.extend_satisfies_of_mem Γ₀ βs
    (List.mem_map_of_mem (f := LftOptConstraint.substArgs (T_d.extendLfts βs)
      (T_d.extendArgsOpt αb βs)) hc₀)
  exact .trans (.trans (hlft c₀ hc₀).1 hsat) (hlft c₀ hc₀).2

/-- The components of a declared function pointer, opened at fresh lifetimes, are
    declared types of the extended declaration. -/
theorem WfDeclTy.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {sh : Bool} {p : Variance}
    {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hf : WfDeclTy D sh p T_d (.fnPtr m C₀ fs f₀)) {βs : List Lifetime}
    (hfr : Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes)) :
    (∀ k (hk : k < fs.length),
      WfDeclTy D sh p.reverse (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
    WfDeclTy D sh p (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
    (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
      WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) := by
  obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hf.variance hfr
  obtain ⟨-, hwfs, hwf₀⟩ := Value.WellFormed.fnPtr_at hD hf.wf hfr.1
  have hne := hf.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨-, hτsl, hτl⟩ := Value.allLifetimes_fnPtr_components (n := m) (C := C₀)
    (τs := fs) (τ := f₀)
  have hsc : ∀ x : Value, (∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr m C₀ fs f₀).allLifetimes) →
      ∀ a ∈ (x.openBody (βs.map some)).allLifetimes, a ∈ (T_d.extendLfts βs).boundLifetimes := by
    intro x hx a ha
    rw [TypeDecl.boundLifetimes_extendLfts_iff]
    rcases Value.mem_allLifetimes_openBody ha with h | h
    · exact Or.inl (hf.lftScoped a (hx a h))
    · exact Or.inr h
  have hocso : ∀ x : Value, (x = f₀ ∨ x ∈ fs) →
      (x.openBody (βs.map some)).OutermostCS D (T_d.extendLfts βs).tyVarCtx := by
    rintro x (rfl | hx)
    · exact hwf₀.toCS.outermostCS
    · exact (hwfs x hx).toCS.outermostCS
  refine ⟨fun k hk => ⟨WfVariance.extendLfts _ _ (Nat.lt_succ_self _) (hfs' k hk),
      hwfs _ (List.getElem_mem hk),
      Value.noEmptyLifetime_openLft βs _ 0 (hne.2.1 _ (List.getElem_mem hk)),
      hsc _ (hτsl _ (List.getElem_mem hk)), hocso _ (Or.inr (List.getElem_mem hk))⟩,
    ⟨WfVariance.extendLfts _ _ (Nat.lt_succ_self _) hf₀', hwf₀,
      Value.noEmptyLifetime_openLft βs _ 0 hne.2.2, hsc _ hτl, hocso _ (Or.inl rfl)⟩, hcl', hC'⟩

/-- `WfDeclTy.fnPtr_open` for the regular walk (the guard is inherited). -/
theorem WfDeclTyG.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {G : Nat → Bool} {p : Variance}
    {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hf : WfDeclTyG D G p T_d (.fnPtr m C₀ fs f₀)) {βs : List Lifetime}
    (hfr : Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes)) :
    (∀ k (hk : k < fs.length),
      WfDeclTyG D G p.reverse (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
    WfDeclTyG D G p (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
    (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
      WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) := by
  obtain ⟨hfs, hf₀, hcl, hC⟩ := hf.ty.fnPtr_open hD hfr
  refine ⟨fun k hk => ⟨hfs k hk, fun j hj hm => hf.guard j hj ?_⟩,
    ⟨hf₀, fun j hj hm => hf.guard j hj ?_⟩, hcl, hC⟩
  · rw [Value.openBody, Value.tyvars_openLft_eq] at hm
    simp only [Value.tyvars]
    exact Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hm)
  · rw [Value.openBody, Value.tyvars_openLft_eq] at hm
    simp only [Value.tyvars]
    exact Finset.mem_union_right _ hm

/-- The variance comparison of a lifetime gives its order, covariantly. -/
theorem LftComp.le_of_cov {Γ : LftCtx} {p : Variance} (hp : .covariant ≤ p)
    {a b : Option Lifetime} (h : LftComp Γ p a b) : LftLe Γ b a :=
  LftComp.of_le hp h

/-- The variance comparison of a lifetime gives its order, contravariantly. -/
theorem LftComp.le_of_contra {Γ : LftCtx} {p : Variance} (hp : .contravariant ≤ p)
    {a b : Option Lifetime} (h : LftComp Γ p a b) : LftLe Γ a b :=
  LftComp.of_le hp h

theorem Variance.contra_le_reverse {p : Variance} (hp : .covariant ≤ p) :
    .contravariant ≤ p.reverse := by
  cases p with
  | covariant => exact Variance.le_refl
  | contravariant => exact absurd hp Variance.covariant_not_le_contravariant
  | invariant => exact Variance.le_invariant

theorem Variance.cov_le_reverse {p : Variance} (hp : .contravariant ≤ p) :
    .covariant ≤ p.reverse := by
  cases p with
  | covariant => exact absurd hp Variance.contravariant_not_le_covariant
  | contravariant => exact Variance.le_refl
  | invariant => exact Variance.le_invariant


/-- Satisfaction of instantiated constraints from their instantiation at other
    arguments, endpoint by endpoint. -/
theorem fnPtrHdr_sat' {X : LftCtx} {T_d : TypeDecl} {βs : List Lifetime}
    {C₀ : List LftVarConstraint} {αa αb : List (Option Lifetime)}
    (hsat : X.SatisfiesList (fnCx T_d C₀ βs αb))
    (hlft : ∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
      LftLe X (c.shorter.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αa βs)))
          (c.shorter.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αb βs))) ∧
        LftLe X (c.longer.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αb βs)))
          (c.longer.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αa βs)))) :
    X.SatisfiesList (fnCx T_d C₀ βs αa) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact .trans (.trans (hlft c₀ hc₀).1 (hsat _ (List.mem_map_of_mem hc₀))) (hlft c₀ hc₀).2

/-- `WfDeclTy.fnPtr_open` for the shared walk. -/
theorem WfDeclTyS.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {p : Variance}
    {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hf : WfDeclTyS D p T_d (.fnPtr m C₀ fs f₀)) {βs : List Lifetime}
    (hfr : Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes)) :
    (∀ k (hk : k < fs.length),
      WfDeclTyS D p.reverse (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
    WfDeclTyS D p (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
    (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
      WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) := by
  obtain ⟨hfs, hf₀, hcl, hC⟩ := hf.ty.fnPtr_open hD hfr
  exact ⟨fun k hk => ⟨hfs k hk⟩, ⟨hf₀⟩, hcl, hC⟩

set_option maxHeartbeats 4000000 in
mutual

theorem SubtypeDTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G)
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} :
    SubtypeDTF D Δ Γ₀ Α v₀ w₀ →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyG D G p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         v₀.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         SubtypeDTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         v₀.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         SubtypeDTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w₀.Closed →
         SubtypeDTF D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w₀.Closed →
         SubtypeDTF D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)
  | @SubtypeDTF.fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      /- GAMMA-TODO(R4-replace): open. The statement is not refuted for well-formed inputs
         (the Session-17 instance has a non-`callable` argument, excluded by the header's
         `SubstWfOkC`). The premises of the new FnPtr rule are at `(Γ'.freshBelow γ).extend β⃗ …`
         on the replaced components, i.e. the instantiation at the replaced arguments
         (`Value.substDecl_mapOpt_repl`, in `T_d` extended by the other free lifetimes); the
         recursion needs the header `SubstHdrD` for those arguments there. Its `wf`/`lft`/`tyV`/
         `styV` parts transport (`SubstWfOkC.mapOpt`, `LftComp.replaceDead`,
         `{Subtype,Shared}VDTF.replaceDead` at the `Callable` variables), but its composition
         fields (`post`, `pre`, `spost`, … : composing with the argument comparisons at every
         weakening) do not: they come from the cut induction (`SubstHdrD.of_smaller`,
         `CutPrelude.lean`) at the original arguments. Missing: a height-preserving
         `replaceDead` on `SubtypeDTFH`/`SharedDTFH` and header fields for the replaced
         arguments built by `SubstHdrD.of_smaller` (reports/gamma-wp3.md, Session 29). -/
      sorry
  | @SubtypeDTF.symbolicLeft _ _ Γ' Α v w s l he hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .symbolicLeft he hs
      refine ⟨fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).1 hp hw (by lcv_close) (by lcv_close)),
        fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).2.1 hp hw (by lcv_close) (by lcv_close)), ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.varTrans hΓ hf d).2.2
      | symbolic s' l' => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.literalValue _ _ Γ' Α v w lit he₀ he₁ => by
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .literalValue he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d⟩
      | symbolic s l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.symbolicElim _ _ Γ' Α v w s l he₀ he₁ => by
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .symbolicElim he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l' =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            (fun _ he => by cases he), (fun _ he => by cases he)⟩
      | symbolic s' l' => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.symbolicSubtype _ _ Γ' Α v w s l l' he₀ he₁ hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .symbolicSubtype he₀ he₁ hs
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l'' => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.ifThenElse _ _ Γ' Α v w τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ hs₀ hs₁ => by
      have ih₀ := SubtypeDTF.substDeclTrans hD hdr hs₀
      have ih₁ := SubtypeDTF.substDeclTrans hD hdr hs₁
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .ifThenElse he₀ he₁ hs₀ hs₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.resLoanLeft _ _ Γ' Α₀ v w α β τp τc τf e he hpc₀ hcf₀ hsub hce hguard hs hwN => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoanLeft he hpc₀ hcf₀ hsub hce hguard hs hwN
      subst he
      have hpre :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SubtypeDTF D Δ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SubtypeDTF D Δ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_inv
            have hml : WfDeclTyG D G p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance, Value.WellFormed.mutLoan_iff.mpr ⟨hgf.ty.wf,
                  by simp⟩, by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x),
                Value.OutermostCS.mutLoan_of hgf.ty.outerCS⟩,
                fun j' hj' hm => hgf.guard j' hj' (by simpa only [Value.tyvars] using hm)⟩
            have hpc := (Value.WellFormed.resLoan_iff.mp hf.ty.wf).1
            have hcf := hpc.symm.trans (Value.WellFormed.resLoan_iff.mp hf.ty.wf).2.1
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toSubtypeV.of_le hp).out_cov
              have hpv := ((hdr.transport hΓ hgp).toSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_contra
              apply SubtypeDTF.resLoanLeft rfl
                (hdr.wf.compatSub₀ hpc hgp.ty.wf hgc.ty.wf) (hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf)
                (Subtype.trans hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst hgc.ty.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
              · exact hdr.wf.wfInst hgp.ty.wf
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toSubtypeV.of_le hp).out_contra
              have hpv := ((hdr.transport hΓ hgp).toSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_cov
              apply SubtypeDTF.resLoanLeft rfl
                ((by first | exact hdr.wf.compatSub₀ hpc hgp.ty.wf hgc.ty.wf | exact hdr.wf.compatSub₁ hpc hgp.ty.wf hgc.ty.wf)) ((by first | exact hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ hcf hgc.ty.wf hgf.ty.wf))
                (Subtype.trans hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst' hgc.ty.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
              · exact hdr.wf.wfInst' hgp.ty.wf
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).1 hp he
          (by lcv_close) (by lcv_close)) hwN,
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).2.1 hp he
            (by lcv_close) (by lcv_close)) hwN, hpre⟩
  | @SubtypeDTF.resBorrowLeft _ _ Γ' Α₀ v w α β τp τf he hd hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resBorrowLeft he hd hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SubtypeDTF D Δ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SubtypeDTF D Δ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_inv
            have hw := Value.WellFormed.resBorrow_iff.mp hf.ty.wf
            have hmb : WfDeclTyG D G p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance hgp.ty.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.ty.wf, hgp.ty.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty, hgp.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.ty.lftScoped x hx
                  · exact hgp.ty.lftScoped x hx,
                Value.OutermostCS.mutBorrow_of hgf.ty.outerCS hgp.ty.outerCS⟩,
                fun j' hj' hm => by
                  simp only [Value.tyvars, Finset.mem_union] at hm
                  rcases hm with hm | hm
                  · exact hgf.guard j' hj' hm
                  · exact hgp.guard j' hj' hm⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeDTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hmb).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeDTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hmb).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), hpre⟩
  | @SubtypeDTF.resLoanRight _ _ Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs hwN₁ hwN₂ => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs hwN₁ hwN₂
      subst he
      have hpost :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SubtypeDTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SubtypeDTF D Δ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_inv
            have hml : WfDeclTyG D G p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance, Value.WellFormed.mutLoan_iff.mpr ⟨hgf.ty.wf,
                  by simp⟩, by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x),
                Value.OutermostCS.mutLoan_of hgf.ty.outerCS⟩,
                fun j' hj' hm => hgf.guard j' hj' (by simpa only [Value.tyvars] using hm)⟩
            have hw := Value.WellFormed.resLoan_iff.mp hf.ty.wf
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeDTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.wf.compatSub₀ hw.1 hgp.ty.wf hgc.ty.wf | exact hdr.wf.compatSub₁ hw.1 hgp.ty.wf hgc.ty.wf)
              · exact (by first | exact hdr.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf)
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
              · exact hdr.wf.wfInst' hgp.ty.wf
              · exact hdr.wf.wfInst' hgc.ty.wf
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeDTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact hdr.wf.compatSub₀ hw.1 hgp.ty.wf hgc.ty.wf
              · exact hdr.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
              · exact hdr.wf.wfInst hgp.ty.wf
              · exact hdr.wf.wfInst hgc.ty.wf
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf
          ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)) hwN₁ hwN₂,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf
          ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)) hwN₁ hwN₂⟩
  | @SubtypeDTF.resBorrowRight _ _ Γ' Α₀ v w α β τp τf he hs hwN => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resBorrowRight he hs hwN
      subst he
      have hpost :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SubtypeDTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SubtypeDTF D Δ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_inv
            have hw := Value.WellFormed.resBorrow_iff.mp hf.ty.wf
            have hmb : WfDeclTyG D G p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance hgp.ty.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.ty.wf, hgp.ty.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty, hgp.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.ty.lftScoped x hx
                  · exact hgp.ty.lftScoped x hx,
                Value.OutermostCS.mutBorrow_of hgf.ty.outerCS hgp.ty.outerCS⟩,
                fun j' hj' hm => by
                  simp only [Value.tyvars, Finset.mem_union] at hm
                  rcases hm with hm | hm
                  · exact hgf.guard j' hj' hm
                  · exact hgp.guard j' hj' hm⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              refine SubtypeDTF.resBorrowRight rfl ?_ (hdr.wf.wfInst' hgf.ty.wf)
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              refine SubtypeDTF.resBorrowRight rfl ?_ (hdr.wf.wfInst hgf.ty.wf)
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resBorrowRight rfl
          ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)) hwN,
        fun hp he hlv hlw => .resBorrowRight rfl
          ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)) hwN⟩
  | @SubtypeDTF.resLoan _ _ Γ' Α₀ v w α α' β β' τp τ'p τc τ'c τf τ'f he0 he1 hα hβ hp hc hff hwN => by
      have ihp := SubtypeDTF.substDeclTrans hD hdr hp
      have ihc := SubtypeDTF.substDeclTrans hD hdr hc
      have ihf := SubtypeDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoan he0 he1 hα hβ hp hc hff hwN
      subst he0; subst he1
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_inv
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).1 hpol hef
                  (by lcv_close) (by lcv_close)) (hdr.wf.wfInst' hgp.ty.wf)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.1 hpol hef
                  (by lcv_close) (by lcv_close)) (hdr.wf.wfInst hgp.ty.wf)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.1 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.1 hpol hef (by lcv_close) (by lcv_close)) hwN
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.2 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.2 hpol hef (by lcv_close) (by lcv_close)) hwN
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.resBorrow _ _ Γ' Α₀ v w α α' β β' τp τ'p τf τ'f he0 he1 hα hβ hp hff hwN => by
      have ihp := SubtypeDTF.substDeclTrans hD hdr hp
      have ihf := SubtypeDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resBorrow he0 he1 hα hβ hp hff hwN
      subst he0; subst he1
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_inv
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.2 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst' hgf.ty.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst hgf.ty.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.1 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              hwN
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.2 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              hwN
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.refl _ _ Γ' Α₀ v w he₀ => by
      intro hΓ p f hf
      subst he₀
      exact ⟨fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
  | @SubtypeDTF.mutBorrow _ _ Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur hwN => by
      have ihp := SubtypeDTF.substDeclTrans hD hdr hprom
      have ihc := SubtypeDTF.substDeclTrans hD hdr hcur
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur hwN
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).1 hp hgce (by lcv_close) (by lcv_close)) (hdr.wf.wfInst' hgp.ty.wf)
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_close) (by lcv_close)) (hdr.wf.wfInst hgp.ty.wf)
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.1 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcov hp))) hwN
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.2 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcon hp))) hwN
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.shrBorrow _ _ Γ' Α₀ v w α β τ τ' he0 he1 hle hss => by
      have ihq0 := SharedDTF.substDeclTrans hD hdr hss
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := ihq0 hΓ hg
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle)) (hst.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle)) (hst.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp)) (hst.2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp)) (hst.2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.mutLoan _ _ Γ' Α₀ v w α β τ τ' he0 he1 hle hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1 hp hge
                (by lcv_close) (by lcv_close))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).2.1 hp hge
                (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge
                (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge
                (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.shrLoan _ _ Γ' Α₀ v w α β τ τ' he0 he1 hle hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .shrLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp))
              (((ih hΓ hg).1 hp hge (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.refl hβ) (hfwd hp)))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp))
              (((ih hΓ hg).2.1 hp hge (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans
                  (LftLe.refl hβ) (hbwd hp)))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge
                (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge
                (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.shrLoanSubsumed _ _ Γ' Α₀ v w α β τ τ' he0 he1 hmem hle hs => by
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source keeps its shared loan and
         `Subtype-SharedLoan-Subsumed` is re-applied at the transported source
         lifetime, which is still below the same witness `β? ∈ Α`. -/
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he (by lcv_close)
            (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.box _ _ Γ' Α₀ v w τ τ' he0 he1 hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he) (by lcv_close) (by lcv_close))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.tuple _ _ Γ' Α₀ v w as bs he0 he1 hlen hss => by
      have ih := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hss i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.bot _ _ Γ' Α₀ v w τ τb he0 he1 hforget hcompat hwN => by
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat hwN
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtypeRecV hD (hdr.wfInst hf.ty.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.ty.wf).symm)) hwN,
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtypeRecV hD (hdr.wfInst' hf.ty.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.ty.wf)) hwN⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compatL (Value.WellFormed.bot_iff.mp hf.ty.wf).toLayout).symm) (hg ▸ hcompat))
              (hdr.wf.wfInst' (Value.WellFormed.bot_iff.mp hf.ty.wf))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compatL (Value.WellFormed.bot_iff.mp hf.ty.wf).toLayout) (hg ▸ hcompat))
              (hdr.wf.wfInst (Value.WellFormed.bot_iff.mp hf.ty.wf))
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.mutLoanDeadLeft _ _ Γ' Α₀ v w α τ τ' he0 he1 hd hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.shrLoanDeadLeft _ _ Γ' Α₀ v w α τ τ' he0 he1 hd hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.mutLoanRight _ _ Γ' Α₀ v w α τ τ' he0 he1 hs hforget => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he (by lcv_close) (by lcv_close))
          (Forgettable.of_subtypeRecV hD (hdr.wfInst hf.ty.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)),
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he (by lcv_close) (by lcv_close))
          (Forgettable.of_subtypeRecV hD (hdr.wfInst' hf.ty.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ' (by lcv_close) (by lcv_close)).mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.mutLoanSame _ _ Γ' Α₀ v w α τ τ' he0 he1 hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).2.1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.shrLoanRight _ _ Γ' Α₀ v w α τ τ' he0 he1 hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.adt _ _ Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv hcall hwN' hwN => by
      have ihv := fun j hj => SubtypeVDTF.substDeclTrans hD hdr (hsv j hj)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv hcall hwN' hwN
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.ty.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU'
          have hcl' : ∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
              cs[i] = some (T_d.lifetimes[l]).name ∧
                p.compose (U'_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance := by
            intro i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
            exact ⟨l, hl, LftVar.ofOpt_inj.mp (by
              simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli), hle⟩
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst' (hgl j (by simpa using hj)).ty.wf)
              hwN
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by omega
              refine ⟨(hcall j hj hcj).1, ?_⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs' hdr.wf.closed'
                hdr.wf.callable'
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst (hgl j (by simpa using hj)).ty.wf)
              hwN
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by omega
              refine ⟨(hcall j hj hcj).1, ?_⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs hdr.wf.closed
                hdr.wf.callable
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_ hwN'
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst (hgl j (by simpa using hj)).ty.wf)
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by simpa using hj
              refine ⟨?_, (hcall j (by simpa using hj') hcj).2⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs hdr.wf.closed
                hdr.wf.callable
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_ hwN'
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst' (hgl j (by simpa using hj)).ty.wf)
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by simpa using hj
              refine ⟨?_, (hcall j (by simpa using hj') hcj).2⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs' hdr.wf.closed'
                hdr.wf.callable'
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.cons _ _ Γ' Α₀ v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus hwN' => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .cons he0 he1 hlenσ hcompat hlenu hus hwN'
      subst he0; subst he1
      cases f with
      | cons U' n' gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_ hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_ hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.consAdt _ _ Γ' Α₀ v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hcs hwf hn htf hlenu hus => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hcs hwf hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.transport hΓ hf).wf_cov hD hp h) hcs hwf
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTyG.fieldType hD hd hf (by omega))).1 hp ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.transport hΓ hf).wf_contra hD hp h) hcs hwf
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTyG.fieldType hD hd hf (by omega))).2.1 hp ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.adtStruct _ _ Γ' Α₀ v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus hcN hwN hwN' => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w :=
        .adtStruct he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus hcN hwN hwN'
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hcN hwN
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hcN hwN
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs
                  hdr.wf.closed hdr.wf.callable)
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTyG.fieldType hD hd hf hk)).2.2.1 hp ?_
                  (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs'
                  hdr.wf.closed' hdr.wf.callable')
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTyG.fieldType hD hd hf hk)).2.2.2 hp ?_
                  (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.adtStructAdt _ _ Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hone hlenb hlenb' hlenσ hcompat hcs hwf hus hcN hwN => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w :=
        .adtStructAdt he0 he1 hd hone hlenb hlenb' hlenσ hcompat hcs hwf hus hcN hwN
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.transport hΓ hf).wf_cov hD hp h) hcs hwf
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 ?_ hcN hwN
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTyG.fieldType hD hd hf hkf)).1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.transport hΓ hf).wf_contra hD hp h) hcs hwf
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 ?_ hcN hwN
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTyG.fieldType hD hd hf hkf)).2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs
                  hdr.wf.closed hdr.wf.callable)
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs'))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTyG.fieldType hD hd hf hkf)).2.2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs'
                  hdr.wf.closed' hdr.wf.callable')
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTyG.fieldType hD hd hf hkf)).2.2.2 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩

private theorem SubtypeVDTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G)
    {Γ₀ : LftCtx} {q : Variance} {a b : Value} :
    SubtypeVDTF D Δ Γ₀ q a b →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyG D G p T_d f →
      (q ≤ p → b = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         a.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         SubtypeVDTF D Δ Γ₀ q a (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (q.reverse ≤ p → b = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         a.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         SubtypeVDTF D Δ Γ₀ q a (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (q ≤ p → a = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → b.Closed →
         SubtypeVDTF D Δ Γ₀ q (f.substDecl T_d (αs.map LftVar.ofOpt) τs) b) ∧
      (q.reverse ≤ p → a = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → b.Closed →
         SubtypeVDTF D Δ Γ₀ q (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') b)
  | @SubtypeVDTF.covariant _ _ Γ' a b hprem0 => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hprem0
      intro hΓ p f hf
      exact ⟨fun hp he hlv hlw => .covariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  | @SubtypeVDTF.contravariant _ _ Γ' a b hprem0 => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hprem0
      intro hΓ p f hf
      exact ⟨fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close))⟩
  | @SubtypeVDTF.invariant _ _ Γ' a b hprem0 hprem1 => by
      have ih₀ := SubtypeDTF.substDeclTrans hD hdr hprem0
      have ih₁ := SubtypeDTF.substDeclTrans hD hdr hprem1
      intro hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).1 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).2.2.2 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close))
            ((ih₁ hΓ hf).2.2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).1 (hco hp) he (by lcv_close) (by lcv_close))⟩

theorem SharedDTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G)
    {Γ₀ : LftCtx} {v₀ w₀ : Value} :
    SharedDTF D Δ Γ₀ v₀ w₀ →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyS D p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         v₀.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         SharedDTF D Δ Γ₀ v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         v₀.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         SharedDTF D Δ Γ₀ v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w₀.Closed →
         SharedDTF D Δ Γ₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w₀.Closed →
         SharedDTF D Δ Γ₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)
  | @SharedDTF.refl _ _ Γ' v w he₀ => by
      intro hΓ p f hf
      subst he₀
      exact ⟨fun hp he hlv hlw => he ▸ ((hdr.stransport hΓ hf).of_le hp).out_cov,
        fun hp he hlv hlw => he ▸ ((hdr.stransport hΓ hf).of_le hp).out_contra,
        fun hp he hlv hlw => he ▸ ((hdr.stransport hΓ hf).of_le hp).out_cov,
        fun hp he hlv hlw => he ▸ ((hdr.stransport hΓ hf).of_le hp).out_contra⟩
  | @SharedDTF.literalValue _ _ Γ' v w lit he₀ he₁ => by
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .literalValue he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.svarTrans hΓ hf d
      | lit l =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d⟩
      | symbolic s l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.symbolicElim _ _ Γ' v w s l he₀ he₁ => by
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .symbolicElim he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.svarTrans hΓ hf d
      | lit l' =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            (fun _ he => by cases he), (fun _ he => by cases he)⟩
      | symbolic s' l' => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.symbolicSubtype _ _ Γ' v w s l l' he₀ he₁ hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .symbolicSubtype he₀ he₁ hs
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.svarTrans hΓ hf d
      | symbolic s' l'' => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.ifThenElse _ _ Γ' v w τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ hs₀ hs₁ => by
      have ih₀ := SharedDTF.substDeclTrans hD hdr hs₀
      have ih₁ := SharedDTF.substDeclTrans hD hdr hs₁
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .ifThenElse he₀ he₁ hs₀ hs₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.svarTrans hΓ hf d
      | symbolic s' l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.symbolicLeft _ _ Γ' v w s l he hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .symbolicLeft he hs
      refine ⟨fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).1 hp hw (by lcv_close) (by lcv_close)),
        fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).2.1 hp hw (by lcv_close) (by lcv_close)), ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.svarTrans hΓ hf d).2.2
      | symbolic s' l' => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.mutBorrow _ _ Γ' v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur hwN => by
      have ihp := SharedDTF.substDeclTrans hD hdr hprom
      have ihc := SharedDTF.substDeclTrans hD hdr hcur
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .mutBorrow he0 he1 hle hprom hcur hwN
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).1 hp hgce (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst' hgp.ty.wf)
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst hgp.ty.wf)
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.2.1 hp hgce (by lcv_close) (by lcv_close))
              hwN
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.2.2 hp hgce (by lcv_close) (by lcv_close))
              hwN
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.shrBorrow _ _ Γ' v w α β τ τ' he0 he1 hle hss => by
      have ihq0 := SharedDTF.substDeclTrans hD hdr hss
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := ihq0 hΓ hg
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle)) (hst.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle)) (hst.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp)) (hst.2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp)) (hst.2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.mutLoan _ _ Γ' v w α β τ τ' he0 he1 hle hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1 hp hge
              (by lcv_close) (by lcv_close))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).2.1 hp hge
              (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge
              (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge
              (by lcv_close) (by lcv_close))
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.shrLoan _ _ Γ' v w α β τ τ' he0 he1 hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .shrLoan he0 he1 hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.shrLoan_iff.mp hf.ty.wf).2
          have hg := hf.shrLoan_inv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with _ hge
            exact .shrLoan rfl rfl ((ih hΓ hg).1 hp hge (by lcv_close) (by lcv_close))
          · injection he with _ hge
            exact .shrLoan rfl rfl ((ih hΓ hg).2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with _ hge
            exact .shrLoan rfl rfl ((ih hΓ hg).2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with _ hge
            exact .shrLoan rfl rfl ((ih hΓ hg).2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.resBorrow _ _ Γ' v w α α' β β' τp τ'p τf τ'f he0 he1 hα hβ hp hff hwN => by
      have ihp := SharedDTF.substDeclTrans hD hdr hp
      have ihf := SharedDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resBorrow he0 he1 hα hβ hp hff hwN
      subst he0; subst he1
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_inv
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.2 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst' hgf.ty.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst hgf.ty.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              ((ihp hΓ hgp).2.2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              hwN
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              ((ihp hΓ hgp).2.2.2 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              hwN
      | var a => exact hdr.svarTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.resLoan _ _ Γ' v w α α' β β' τp τ'p τc τ'c τf τ'f he0 he1 hα hβ hp hc hff hwN => by
      have ihc := SharedDTF.substDeclTrans hD hdr hc
      have ihf := SharedDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resLoan he0 he1 hα hβ hp hc hff hwN
      subst he0; subst he1
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_inv
          have hcp := hdr.compat hgp
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((hep ▸ hp).trans hcp)
              ((ihc hΓ hgc).1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).1 hpol hef
                (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst' hgp)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((hep ▸ hp).trans hcp.symm)
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.1 hpol hef
                (by lcv_close) (by lcv_close))
              (hdr.wf.wfInst hgp)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              (hcp.trans (hep ▸ hp))
              ((ihc hΓ hgc).2.2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.2.1 hpol
                hef (by lcv_close) (by lcv_close))
              hwN
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              (hcp.symm.trans (hep ▸ hp))
              ((ihc hΓ hgc).2.2.2 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.2.2 hpol
                hef (by lcv_close) (by lcv_close))
              hwN
      | var a => exact hdr.svarTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.resBorrowLeft _ _ Γ' v w α β τp τf he hd hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resBorrowLeft he hd hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SharedDTF D Δ Γ' (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SharedDTF D Δ Γ' (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_inv
            have hw := Value.WellFormed.resBorrow_iff.mp hf.ty.wf
            have hmb : WfDeclTyS D p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance hgp.ty.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.ty.wf, hgp.ty.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty, hgp.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.ty.lftScoped x hx
                  · exact hgp.ty.lftScoped x hx,
                Value.OutermostCS.mutBorrow_of hgf.ty.outerCS hgp.ty.outerCS⟩⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hmb).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hmb).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.svarTrans hΓ hf d).2.2.1, (hdr.svarTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), hpre⟩
  | @SharedDTF.resBorrowRightF _ _ Γ' v w α β τp τf he hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resBorrowRightF he hs
      subst he
      have hpost :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SharedDTF D Δ Γ' v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SharedDTF D Δ Γ' v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_inv
            have hw := Value.WellFormed.resBorrow_iff.mp hf.ty.wf
            have hmb : WfDeclTyS D p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance hgp.ty.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.ty.wf, hgp.ty.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty, hgp.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.ty.lftScoped x hx
                  · exact hgp.ty.lftScoped x hx,
                Value.OutermostCS.mutBorrow_of hgf.ty.outerCS hgp.ty.outerCS⟩⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resBorrowRightF rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resBorrowRightF rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.svarTrans hΓ hf d).1, (hdr.svarTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resBorrowRightF rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resBorrowRightF rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  | @SharedDTF.resLoanLeft _ _ Γ' v w α β τp τc τf he hpc₀ hcf₀ hs hwN => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resLoanLeft he hpc₀ hcf₀ hs hwN
      subst he
      have hpre :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SharedDTF D Δ Γ' (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SharedDTF D Δ Γ' (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_inv
            have hml : WfDeclTyS D p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance,
                  Value.WellFormed.mutLoan_iff.mpr ⟨hgf.ty.wf, by simp⟩,
                  by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x),
                Value.OutermostCS.mutLoan_of hgf.ty.outerCS⟩⟩
            have hpc := (Value.WellFormed.resLoan_iff.mp hf.ty.wf).1
            have hcf := hpc.symm.trans (Value.WellFormed.resLoan_iff.mp hf.ty.wf).2.1
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              refine SharedDTF.resLoanLeft rfl
                (hdr.wf.compatSub₀ hpc hgp hgc.ty.wf)
                (hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf) ?_ (.inr ⟨_, Compat.refl rfl, hdr.wf.wfInst hgp⟩)
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                  (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              refine SharedDTF.resLoanLeft rfl
                ((by first | exact hdr.wf.compatSub₀ hpc hgp hgc.ty.wf | exact hdr.wf.compatSub₁ hpc hgp hgc.ty.wf))
                ((by first | exact hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ hcf hgc.ty.wf hgf.ty.wf))
                ?_ (.inr ⟨_, Compat.refl rfl, hdr.wf.wfInst' hgp⟩)
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hml).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                  (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.svarTrans hΓ hf d).2.2.1, (hdr.svarTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀
          ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)) hwN,
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀
          ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)) hwN, hpre⟩
  | @SharedDTF.resLoanRightF _ _ Γ' v w α β τp τc τf he hd hpc hcf hs hwN₁ hwN₂ => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resLoanRightF he hd hpc hcf hs hwN₁ hwN₂
      subst he
      have hpost :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SharedDTF D Δ Γ' v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SharedDTF D Δ Γ' v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_inv
            have hml : WfDeclTyS D p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance, Value.WellFormed.mutLoan_iff.mpr ⟨hgf.ty.wf,
                  by simp⟩, by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x),
                Value.OutermostCS.mutLoan_of hgf.ty.outerCS⟩⟩
            have hw := Value.WellFormed.resLoan_iff.mp hf.ty.wf
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resLoanRightF rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.wf.compatSub₀ hw.1 hgp hgc.ty.wf | exact hdr.wf.compatSub₁ hw.1 hgp hgc.ty.wf)
              · exact (by first | exact hdr.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf)
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
              · exact hdr.wf.wfInst' hgp
              · exact hdr.wf.wfInst' hgc.ty.wf
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resLoanRightF rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact hdr.wf.compatSub₀ hw.1 hgp hgc.ty.wf
              · exact hdr.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                    (by lcv_close) (by lcv_close)
              · exact hdr.wf.wfInst hgp
              · exact hdr.wf.wfInst hgc.ty.wf
        | var a => exact ⟨(hdr.svarTrans hΓ hf d).1, (hdr.svarTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRightF rfl hd hpc hcf
          ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)) hwN₁ hwN₂,
        fun hp he hlv hlw => .resLoanRightF rfl hd hpc hcf
          ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)) hwN₁ hwN₂⟩
  | @SharedDTF.box _ _ Γ' v w τ τ' he0 he1 hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he) (by lcv_close) (by lcv_close))⟩
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.tuple _ _ Γ' v w as bs he0 he1 hlen hss => by
      have ih := fun i hi => SharedDTF.substDeclTrans hD hdr (hss i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.bot _ _ Γ' v w τ τb he0 he1 hcompat hwN => by
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .bot he0 he1 hcompat hwN
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun _ he _ _ => .bot rfl rfl (Compat.trans (hdr.compat hf.ty.wf) (he ▸ hcompat)) hwN,
        fun _ he _ _ => .bot rfl rfl (Compat.trans (hdr.compat hf.ty.wf).symm (he ▸ hcompat)) hwN⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.svarTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl
              (Compat.trans (hg ▸ hcompat) (hdr.compatL (Value.WellFormed.bot_iff.mp hf.ty.wf).toLayout))
              (hdr.wf.wfInst' (Value.WellFormed.bot_iff.mp hf.ty.wf))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.svarTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl
              (Compat.trans (hg ▸ hcompat)
                (hdr.compatL (Value.WellFormed.bot_iff.mp hf.ty.wf).toLayout).symm)
              (hdr.wf.wfInst (Value.WellFormed.bot_iff.mp hf.ty.wf))
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.mutLoanDeadLeft _ _ Γ' v w α τ τ' he0 he1 hd hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.shrLoanLeft _ _ Γ' v w α τ τ' he0 he1 hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .shrLoanLeft he0 he1 hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanLeft rfl rfl ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanLeft rfl rfl ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
              (Value.WellFormed.shrLoan_iff.mp hf.ty.wf).2
            simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with _ hτ
            exact .shrLoanLeft rfl rfl ((ih hΓ hf.shrLoan_inv).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
              (Value.WellFormed.shrLoan_iff.mp hf.ty.wf).2
            simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with _ hτ
            exact .shrLoanLeft rfl rfl ((ih hΓ hf.shrLoan_inv).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.mutLoanRight _ _ Γ' v w α τ τ' he0 he1 hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .mutLoanRight he0 he1 hs
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ' (by lcv_close) (by lcv_close)).mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.svarTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.svarTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.shrLoanRight _ _ Γ' v w α τ τ' he0 he1 hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
              (Value.WellFormed.shrLoan_iff.mp hf.ty.wf).2
            simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with _ hτ'
            exact .shrLoanRight rfl rfl ((ih hΓ hf.shrLoan_inv).1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.svarTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
              (Value.WellFormed.shrLoan_iff.mp hf.ty.wf).2
            simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with _ hτ'
            exact .shrLoanRight rfl rfl ((ih hΓ hf.shrLoan_inv).2.1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.svarTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.adt _ _ Γ' v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsh hcall hwN' hwN => by
      have ihs := fun j hj => SharedVDTF.substDeclTrans hD hdr (hsh j hj)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .adt he0 he1 hd hlenb hlft hlenσ hsh hcall hwN' hwN
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.ty.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU'
          have hcl' : ∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
              cs[i] = some (T_d.lifetimes[l]).name ∧
                p.compose (U'_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance := by
            intro i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
            exact ⟨l, hl, LftVar.ofOpt_inj.mp (by
              simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli), hle⟩
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst' (hgl j (by simpa using hj)).ty.wf)
              hwN
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by omega
              refine ⟨(hcall j hj hcj).1, ?_⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs' hdr.wf.closed'
                hdr.wf.callable'
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihs j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst (hgl j (by simpa using hj)).ty.wf)
              hwN
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by omega
              refine ⟨(hcall j hj hcj).1, ?_⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs hdr.wf.closed
                hdr.wf.callable
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihs j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_ hwN'
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst (hgl j (by simpa using hj)).ty.wf)
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by simpa using hj
              refine ⟨?_, (hcall j (by simpa using hj') hcj).2⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs hdr.wf.closed
                hdr.wf.callable
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihs j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_ hwN'
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst' (hgl j (by simpa using hj)).ty.wf)
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by simpa using hj
              refine ⟨?_, (hcall j (by simpa using hj') hcj).2⟩
              simp only [List.getElem_map]
              exact (hf.ty.outerCS.adt hdU' hj' hcj).substDeclHyp αs' hdr.wf.closed'
                hdr.wf.callable'
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihs j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.cons _ _ Γ' v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus hwN' => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .cons he0 he1 hlenσ hcompat hlenu hus hwN'
      subst he0; subst he1
      cases f with
      | cons U' n' gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_ hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_ hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.consAdt _ _ Γ' v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hcs hwf hn htf hlenu hus => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hcs hwf hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.stransport hΓ hf).wf_cov hD hp h) hcs hwf
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTyS.fieldType hD hd hf (by omega))).1 hp ?_ (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.svarTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.stransport hΓ hf).wf_contra hD hp h) hcs hwf
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTyS.fieldType hD hd hf (by omega))).2.1 hp ?_ (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.svarTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.adtStruct _ _ Γ' v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus hcN hwN hwN' => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w :=
        .adtStruct he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus hcN hwN hwN'
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hcN hwN
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.svarTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hcN hwN
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.cons_iff.mp hf.ty.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.svarTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs
                  hdr.wf.closed hdr.wf.callable)
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTyS.fieldType hD hd hf hk)).2.2.1 hp ?_ (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs'
                  hdr.wf.closed' hdr.wf.callable')
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hwN'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTyS.fieldType hD hd hf hk)).2.2.2 hp ?_ (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.adtStructAdt _ _ Γ' v w U U_d bs bs' σs σs' he0 he1 hd hone hlenb hlenb' hlenσ hcompat hcs hwf hus hcN hwN => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w :=
        .adtStructAdt he0 he1 hd hone hlenb hlenb' hlenσ hcompat hcs hwf hus hcN hwN
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.ty.wf).2.2
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.stransport hΓ hf).wf_cov hD hp h) hcs hwf
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 ?_ hcN hwN
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTyS.fieldType hD hd hf hkf)).1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hcw := Value.adtSubstDecl_consAdtArgs hd
              (by simpa only [List.length_map] using (hf.ty.adt_inv hd).1)
              (hf.ty.adt_inv hd).2.2.1 (fun h => (hdr.stransport hΓ hf).wf_contra hD hp h) hcs hwf
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw.1 hcw.2 ?_ hcN hwN
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTyS.fieldType hD hd hf hkf)).2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs
                  hdr.wf.closed hdr.wf.callable)
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs'))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTyS.fieldType hD hd hf hkf)).2.2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hcs hwf ?_
              (fun j (hj : j < _) hcj => by
                simp only [List.getElem_map]
                exact (hf.ty.outerCS.adt hd (by simpa using hj) hcj).substDeclHyp αs'
                  hdr.wf.closed' hdr.wf.callable')
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.wf.wfInst'
                  ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.ty.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTyS.fieldType hD hd hf hkf)).2.2.2 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
      | var a => exact hdr.svarTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩

  | @SharedDTF.fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      /- GAMMA-TODO(R4-replace): open. The statement is not refuted for well-formed inputs
         (the Session-17 instance has a non-`callable` argument, excluded by the header's
         `SubstWfOkC`). The premises of the new FnPtr rule are at `(Γ'.freshBelow γ).extend β⃗ …`
         on the replaced components, i.e. the instantiation at the replaced arguments
         (`Value.substDecl_mapOpt_repl`, in `T_d` extended by the other free lifetimes); the
         recursion needs the header `SubstHdrD` for those arguments there. Its `wf`/`lft`/`tyV`/
         `styV` parts transport (`SubstWfOkC.mapOpt`, `LftComp.replaceDead`,
         `{Subtype,Shared}VDTF.replaceDead` at the `Callable` variables), but its composition
         fields (`post`, `pre`, `spost`, … : composing with the argument comparisons at every
         weakening) do not: they come from the cut induction (`SubstHdrD.of_smaller`,
         `CutPrelude.lean`) at the original arguments. Missing: a height-preserving
         `replaceDead` on `SubtypeDTFH`/`SharedDTFH` and header fields for the replaced
         arguments built by `SubstHdrD.of_smaller` (reports/gamma-wp3.md, Session 29). -/
      sorry

private theorem SharedVDTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G)
    {Γ₀ : LftCtx} {q : Variance} {a b : Value} :
    SharedVDTF D Δ Γ₀ q a b →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyS D p T_d f →
      (q ≤ p → b = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         a.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         SharedVDTF D Δ Γ₀ q a (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (q.reverse ≤ p → b = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         a.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         SharedVDTF D Δ Γ₀ q a (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (q ≤ p → a = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → b.Closed →
         SharedVDTF D Δ Γ₀ q (f.substDecl T_d (αs.map LftVar.ofOpt) τs) b) ∧
      (q.reverse ≤ p → a = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → b.Closed →
         SharedVDTF D Δ Γ₀ q (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') b)
  | @SharedVDTF.covariant _ _ Γ' a b hprem0 => by
      have ih := SharedDTF.substDeclTrans hD hdr hprem0
      intro hΓ p f hf
      exact ⟨fun hp he hlv hlw => .covariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  | @SharedVDTF.contravariant _ _ Γ' a b hprem0 => by
      have ih := SharedDTF.substDeclTrans hD hdr hprem0
      intro hΓ p f hf
      exact ⟨fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close))⟩
  | @SharedVDTF.invariant _ _ Γ' a b hprem0 hprem1 => by
      have ih₀ := SharedDTF.substDeclTrans hD hdr hprem0
      have ih₁ := SharedDTF.substDeclTrans hD hdr hprem1
      intro hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).1 (hco hp) he (by lcv_close)
        (by lcv_close)) ((ih₁ hΓ hf).2.2.2 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).2.2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).1 (hco hp) he (by lcv_close) (by lcv_close))⟩

end

end BorrowCheck.BC

end
