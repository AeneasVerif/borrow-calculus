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

/-- The opened constraints of an instantiated function pointer, at the extended
    declaration. -/
abbrev fnCx (T_d : TypeDecl) (C₀ : List LftVarConstraint) (βs : List Lifetime)
    (αs : List (Option Lifetime)) : List LftOptConstraint :=
  (LftVarConstraint.openFree (βs.map some) C₀).map
    (LftOptConstraint.substArgs (T_d.extendLfts βs) (T_d.extendArgsOpt αs βs))

/-- An opened component of a declared function pointer, instantiated at the
    extended declaration. -/
abbrev fnFx (T_d : TypeDecl) (x : Value) (βs : List Lifetime) (αs : List (Option Lifetime))
    (τs : List Value) : Value :=
  (x.openBody (βs.map some)).substDecl (T_d.extendLfts βs) ((T_d.extendArgsOpt αs βs).map LftVar.ofOpt)
    τs

theorem Value.substDecl_fnPtr_eq (T : TypeDecl) (m : Nat) (C : List LftVarConstraint)
    (fs : List Value) (f : Value) (αs : List (Option LftVar)) (τs : List Value) :
    (Value.fnPtr m C fs f).substDecl T αs τs = Value.fnPtr m
      (T.substConstraints (αs.map (·.map (LftVar.shift 0))) C)
      (fs.map (fun x => x.substDecl T (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
      (f.substDecl T (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))) := by
  simp only [Value.substDecl]

/-- Opening the components of an instantiated function pointer. -/
theorem fnPtr_inst_rw {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value}
    {f₀ : Value} {βs : List Lifetime} (hT : ∀ γ ∈ βs, γ ∉ T_d.boundLifetimes)
    (hγ : ∀ γ ∈ βs, γ ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀))
    (αs : List (Option Lifetime)) {τs : List Value} (hτs : ∀ v ∈ τs, v.Closed) :
    LftVarConstraint.openFree (βs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C₀) =
      fnCx T_d C₀ βs αs ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C₀)) ∧
    (∀ x ∈ fs, (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Value.shiftLft 0))).openBody (βs.map some) = fnFx T_d x βs αs τs) ∧
    (f₀.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Value.shiftLft 0))).openBody (βs.map some) = fnFx T_d f₀ βs αs τs := by
  obtain ⟨hCv, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := m) (C := C₀)
    (τs := fs) (τ := f₀)
  have hC : ∀ γ ∈ βs, γ ∉ LftVarConstraint.lifetimes C₀ := fun γ hb hm => hγ γ hb (hCv γ hm)
  exact ⟨LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αs,
    LftVarConstraint.closed_openBody_substConstraints_extendOpt hT hC hcl αs,
    fun x hx => Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hfsv x hx γ hm))
      αs hτs,
    Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hf₀v γ hm)) αs hτs⟩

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
  refine ⟨fun k hk => ⟨WfVariance.extendLfts _ _ (Nat.lt_succ_self _) (hfs' k hk),
      hwfs _ (List.getElem_mem hk),
      Value.noEmptyLifetime_openLft βs _ 0 (hne.2.1 _ (List.getElem_mem hk)),
      hsc _ (hτsl _ (List.getElem_mem hk))⟩,
    ⟨WfVariance.extendLfts _ _ (Nat.lt_succ_self _) hf₀', hwf₀,
      Value.noEmptyLifetime_openLft βs _ 0 hne.2.2, hsc _ hτl⟩, hcl', hC'⟩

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

theorem SubtypeDTF.fnPtr_into_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {n : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αt : List (Option Lifetime)} {τt : List Value} {C : List LftVarConstraint}
    {τs₁ : List Value} {τ : Value} (L : Finset Lifetime) (hct : ∀ v ∈ τt, v.Closed)
    (hlen : τs₁.length = fs.length)
    (hprem : ∀ βs, Fresh n βs (L ∪ Γ₀.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
        ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      (∀ γ ∈ βs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ βs, γ ∉ (Value.fnPtr n C₀ fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      (Γ₀.extend βs (fnCx T_d C₀ βs αt)).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C) ∧
      (∀ k (hk : k < fs.length), SubtypeDTF D Δ (Γ₀.extend βs (fnCx T_d C₀ βs αt)) ∅
        (fnFx T_d fs[k] βs αt τt) ((τs₁[k]'(by omega)).openBody (βs.map some))) ∧
      SubtypeDTF D Δ (Γ₀.extend βs (fnCx T_d C₀ βs αt)) ∅ (τ.openBody (βs.map some))
        (fnFx T_d f₀ βs αt τt)) :
    SubtypeDTF D Δ Γ₀ Α (.fnPtr n C τs₁ τ)
      ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  refine SubtypeDTF.fnPtr rfl (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (by simpa using hlen) L
    (fun βs hfr => ?_) (fun βs hfr k hk => ?_) (fun βs hfr => ?_)
  · obtain ⟨hT, hγ, hcl₀, hclC, hsat, -, -⟩ := hprem βs hfr
    obtain ⟨hrw, hclt, -, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    exact ⟨hclt, hclC, by rw [hrw]; exact hsat⟩
  · obtain ⟨hT, hγ, hcl₀, -, -, hargs, -⟩ := hprem βs hfr
    obtain ⟨hrw, -, hrws, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    have hk' : k < fs.length := by omega
    simp only [List.getElem_map]
    rw [hrw, hrws _ (List.getElem_mem hk')]
    exact hargs k hk'
  · obtain ⟨hT, hγ, hcl₀, -, -, -, hret⟩ := hprem βs hfr
    obtain ⟨hrw, -, -, hrwr⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    rw [hrw, hrwr]
    exact hret

theorem SubtypeDTF.fnPtr_from_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {n : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αt : List (Option Lifetime)} {τt : List Value} {C' : List LftVarConstraint}
    {τs'₁ : List Value} {τ' : Value} (L : Finset Lifetime) (hct : ∀ v ∈ τt, v.Closed)
    (hlen : fs.length = τs'₁.length)
    (hprem : ∀ βs, Fresh n βs (L ∪ Γ₀.lifetimes ∪
        ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes ∪
        (Value.fnPtr n C' τs'₁ τ').allLifetimes) →
      (∀ γ ∈ βs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ βs, γ ∉ (Value.fnPtr n C₀ fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
      (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (fnCx T_d C₀ βs αt) ∧
      (∀ k (hk : k < fs.length),
        SubtypeDTF D Δ (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C')) ∅
          ((τs'₁[k]'(by omega)).openBody (βs.map some)) (fnFx T_d fs[k] βs αt τt)) ∧
      SubtypeDTF D Δ (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C')) ∅
        (fnFx T_d f₀ βs αt τt) (τ'.openBody (βs.map some))) :
    SubtypeDTF D Δ Γ₀ Α ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt)
      (.fnPtr n C' τs'₁ τ') := by
  refine SubtypeDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) rfl (by simpa using hlen) L
    (fun βs hfr => ?_) (fun βs hfr k hk => ?_) (fun βs hfr => ?_)
  · obtain ⟨hT, hγ, hcl₀, hclC, hsat, -, -⟩ := hprem βs hfr
    obtain ⟨hrw, hclt, -, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    exact ⟨hclC, hclt, by rw [hrw]; exact hsat⟩
  · obtain ⟨hT, hγ, hcl₀, -, -, hargs, -⟩ := hprem βs hfr
    obtain ⟨-, -, hrws, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    have hk' : k < fs.length := by simpa using hk
    simp only [List.getElem_map]
    rw [hrws _ (List.getElem_mem hk')]
    exact hargs k hk'
  · obtain ⟨hT, hγ, hcl₀, -, -, -, hret⟩ := hprem βs hfr
    obtain ⟨-, -, -, hrwr⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    rw [hrwr]
    exact hret

theorem SharedDTF.fnPtr_into_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αt : List (Option Lifetime)} {τt : List Value} {C : List LftVarConstraint}
    {τs₁ : List Value} {τ : Value} (L : Finset Lifetime) (hct : ∀ v ∈ τt, v.Closed)
    (hlen : τs₁.length = fs.length)
    (hprem : ∀ βs, Fresh n βs (L ∪ Γ₀.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
        ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      (∀ γ ∈ βs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ βs, γ ∉ (Value.fnPtr n C₀ fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      (Γ₀.extend βs (fnCx T_d C₀ βs αt)).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C) ∧
      (∀ k (hk : k < fs.length), SharedDTF D Δ (Γ₀.extend βs (fnCx T_d C₀ βs αt))
        (fnFx T_d fs[k] βs αt τt) ((τs₁[k]'(by omega)).openBody (βs.map some))) ∧
      SharedDTF D Δ (Γ₀.extend βs (fnCx T_d C₀ βs αt)) (τ.openBody (βs.map some))
        (fnFx T_d f₀ βs αt τt)) :
    SharedDTF D Δ Γ₀ (.fnPtr n C τs₁ τ)
      ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  refine SharedDTF.fnPtr rfl (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (by simpa using hlen) L
    (fun βs hfr => ?_) (fun βs hfr k hk => ?_) (fun βs hfr => ?_)
  · obtain ⟨hT, hγ, hcl₀, hclC, hsat, -, -⟩ := hprem βs hfr
    obtain ⟨hrw, hclt, -, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    exact ⟨hclt, hclC, by rw [hrw]; exact hsat⟩
  · obtain ⟨hT, hγ, hcl₀, -, -, hargs, -⟩ := hprem βs hfr
    obtain ⟨hrw, -, hrws, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    have hk' : k < fs.length := by omega
    simp only [List.getElem_map]
    rw [hrw, hrws _ (List.getElem_mem hk')]
    exact hargs k hk'
  · obtain ⟨hT, hγ, hcl₀, -, -, -, hret⟩ := hprem βs hfr
    obtain ⟨hrw, -, -, hrwr⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    rw [hrw, hrwr]
    exact hret

theorem SharedDTF.fnPtr_from_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αt : List (Option Lifetime)} {τt : List Value} {C' : List LftVarConstraint}
    {τs'₁ : List Value} {τ' : Value} (L : Finset Lifetime) (hct : ∀ v ∈ τt, v.Closed)
    (hlen : fs.length = τs'₁.length)
    (hprem : ∀ βs, Fresh n βs (L ∪ Γ₀.lifetimes ∪
        ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes ∪
        (Value.fnPtr n C' τs'₁ τ').allLifetimes) →
      (∀ γ ∈ βs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ βs, γ ∉ (Value.fnPtr n C₀ fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
      (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (fnCx T_d C₀ βs αt) ∧
      (∀ k (hk : k < fs.length),
        SharedDTF D Δ (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C'))
          ((τs'₁[k]'(by omega)).openBody (βs.map some)) (fnFx T_d fs[k] βs αt τt)) ∧
      SharedDTF D Δ (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C'))
        (fnFx T_d f₀ βs αt τt) (τ'.openBody (βs.map some))) :
    SharedDTF D Δ Γ₀ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt)
      (.fnPtr n C' τs'₁ τ') := by
  refine SharedDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) rfl (by simpa using hlen) L
    (fun βs hfr => ?_) (fun βs hfr k hk => ?_) (fun βs hfr => ?_)
  · obtain ⟨hT, hγ, hcl₀, hclC, hsat, -, -⟩ := hprem βs hfr
    obtain ⟨hrw, hclt, -, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    exact ⟨hclC, hclt, by rw [hrw]; exact hsat⟩
  · obtain ⟨hT, hγ, hcl₀, -, -, hargs, -⟩ := hprem βs hfr
    obtain ⟨-, -, hrws, -⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    have hk' : k < fs.length := by simpa using hk
    simp only [List.getElem_map]
    rw [hrws _ (List.getElem_mem hk')]
    exact hargs k hk'
  · obtain ⟨hT, hγ, hcl₀, -, -, -, hret⟩ := hprem βs hfr
    obtain ⟨-, -, -, hrwr⟩ := fnPtr_inst_rw hT hγ hcl₀ αt hct
    rw [hrwr]
    exact hret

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
  | @SubtypeDTF.fnPtr _ _ Γ' Α v w n C C' τs₁ τs'₁ τ τ' he₀ he₁ hlen L hc hs hr => by
      have ihs := fun βs hfr k hk {Γh : LftCtx} {T_dh : TypeDecl} {Gh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh) =>
        SubtypeDTF.substDeclTrans hD hdr' (hs βs hfr k hk)
      have ihr := fun βs hfr {Γh : LftCtx} {T_dh : TypeDecl} {Gh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh) =>
        SubtypeDTF.substDeclTrans hD hdr' (hr βs hfr)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .fnPtr he₀ he₁ hlen L hc hs hr
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | fnPtr m C₀ fs f₀ =>
          let X : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes ∪
            (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
            (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
            (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪ Γ.lifetimes
          have hX : ∀ {βs : List Lifetime}, (∀ β ∈ βs, β ∉ X) →
              (∀ γ ∈ βs, γ ∉ Γ.live) ∧ (∀ γ ∈ βs, γ ∉ T_d.boundLifetimes) ∧
              (∀ γ ∈ βs, γ ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes) ∧
              (∀ γ ∈ βs, some γ ∉ αs) ∧ (∀ γ ∈ βs, some γ ∉ αs') ∧
              (∀ γ ∈ βs, ∀ v ∈ τs, γ ∉ v.allLifetimes) ∧
              (∀ γ ∈ βs, ∀ v ∈ τs', γ ∉ v.allLifetimes) := by
            intro βs hβ
            refine ⟨fun γ hb hm => hβ γ hb (by
                have := LftCtx.live_sub_lifetimes Γ γ hm
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by
                have : γ ∈ (αs.filterMap id).toFinset :=
                  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by
                have : γ ∈ (αs'.filterMap id).toFinset :=
                  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb v hv hm => hβ γ hb (by
                have : γ ∈ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
                  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb v hv hm => hβ γ hb (by
                have : γ ∈ (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
                  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
                simp only [X, Finset.mem_union]; tauto)⟩
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
            fun hp he hlv hlw => ?_⟩
          · -- conjunct 1
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC' hτs' hτ'
            subst hm hC' hτs' hτ'
            refine SubtypeDTF.fnPtr_into_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes)
              hdr.wf.closed' (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨-, hcC, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hle₁ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs)
            have hle₂ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs')
            have h12 : Ctx.Le (Γ'.extend βs (fnCx T_d C₀ βs αs))
                (Γ'.extend βs (fnCx T_d C₀ βs αs')) :=
              LftCtx.extend_ctxLe_of_satisfies Γ' βs (fnPtrHdr_sat fun c hc' =>
                ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂),
                 LftComp.le_of_cov hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂)⟩)
            have hlw' := hlw
            rw [Value.substDecl_fnPtr_eq] at hlw'
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw' hfr.1
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv hfr.1
            refine ⟨hT, hγf, hcl₀, hcC, fun c hc' => h12.lftLe (hsat₁ c hc'), fun k hk => ?_, ?_⟩
            · have hk' : k < τs₁.length := by simpa using (hlen ▸ (by simpa using hk : k < (fs.map
                  (fun x => x.substDecl T_d (((αs.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                    (τs.map (Value.shiftLft 0)))).length))
              have ih := ihs βs hfr₀ k hk' hdr' (by rw [hrw]; exact hle₁) (hfk k hk)
              have hres := ih.2.2.2 (Variance.contra_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk'))
              rw [hrw] at hres
              exact hres.mono h12
            · have ih := ihr βs hfr₀ hdr' (by rw [hrw]; exact hle₁) hf0
              have hres := ih.1 hp hrwr hclvr (by have h := hclwr; rw [hrwr'] at h; exact h)
              rw [hrw] at hres
              exact hres.mono h12
          · -- conjunct 2
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC' hτs' hτ'
            subst hm hC' hτs' hτ'
            refine SubtypeDTF.fnPtr_into_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes)
              hdr.wf.closed (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨-, hcC, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hle₁ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs')
            have hle₂ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs)
            have h12 : Ctx.Le (Γ'.extend βs (fnCx T_d C₀ βs αs'))
                (Γ'.extend βs (fnCx T_d C₀ βs αs)) :=
              LftCtx.extend_ctxLe_of_satisfies Γ' βs (fnPtrHdr_sat fun c hc' =>
                ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂),
                 LftComp.le_of_contra hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂)⟩)
            have hlw' := hlw
            rw [Value.substDecl_fnPtr_eq] at hlw'
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw' hfr.1
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv hfr.1
            refine ⟨hT, hγf, hcl₀, hcC, fun c hc' => h12.lftLe (hsat₁ c hc'), fun k hk => ?_, ?_⟩
            · have hk' : k < τs₁.length := by simpa using (hlen ▸ (by simpa using hk : k < (fs.map
                  (fun x => x.substDecl T_d (((αs'.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                    (τs'.map (Value.shiftLft 0)))).length))
              have ih := ihs βs hfr₀ k hk' hdr' (by rw [hrw]; exact hle₁) (hfk k hk)
              have hres := ih.2.2.1 (Variance.cov_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk'))
              rw [hrw] at hres
              exact hres.mono h12
            · have ih := ihr βs hfr₀ hdr' (by rw [hrw]; exact hle₁) hf0
              have hres := ih.2.1 hp hrwr hclvr (by have h := hclwr; rw [hrwr'] at h; exact h)
              rw [hrw] at hres
              exact hres.mono h12
          · -- conjunct 3
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC hτs hτ
            subst hm hC hτs hτ
            refine SubtypeDTF.fnPtr_from_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes)
              hdr.wf.closed (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes ∪
              (Value.fnPtr n C' τs'₁ τ').allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨hcC', -, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hleX := fnPtrHdr_ctx hΓ hβΓ (LftVarConstraint.openFree (βs.map some) C')
            have hlv' := hlv
            rw [Value.substDecl_fnPtr_eq] at hlv'
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv' hfr.1
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw hfr.1
            refine ⟨hT, hγf, hcl₀, hcC', fnPtrHdr_sat' hsat₁ fun c hc' =>
                ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX),
                 LftComp.le_of_cov hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX)⟩,
              fun k hk => ?_, ?_⟩
            · have hk' : k < (fs.map (fun x => x.substDecl T_d
                  (((αs'.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                  (τs'.map (Value.shiftLft 0)))).length := by simpa using hk
              have ih := ihs βs hfr₀ k hk' hdr' hleX (hfk k hk)
              exact ih.2.1 (Variance.contra_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (hclws _ (List.getElem_mem _))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
            · have ih := ihr βs hfr₀ hdr' hleX hf0
              exact ih.2.2.1 hp hrwr (by have h := hclvr; rw [hrwr'] at h; exact h) hclwr
          · -- conjunct 4
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC hτs hτ
            subst hm hC hτs hτ
            refine SubtypeDTF.fnPtr_from_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes)
              hdr.wf.closed' (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
              (Value.fnPtr n C' τs'₁ τ').allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨hcC', -, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hleX := fnPtrHdr_ctx hΓ hβΓ (LftVarConstraint.openFree (βs.map some) C')
            have hlv' := hlv
            rw [Value.substDecl_fnPtr_eq] at hlv'
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv' hfr.1
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw hfr.1
            refine ⟨hT, hγf, hcl₀, hcC', fnPtrHdr_sat' hsat₁ fun c hc' =>
                ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX),
                 LftComp.le_of_contra hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX)⟩,
              fun k hk => ?_, ?_⟩
            · have hk' : k < (fs.map (fun x => x.substDecl T_d
                  (((αs.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                  (τs.map (Value.shiftLft 0)))).length := by simpa using hk
              have ih := ihs βs hfr₀ k hk' hdr' hleX (hfk k hk)
              exact ih.1 (Variance.cov_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (hclws _ (List.getElem_mem _))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
            · have ih := ihr βs hfr₀ hdr' hleX hf0
              exact ih.2.2.2 hp hrwr (by have h := hclvr; rw [hrwr'] at h; exact h) hclwr
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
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
  | @SubtypeDTF.resLoanLeft _ _ Γ' Α₀ v w α β τp τc τf e he hpc₀ hcf₀ hsub hce hguard hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoanLeft he hpc₀ hcf₀ hsub hce hguard hs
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
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x)⟩,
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
                ((by first | exact hdr.wf.compatSub₀ hpc hgp.ty.wf hgc.ty.wf | exact hdr.wf.compatSub₁ hpc hgp.ty.wf hgc.ty.wf)) ((by first | exact hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ hcf hgc.ty.wf hgf.ty.wf))
                (Subtype.trans hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst hgc.ty.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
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
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).1 hp he
          (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).2.1 hp he
            (by lcv_close) (by lcv_close)), hpre⟩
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
                  · exact hgp.ty.lftScoped x hx⟩,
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
  | @SubtypeDTF.resLoanRight _ _ Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs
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
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x)⟩,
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
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeDTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.wf.compatSub₀ hw.1 hgp.ty.wf hgc.ty.wf | exact hdr.wf.compatSub₁ hw.1 hgp.ty.wf hgc.ty.wf)
              · exact (by first | exact hdr.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf)
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  | @SubtypeDTF.resBorrowRight _ _ Γ' Α₀ v w α β τp τf he hs => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resBorrowRight he hs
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
                  · exact hgp.ty.lftScoped x hx⟩,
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
              apply SubtypeDTF.resBorrowRight rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeDTF.resBorrowRight rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  | @SubtypeDTF.resLoan _ _ Γ' Α₀ v w α α' β β' τp τ'p τc τ'c τf τ'f he0 he1 hα hβ hp hc hff => by
      have ihp := SubtypeDTF.substDeclTrans hD hdr hp
      have ihc := SubtypeDTF.substDeclTrans hD hdr hc
      have ihf := SubtypeDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoan he0 he1 hα hβ hp hc hff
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
                  (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.1 hpol hef
                  (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.1 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.1 hpol hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.2 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.2 hpol hef (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  | @SubtypeDTF.resBorrow _ _ Γ' Α₀ v w α α' β β' τp τ'p τf τ'f he0 he1 hα hβ hp hff => by
      have ihp := SubtypeDTF.substDeclTrans hD hdr hp
      have ihf := SubtypeDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resBorrow he0 he1 hα hβ hp hff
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
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.1 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.2 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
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
  | @SubtypeDTF.mutBorrow _ _ Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur => by
      have ihp := SubtypeDTF.substDeclTrans hD hdr hprom
      have ihc := SubtypeDTF.substDeclTrans hD hdr hcur
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur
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
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_close) (by lcv_close))
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.1 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcov hp)))
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.2 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcon hp)))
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
  | @SubtypeDTF.bot _ _ Γ' Α₀ v w τ τb he0 he1 hforget hcompat => by
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtypeRecV hD (hdr.wfInst hf.ty.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.ty.wf).symm)),
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtypeRecV hD (hdr.wfInst' hf.ty.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.ty.wf))⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.bot_iff.mp hf.ty.wf)).symm) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compat (Value.WellFormed.bot_iff.mp hf.ty.wf)) (hg ▸ hcompat))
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
  | @SubtypeDTF.adt _ _ Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv => by
      have ihv := fun j hj => SubtypeVDTF.substDeclTrans hD hdr (hsv j hj)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv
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
              (by simp only [List.length_map]; omega) ?_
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
              (by simp only [List.length_map]; omega) ?_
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
              (by simp only [List.length_map]; omega) ?_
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
              (by simp only [List.length_map]; omega) ?_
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
  | @SubtypeDTF.cons _ _ Γ' Α₀ v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .cons he0 he1 hlenσ hcompat hlenu hus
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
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
  | @SubtypeDTF.consAdt _ _ Γ' Α₀ v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus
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
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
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
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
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
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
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
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SubtypeDTF.adtStruct _ _ Γ' Α₀ v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w :=
        .adtStruct he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
  | @SubtypeDTF.adtStructAdt _ _ Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus => by
      have ihus := fun i hi => SubtypeDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w :=
        .adtStructAdt he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus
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
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
  | @SharedDTF.mutBorrow _ _ Γ' v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur => by
      have ihp := SharedDTF.substDeclTrans hD hdr hprom
      have ihc := SharedDTF.substDeclTrans hD hdr hcur
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .mutBorrow he0 he1 hle hprom hcur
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
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_close) (by lcv_close))
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.2.1 hp hgce (by lcv_close) (by lcv_close))
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.2.2 hp hgce (by lcv_close) (by lcv_close))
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
  | @SharedDTF.resBorrow _ _ Γ' v w α α' β β' τp τ'p τf τ'f he0 he1 hα hβ hp hff => by
      have ihp := SharedDTF.substDeclTrans hD hdr hp
      have ihf := SharedDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resBorrow he0 he1 hα hβ hp hff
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
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              ((ihp hΓ hgp).2.2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              ((ihp hΓ hgp).2.2.2 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
      | var a => exact hdr.svarTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  | @SharedDTF.resLoan _ _ Γ' v w α α' β β' τp τ'p τc τ'c τf τ'f he0 he1 hα hβ hp hc hff => by
      have ihc := SharedDTF.substDeclTrans hD hdr hc
      have ihf := SharedDTF.substDeclTrans hD hdr hff
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resLoan he0 he1 hα hβ hp hc hff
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
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((hep ▸ hp).trans hcp.symm)
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.1 hpol hef
                (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              (hcp.trans (hep ▸ hp))
              ((ihc hΓ hgc).2.2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.2.1 hpol
                hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj
                (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              (hcp.symm.trans (hep ▸ hp))
              ((ihc hΓ hgc).2.2.2 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.2.2 hpol
                hef (by lcv_close) (by lcv_close))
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
                  · exact hgp.ty.lftScoped x hx⟩⟩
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
                  · exact hgp.ty.lftScoped x hx⟩⟩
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
  | @SharedDTF.resLoanLeft _ _ Γ' v w α β τp τc τf he hpc₀ hcf₀ hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resLoanLeft he hpc₀ hcf₀ hs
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
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x)⟩⟩
            have hpc := (Value.WellFormed.resLoan_iff.mp hf.ty.wf).1
            have hcf := hpc.symm.trans (Value.WellFormed.resLoan_iff.mp hf.ty.wf).2.1
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resLoanLeft rfl
                ((by first | exact hdr.wf.compatSub₀ hpc hgp hgc.ty.wf | exact hdr.wf.compatSub₁ hpc hgp hgc.ty.wf))
                ((by first | exact hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ hcf hgc.ty.wf hgf.ty.wf))
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                  (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resLoanLeft rfl
                ((by first | exact hdr.wf.compatSub₀ hpc hgp hgc.ty.wf | exact hdr.wf.compatSub₁ hpc hgp hgc.ty.wf))
                ((by first | exact hdr.wf.compatSub₀ hcf hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ hcf hgc.ty.wf hgf.ty.wf))
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hml).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                  (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.svarTrans hΓ hf d).2.2.1, (hdr.svarTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), hpre⟩
  | @SharedDTF.resLoanRightF _ _ Γ' v w α β τp τc τf he hd hpc hcf hs => by
      have ih := SharedDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .resLoanRightF he hd hpc hcf hs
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
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x)⟩⟩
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
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SharedDTF.resLoanRightF rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.wf.compatSub₀ hw.1 hgp hgc.ty.wf | exact hdr.wf.compatSub₁ hw.1 hgp hgc.ty.wf)
              · exact (by first | exact hdr.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf | exact hdr.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.ty.wf hgf.ty.wf)
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                    (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.svarTrans hΓ hf d).1, (hdr.svarTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRightF rfl hd hpc hcf ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resLoanRightF rfl hd hpc hcf ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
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
  | @SharedDTF.bot _ _ Γ' v w τ τb he0 he1 hcompat => by
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .bot he0 he1 hcompat
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun _ he _ _ => .bot rfl rfl (Compat.trans (hdr.compat hf.ty.wf) (he ▸ hcompat)),
        fun _ he _ _ => .bot rfl rfl (Compat.trans (hdr.compat hf.ty.wf).symm (he ▸ hcompat))⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.svarTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl
              (Compat.trans (hg ▸ hcompat) (hdr.compat (Value.WellFormed.bot_iff.mp hf.ty.wf)))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.svarTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl
              (Compat.trans (hg ▸ hcompat)
                (hdr.compat (Value.WellFormed.bot_iff.mp hf.ty.wf)).symm)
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
  | @SharedDTF.adt _ _ Γ' v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsh => by
      have ihs := fun j hj => SharedVDTF.substDeclTrans hD hdr (hsh j hj)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .adt he0 he1 hd hlenb hlft hlenσ hsh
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
              (by simp only [List.length_map]; omega) ?_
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
              (by simp only [List.length_map]; omega) ?_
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
              (by simp only [List.length_map]; omega) ?_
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
              (by simp only [List.length_map]; omega) ?_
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
  | @SharedDTF.cons _ _ Γ' v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .cons he0 he1 hlenσ hcompat hlenu hus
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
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
  | @SharedDTF.consAdt _ _ Γ' v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus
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
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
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
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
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
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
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
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.svarTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  | @SharedDTF.adtStruct _ _ Γ' v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w :=
        .adtStruct he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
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
  | @SharedDTF.adtStructAdt _ _ Γ' v w U U_d bs bs' σs σs' he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus => by
      have ihus := fun i hi => SharedDTF.substDeclTrans hD hdr (hus i hi)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w :=
        .adtStructAdt he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus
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
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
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

  | @SharedDTF.fnPtr _ _ Γ' v w n C C' τs₁ τs'₁ τ τ' he₀ he₁ hlen L hc hs hr => by
      have ihs := fun βs hfr k hk {Γh : LftCtx} {T_dh : TypeDecl} {Gh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh) =>
        SharedDTF.substDeclTrans hD hdr' (hs βs hfr k hk)
      have ihr := fun βs hfr {Γh : LftCtx} {T_dh : TypeDecl} {Gh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh) =>
        SharedDTF.substDeclTrans hD hdr' (hr βs hfr)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .fnPtr he₀ he₁ hlen L hc hs hr
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.svarTrans hΓ hf d
      | symbolic s' l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | fnPtr m C₀ fs f₀ =>
          let X : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes ∪
            (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
            (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
            (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪ Γ.lifetimes
          have hX : ∀ {βs : List Lifetime}, (∀ β ∈ βs, β ∉ X) →
              (∀ γ ∈ βs, γ ∉ Γ.live) ∧ (∀ γ ∈ βs, γ ∉ T_d.boundLifetimes) ∧
              (∀ γ ∈ βs, γ ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes) ∧
              (∀ γ ∈ βs, some γ ∉ αs) ∧ (∀ γ ∈ βs, some γ ∉ αs') ∧
              (∀ γ ∈ βs, ∀ v ∈ τs, γ ∉ v.allLifetimes) ∧
              (∀ γ ∈ βs, ∀ v ∈ τs', γ ∉ v.allLifetimes) := by
            intro βs hβ
            refine ⟨fun γ hb hm => hβ γ hb (by
                have := LftCtx.live_sub_lifetimes Γ γ hm
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by
                have : γ ∈ (αs.filterMap id).toFinset :=
                  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb hm => hβ γ hb (by
                have : γ ∈ (αs'.filterMap id).toFinset :=
                  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb v hv hm => hβ γ hb (by
                have : γ ∈ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
                  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
                simp only [X, Finset.mem_union]; tauto),
              fun γ hb v hv hm => hβ γ hb (by
                have : γ ∈ (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
                  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
                simp only [X, Finset.mem_union]; tauto)⟩
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
            fun hp he hlv hlw => ?_⟩
          · -- conjunct 1
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC' hτs' hτ'
            subst hm hC' hτs' hτ'
            refine SharedDTF.fnPtr_into_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes)
              hdr.wf.closed' (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨-, hcC, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hle₁ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs)
            have hle₂ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs')
            have h12 : Ctx.Le (Γ'.extend βs (fnCx T_d C₀ βs αs))
                (Γ'.extend βs (fnCx T_d C₀ βs αs')) :=
              LftCtx.extend_ctxLe_of_satisfies Γ' βs (fnPtrHdr_sat fun c hc' =>
                ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂),
                 LftComp.le_of_cov hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂)⟩)
            have hlw' := hlw
            rw [Value.substDecl_fnPtr_eq] at hlw'
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw' hfr.1
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv hfr.1
            refine ⟨hT, hγf, hcl₀, hcC, fun c hc' => h12.lftLe (hsat₁ c hc'), fun k hk => ?_, ?_⟩
            · have hk' : k < τs₁.length := by simpa using (hlen ▸ (by simpa using hk : k < (fs.map
                  (fun x => x.substDecl T_d (((αs.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                    (τs.map (Value.shiftLft 0)))).length))
              have ih := ihs βs hfr₀ k hk' hdr' (by rw [hrw]; exact hle₁) (hfk k hk)
              have hres := ih.2.2.2 (Variance.contra_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk'))
              rw [hrw] at hres
              exact hres.mono h12
            · have ih := ihr βs hfr₀ hdr' (by rw [hrw]; exact hle₁) hf0
              have hres := ih.1 hp hrwr hclvr (by have h := hclwr; rw [hrwr'] at h; exact h)
              rw [hrw] at hres
              exact hres.mono h12
          · -- conjunct 2
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC' hτs' hτ'
            subst hm hC' hτs' hτ'
            refine SharedDTF.fnPtr_into_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes)
              hdr.wf.closed (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨-, hcC, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hle₁ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs')
            have hle₂ := fnPtrHdr_ctx hΓ hβΓ (fnCx T_d C₀ βs αs)
            have h12 : Ctx.Le (Γ'.extend βs (fnCx T_d C₀ βs αs'))
                (Γ'.extend βs (fnCx T_d C₀ βs αs)) :=
              LftCtx.extend_ctxLe_of_satisfies Γ' βs (fnPtrHdr_sat fun c hc' =>
                ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂),
                 LftComp.le_of_contra hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hle₂)⟩)
            have hlw' := hlw
            rw [Value.substDecl_fnPtr_eq] at hlw'
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw' hfr.1
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv hfr.1
            refine ⟨hT, hγf, hcl₀, hcC, fun c hc' => h12.lftLe (hsat₁ c hc'), fun k hk => ?_, ?_⟩
            · have hk' : k < τs₁.length := by simpa using (hlen ▸ (by simpa using hk : k < (fs.map
                  (fun x => x.substDecl T_d (((αs'.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                    (τs'.map (Value.shiftLft 0)))).length))
              have ih := ihs βs hfr₀ k hk' hdr' (by rw [hrw]; exact hle₁) (hfk k hk)
              have hres := ih.2.2.1 (Variance.cov_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk'))
              rw [hrw] at hres
              exact hres.mono h12
            · have ih := ihr βs hfr₀ hdr' (by rw [hrw]; exact hle₁) hf0
              have hres := ih.2.1 hp hrwr hclvr (by have h := hclwr; rw [hrwr'] at h; exact h)
              rw [hrw] at hres
              exact hres.mono h12
          · -- conjunct 3
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC hτs hτ
            subst hm hC hτs hτ
            refine SharedDTF.fnPtr_from_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes)
              hdr.wf.closed (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes ∪
              (Value.fnPtr n C' τs'₁ τ').allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨hcC', -, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hleX := fnPtrHdr_ctx hΓ hβΓ (LftVarConstraint.openFree (βs.map some) C')
            have hlv' := hlv
            rw [Value.substDecl_fnPtr_eq] at hlv'
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv' hfr.1
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw hfr.1
            refine ⟨hT, hγf, hcl₀, hcC', fnPtrHdr_sat' hsat₁ fun c hc' =>
                ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX),
                 LftComp.le_of_cov hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX)⟩,
              fun k hk => ?_, ?_⟩
            · have hk' : k < (fs.map (fun x => x.substDecl T_d
                  (((αs'.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                  (τs'.map (Value.shiftLft 0)))).length := by simpa using hk
              have ih := ihs βs hfr₀ k hk' hdr' hleX (hfk k hk)
              exact ih.2.1 (Variance.contra_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (hclws _ (List.getElem_mem _))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
            · have ih := ihr βs hfr₀ hdr' hleX hf0
              exact ih.2.2.1 hp hrwr (by have h := hclvr; rw [hrwr'] at h; exact h) hclwr
          · -- conjunct 4
            rw [Value.substDecl_fnPtr_eq] at he
            injection he with hm hC hτs hτ
            subst hm hC hτs hτ
            refine SharedDTF.fnPtr_from_substDecl (L ∪ X ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes)
              hdr.wf.closed' (by simpa using hlen) (fun βs hfr => ?_)
            have hfr₀ := hfr.mono (Y := L ∪ Γ'.lifetimes ∪
              ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
              (Value.fnPtr n C' τs'₁ τ').allLifetimes)
              (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            rw [Value.substDecl_fnPtr_eq] at hfr₀
            obtain ⟨hβΓ, hT, hγf, hγα, hγα', hγτ, hγτ'⟩ := hX (fun β hβ hm => hfr.not_mem hβ (by
              simp only [Finset.mem_union]; tauto))
            obtain ⟨hfk, hf0, hcl₀, hCv⟩ := hf.fnPtr_open hD (hfr.mono (fun x hx => by
              simp only [X, Finset.mem_union] at hx ⊢; tauto))
            obtain ⟨hrw, -, hrws, hrwr⟩ := fnPtr_inst_rw hT hγf hcl₀ αs hdr.wf.closed
            obtain ⟨-, -, hrws', hrwr'⟩ := fnPtr_inst_rw hT hγf hcl₀ αs' hdr.wf.closed'
            obtain ⟨hcC', -, hsat₁⟩ := hc βs hfr₀
            rw [hrw] at hsat₁
            have hdr' := hdr.addLives hβΓ hT hγα hγα' hγτ hγτ'
            have hleX := fnPtrHdr_ctx hΓ hβΓ (LftVarConstraint.openFree (βs.map some) C')
            have hlv' := hlv
            rw [Value.substDecl_fnPtr_eq] at hlv'
            obtain ⟨hclvs, hclvr⟩ := Value.fnPtr_openBody_closed hlv' hfr.1
            obtain ⟨hclws, hclwr⟩ := Value.fnPtr_openBody_closed hlw hfr.1
            refine ⟨hT, hγf, hcl₀, hcC', fnPtrHdr_sat' hsat₁ fun c hc' =>
                ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX),
                 LftComp.le_of_contra hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr'.lft l hl).mono hleX)⟩,
              fun k hk => ?_, ?_⟩
            · have hk' : k < (fs.map (fun x => x.substDecl T_d
                  (((αs.map LftVar.ofOpt)).map (·.map (LftVar.shift 0)))
                  (τs.map (Value.shiftLft 0)))).length := by simpa using hk
              have ih := ihs βs hfr₀ k hk' hdr' hleX (hfk k hk)
              exact ih.1 (Variance.cov_le_reverse hp)
                (by simp only [List.getElem_map]; exact hrws _ (List.getElem_mem hk))
                (hclws _ (List.getElem_mem _))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hk))
                  rw [hrws' _ (List.getElem_mem hk)] at h
                  exact h)
            · have ih := ihr βs hfr₀ hdr' hleX hf0
              exact ih.2.2.2 hp hrwr (by have h := hclvr; rw [hrwr'] at h; exact h) hclwr
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩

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
