/-
  BorrowCheck.BC.Proofs.DeepTF.SubstDeclTrans — composing an ADT header's
  variance transport onto one side of an arbitrary deep trans-free derivation,
  by structural recursion on that derivation (regular and shared, mutually).

  Deep counterpart of `SubtypeTF.substDeclTrans` (`TransFree.lean`): at a
  `Subtype-FnPtr` or `Subtype-SharedBorrow` partner the recursion continues into
  the (now deep) premises instead of appealing to core transitivity. The shared
  half is new: `SharedSubtype` has primitive transitivity, so the core
  `SharedSubtype.substDeclTrans` never needed it.

  At a `Subtype-FnPtr` partner the premises compare the components after
  `replace_dead(Γ', γ, ·)` at a fresh `γ`; those of the declared pointer are its
  components instantiated at the replaced arguments (`fnPtr_repl_pieces`), so the
  recursion continues with the header moved along `replace_dead` at the (callable) type
  variables of the pointer and under its binders (`SubstHdrD.fnPtrHdr`).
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
theorem WfDeclTyS.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {SG : Nat → Bool}
    {p : Variance}
    {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hf : WfDeclTyS D SG p T_d (.fnPtr m C₀ fs f₀)) {βs : List Lifetime}
    (hfr : Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes)) :
    (∀ k (hk : k < fs.length),
      WfDeclTyS D SG p.reverse (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
    WfDeclTyS D SG p (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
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

/-! ### Function pointers under a header, after `replace_dead`

A deep comparison with an instantiated declared function pointer has its premises at a
fresh `γ`, between the components after `replace_dead(Γ', γ, ·)`, which are the
components instantiated at the replaced arguments (`Value.substDecl_mapOpt_repl`). The
walk continues there with the header moved along `replace_dead` (`SubstHdrD.repl`) at the
type variables of the pointer, which are `callable`, and under the binders
(`SubstHdrD.addLives`). -/

/-- The guard `G` restricted to the type variables in `X` (proof-only). -/
def restrictG (T_d : TypeDecl) (X : Finset String) (G : Nat → Bool) : Nat → Bool :=
  fun j => G j && (T_d.typeVars[j]?.any (fun b => decide (b.name ∈ X)))

theorem restrictG_eq_true {T_d : TypeDecl} {X : Finset String} {G : Nat → Bool} {j : Nat}
    (hj : j < T_d.typeVars.length) :
    restrictG T_d X G j = true ↔ G j = true ∧ (T_d.typeVars[j]).name ∈ X := by
  simp [restrictG, List.getElem?_eq_getElem hj]

theorem WfDeclTyG.restrict {D : DeclCtx} {G : Nat → Bool} {p : Variance} {T_d : TypeDecl}
    {βs : List Lifetime} {g : Value} (h : WfDeclTyG D G p (T_d.extendLfts βs) g)
    {X : Finset String} (hX : g.tyvars ⊆ X) :
    WfDeclTyG D (restrictG T_d X G) p (T_d.extendLfts βs) g :=
  ⟨h.ty, fun j hj hm => (restrictG_eq_true (T_d := T_d) hj).2 ⟨h.guard j hj hm, hX hm⟩⟩

theorem WfDeclTyS.restrict {D : DeclCtx} {SG : Nat → Bool} {p : Variance} {T_d : TypeDecl}
    {βs : List Lifetime} {g : Value} (h : WfDeclTyS D SG p (T_d.extendLfts βs) g)
    {X : Finset String} (hX : g.tyvars ⊆ X) :
    WfDeclTyS D (restrictG T_d X SG) p (T_d.extendLfts βs) g :=
  ⟨h.ty, fun j hj hm => (restrictG_eq_true (T_d := T_d) hj).2 ⟨h.guard j hj hm, hX hm⟩⟩

/-- `WfDeclTyG.fnPtr_open`, at the guard restricted to the type variables of the pointer. -/
theorem WfDeclTyG.fnPtr_openR {D : DeclCtx} (hD : D.WellFormed) {G : Nat → Bool} {p : Variance}
    {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hf : WfDeclTyG D G p T_d (.fnPtr m C₀ fs f₀)) {βs : List Lifetime}
    (hfr : Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes)) :
    (∀ k (hk : k < fs.length),
      WfDeclTyG D (restrictG T_d (Value.fnPtr m C₀ fs f₀).tyvars G) p.reverse
        (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
    WfDeclTyG D (restrictG T_d (Value.fnPtr m C₀ fs f₀).tyvars G) p (T_d.extendLfts βs)
      (f₀.openBody (βs.map some)) := by
  obtain ⟨hfs, hf₀, -, -⟩ := hf.fnPtr_open hD hfr
  refine ⟨fun k hk => (hfs k hk).restrict ?_, hf₀.restrict ?_⟩
  · intro a hm
    rw [Value.openBody, Value.tyvars_openLft_eq] at hm
    simp only [Value.tyvars]
    exact Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hm)
  · intro a hm
    rw [Value.openBody, Value.tyvars_openLft_eq] at hm
    simp only [Value.tyvars]
    exact Finset.mem_union_right _ hm

/-- `WfDeclTyS.fnPtr_open`, at the guard restricted to the type variables of the pointer. -/
theorem WfDeclTyS.fnPtr_openR {D : DeclCtx} (hD : D.WellFormed) {SG : Nat → Bool}
    {p : Variance}
    {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hf : WfDeclTyS D SG p T_d (.fnPtr m C₀ fs f₀)) {βs : List Lifetime}
    (hfr : Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes)) :
    (∀ k (hk : k < fs.length),
      WfDeclTyS D (restrictG T_d (Value.fnPtr m C₀ fs f₀).tyvars SG) p.reverse
        (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
    WfDeclTyS D (restrictG T_d (Value.fnPtr m C₀ fs f₀).tyvars SG) p (T_d.extendLfts βs)
      (f₀.openBody (βs.map some)) := by
  obtain ⟨hfs, hf₀, -, -⟩ := hf.fnPtr_open hD hfr
  refine ⟨fun k hk => (hfs k hk).restrict ?_, hf₀.restrict ?_⟩
  · intro a hm
    rw [Value.openBody, Value.tyvars_openLft_eq] at hm
    simp only [Value.tyvars]
    exact Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hm)
  · intro a hm
    rw [Value.openBody, Value.tyvars_openLft_eq] at hm
    simp only [Value.tyvars]
    exact Finset.mem_union_right _ hm

/-- The lifetimes a fresh choice avoids for a declared function pointer `fP` under a
    header (proof-only). -/
noncomputable def fnAvoid (T_d : TypeDecl) (fP : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (Γ' : LftCtx) : Finset Lifetime :=
  T_d.boundLifetimes ∪ fP.allLifetimes ∪ (αs.filterMap id).toFinset ∪
    (αs'.filterMap id).toFinset ∪ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
    (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪ Γ'.lifetimes

theorem fnAvoid_args {T_d : TypeDecl} {fP : Value} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {Γ' : LftCtx} {x : Lifetime}
    (hx : x ∉ fnAvoid T_d fP αs αs' τs τs' Γ') :
    x ∉ T_d.boundLifetimes ∧ x ∉ fP.allLifetimes ∧ some x ∉ αs ∧ some x ∉ αs' ∧
      (∀ v ∈ τs, x ∉ v.allLifetimes) ∧ (∀ v ∈ τs', x ∉ v.allLifetimes) ∧
      x ∉ Γ'.lifetimes := by
  simp only [fnAvoid, Finset.mem_union, not_or] at hx
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := hx
  refine ⟨h₁, h₂, fun hm => h₃ ?_, fun hm => h₄ ?_, fun v hv hm => h₅ ?_, fun v hv hm => h₆ ?_,
    h₇⟩
  · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
  · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)

/-- **The replaced components of an instantiated declared function pointer** are the
    components instantiated at the replaced arguments, opened. -/
theorem fnPtr_repl_pieces {Γ : LftCtx} {γ : Lifetime} {T_d : TypeDecl} {m : Nat}
    {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value} {βs : List Lifetime}
    (hS : (Value.fnPtr m C₀ fs f₀).allLifetimes ⊆ T_d.boundLifetimes)
    (hne : (Value.fnPtr m C₀ fs f₀).noEmptyLifetime)
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes)
    (hγf : ∀ β ∈ βs, β ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀))
    {as : List (Option Lifetime)} {ts : List Value} (hts : ∀ v ∈ ts, v.Closed)
    {C' : List LftVarConstraint} {τs' : List Value} {τ' : Value}
    (he : (Value.fnPtr m C₀ fs f₀).substDecl T_d (as.map LftVar.ofOpt) ts = .fnPtr m C' τs' τ') :
    LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C') =
        fnCx T_d C₀ βs (T_d.replArgs [] (Γ.substDead γ) as) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
      τs'.length = fs.length ∧
      (∀ k (hk : k < τs'.length) (hk' : k < fs.length),
        ((τs'[k]).mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some) =
          fnFx T_d fs[k] βs (T_d.replArgs [] (Γ.substDead γ) as)
            (ts.map (Value.mapOptLifetimes (Γ.substDead γ)))) ∧
      (τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some) =
        fnFx T_d f₀ βs (T_d.replArgs [] (Γ.substDead γ) as)
          (ts.map (Value.mapOptLifetimes (Γ.substDead γ))) := by
  have h := Value.substDecl_mapOpt_repl (ηs := []) (Γ.substDead γ) hne
    (fun x hx => Finset.mem_union_left _ (hS hx)) as ts
  rw [TypeDecl.extendLfts_nil_eq, he, Value.substDecl_fnPtr_eq] at h
  simp only [Value.mapOptLifetimes] at h
  injection h with _ hC hfs hf
  have hts' : ∀ v ∈ ts.map (Value.mapOptLifetimes (Γ.substDead γ)), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff _ u).mpr (hts u hu)
  obtain ⟨hCx, hclx, hfx, hfr⟩ :=
    fnPtr_inst_rw hT hγf hcl (T_d.replArgs [] (Γ.substDead γ) as) hts'
  refine ⟨by rw [hC]; exact hCx, by rw [hC]; exact hclx,
    by simpa using congrArg List.length hfs, fun k hk hk' => ?_, by rw [hf]; exact hfr⟩
  have h := congrArg (fun l => l[k]?) hfs
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
    Option.map_some, Option.some.injEq] at h
  rw [h]
  exact hfx _ (List.getElem_mem hk')

/-- The opened components of a function pointer, after a map of their lifetimes, are
    closed. -/
theorem Value.fnPtr_mapOpt_open_closed {n : Nat} {C : List LftVarConstraint} {τs : List Value}
    {τ : Value} (g : Option Lifetime → Option Lifetime) (hc : (Value.fnPtr n C τs τ).Closed)
    {βs : List Lifetime} (hβ : βs.length = n) :
    (∀ τ₀ ∈ τs, ((τ₀.mapOptLifetimes g).openBody (βs.map some)).Closed) ∧
      ((τ.mapOptLifetimes g).openBody (βs.map some)).Closed := by
  have he : (Value.fnPtr n C τs τ).mapOptLifetimes g = Value.fnPtr n
      (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimes g))
      (τ.mapOptLifetimes g) := by
    simp [Value.mapOptLifetimes]
  have hcm := (Value.closedIn_mapOptLifetimes_iff g (Value.fnPtr n C τs τ) (A := [])).mpr hc
  rw [he] at hcm
  obtain ⟨hcl, hclr⟩ := Value.fnPtr_openBody_closed hcm hβ
  exact ⟨fun τ₀ h₀ => hcl _ (List.mem_map_of_mem h₀), hclr⟩

section FnPtrHdr

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {G SG : Nat → Bool}

/-- **The header for the components of a declared function pointer `fP`**, at a fresh
    `γ` and an opening `β⃗`: moved along `replace_dead(Γ', γ, ·)` at the type variables of
    `fP` (`SubstHdrD.repl`), then under the binders `β⃗` (`SubstHdrD.addLives`). -/
theorem SubstHdrD.fnPtrHdr (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {fP : Value} (hcf : fP.Callable D T_d.tyVarCtx) {γ : Lifetime}
    (hγ : γ ∉ fnAvoid T_d fP αs αs' τs τs' Γ') {m : Nat} {βs : List Lifetime}
    (hβ : Fresh m βs ((Γ'.freshBelow γ).lifetimes ∪ fnAvoid T_d fP αs αs' τs τs' Γ')) :
    SubstHdrD D Δ ((Γ'.freshBelow γ).addLives βs) (T_d.extendLfts βs)
      (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs) βs)
      (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs') βs)
      (τs.map (Value.mapOptLifetimes (Γ'.substDead γ)))
      (τs'.map (Value.mapOptLifetimes (Γ'.substDead γ)))
      (restrictG T_d fP.tyvars G) (restrictG T_d fP.tyvars SG) := by
  obtain ⟨-, -, -, -, hγτ, hγτ', hγΓ⟩ := fnAvoid_args hγ
  have hR := hdr.repl hΓ hγΓ hγτ hγτ' (G' := restrictG T_d fP.tyvars G)
    (SG' := restrictG T_d fP.tyvars SG)
    (fun j hj h => ⟨((restrictG_eq_true hj).1 h).1,
      hcf.tyVarCallable_of_mem _ ((restrictG_eq_true hj).1 h).2⟩)
    (fun j hj h => ⟨((restrictG_eq_true hj).1 h).1,
      hcf.tyVarCallable_of_mem _ ((restrictG_eq_true hj).1 h).2⟩)
    (fun j hj h => (restrictG_eq_true hj).2
      ⟨hdr.gsg j hj ((restrictG_eq_true hj).1 h).1, ((restrictG_eq_true hj).1 h).2⟩)
  have hβX : ∀ β ∈ βs, β ∉ fnAvoid T_d fP αs αs' τs τs' Γ' := fun β hb => hβ.not_mem_right hb
  have hβγ : ∀ β ∈ βs, β ≠ γ := fun β hb he => hβ.not_mem hb
    (Finset.mem_union_left _ (he ▸ LftCtx.mem_lifetimes_freshBelow Γ' γ))
  refine hR.addLives (fun β hb hl => hβ.not_mem hb
      (Finset.mem_union_left _ (LftCtx.live_sub_lifetimes _ β hl)))
    (fun β hb => (fnAvoid_args (hβX β hb)).1)
    (fun β hb hm => ?_) (fun β hb hm => ?_) (fun β hb v hv hm => ?_) (fun β hb v hv hm => ?_)
  · rcases TypeDecl.mem_replArgs_substDead hm with h | h
    · exact hβγ β hb h
    · exact (fnAvoid_args (hβX β hb)).2.2.1 h
  · rcases TypeDecl.mem_replArgs_substDead hm with h | h
    · exact hβγ β hb h
    · exact (fnAvoid_args (hβX β hb)).2.2.2.1 h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ u hm) with h | h
    · exact hβγ β hb h
    · exact (fnAvoid_args (hβX β hb)).2.2.2.2.1 u hu h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ u hm) with h | h
    · exact hβγ β hb h
    · exact (fnAvoid_args (hβX β hb)).2.2.2.2.2.1 u hu h

end FnPtrHdr

/-! ### Function pointers with instantiated binders under a header -/

open Classical in
/-- A context weakens the context with lifetimes made live (it has the same constraints). -/
theorem Ctx.Le.addLives_back (Θ : LftCtx) (ζs : List Lifetime) : Ctx.Le (Θ.addLives ζs) Θ := by
  refine ⟨fun c hc => .assum ?_, fun x hx => .mem fun hl => hx ?_⟩
  · obtain ⟨u, v⟩ := c
    rw [LftCtx.addLives, LftCtx.extend_eq_killSet] at hc
    rcases LftCtx.mem_extendPre_constraints (Finset.mem_filter.mp hc).1 with h | ⟨⟨e, he, -⟩, -⟩
    · exact h
    · simp at he
  · exact LftCtx.mem_extend_live_of_longer (fun c hc => by simp at hc) (Or.inl hl)

/-- The header context under the opening `β⃗` weakens the premise context
    `Γ''' = (Θ ∪ {β⃗, E}).freshBelow δ`, except on `δ`. -/
theorem fnHdr_leExcept_same (Θ : LftCtx) (βs : List Lifetime) (E : List LftOptConstraint)
    {δ : Lifetime} (hδ : δ ∉ Θ.live) (hδβ : δ ∉ βs) :
    Ctx.LeExcept {δ} (Θ.addLives βs) ((Θ.extend βs E).freshBelow δ) := by
  have h := ((Ctx.Le.addLives_extend Θ βs E).leExcept ∅).comp
    (Ctx.LeExcept.freshBelow_self _ δ) (fun z hz hl => by
      rw [Finset.mem_singleton.mp hz] at hl
      rcases LftCtx.mem_extend_live hl with h | h
      · exact hδ h
      · exact hδβ h)
  rwa [Finset.empty_union] at h

/-- The header context under fresh binders `ζ⃗` weakens the premise context
    `Γ''' = (Θ ∪ {β⃗, E}).freshBelow δ`, except on `β⃗` and `δ`. -/
theorem fnHdr_leExcept (Θ : LftCtx) (ζs βs : List Lifetime) (E : List LftOptConstraint)
    {δ : Lifetime} (hβ : ∀ β ∈ βs, β ∉ Θ.live ∧ β ∉ ζs) (hδ : δ ∉ Θ.live) (hδζ : δ ∉ ζs) :
    Ctx.LeExcept (βs.toFinset ∪ {δ}) (Θ.addLives ζs) ((Θ.extend βs E).freshBelow δ) := by
  have h₁ := ((Ctx.Le.addLives_back Θ ζs).leExcept ∅).comp (Ctx.LeExcept.extend_self Θ E)
    (fun z hz hl => by
      have hz' := hβ z (List.mem_toFinset.mp hz)
      rcases LftCtx.mem_extend_live hl with h | h
      · exact hz'.1 h
      · exact hz'.2 h)
  have h₂ := h₁.comp (Ctx.LeExcept.freshBelow_self _ δ) (fun z hz hl => by
    rw [Finset.mem_singleton.mp hz] at hl
    rcases LftCtx.mem_extend_live hl with h | h
    · exact hδ h
    · exact hδζ h)
  rwa [Finset.empty_union] at h₂

/-- A weakening on both sides of a fresh `δ` below the live lifetimes. -/
theorem Ctx.Le.freshBelow_both {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    (hlive : ∀ l ∈ Γ.live, l ∈ Γ'.live) {δ : Lifetime} (hδ : δ ∉ Γ.live) :
    Ctx.Le (Γ.freshBelow δ) (Γ'.freshBelow δ) := by
  have h' := (h.leExcept ∅).freshBelow_both hlive hδ
  exact ⟨h'.1, fun x hx => h'.2 x (Finset.notMem_empty x) hx⟩

/-- A lifetime among extended arguments is an argument or one of the extension. -/
theorem TypeDecl.mem_extendArgsOpt {T_d : TypeDecl} {A : List (Option Lifetime)}
    {ζs : List Lifetime} {z : Lifetime} (h : some z ∈ T_d.extendArgsOpt A ζs) :
    some z ∈ A ∨ z ∈ ζs := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    left
    cases ha : A[i]? with
    | none => rw [ha] at hi; cases hi
    | some a =>
        rw [ha, Option.getD_some] at hi
        rw [← hi]
        exact List.mem_of_getElem? ha
  · obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    exact Or.inr (Option.some.inj he ▸ hb)

section FnPtrInstHdr

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {G SG : Nat → Bool}

/-- **A header along a weakening except on `Z`**, whose lifetimes the header avoids. -/
theorem SubstHdrD.weakenX (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    {Z : Finset Lifetime} (hle : Ctx.LeExcept Z Γ Γ') (hZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hα : ∀ z ∈ Z, some z ∉ αs) (hα' : ∀ z ∈ Z, some z ∉ αs')
    (hτ : ∀ z ∈ Z, ∀ v ∈ τs, z ∉ v.allLifetimes)
    (hτ' : ∀ z ∈ Z, ∀ v ∈ τs', z ∉ v.allLifetimes) :
    SubstHdrD D Δ Γ' T_d αs αs' τs τs' G SG := by
  obtain ⟨n, ih, hreg, hsh⟩ := hdr.raw
  refine ⟨hdr.wf, fun l hl => ?_, hdr.gsg, n, ih, fun j hj hG => ?_, fun j hj hSG => ?_⟩
  · refine LftComp.leExcept hle (hdr.lft l hl) ?_ ?_
    · intro z hz heq
      exact hα z hz (TypeDecl.lftArg_some_mem heq)
    · intro z hz heq
      exact hα' z hz (TypeDecl.lftArg_some_mem heq)
  · obtain ⟨ihR, k, hk, h⟩ := hreg j hj hG
    exact ⟨ihR, k, hk, h.transportX hle hZ (TypeDecl.tyArg_getD_avoid hτ _)
      (TypeDecl.tyArg_getD_avoid hτ' _)⟩
  · obtain ⟨k, hk, h⟩ := hsh j hj hSG
    exact ⟨k, hk, h.transportX hle hZ (TypeDecl.tyArg_getD_avoid hτ _)
      (TypeDecl.tyArg_getD_avoid hτ' _)⟩

/-- **Instantiating the extension of a header.** The extended lifetimes `ζ⃗`, sent to
    themselves on both sides, may be sent to any lifetimes (`σ`, the identity outside
    `ζ⃗`), the same on both sides. -/
theorem SubstHdrD.inst {ζs : List Lifetime}
    (hdr : SubstHdrD D Δ Γ (T_d.extendLfts ζs) (T_d.extendArgsOpt αs ζs)
      (T_d.extendArgsOpt αs' ζs) τs τs' G SG)
    {σ : Lifetime → Lifetime} (hσ : ∀ x, x ∉ ζs → σ x = x)
    (hα : ∀ ζ ∈ ζs, some ζ ∉ αs) (hα' : ∀ ζ ∈ ζs, some ζ ∉ αs') :
    SubstHdrD D Δ Γ (T_d.extendLfts ζs) ((T_d.extendArgsOpt αs ζs).map (Option.map σ))
      ((T_d.extendArgsOpt αs' ζs).map (Option.map σ)) τs τs' G SG := by
  refine ⟨hdr.wf, fun l hl => ?_, hdr.gsg, hdr.raw⟩
  have h := hdr.lft l hl
  have hfix : ∀ (A : List (Option Lifetime)), (∀ ζ ∈ ζs, some ζ ∉ A) → ∀ x,
      Option.map σ (T_d.lftArg A x) = T_d.lftArg A x := by
    intro A hA x
    cases hx : T_d.lftArg A x with
    | none => rfl
    | some y =>
        rw [Option.map_some, hσ y (fun hy => hA y hy (TypeDecl.lftArg_some_mem hx))]
  rw [← TypeDecl.lftArg_map (f := Option.map σ) rfl, ← TypeDecl.lftArg_map (f := Option.map σ) rfl,
    TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt]
  rw [TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt] at h
  split_ifs at h ⊢ with hb hz
  · rw [hfix αs hα, hfix αs' hα']
    exact h
  · exact LftComp.refl_self
  · exact LftComp.refl_self

end FnPtrInstHdr

/-- Satisfaction of instantiated constraints from their instantiation at other
    arguments, endpoint by endpoint (any argument lists). -/
theorem fnPtrHdr_satG {X : LftCtx} {T' : TypeDecl} {E : List LftOptConstraint}
    {Aa Ab : List (Option Lifetime)}
    (hsat : X.SatisfiesList (E.map (LftOptConstraint.substArgs T' Ab)))
    (hlft : ∀ c ∈ E, LftLe X (c.shorter.bind (T'.lftArg Aa)) (c.shorter.bind (T'.lftArg Ab)) ∧
        LftLe X (c.longer.bind (T'.lftArg Ab)) (c.longer.bind (T'.lftArg Aa))) :
    X.SatisfiesList (E.map (LftOptConstraint.substArgs T' Aa)) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact .trans (.trans (hlft c₀ hc₀).1 (hsat _ (List.mem_map_of_mem hc₀))) (hlft c₀ hc₀).2

/-- **An opened component of a declared function pointer at an instantiation `ι⃗`**: the
    component opened at fresh `ζ⃗`, with the extra declared lifetimes `ζ⃗` instantiated
    by `ι⃗`. -/
theorem fnFx_inst {T_d : TypeDecl} {x X : Value} {ζs ιs : List Lifetime}
    {A : List (Option Lifetime)} {ts : List Value} (hnd : ζs.Nodup)
    (hlen : ζs.length = ιs.length) (hX : X.openBody (ζs.map some) = fnFx T_d x ζs A ts)
    (hXζ : ∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) (hts : ∀ ζ ∈ ζs, ∀ v ∈ ts, ζ ∉ v.allLifetimes) :
    X.openBody (ιs.map some) = (x.openBody (ζs.map some)).substDecl (T_d.extendLfts ζs)
      (((T_d.extendArgsOpt A ζs).map (Option.map (Lifetime.instList ζs ιs))).map LftVar.ofOpt)
      ts := by
  have h := congrArg (Value.substLifetimes (Lifetime.instList ζs ιs)) hX
  rw [Value.substLifetimes_openBody, Lifetime.instList_map hnd hlen,
    Value.substLifetimes_eq_self (fun y hy => Lifetime.instList_of_not_mem fun hm => hXζ y hm hy)]
    at h
  rw [h, fnFx, Value.substDecl_substLifetimes]
  congr 1
  · rw [List.map_map, List.map_map]
    congr 1
    funext a
    cases a with
    | none => rfl
    | some y => rfl
  · conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left fun v hv => Value.substLifetimes_eq_self fun y hy =>
      Lifetime.instList_of_not_mem fun hm => hts y hm v hv hy

/-- **The opened constraints of a declared function pointer at an instantiation `ι⃗`**. -/
theorem fnCx_inst {T_d : TypeDecl} {C₀ Y : List LftVarConstraint} {ζs ιs : List Lifetime}
    {A : List (Option Lifetime)} (hnd : ζs.Nodup) (hlen : ζs.length = ιs.length)
    (hY : LftVarConstraint.openFree (ζs.map some) Y = fnCx T_d C₀ ζs A)
    (hYζ : ∀ ζ ∈ ζs, ζ ∉ LftVarConstraint.lifetimes Y) :
    LftVarConstraint.openFree (ιs.map some) Y = (LftVarConstraint.openFree (ζs.map some) C₀).map
      (LftOptConstraint.substArgs (T_d.extendLfts ζs)
        ((T_d.extendArgsOpt A ζs).map (Option.map (Lifetime.instList ζs ιs)))) := by
  have h := congrArg (LftOptConstraint.substLifetimes (Lifetime.instList ζs ιs)) hY
  rw [LftVarConstraint.substLifetimes_openFree, Lifetime.instList_map hnd hlen,
    LftVarConstraint.substLifetimes_eq_self
      (fun y hy => Lifetime.instList_of_not_mem fun hm => hYζ y hm hy)] at h
  rw [h, fnCx, LftOptConstraint.substLifetimes, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  have hb : ∀ o : Option Lifetime, Option.map (Lifetime.instList ζs ιs)
      (o.bind ((T_d.extendLfts ζs).lftArg (T_d.extendArgsOpt A ζs))) =
      o.bind ((T_d.extendLfts ζs).lftArg
        ((T_d.extendArgsOpt A ζs).map (Option.map (Lifetime.instList ζs ιs)))) := by
    intro o
    cases o with
    | none => rfl
    | some y => exact TypeDecl.lftArg_map (f := Option.map (Lifetime.instList ζs ιs)) rfl
  simp only [Function.comp_apply, LftOptConstraint.substArgs]
  rw [hb, hb]

/-- **The replaced components of an instantiated declared function pointer, at an
    instantiation `ι⃗` of its binders**: `fnPtr_repl_pieces` at fresh `ζ⃗`, renamed along
    `ζ⃗ ↦ ι⃗` (the extra declared lifetimes `ζ⃗` instantiated by `ι⃗`). -/
theorem fnPtr_repl_pieces_inst {Γ : LftCtx} {γ : Lifetime} {T_d : TypeDecl} {m : Nat}
    {C₀ : List LftVarConstraint} {fs : List Value} {f₀ : Value} {ζs ιs : List Lifetime}
    (hS : (Value.fnPtr m C₀ fs f₀).allLifetimes ⊆ T_d.boundLifetimes)
    (hne : (Value.fnPtr m C₀ fs f₀).noEmptyLifetime) (hnd : ζs.Nodup)
    (hlen : ζs.length = ιs.length) (hT : ∀ β ∈ ζs, β ∉ T_d.boundLifetimes)
    (hγf : ∀ β ∈ ζs, β ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (ζs.map some) C₀))
    {as : List (Option Lifetime)} {ts : List Value} (hts : ∀ v ∈ ts, v.Closed)
    {C' : List LftVarConstraint} {τs' : List Value} {τ' : Value}
    (he : (Value.fnPtr m C₀ fs f₀).substDecl T_d (as.map LftVar.ofOpt) ts = .fnPtr m C' τs' τ')
    (hζv : ∀ ζ ∈ ζs,
      ζ ∉ ((Value.fnPtr m C' τs' τ').mapOptLifetimes (Γ.substDead γ)).allLifetimes)
    (hζts : ∀ ζ ∈ ζs, ∀ v ∈ ts, ζ ∉ (v.mapOptLifetimes (Γ.substDead γ)).allLifetimes) :
    LftVarConstraint.openFree (ιs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C') =
        (LftVarConstraint.openFree (ζs.map some) C₀).map
          (LftOptConstraint.substArgs (T_d.extendLfts ζs)
            ((T_d.extendArgsOpt (T_d.replArgs [] (Γ.substDead γ) as) ζs).map
              (Option.map (Lifetime.instList ζs ιs)))) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
      τs'.length = fs.length ∧
      (∀ k (hk : k < τs'.length) (hk' : k < fs.length),
        ((τs'[k]).mapOptLifetimes (Γ.substDead γ)).openBody (ιs.map some) =
          (fs[k].openBody (ζs.map some)).substDecl (T_d.extendLfts ζs)
            (((T_d.extendArgsOpt (T_d.replArgs [] (Γ.substDead γ) as) ζs).map
              (Option.map (Lifetime.instList ζs ιs))).map LftVar.ofOpt)
            (ts.map (Value.mapOptLifetimes (Γ.substDead γ)))) ∧
      (τ'.mapOptLifetimes (Γ.substDead γ)).openBody (ιs.map some) =
        (f₀.openBody (ζs.map some)).substDecl (T_d.extendLfts ζs)
          (((T_d.extendArgsOpt (T_d.replArgs [] (Γ.substDead γ) as) ζs).map
            (Option.map (Lifetime.instList ζs ιs))).map LftVar.ofOpt)
          (ts.map (Value.mapOptLifetimes (Γ.substDead γ))) := by
  obtain ⟨hP, hPc, hPl, hPk, hPr⟩ := fnPtr_repl_pieces (Γ := Γ) (γ := γ) hS hne hT hγf hcl hts he
  have hv : (Value.fnPtr m C' τs' τ').mapOptLifetimes (Γ.substDead γ) =
      .fnPtr m (LftVarConstraint.mapFree (Γ.substDead γ) C')
        (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ'.mapOptLifetimes (Γ.substDead γ)) := by
    simp [Value.mapOptLifetimes]
  rw [hv] at hζv
  obtain ⟨hCX, hτsX, hτX⟩ := Value.allLifetimes_fnPtr_components (n := m)
    (C := LftVarConstraint.mapFree (Γ.substDead γ) C')
    (τs := τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ := τ'.mapOptLifetimes (Γ.substDead γ))
  have hts' : ∀ ζ ∈ ζs, ∀ v ∈ ts.map (Value.mapOptLifetimes (Γ.substDead γ)),
      ζ ∉ v.allLifetimes := fun ζ hζ v hv' => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    exact hζts ζ hζ u hu
  refine ⟨fnCx_inst hnd hlen hP (fun ζ hζ hm => hζv ζ hζ (hCX ζ hm)),
    LftVarConstraint.closed_openBody_mapFree_congr (l := ζs) (l' := ιs) hlen _ _ hPc, hPl,
    fun k hk hk' => fnFx_inst hnd hlen (hPk k hk hk')
      (fun ζ hζ hm => hζv ζ hζ (hτsX _ (List.mem_map_of_mem (List.getElem_mem hk)) ζ hm)) hts',
    fnFx_inst hnd hlen hPr (fun ζ hζ hm => hζv ζ hζ (hτX ζ hm)) hts'⟩

/-- A lifetime outside `Θ.live` and `β⃗` is not live in `Θ ∪ {β⃗, E}`. -/
theorem fnδ_not_live {Θ : LftCtx} {βs : List Lifetime} {E : List LftOptConstraint} {δ : Lifetime}
    (hΘ : δ ∉ Θ.live) (hβ : δ ∉ βs) : δ ∉ (Θ.extend βs E).live := fun hm => by
  rcases LftCtx.mem_extend_live hm with h | h
  · exact hΘ h
  · exact hβ h

/-- The freshness of `δ` for a premise context `Θ ∪ {β⃗, E}`. -/
theorem fnδ_back {Θ : LftCtx} {βs : List Lifetime} {E : List LftOptConstraint} {δ : Lifetime}
    {L V W : Finset Lifetime} (hL : δ ∉ L) (hΘ : δ ∉ Θ.live) (hβ : δ ∉ βs) (hV : δ ∉ V)
    (hW : δ ∉ W) : δ ∉ L ∪ (Θ.extend βs E).lifetimes ∪ V ∪ W := by
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨⟨hL, fun hm => fnδ_not_live hΘ hβ (LftCtx.mem_live_of_mem_lifetimes hm)⟩, hV⟩, hW⟩

/-- The live lifetimes of an opened context are live in an opened context killing
    nothing. -/
theorem fnCtx2_live_sub {Γ : LftCtx} {γ : Lifetime} {βs : List Lifetime}
    {E : List LftOptConstraint} {C₂ : List LftVarConstraint}
    (hcl₂ : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))) {x : Lifetime}
    (hx : x ∈ ((Γ.freshBelow γ).extend βs E).live) :
    x ∈ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).live :=
  LftCtx.mem_extend_replaced_live hcl₂ (LftCtx.mem_extend_live hx)

/-- The lifetimes avoided by the header of a declared function pointer. -/
theorem fnHdr_avoid {T_d : TypeDecl} {fP : Value} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {Γ' : LftCtx} {γ : Lifetime} {ζs : List Lifetime}
    {Z : Finset Lifetime}
    (hZ : ∀ z ∈ Z, z ∉ fnAvoid T_d fP αs αs' τs τs' Γ' ∧ z ≠ γ ∧ z ∉ ζs) :
    (∀ z ∈ Z, some z ∉ T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs) ζs) ∧
    (∀ z ∈ Z, some z ∉ T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs') ζs) ∧
    (∀ z ∈ Z, ∀ v ∈ τs.map (Value.mapOptLifetimes (Γ'.substDead γ)), z ∉ v.allLifetimes) ∧
    (∀ z ∈ Z, ∀ v ∈ τs'.map (Value.mapOptLifetimes (Γ'.substDead γ)), z ∉ v.allLifetimes) := by
  refine ⟨fun z hz hm => ?_, fun z hz hm => ?_, fun z hz v hv hm => ?_, fun z hz v hv hm => ?_⟩
  · obtain ⟨hA, hγ, hζ⟩ := hZ z hz
    rcases TypeDecl.mem_extendArgsOpt hm with h | h
    · rcases TypeDecl.mem_replArgs_substDead h with h | h
      · exact hγ h
      · exact (fnAvoid_args hA).2.2.1 h
    · exact hζ h
  · obtain ⟨hA, hγ, hζ⟩ := hZ z hz
    rcases TypeDecl.mem_extendArgsOpt hm with h | h
    · rcases TypeDecl.mem_replArgs_substDead h with h | h
      · exact hγ h
      · exact (fnAvoid_args hA).2.2.2.1 h
    · exact hζ h
  · obtain ⟨hA, hγ, -⟩ := hZ z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ u hm) with h | h
    · exact hγ h
    · exact (fnAvoid_args hA).2.2.2.2.1 u hu h
  · obtain ⟨hA, hγ, -⟩ := hZ z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ u hm) with h | h
    · exact hγ h
    · exact (fnAvoid_args hA).2.2.2.2.2.1 u hu h

set_option maxHeartbeats 16000000 in
mutual

theorem SubtypeDTF.substDeclTrans {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G SG : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG)
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} :
    SubtypeDTF D Δ Γ₀ Α v₀ w₀ →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyG D G p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         v₀.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         (hcs : autoParam (v₀.WellFormedCS D Δ) BorrowCheck.Tactics.csCloseAuto) →
         SubtypeDTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         v₀.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         (hcs : autoParam (v₀.WellFormedCS D Δ) BorrowCheck.Tactics.csCloseAuto) →
         SubtypeDTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w₀.Closed →
         SubtypeDTF D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w₀.Closed →
         SubtypeDTF D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)
  | @SubtypeDTF.fnPtr _ _ Γ' Α v w n n' C C' τs₁ τs'₁ τ τ' he₀ he₁ hcv hcw hlen L ιf hc hs hr hww => by
      have ihs := fun γ hγ βs hfr δ hδ k hk {Γh : LftCtx} {T_dh : TypeDecl} {Gh SGh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh SGh) =>
        SubtypeDTF.substDeclTrans hD hdr' (hs γ hγ βs hfr δ hδ k hk)
      have ihr := fun γ hγ βs hfr δ hδ {Γh : LftCtx} {T_dh : TypeDecl} {Gh SGh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh SGh) =>
        SubtypeDTF.substDeclTrans hD hdr' (hr γ hγ βs hfr δ hδ)
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α v w := .fnPtr he₀ he₁ hcv hcw hlen L ιf hc hs hr hww
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | fnPtr m C₀ fs f₀ =>
          have hS : (Value.fnPtr m C₀ fs f₀).allLifetimes ⊆ T_d.boundLifetimes :=
            fun x hx => hf.ty.lftScoped x hx
          have hcf : (Value.fnPtr m C₀ fs f₀).Callable D T_d.tyVarCtx :=
            hf.ty.wf.toCS.outermostCS.fnPtr
          have hcI := hcf.substDeclHyp αs hdr.wf.closed hdr.wf.callable
          have hcI' := hcf.substDeclHyp αs' hdr.wf.closed' hdr.wf.callable'
          have hwI := hdr.wf.wfInst (αs := αs) hf.ty.wf
          have hwI' := hdr.wf.wfInst' (αs := αs') hf.ty.wf
          -- the facts at a fresh choice `(γ, β⃗)` avoiding the header data
          have step : ∀ {γ : Lifetime}, γ ∉ fnAvoid T_d (.fnPtr m C₀ fs f₀) αs αs' τs τs' Γ' →
              ∀ {βs : List Lifetime}, Fresh m βs ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr m C₀ fs f₀) αs αs' τs τs' Γ') →
              (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
              Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes) ∧
              (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
              (∀ β ∈ βs, β ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes) := by
            intro γ hγA βs hβA
            refine ⟨fun β hb hl => hβA.not_mem hb
                (Finset.mem_union_left _ (LftCtx.live_sub_lifetimes _ β hl)),
              hβA.mono (fun x hx => by
                simp only [fnAvoid, Finset.mem_union] at hx ⊢; tauto),
              fun β hb => (fnAvoid_args (hβA.not_mem_right hb)).1,
              fun β hb => (fnAvoid_args (hβA.not_mem_right hb)).2.1⟩
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_,
            fun hp he hlv hlw => ?_⟩
          · -- conjunct 1: `w` is the instantiation at `(αs, τs)`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs'
            subst hnm
            have hlvF := hlw
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                  ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) →
                γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
                    WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) ∧
                  SubstHdrD D Δ ((Γ'.freshBelow γ).addLives βs) (T_d.extendLfts βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs) βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs') βs)
                    (τs.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (τs'.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G)
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) ∧
                  (∀ k (hk : k < fs.length),
                    WfDeclTyG D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G) p.reverse
                      (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
                  WfDeclTyG D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G) p
                    (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
                  LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
                  (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Value.fnPtr n' C₀ fs f₀).allLifetimes) := by
              intro γ hγ βs hfr
              have hγA : γ ∉ fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ' := fun hm =>
                hγ (by simp only [Finset.mem_union]; tauto)
              have hβA : Fresh n' βs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') :=
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
              obtain ⟨hβl, hβT, hT, hγf⟩ := step hγA hβA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hβT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hβT
              exact ⟨fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                hβl, hCv, hdr.fnPtrHdr hΓ hcf hγA hβA, hfk, hf0, hcl₀, hT, hγf⟩
            refine SubtypeDTF.fnPtr rfl (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) hcv hcI'
              (by rw [hlen, hτs']; simp) (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hwI'
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed he.symm
              obtain ⟨hP', hPc', -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs'))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs)
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs') fun c hc' =>
                  ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_cov hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              obtain ⟨-, hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              refine ⟨hPc', hιlen, fun ι hι => ?_, hclι, fun c hc' => h12₃.lftLe (hsat c hc')⟩
              rcases Finset.mem_insert.mp (hιl ι hι) with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (fnCtx2_live_sub hPc' h)
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', hfk, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, hPl, hPk, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed he.symm
              obtain ⟨hP', hPc', hPl', hPk', -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed' (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs'))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs)
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs') fun c hc' =>
                  ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_cov hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              have hkf : k < fs.length := by omega
              have hk' : k < τs'₁.length := by omega
              have hPkk' := hPk' k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPkk'
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk hdr₃ (Ctx.Le.refl _) (hfk k hkf)
              have hres := ih.2.2.2 (Variance.contra_le_reverse hp) (hPk k hk' hkf)
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPkk'] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk))
              simp only [List.getElem_map]
              rw [hPkk']
              exact hres.mono h12₃
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, hf0, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, hPr⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed he.symm
              obtain ⟨hP', hPc', -, -, hPr'⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed' (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs'))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs)
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs') fun c hc' =>
                  ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_cov hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdr₃ (Ctx.Le.refl _) hf0
              have hcsr := (Value.WellFormedCS.fnPtr_mapOpt_open (Γ'.substDead γ) hwcs hιlen).2
              have hres := ih.1 hp hPr hclvr (by have h := hclwr; rw [hPr'] at h; exact h)
              rw [hPr']
              exact hres.mono h12₃
          · -- conjunct 2: `w` is the instantiation at `(αs', τs')`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs'
            subst hnm
            have hlvF := hlw
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                  ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) →
                γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
                    WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) ∧
                  SubstHdrD D Δ ((Γ'.freshBelow γ).addLives βs) (T_d.extendLfts βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs) βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs') βs)
                    (τs.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (τs'.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G)
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) ∧
                  (∀ k (hk : k < fs.length),
                    WfDeclTyG D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G) p.reverse
                      (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
                  WfDeclTyG D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G) p
                    (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
                  LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
                  (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Value.fnPtr n' C₀ fs f₀).allLifetimes) := by
              intro γ hγ βs hfr
              have hγA : γ ∉ fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ' := fun hm =>
                hγ (by simp only [Finset.mem_union]; tauto)
              have hβA : Fresh n' βs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') :=
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
              obtain ⟨hβl, hβT, hT, hγf⟩ := step hγA hβA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hβT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hβT
              exact ⟨fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                hβl, hCv, hdr.fnPtrHdr hΓ hcf hγA hβA, hfk, hf0, hcl₀, hT, hγf⟩
            refine SubtypeDTF.fnPtr rfl (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) hcv hcI
              (by rw [hlen, hτs']; simp) (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hwI
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' he.symm
              obtain ⟨hP', hPc', -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs')
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs) fun c hc' =>
                  ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_contra hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              obtain ⟨-, hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              refine ⟨hPc', hιlen, fun ι hι => ?_, hclι, fun c hc' => h12₃.lftLe (hsat c hc')⟩
              rcases Finset.mem_insert.mp (hιl ι hι) with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (fnCtx2_live_sub hPc' h)
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', hfk, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, hPl, hPk, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' he.symm
              obtain ⟨hP', hPc', hPl', hPk', -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs')
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs) fun c hc' =>
                  ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_contra hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              have hkf : k < fs.length := by omega
              have hk' : k < τs'₁.length := by omega
              have hPkk' := hPk' k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPkk'
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk hdr₃ (Ctx.Le.refl _) (hfk k hkf)
              have hres := ih.2.2.1 (Variance.cov_le_reverse hp) (hPk k hk' hkf)
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPkk'] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk))
              simp only [List.getElem_map]
              rw [hPkk']
              exact hres.mono h12₃
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, hf0, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, hPr⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' he.symm
              obtain ⟨hP', hPc', -, -, hPr'⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs')
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs) fun c hc' =>
                  ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_contra hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdr₃ (Ctx.Le.refl _) hf0
              have hcsr := (Value.WellFormedCS.fnPtr_mapOpt_open (Γ'.substDead γ) hwcs hιlen).2
              have hres := ih.2.1 hp hPr hclvr (by have h := hclwr; rw [hPr'] at h; exact h)
              rw [hPr']
              exact hres.mono h12₃
          · -- conjunct 3: `v` is the instantiation at `(αs', τs')`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs
            subst hnm
            have hlvF := hlv
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
                (Value.fnPtr n' C' τs'₁ τ').allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪
                  ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
                  (Value.fnPtr n' C' τs'₁ τ').allLifetimes) →
                γ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ β ∈ βs, β ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') := by
              intro γ hγ βs hfr
              refine ⟨fun hm => hγ (by simp only [Finset.mem_union]; tauto),
                fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                fun β hb hl => hfr.not_mem hb (by
                  simp only [Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inr (LftCtx.live_sub_lifetimes _ β hl)))),
                fun β hb hm => hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)⟩
            refine SubtypeDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) rfl hcI hcw
              (by rw [← hlen, hτs]; simp) (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hww
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed' he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              refine ⟨hcC', hιlen, hιl, hPcn, ?_⟩
              rw [hPn]
              rw [hPo] at hsat
              exact fnPtrHdr_satG hsat fun c hc' =>
                ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => hdrI.lft l hl),
                 LftComp.le_of_cov hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => hdrI.lft l hl)⟩
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed' he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              have hkf : k < fs.length := by simpa using hk
              have hk₁ : k < τs₁.length := by rw [hτs]; simpa using hkf
              have hk' : k < τs'₁.length := by omega
              have hPknk := hPkn k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPknk
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk₁ hdrI (Ctx.Le.refl _) (hfk k hkf)
              have hcsp := (Value.WellFormedCS.fnPtr_mapOpt_open (Γ'.substDead γ) hww.toCS hfr.1).1 _
                (List.getElem_mem hk')
              have hres := ih.2.1 (Variance.contra_le_reverse hp) (hPko k hk₁ hkf)
                (hclws _ (List.getElem_mem hk'))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPknk] at h
                  exact h)
              simp only [List.getElem_map]
              rw [hPknk]
              exact hres
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed' he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdrI (Ctx.Le.refl _) hf0
              have hres := ih.2.2.1 hp hPro (by have h := hclvr; rw [hPrn] at h; exact h) hclwr
              rw [hPrn]
              exact hres
          · -- conjunct 4: `v` is the instantiation at `(αs, τs)`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs
            subst hnm
            have hlvF := hlv
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes ∪
                (Value.fnPtr n' C' τs'₁ τ').allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪
                  ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes ∪
                  (Value.fnPtr n' C' τs'₁ τ').allLifetimes) →
                γ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ β ∈ βs, β ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') := by
              intro γ hγ βs hfr
              refine ⟨fun hm => hγ (by simp only [Finset.mem_union]; tauto),
                fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                fun β hb hl => hfr.not_mem hb (by
                  simp only [Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inr (LftCtx.live_sub_lifetimes _ β hl)))),
                fun β hb hm => hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)⟩
            refine SubtypeDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) rfl hcI' hcw
              (by rw [← hlen, hτs]; simp) (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hww
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed'
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              refine ⟨hcC', hιlen, hιl, hPcn, ?_⟩
              rw [hPn]
              rw [hPo] at hsat
              exact fnPtrHdr_satG hsat fun c hc' =>
                ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => hdrI.lft l hl),
                 LftComp.le_of_contra hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => hdrI.lft l hl)⟩
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed'
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              have hkf : k < fs.length := by simpa using hk
              have hk₁ : k < τs₁.length := by rw [hτs]; simpa using hkf
              have hk' : k < τs'₁.length := by omega
              have hPknk := hPkn k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPknk
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk₁ hdrI (Ctx.Le.refl _) (hfk k hkf)
              have hcsp := (Value.WellFormedCS.fnPtr_mapOpt_open (Γ'.substDead γ) hww.toCS hfr.1).1 _
                (List.getElem_mem hk')
              have hres := ih.1 (Variance.cov_le_reverse hp) (hPko k hk₁ hkf)
                (hclws _ (List.getElem_mem hk'))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPknk] at h
                  exact h)
              simp only [List.getElem_map]
              rw [hPknk]
              exact hres
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed'
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdrI (Ctx.Le.refl _) hf0
              have hres := ih.2.2.2 hp hPro (by have h := hclvr; rw [hPrn] at h; exact h) hclwr
              rw [hPrn]
              exact hres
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
      refine ⟨fun hp hw hlv hlw hwcs => .symbolicLeft he ((ih hΓ hf).1 hp hw (by lcv_close) (by lcv_close)),
        fun hp hw hlv hlw hwcs => .symbolicLeft he ((ih hΓ hf).2.1 hp hw (by lcv_close) (by lcv_close)), ?_⟩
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
          exact ⟨fun _ he _ _ _ => he ▸ d, fun _ he _ _ _ => he ▸ d,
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
          exact ⟨fun _ he _ _ _ => he ▸ d, fun _ he _ _ _ => he ▸ d,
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
      exact ⟨fun hp he hlv hlw hwcs => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).1 hp he
          (by lcv_close) (by lcv_close)) hwN,
        fun hp he hlv hlw hwcs => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).2.1 hp he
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
      exact ⟨fun hp he hlv hlw hwcs => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), hpre⟩
  | @SubtypeDTF.resLoanRight _ _ Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs hwN₁ hwN₂ => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hs
      intro hΓ p f hf
      have d : SubtypeDTF D Δ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs hwN₁ hwN₂
      subst he
      have hpost :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            v.WellFormedCS D Δ →
            SubtypeDTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            v.WellFormedCS D Δ →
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
            · intro hp he hlv hlw hwcs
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
            · intro hp he hlv hlw hwcs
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
        | var a =>
            exact ⟨fun hp he hl hl' hwcs => (hdr.varTrans hΓ hf d).1 hp he hl hl' hwcs,
              fun hp he hl hl' hwcs => (hdr.varTrans hΓ hf d).2.1 hp he hl hl' hwcs⟩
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
            v.WellFormedCS D Δ →
            SubtypeDTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            v.WellFormedCS D Δ →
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
            · intro hp he hlv hlw hwcs
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              refine SubtypeDTF.resBorrowRight rfl ?_ (hdr.wf.wfInst' hgf.ty.wf)
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw hwcs
              simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              refine SubtypeDTF.resBorrowRight rfl ?_ (hdr.wf.wfInst hgf.ty.wf)
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
        | var a =>
            exact ⟨fun hp he hl hl' hwcs => (hdr.varTrans hΓ hf d).1 hp he hl hl' hwcs,
              fun hp he hl hl' hwcs => (hdr.varTrans hΓ hf d).2.1 hp he hl hl' hwcs⟩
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
          refine ⟨fun hpol he hlv hlw hwcs => ?_, fun hpol he hlv hlw hwcs => ?_,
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
          refine ⟨fun hpol he hlv hlw hwcs => ?_, fun hpol he hlv hlw hwcs => ?_,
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
      exact ⟨fun hp he hlv hlw hwcs => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw hwcs => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
          have hst := ihq0 hΓ (hg.mono hdr.gsg)
          simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
      refine ⟨fun hp he hlv hlw hwcs => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he (by lcv_close)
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
          exact ⟨fun hp he hlv hlw hwcs => .box rfl rfl ((ih hΓ hg).1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw hwcs => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
          (Forgettable.of_subtype hD (hdr.wf.wfInst hf.ty.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.ty.wf).symm)) hwN,
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtype hD (hdr.wf.wfInst' hf.ty.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.ty.wf)) hwN⟩
      · intro hp he hlv hlw hwcs
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compatL (Value.WellFormed.bot_iff.mp hf.ty.wf).toLayout).symm) (hg ▸ hcompat))
              (hdr.wf.wfInst' (Value.WellFormed.bot_iff.mp hf.ty.wf))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw hwcs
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
      refine ⟨fun hp he hlv hlw hwcs => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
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
      refine ⟨fun hp he hlv hlw hwcs => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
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
          (Forgettable.of_subtype hD (hdr.wf.wfInst hf.ty.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)),
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he (by lcv_close) (by lcv_close))
          (Forgettable.of_subtype hD (hdr.wf.wfInst' hf.ty.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))⟩
      · intro hp he hlv hlw hwcs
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
      · intro hp he hlv hlw hwcs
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
      · intro hp he hlv hlw hwcs
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar_coe, TypeDecl.lftArg_map_ofOpt] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw hwcs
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
      · intro hp he hlv hlw hwcs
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
      · intro hp he hlv hlw hwcs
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
      refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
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
      refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            have hlenU : U_d.typeVars.length = σs.length := by
              obtain ⟨-, ⟨U₀, hd₀, hl₀, -⟩, -⟩ := Value.WellFormed.cons_iff.mp hf.ty.wf
              obtain rfl := hd.unique hd₀
              simp only [List.length_map] at hlenσ
              omega
            have hcsf : ∀ x ∈ tf, x.WellFormedCS D Δ := by
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
              subst htf
              exact TypeDecl.fieldTypes_wellFormedCS hD hd hlenU hwcs hlv k hk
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
            have hlenU : U_d.typeVars.length = σs.length := by
              obtain ⟨-, ⟨U₀, hd₀, hl₀, -⟩, -⟩ := Value.WellFormed.cons_iff.mp hf.ty.wf
              obtain rfl := hd.unique hd₀
              simp only [List.length_map] at hlenσ
              omega
            have hcsf : ∀ x ∈ tf, x.WellFormedCS D Δ := by
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
              subst htf
              exact TypeDecl.fieldTypes_wellFormedCS hD hd hlenU hwcs hlv k hk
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
          refine ⟨fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw hwcs => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hlenU : U_d.typeVars.length = σs.length := by
              have := (hf.ty.adt_inv hd).2.2.1
              simp only [List.length_map] at hlenσ
              omega
            have hcsf : ∀ x ∈ U_d.fieldTypes 0 bs σs, x.WellFormedCS D Δ := by
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
              exact TypeDecl.fieldTypes_wellFormedCS hD hd hlenU hwcs hlv k hk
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
            have hlenU : U_d.typeVars.length = σs.length := by
              have := (hf.ty.adt_inv hd).2.2.1
              simp only [List.length_map] at hlenσ
              omega
            have hcsf : ∀ x ∈ U_d.fieldTypes 0 bs σs, x.WellFormedCS D Δ := by
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
              exact TypeDecl.fieldTypes_wellFormedCS hD hd hlenU hwcs hlv k hk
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

private theorem SubtypeVDTF.substDeclTrans {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G SG : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG)
    {Γ₀ : LftCtx} {q : Variance} {a b : Value} :
    SubtypeVDTF D Δ Γ₀ q a b →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyG D G p T_d f →
      (q ≤ p → b = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         a.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         (hcs : autoParam (a.WellFormedCS D Δ) BorrowCheck.Tactics.csCloseAuto) →
         SubtypeVDTF D Δ Γ₀ q a (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (q.reverse ≤ p → b = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         a.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         (hcs : autoParam (a.WellFormedCS D Δ) BorrowCheck.Tactics.csCloseAuto) →
         SubtypeVDTF D Δ Γ₀ q a (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (q ≤ p → a = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → b.Closed →
         (hcs : autoParam (b.WellFormedCS D Δ) BorrowCheck.Tactics.csCloseAuto) →
         SubtypeVDTF D Δ Γ₀ q (f.substDecl T_d (αs.map LftVar.ofOpt) τs) b) ∧
      (q.reverse ≤ p → a = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → b.Closed →
         (hcs : autoParam (b.WellFormedCS D Δ) BorrowCheck.Tactics.csCloseAuto) →
         SubtypeVDTF D Δ Γ₀ q (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') b)
  | @SubtypeVDTF.covariant _ _ Γ' a b hprem0 => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hprem0
      intro hΓ p f hf
      exact ⟨fun hp he hlv hlw hwcs => .covariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .covariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .covariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .covariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  | @SubtypeVDTF.contravariant _ _ Γ' a b hprem0 => by
      have ih := SubtypeDTF.substDeclTrans hD hdr hprem0
      intro hΓ p f hf
      exact ⟨fun hp he hlv hlw hwcs => .contravariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .contravariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .contravariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .contravariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close))⟩
  | @SubtypeVDTF.invariant _ _ Γ' a b hprem0 hprem1 => by
      have ih₀ := SubtypeDTF.substDeclTrans hD hdr hprem0
      have ih₁ := SubtypeDTF.substDeclTrans hD hdr hprem1
      intro hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he hlv hlw hwcs => .invariant ((ih₀ hΓ hf).1 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).2.2.2 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close))
            ((ih₁ hΓ hf).2.2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw hwcs => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).1 (hco hp) he (by lcv_close) (by lcv_close))⟩

theorem SharedDTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G SG : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG)
    {Γ₀ : LftCtx} {v₀ w₀ : Value} :
    SharedDTF D Δ Γ₀ v₀ w₀ →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyS D SG p T_d f →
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
            have hmb : WfDeclTyS D SG p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance hgp.ty.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.ty.wf, hgp.ty.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty, hgp.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.ty.lftScoped x hx
                  · exact hgp.ty.lftScoped x hx,
                Value.OutermostCS.mutBorrow_of hgf.ty.outerCS hgp.ty.outerCS⟩, fun j' hj' hm => hf.guard j' hj' (by simp only [Value.tyvars, Finset.mem_union] at hm ⊢; tauto)⟩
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
            have hmb : WfDeclTyS D SG p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance hgp.ty.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.ty.wf, hgp.ty.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty, hgp.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.ty.lftScoped x hx
                  · exact hgp.ty.lftScoped x hx,
                Value.OutermostCS.mutBorrow_of hgf.ty.outerCS hgp.ty.outerCS⟩, fun j' hj' hm => hf.guard j' hj' (by simp only [Value.tyvars, Finset.mem_union] at hm ⊢; tauto)⟩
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
            have hml : WfDeclTyS D SG p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance,
                  Value.WellFormed.mutLoan_iff.mpr ⟨hgf.ty.wf, by simp⟩,
                  by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x),
                Value.OutermostCS.mutLoan_of hgf.ty.outerCS⟩, fun j' hj' hm => hf.guard j' hj' (by simp only [Value.tyvars, Finset.mem_union] at hm ⊢; tauto)⟩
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
            have hml : WfDeclTyS D SG p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.ty.variance, Value.WellFormed.mutLoan_iff.mpr ⟨hgf.ty.wf,
                  by simp⟩, by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.ty.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.ty.lftScoped x),
                Value.OutermostCS.mutLoan_of hgf.ty.outerCS⟩, fun j' hj' hm => hf.guard j' hj' (by simp only [Value.tyvars, Finset.mem_union] at hm ⊢; tauto)⟩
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

  | @SharedDTF.fnPtr _ _ Γ' v w n n' C C' τs₁ τs'₁ τ τ' he₀ he₁ hcv hcw hlen L ιf hc hs hr hww => by
      have ihs := fun γ hγ βs hfr δ hδ k hk {Γh : LftCtx} {T_dh : TypeDecl} {Gh SGh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh SGh) =>
        SharedDTF.substDeclTrans hD hdr' (hs γ hγ βs hfr δ hδ k hk)
      have ihr := fun γ hγ βs hfr δ hδ {Γh : LftCtx} {T_dh : TypeDecl} {Gh SGh : Nat → Bool}
          {αh αh' : List (Option Lifetime)} {τh τh' : List Value}
          (hdr' : SubstHdrD D Δ Γh T_dh αh αh' τh τh' Gh SGh) =>
        SharedDTF.substDeclTrans hD hdr' (hr γ hγ βs hfr δ hδ)
      intro hΓ p f hf
      have d : SharedDTF D Δ Γ' v w := .fnPtr he₀ he₁ hcv hcw hlen L ιf hc hs hr hww
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.svarTrans hΓ hf d
      | symbolic s' l => exact hf.ty.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.ty.variance.staticHead.elim
      | fnPtr m C₀ fs f₀ =>
          have hS : (Value.fnPtr m C₀ fs f₀).allLifetimes ⊆ T_d.boundLifetimes :=
            fun x hx => hf.ty.lftScoped x hx
          have hcf : (Value.fnPtr m C₀ fs f₀).Callable D T_d.tyVarCtx :=
            hf.ty.wf.toCS.outermostCS.fnPtr
          have hcI := hcf.substDeclHyp αs hdr.wf.closed hdr.wf.callable
          have hcI' := hcf.substDeclHyp αs' hdr.wf.closed' hdr.wf.callable'
          have hwI := hdr.wf.wfInst (αs := αs) hf.ty.wf
          have hwI' := hdr.wf.wfInst' (αs := αs') hf.ty.wf
          -- the facts at a fresh choice `(γ, β⃗)` avoiding the header data
          have step : ∀ {γ : Lifetime}, γ ∉ fnAvoid T_d (.fnPtr m C₀ fs f₀) αs αs' τs τs' Γ' →
              ∀ {βs : List Lifetime}, Fresh m βs ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr m C₀ fs f₀) αs αs' τs τs' Γ') →
              (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
              Fresh m βs (T_d.boundLifetimes ∪ (Value.fnPtr m C₀ fs f₀).allLifetimes) ∧
              (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
              (∀ β ∈ βs, β ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes) := by
            intro γ hγA βs hβA
            refine ⟨fun β hb hl => hβA.not_mem hb
                (Finset.mem_union_left _ (LftCtx.live_sub_lifetimes _ β hl)),
              hβA.mono (fun x hx => by
                simp only [fnAvoid, Finset.mem_union] at hx ⊢; tauto),
              fun β hb => (fnAvoid_args (hβA.not_mem_right hb)).1,
              fun β hb => (fnAvoid_args (hβA.not_mem_right hb)).2.1⟩
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
            fun hp he hlv hlw => ?_⟩
          · -- conjunct 1: `w` is the instantiation at `(αs, τs)`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs'
            subst hnm
            have hlvF := hlw
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                  ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) →
                γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
                    WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) ∧
                  SubstHdrD D Δ ((Γ'.freshBelow γ).addLives βs) (T_d.extendLfts βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs) βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs') βs)
                    (τs.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (τs'.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G)
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) ∧
                  (∀ k (hk : k < fs.length),
                    WfDeclTyS D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) p.reverse
                      (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
                  WfDeclTyS D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) p
                    (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
                  LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
                  (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Value.fnPtr n' C₀ fs f₀).allLifetimes) := by
              intro γ hγ βs hfr
              have hγA : γ ∉ fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ' := fun hm =>
                hγ (by simp only [Finset.mem_union]; tauto)
              have hβA : Fresh n' βs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') :=
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
              obtain ⟨hβl, hβT, hT, hγf⟩ := step hγA hβA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hβT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hβT
              exact ⟨fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                hβl, hCv, hdr.fnPtrHdr hΓ hcf hγA hβA, hfk, hf0, hcl₀, hT, hγf⟩
            refine SharedDTF.fnPtr rfl (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) hcv hcI'
              (by rw [hlen, hτs']; simp) (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hwI'
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed he.symm
              obtain ⟨hP', hPc', -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs'))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs)
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs') fun c hc' =>
                  ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_cov hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              obtain ⟨-, hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              refine ⟨hPc', hιlen, fun ι hι => ?_, hclι, fun c hc' => h12₃.lftLe (hsat c hc')⟩
              rcases Finset.mem_insert.mp (hιl ι hι) with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (fnCtx2_live_sub hPc' h)
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', hfk, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, hPl, hPk, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed he.symm
              obtain ⟨hP', hPc', hPl', hPk', -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed' (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs'))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs)
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs') fun c hc' =>
                  ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_cov hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              have hkf : k < fs.length := by omega
              have hk' : k < τs'₁.length := by omega
              have hPkk' := hPk' k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPkk'
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk hdr₃ (Ctx.Le.refl _) (hfk k hkf)
              have hres := ih.2.2.2 (Variance.contra_le_reverse hp) (hPk k hk' hkf)
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPkk'] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk))
              simp only [List.getElem_map]
              rw [hPkk']
              exact hres.mono h12₃
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, hf0, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, hPr⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed he.symm
              obtain ⟨hP', hPc', -, -, hPr'⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed' (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs'))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs)
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs') fun c hc' =>
                  ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_cov hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdr₃ (Ctx.Le.refl _) hf0
              have hres := ih.1 hp hPr hclvr (by have h := hclwr; rw [hPr'] at h; exact h)
              rw [hPr']
              exact hres.mono h12₃
          · -- conjunct 2: `w` is the instantiation at `(αs', τs')`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs'
            subst hnm
            have hlvF := hlw
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                  ((Value.fnPtr n' C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) →
                γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ c ∈ LftVarConstraint.openFree (βs.map some) C₀,
                    WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) ∧
                  SubstHdrD D Δ ((Γ'.freshBelow γ).addLives βs) (T_d.extendLfts βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs) βs)
                    (T_d.extendArgsOpt (T_d.replArgs [] (Γ'.substDead γ) αs') βs)
                    (τs.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (τs'.map (Value.mapOptLifetimes (Γ'.substDead γ)))
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars G)
                    (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) ∧
                  (∀ k (hk : k < fs.length),
                    WfDeclTyS D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) p.reverse
                      (T_d.extendLfts βs) (fs[k].openBody (βs.map some))) ∧
                  WfDeclTyS D (restrictG T_d (Value.fnPtr n' C₀ fs f₀).tyvars SG) p
                    (T_d.extendLfts βs) (f₀.openBody (βs.map some)) ∧
                  LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) ∧
                  (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Value.fnPtr n' C₀ fs f₀).allLifetimes) := by
              intro γ hγ βs hfr
              have hγA : γ ∉ fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ' := fun hm =>
                hγ (by simp only [Finset.mem_union]; tauto)
              have hβA : Fresh n' βs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ') :=
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
              obtain ⟨hβl, hβT, hT, hγf⟩ := step hγA hβA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hβT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hβT
              exact ⟨fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                hβl, hCv, hdr.fnPtrHdr hΓ hcf hγA hβA, hfk, hf0, hcl₀, hT, hγf⟩
            refine SharedDTF.fnPtr rfl (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) hcv hcI
              (by rw [hlen, hτs']; simp) (L ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∪
                fnAvoid T_d (.fnPtr n' C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hwI
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' he.symm
              obtain ⟨hP', hPc', -, -, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs')
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs) fun c hc' =>
                  ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_contra hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              obtain ⟨-, hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              refine ⟨hPc', hιlen, fun ι hι => ?_, hclι, fun c hc' => h12₃.lftLe (hsat c hc')⟩
              rcases Finset.mem_insert.mp (hιl ι hι) with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (fnCtx2_live_sub hPc' h)
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', hfk, -, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, hPl, hPk, -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' he.symm
              obtain ⟨hP', hPc', hPl', hPk', -⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs')
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs) fun c hc' =>
                  ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_contra hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              have hkf : k < fs.length := by omega
              have hk' : k < τs'₁.length := by omega
              have hPkk' := hPk' k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPkk'
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk hdr₃ (Ctx.Le.refl _) (hfk k hkf)
              have hres := ih.2.2.1 (Variance.cov_le_reverse hp) (hPk k hk' hkf)
                (by
                  have h := hclws _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPkk'] at h
                  exact h)
                (hclvs _ (List.getElem_mem hk))
              simp only [List.getElem_map]
              rw [hPkk']
              exact hres.mono h12₃
            · obtain ⟨hγd, hfrd, hβl, hCv, hdr'', -, hf0, hcl₀, hT, hγf⟩ := key hγ hfr
              obtain ⟨hP, -, -, -, hPr⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS hf.ty.noEmpty
                hT hγf hcl₀ hdr.wf.closed' he.symm
              obtain ⟨hP', hPc', -, -, hPr'⟩ := fnPtr_repl_pieces (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hT hγf hcl₀ hdr.wf.closed (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
              have hle₂ := fnPtrHdr_ctx (Ctx.Le.refl _) hβl
                (fnCx T_d C₀ βs (T_d.replArgs [] (Γ'.substDead γ) αs))
              have h12 := LftCtx.extend_ctxLe_of_satisfies (Γ'.freshBelow γ) βs
                (fnPtrHdr_sat (T_d := T_d) (C₀ := C₀)
                  (αa := T_d.replArgs [] (Γ'.substDead γ) αs')
                  (αb := T_d.replArgs [] (Γ'.substDead γ) αs) fun c hc' =>
                  ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                    ((hCv c hc').1.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂),
                   LftComp.le_of_contra hp
                    ((hCv c hc').2.extendLfts.lftComp fun l hl => (hdr''.lft l hl).mono hle₂)⟩)
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδw⟩, hδA⟩, hδΓ''⟩, hδv⟩, -⟩ := hδ
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hPc' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes :=
                fnδ_back hδL hδl hδβ hδv hδw
              rw [← hP, ← hP'] at h12
              have h12₃ := h12.freshBelow_both (fun x hx => fnCtx2_live_sub hPc' hx)
                (fnδ_not_live hδl hδβ)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := {δ}) (ζs := βs) (γ := γ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hδA, hδγ, hδβ⟩)
              have hdr₃ := hdr''.weakenX (fnHdr_leExcept_same (Γ'.freshBelow γ) βs
                  (LftVarConstraint.openFree (βs.map some)
                    (LftVarConstraint.mapFree (Γ'.substDead γ) C')) hδl hδβ)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact fnδ_not_live hδl hδβ)
                hav₁ hav₂ hav₃ hav₄
              obtain ⟨-, hιlen, -⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlv hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdr₃ (Ctx.Le.refl _) hf0
              have hres := ih.2.1 hp hPr hclvr (by have h := hclwr; rw [hPr'] at h; exact h)
              rw [hPr']
              exact hres.mono h12₃
          · -- conjunct 3: `v` is the instantiation at `(αs', τs')`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs
            subst hnm
            have hlvF := hlv
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
                (Value.fnPtr n' C' τs'₁ τ').allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪
                  ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
                  (Value.fnPtr n' C' τs'₁ τ').allLifetimes) →
                γ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ β ∈ βs, β ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') := by
              intro γ hγ βs hfr
              refine ⟨fun hm => hγ (by simp only [Finset.mem_union]; tauto),
                fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                fun β hb hl => hfr.not_mem hb (by
                  simp only [Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inr (LftCtx.live_sub_lifetimes _ β hl)))),
                fun β hb hm => hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)⟩
            refine SharedDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) rfl hcI hcw
              (by rw [← hlen, hτs]; simp) (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hww
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed' he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              refine ⟨hcC', hιlen, hιl, hPcn, ?_⟩
              rw [hPn]
              rw [hPo] at hsat
              exact fnPtrHdr_satG hsat fun c hc' =>
                ⟨LftComp.le_of_contra (Variance.contra_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => hdrI.lft l hl),
                 LftComp.le_of_cov hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => hdrI.lft l hl)⟩
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed' he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              have hkf : k < fs.length := by simpa using hk
              have hk₁ : k < τs₁.length := by rw [hτs]; simpa using hkf
              have hk' : k < τs'₁.length := by omega
              have hPknk := hPkn k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPknk
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk₁ hdrI (Ctx.Le.refl _) (hfk k hkf)
              have hres := ih.2.1 (Variance.contra_le_reverse hp) (hPko k hk₁ hkf)
                (hclws _ (List.getElem_mem hk'))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPknk] at h
                  exact h)
              simp only [List.getElem_map]
              rw [hPknk]
              exact hres
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed' he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdrI (Ctx.Le.refl _) hf0
              have hres := ih.2.2.1 hp hPro (by have h := hclvr; rw [hPrn] at h; exact h) hclwr
              rw [hPrn]
              exact hres
          · -- conjunct 4: `v` is the instantiation at `(αs, τs)`
            have he' := he
            rw [Value.substDecl_fnPtr_eq] at he'
            injection he' with hnm _ hτs
            subst hnm
            have hlvF := hlv
            rw [Value.substDecl_fnPtr_eq] at hlvF
            have key : ∀ {γ : Lifetime}, γ ∉ (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪ Γ'.lifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes ∪
                (Value.fnPtr n' C' τs'₁ τ').allLifetimes →
                ∀ {βs : List Lifetime}, Fresh n' βs ((L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') ∪
                  (Γ'.freshBelow γ).lifetimes ∪
                  ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes ∪
                  (Value.fnPtr n' C' τs'₁ τ').allLifetimes) →
                γ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  γ ∉ L ∪ Γ'.lifetimes ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                    (Value.fnPtr n' C' τs'₁ τ').allLifetimes ∧
                  Fresh n' βs (L ∪ (Γ'.freshBelow γ).lifetimes ∪
                    (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes) ∧
                  (∀ β ∈ βs, β ∉ (Γ'.freshBelow γ).live) ∧
                  (∀ β ∈ βs, β ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') := by
              intro γ hγ βs hfr
              refine ⟨fun hm => hγ (by simp only [Finset.mem_union]; tauto),
                fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto),
                hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto),
                fun β hb hl => hfr.not_mem hb (by
                  simp only [Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inr (LftCtx.live_sub_lifetimes _ β hl)))),
                fun β hb hm => hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)⟩
            refine SharedDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) rfl hcI' hcw
              (by rw [← hlen, hτs]; simp) (L ∪ (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ')
              ιf (fun γ hγ βs hfr δ hδ => ?_)
              (fun γ hγ βs hfr δ hδ k hk => ?_) (fun γ hγ βs hfr δ hδ => ?_) hww
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed'
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              refine ⟨hcC', hιlen, hιl, hPcn, ?_⟩
              rw [hPn]
              rw [hPo] at hsat
              exact fnPtrHdr_satG hsat fun c hc' =>
                ⟨LftComp.le_of_cov (Variance.cov_le_reverse hp)
                  ((hCv c hc').1.extendLfts.lftComp fun l hl => hdrI.lft l hl),
                 LftComp.le_of_contra hp
                  ((hCv c hc').2.extendLfts.lftComp fun l hl => hdrI.lft l hl)⟩
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed'
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              have hkf : k < fs.length := by simpa using hk
              have hk₁ : k < τs₁.length := by rw [hτs]; simpa using hkf
              have hk' : k < τs'₁.length := by omega
              have hPknk := hPkn k (by simpa using hkf) hkf
              simp only [List.getElem_map] at hPknk
              obtain ⟨hclvs, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨hclws, -⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihs γ hγd βs hfrd δ hδd k hk₁ hdrI (Ctx.Le.refl _) (hfk k hkf)
              have hres := ih.1 (Variance.cov_le_reverse hp) (hPko k hk₁ hkf)
                (hclws _ (List.getElem_mem hk'))
                (by
                  have h := hclvs _ (List.mem_map_of_mem (List.getElem_mem hkf))
                  rw [hPknk] at h
                  exact h)
              simp only [List.getElem_map]
              rw [hPknk]
              exact hres
            · obtain ⟨hγA, hγd, hfrd, hβl, hβA⟩ := key hγ hfr
              simp only [Finset.mem_union, not_or] at hδ
              obtain ⟨⟨⟨⟨⟨hδL, hδv⟩, hδA⟩, hδΓ''⟩, -⟩, hδw⟩ := hδ
              have hδd : δ ∉ L ∪ ((Γ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))).lifetimes ∪
                  (Value.fnPtr n C τs₁ τ).allLifetimes ∪ (Value.fnPtr n' C' τs'₁ τ').allLifetimes := by
                simp only [Finset.mem_union, not_or]
                exact ⟨⟨⟨hδL, hδΓ''⟩, hδv⟩, hδw⟩
              obtain ⟨hcC', hιlen, hιl, hclι, hsat⟩ := hc γ hγd βs hfrd δ hδd
              obtain ⟨hδΓf, hδβ⟩ := fnPrem_δ_fresh hcC' hδΓ''
              have hδl : δ ∉ (Γ'.freshBelow γ).live := fun h => hδΓf (LftCtx.live_sub_lifetimes _ _ h)
              have hδγ : δ ≠ γ := fun h => hδl (by rw [h]; exact Finset.mem_insert_self _ _)
              obtain ⟨ζs, hζ⟩ := Fresh.exists ((Γ'.freshBelow γ).lifetimes ∪
                fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∪ βs.toFinset ∪ {δ} ∪
                (Value.fnPtr n C τs₁ τ).allLifetimes ∪
                ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes) n
              have hζA : Fresh n ζs ((Γ'.freshBelow γ).lifetimes ∪
                  fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ') :=
                hζ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
              have hζX : ∀ ζ ∈ ζs, ζ ≠ γ ∧ ζ ∉ fnAvoid T_d (.fnPtr n C₀ fs f₀) αs αs' τs τs' Γ' ∧
                  ζ ∉ βs ∧ ζ ≠ δ ∧ ζ ∉ (Value.fnPtr n C τs₁ τ).allLifetimes ∧
                  ζ ∉ ((Value.fnPtr n C₀ fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs').allLifetimes := by
                intro ζ hζ'
                have h := hζ.not_mem hζ'
                simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at h
                exact ⟨fun he => h.1.1.1.1.1 (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ' γ),
                  h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
              obtain ⟨-, hζT, hT, hγf⟩ := step hγA hζA
              obtain ⟨-, -, hcl₀, hCv⟩ := hf.ty.fnPtr_open hD hζT
              obtain ⟨hfk, hf0⟩ := hf.fnPtr_openR hD hζT
              obtain ⟨hav₁, hav₂, hav₃, hav₄⟩ := fnHdr_avoid (Z := βs.toFinset ∪ {δ}) (ζs := ζs)
                (γ := γ) (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact ⟨hβA z hz', fun he => hβl z hz' (by rw [he]; exact Finset.mem_insert_self _ _),
                      fun hm => (hζX z hm).2.2.1 hz'⟩
                  · rw [Finset.mem_singleton.mp hz]
                    exact ⟨hδA, hδγ, fun hm => (hζX δ hm).2.2.2.1 rfl⟩)
              have hdrI := ((hdr.fnPtrHdr hΓ hcf hγA hζA).weakenX
                (fnHdr_leExcept (Γ'.freshBelow γ) ζs βs (LftVarConstraint.openFree (βs.map some)
                  (LftVarConstraint.mapFree (Γ'.substDead γ) C'))
                  (fun β hβ => ⟨hβl β hβ, fun hm => (hζX β hm).2.2.1 hβ⟩) hδl
                  (fun hm => (hζX δ hm).2.2.2.1 rfl))
                (fun z hz => by
                  rcases Finset.mem_union.mp hz with hz | hz
                  · have hz' := List.mem_toFinset.mp hz
                    exact fnδ_not_live (hβl z hz') (fun hm => (hζX z hm).2.2.1 hz')
                  · rw [Finset.mem_singleton.mp hz]
                    exact fnδ_not_live hδl (fun hm => (hζX δ hm).2.2.2.1 rfl))
                hav₁ hav₂ hav₃ hav₄).inst (σ := Lifetime.instList ζs (ιf γ βs δ))
                (fun x hx => Lifetime.instList_of_not_mem hx)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.1)
                (fun ζ hζ' hm => (TypeDecl.mem_replArgs_substDead hm).elim (hζX ζ hζ').1
                  (fnAvoid_args (hζX ζ hζ').2.1).2.2.2.1)
              have hζv : ∀ X : Value, (∀ ζ ∈ ζs, ζ ∉ X.allLifetimes) → ∀ ζ ∈ ζs,
                  ζ ∉ (X.mapOptLifetimes (Γ'.substDead γ)).allLifetimes := fun X hX ζ hζ' hm => by
                rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ' γ X hm) with
                  h | h
                · exact (hζX ζ hζ').1 h
                · exact hX ζ hζ' h
              obtain ⟨hPo, -, -, hPko, hPro⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed he.symm
                (hζv _ fun ζ hζ' => (hζX ζ hζ').2.2.2.2.1)
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨hPn, hPcn, -, hPkn, hPrn⟩ := fnPtr_repl_pieces_inst (Γ := Γ') (γ := γ) hS
                hf.ty.noEmpty hζ.2.1 (hζ.1.trans hιlen.symm) hT hγf hcl₀ hdr.wf.closed'
                (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
                (hζv _ fun ζ hζ' hm => (hζX ζ hζ').2.2.2.2.2 (by rw [Value.substDecl_fnPtr_eq]; exact hm))
                (fun ζ hζ' v hv => hζv v (fun ζ' hζ'' => (fnAvoid_args (hζX ζ' hζ'').2.1).2.2.2.2.2.1 v hv)
                  ζ hζ')
              obtain ⟨-, hclvr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlvF hιlen
              obtain ⟨-, hclwr⟩ := Value.fnPtr_mapOpt_open_closed (Γ'.substDead γ) hlw hfr.1
              have ih := ihr γ hγd βs hfrd δ hδd hdrI (Ctx.Le.refl _) hf0
              have hres := ih.2.2.2 hp hPro (by have h := hclvr; rw [hPrn] at h; exact h) hclwr
              rw [hPrn]
              exact hres
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩

private theorem SharedVDTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {G SG : Nat → Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG)
    {Γ₀ : LftCtx} {q : Variance} {a b : Value} :
    SharedVDTF D Δ Γ₀ q a b →
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTyS D SG p T_d f →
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
