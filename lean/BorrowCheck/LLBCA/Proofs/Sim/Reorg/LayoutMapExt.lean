module

public import BorrowCheck.BC.Proofs.ExtExpand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapInvariant

@[expose] public section

/-!
# Extended subtyping along a layout map

The counterparts, for the layout map `L_φ` (`LLBCA.BCValue.layoutMap`: the lifetimes of the
layout annotations renamed by `φ`), of `ExtSubtype.expandRec` and `ExtForgettable.expandRec`:
a derivation between structurally well-formed closed types, in a context whose bindable
lifetimes are not consumed, holds between their images by `L_φ`.

As for the simplification of conditional types, the field types `fieldTypes(L_φ(τ⃗))` of a fold
differ from `L_φ(fieldTypes(τ⃗))` in their layout annotations (the declared fields may carry layout
annotations mentioning the lifetime parameters, which `L_φ` renames but which `L_φ(τ⃗)` does not
reach), so the induction proves the judgement between all the endpoints related to the images by
`ExpandRel` (layout-equivalent, closed, well-formed, free of forbidden lifetimes). The rules
tying components by equality are re-derived either at the images themselves or, when an endpoint
differs from the image, in `seal(Γ)` with `ExtSubtype.of_layout`. ExtSubtype-FnPtr is re-derived
between the original types in `seal(Γ)` (`ExtSubtype.fnPtr_transfer`) and composed with layout
steps at both ends. Proof-only.
-/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

variable {D : BC.DeclCtx}

/-! ### Well-formedness of BC types along `L_φ` -/

/-- `L_φ` only renames free lifetimes, which the erasure forgets. -/
theorem BCValue.eraseFree_layoutMap (φ : Lifetime → Lifetime) :
    ∀ τ : BC.Value, (BCL φ τ).eraseFree = τ.eraseFree := by
  have hsub : ∀ τ : BC.Value, (τ.substLifetimes φ).eraseFree = τ.eraseFree := fun τ => by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.eraseFree_mapOptLifetimes _ τ
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => simp only [BCValue.layoutMap]
  | tuple τs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihc ⊢
      rw [ihp, ihc]
  | shrBorrow α τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | mutLoan α τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | shrLoan α τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | box τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | bot τ _ =>
      have h := hsub τ
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at h ⊢
      rw [h]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihc ihf ⊢
      rw [ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihf ⊢
      rw [ihp, ihf]
  | adt T αs τs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs _ ihυ =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left fun τ _ => hsub τ
      · exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes,
        List.map_map] at ih ⊢
      rw [ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]

theorem BCValue.closed_layoutMap (φ : Lifetime → Lifetime) {τ : BC.Value} (hc : τ.Closed) :
    (BCL φ τ).Closed :=
  BC.Value.closed_of_eraseFree_eq (BCValue.eraseFree_layoutMap φ τ) hc

theorem BCValue.wellFormed_layoutMap (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    (φ : Lifetime → Lifetime) {τ : BC.Value} (h : τ.WellFormed D Δ) :
    (BCL φ τ).WellFormed D Δ :=
  (h.toLayout.of_eraseFree hD (BCValue.eraseFree_layoutMap φ τ)).toWF

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

local notation "BCL" => LLBCA.BCValue.layoutMap

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

/-! ### The layout map on closed structurally well-formed types -/

section Helpers

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem ExtLftCtx.NoForbidden.layoutMap {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    (φ : Lifetime → Lifetime) : Γ.NoForbidden (BCL φ τ) := by
  unfold ExtLftCtx.NoForbidden at h ⊢
  rw [LLBCA.BCValue.lifetimes_layoutMap]
  exact h

private theorem wfL_lm (φ : Lifetime → Lifetime) (hD : D.WellFormed) {v : Value}
    (hw : v.WellFormedL D Δ) (hc : v.Closed) : (BCL φ v).WellFormedL D Δ :=
  (LLBCA.BCValue.wellFormed_layoutMap hD φ (Value.WellFormed.iff_closed_L.mpr ⟨hc, hw⟩)).toL

private theorem closed_lm (φ : Lifetime → Lifetime) {v : Value} (hc : v.Closed) :
    (BCL φ v).Closed :=
  LLBCA.BCValue.closed_layoutMap φ hc

private theorem shape_lm (φ : Lifetime → Lifetime) (hD : D.WellFormed) {v : Value}
    (hw : v.WellFormedL D Δ) (hc : v.Closed) : (BCL φ v).shape = v.shape :=
  (LLBCA.BCValue.layoutEquivalent_layoutMap hD v φ hw hc).shape_eq.symm

private theorem compat_lm (φ : Lifetime → Lifetime) (hD : D.WellFormed) {v : Value}
    (hw : v.WellFormedL D Δ) (hc : v.Closed) : Compat D v (BCL φ v) :=
  Compat.ofShapeRec hw (wfL_lm φ hD hw hc) hc (closed_lm φ hc) (shape_lm φ hD hw hc).symm

/-- The image of a closed structurally well-formed type is structurally well formed. -/
theorem wfL_lm' (φ : Lifetime → Lifetime) (hD : D.WellFormed) {v : Value}
    (hw : v.WellFormedL D Δ) (hc : v.Closed) : (BCL φ v).WellFormedL D Δ :=
  wfL_lm φ hD hw hc

/-- A closed structurally well-formed type is compatible with its image. -/
theorem Compat.self_layoutMap (φ : Lifetime → Lifetime) (hD : D.WellFormed) {v : Value}
    (hw : v.WellFormedL D Δ) (hc : v.Closed) : Compat D v (BCL φ v) :=
  compat_lm φ hD hw hc

/-- A closed structurally well-formed type is compatible with its renaming. -/
theorem Compat.self_substLifetimes (φ : Lifetime → Lifetime) (hD : D.WellFormed) {τ : Value}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : Compat D τ (τ.substLifetimes φ) := by
  rw [Value.substLifetimes_eq_mapOpt]
  exact Value.compat_mapOptLifetimesRec hD _ hw hc (Value.LC_mapOptLifetimes _ τ hc)

/-- A closed structurally well-formed type free of forbidden lifetimes is an endpoint of its
    image. -/
private theorem ExpandRel.of_lm (φ : Lifetime → Lifetime) (hD : D.WellFormed) {Γ : ExtLftCtx}
    {v : Value} (hw : v.WellFormedL D Δ) (hc : v.Closed) (hn : Γ.NoForbidden v) :
    ExpandRel D Δ Γ (BCL φ v) v :=
  Or.inr ⟨(LLBCA.BCValue.layoutEquivalent_layoutMap hD v φ hw hc).symm, hn.layoutMap φ, hn, hc,
    hw⟩

/-- Endpoints of the images of compatible types are compatible. -/
theorem ExpandRel.compat_of_lm (φ : Lifetime → Lifetime) {Γ Γ' : ExtLftCtx} {a b a' b' : Value}
    (ha : ExpandRel D Δ Γ (BCL φ a) a') (hb : ExpandRel D Δ Γ' (BCL φ b) b')
    (hab : Compat D a b) (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) (hca : a.Closed)
    (hcb : b.Closed) (hD : D.WellFormed) : Compat D a' b' :=
  Compat.ofShapeRec (ha.wf (wfL_lm φ hD hwa hca)) (hb.wf (wfL_lm φ hD hwb hcb))
    (ha.closed (closed_lm φ hca)) (hb.closed (closed_lm φ hcb))
    (ha.shape_eq.symm.trans ((shape_lm φ hD hwa hca).trans (hab.toShape.trans
      ((shape_lm φ hD hwb hcb).symm.trans hb.shape_eq))))

theorem ExpandRel.compat_self_lm (φ : Lifetime → Lifetime) {Γ : ExtLftCtx} {a a' : Value}
    (h : ExpandRel D Δ Γ (BCL φ a) a') (hw : a.WellFormedL D Δ) (hc : a.Closed)
    (hD : D.WellFormed) : Compat D a a' :=
  (compat_lm φ hD hw hc).trans (h.compat (wfL_lm φ hD hw hc) (closed_lm φ hc))

/-- The type arguments of a constructor application are compatible with their renaming
    (`L_φ` renames them fully). -/
private theorem compat_subst (φ : Lifetime → Lifetime) (hD : D.WellFormed) {τ : Value}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : Compat D τ (τ.substLifetimes φ) :=
  Compat.self_substLifetimes φ hD hw hc

/-- The field types of a constructor at endpoints of the images of the type arguments are
    endpoints of the images of the field types, in every premise context in which the arguments
    are not forbidden. -/
theorem ExpandRel.fieldTypes_lm (φ : Lifetime → Lifetime) (hD : D.WellFormed) {Γ : ExtLftCtx}
    {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} (hn : n < T_d.constructors.length)
    {αs γs : List (Option Lifetime)} {τs τs₁ : List Value}
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed)
    (hlen : τs₁.length = τs.length)
    (h₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
      ExpandRel D Δ Γ (BCL φ τs[j]) τs₁[j])
    (hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ) {Γk : ExtLftCtx} (hFk : Γk.forbidden ⊆ Γ.forbidden)
    (hnα : ∀ a, some a ∈ αs → a ∉ Γk.forbidden) (hnγ : ∀ a, some a ∈ γs → a ∉ Γk.forbidden)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (hk₁ : k < (T_d.fieldTypes n αs τs₁ γs).length) :
    ExpandRel D Δ Γk (BCL φ (T_d.fieldTypes n αs τs γs)[k])
      (T_d.fieldTypes n αs τs₁ γs)[k] := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hu
  have hw₁ : ∀ v ∈ τs₁, v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (h₁ j hj (by omega)).wf (wfL_lm φ hD (hargs _ (List.getElem_mem _))
      (hc _ (List.getElem_mem _)))
  have hc₁ : ∀ v ∈ τs₁, v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (h₁ j hj (by omega)).closed (closed_lm φ (hc _ (List.getElem_mem _)))
  have hn₁ : ∀ v ∈ τs₁, Γk.NoForbidden v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ((h₁ j hj (by omega)).noForbidden
      ((hnτ _ (List.getElem_mem (by omega))).layoutMap φ)).mono hFk
  have hok : SubstWfOk D T_d Δ τs τs₁ := by
    refine ⟨hD, hlenτ, by omega, hargs, hw₁, ?_, hc, hc₁⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    simp only [List.getElem_map]
    have hi₀ : i < τs.length := by simpa using hi
    exact (shape_lm φ hD (hargs _ (List.getElem_mem hi₀)) (hc _ (List.getElem_mem hi₀))).symm.trans
      (h₁ i (by simpa using hi') hi₀).shape_eq
  have hl : ∀ i (hi : i < τs.length) (hi' : i < τs₁.length),
      Value.LayoutEquivalent D τs[i] τs₁[i] := fun i hi hi' =>
    (LLBCA.BCValue.layoutEquivalent_layoutMap hD _ φ (hargs _ (List.getElem_mem hi))
      (hc _ (List.getElem_mem hi))).trans (h₁ i hi' hi).layout
  have hwk := TypeDecl.fieldTypes_wellFormedL hD hd hw k hk (Values.LC_iff.mpr hc)
  have hck := TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hc) k hk
  have L := TypeDecl.fieldTypes_layoutEquivalent (αs := αs) (γs := γs) hok hl hd hn k hk
  refine Or.inr ⟨(LLBCA.BCValue.layoutEquivalent_layoutMap hD _ φ hwk hck).symm.trans L, ?_,
    ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hn₁ k hk₁,
    TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hc₁) k hk₁,
    TypeDecl.fieldTypes_wellFormedL hD hd
      (Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, by omega⟩, hw₁⟩) k hk₁
      (Values.LC_iff.mpr hc₁)⟩
  exact (ExtLftCtx.NoForbidden.fieldTypes hnα hnγ
    (fun v hv => (hnτ v hv).mono hFk) k hk).layoutMap φ

end Helpers

/-- The motive of the induction behind `ExtSubtype.layoutMapRec`, for extended subtyping.
    Proof-only. -/
abbrev LayoutSubMotive (D : DeclCtx) (Δ : TyVarCtx) (φ : Lifetime → Lifetime)
    (Γ : ExtLftCtx) (Α : LftSet) (m : ExtSubtypeMode) (v w : Value) : Prop :=
  Γ.exists ∩ Γ.consumed = ∅ → v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
    ∀ v' w', ExpandRel D Δ Γ (BCL φ v) v' → ExpandRel D Δ Γ (BCL φ w) w' →
      ExtSubtype D Δ Γ Α m v' w'

/-- The motive of the induction behind `ExtSubtype.layoutMapRec`, for the variance-indexed
    judgement. Proof-only. -/
abbrev LayoutSubVMotive (D : DeclCtx) (Δ : TyVarCtx) (φ : Lifetime → Lifetime)
    (Γ : ExtLftCtx) (m : ExtSubtypeMode) (p : Variance) (v w : Value) : Prop :=
  Γ.exists ∩ Γ.consumed = ∅ → v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
    ∀ v' w', ExpandRel D Δ Γ (BCL φ v) v' → ExpandRel D Δ Γ (BCL φ w) w' →
      ExtSubtypeV D Δ Γ m p v' w'

/-- The motive of the induction behind `ExtSubtype.layoutMapRec`, for extended forgettability.
    Proof-only. -/
abbrev LayoutForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (φ : Lifetime → Lifetime)
    (Γ : ExtLftCtx) (α : Option Lifetime) (Α : LftSet) (inside : Bool) (v : Value) : Prop :=
  Γ.exists ∩ Γ.consumed = ∅ → v.WellFormedL D Δ → v.Closed →
    ∀ v', ExpandRel D Δ Γ (BCL φ v) v' → ExtForgettable D Δ Γ α Α inside v'

/-- Proven together: the judgements are mutually defined. -/
private theorem layoutBlock {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (φ : Lifetime → Lifetime) :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value},
      ExtSubtype D Δ Γ Α m v w → LayoutSubMotive D Δ φ Γ Α m v w) ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {v : Value},
      ExtForgettable D Δ Γ α Α inside v → LayoutForgetMotive D Δ φ Γ α Α inside v) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m v w _ => LayoutSubMotive D Δ φ Γ Α m v w)
      (fun Γ m p v w _ => LayoutSubVMotive D Δ φ Γ m p v w)
      (fun Γ α Α inside v _ => LayoutForgetMotive D Δ φ Γ α Α inside v)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m v w _ => LayoutSubMotive D Δ φ Γ Α m v w)
      (fun Γ m p v w _ => LayoutSubVMotive D Δ φ Γ m p v w)
      (fun Γ α Α inside v _ => LayoutForgetMotive D Δ φ Γ α Α inside v)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ hnf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    have hnfe := hnf.layoutMap φ
    have hwe := wfL_lm φ hD hwv hcv
    have hce := closed_lm φ hcv
    exact .transRule (hv'.layoutBoth hD hw' hnfe hwe hce rfl Γ.seal_forbidden_subset Α m)
      (.refl rfl rfl ((hw'.noForbidden hnfe).mono Γ.seal_forbidden_subset))
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [Literal.Val.toType, LLBCA.BCValue.layoutMap] at hv' hw'
    rw [hv'.inv_lit, hw'.inv_lit]
    exact .literalValue rfl rfl
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hX hwv hww hcv hcw v' w' hv' hw'
    have hw₁ := (h₀.wellFormedL_iff hD hcv).mp hwv
    have hc₁ := (h₀.closed_iff hD).mp hcv
    exact .transRule
      (ih₀ (ExtLftCtx.disj_seal Γ) hwv hw₁ hcv hc₁ v' _ (hv'.mono Γ.seal_forbidden_subset)
        (ExpandRel.self _))
      (ih₁ (ExtLftCtx.disj_seal Γ) hw₁ hww hc₁ hcw _ w' (ExpandRel.self _)
        (hw'.mono Γ.seal_forbidden_subset))
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge hnf _ _ ihp ihc hX hwv hww hcv hcw v' w'
      hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, c₁, rfl, hp₁, hc₁⟩ := hv'.inv_mutBorrow
    obtain ⟨p₂, c₂, rfl, hp₂, hc₂⟩ := hw'.inv_mutBorrow
    exact .mutBorrow rfl rfl hge hnf
      (ihp (ExtLftCtx.disj_seal Γ) hww.2.1 hwv.2.1 hcw.2.1 hcv.2.1 p₂ p₁
        (hp₂.mono Γ.seal_forbidden_subset) (hp₁.mono Γ.seal_forbidden_subset))
      (ihc hX hwv.2.2 hww.2.2 hcv.2.2 hcw.2.2 c₁ c₂ hc₁ hc₂)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrBorrow
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_shrBorrow
    exact .shrBorrow rfl rfl hge hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv.2 hcw.2 τ₁ τ₂ (h₁.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .mutLoan rfl rfl hle hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv.2 hcw.2 τ₁ τ₂ (h₁.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hle hge hnf _ _ ihp ihf hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
    obtain ⟨p₂, f₂, rfl, hp₂, hf₂⟩ := hw'.inv_resBorrow
    exact .resBorrow rfl rfl hle hge hnf
      (ihp (ExtLftCtx.disj_seal Γ) hwv.2.1 hww.2.1 hcv.2.1 hcw.2.1 p₁ p₂
        (hp₁.mono Γ.seal_forbidden_subset) (hp₂.mono Γ.seal_forbidden_subset))
      (ihf (ExtLftCtx.disj_seal Γ) hww.2.2 hwv.2.2 hcw.2.2.2 hcv.2.2.2 f₂ f₁
        (hf₂.mono Γ.seal_forbidden_subset) (hf₁.mono Γ.seal_forbidden_subset))
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hne hdead hnf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    have key : (v' = .resBorrow (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p)) (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f)) ∧
        w' = .mutBorrow (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f)) ((BCL φ τ_p))) ∨
        (Γ.NoForbidden ((BCL φ τ_p)) ∧ Γ.NoForbidden ((BCL φ τ_f))) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₂.mutBorrow_parts.2.2, h₂.mutBorrow_parts.2.1⟩
      · exact Or.inr ⟨h₁.resBorrow_parts.2.1, h₁.resBorrow_parts.2.2.2⟩
    rcases key with ⟨rfl, rfl⟩ | ⟨hnp, hnf'⟩
    · exact .resBorrowActivate rfl rfl hne hdead hnf
    · obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
      obtain ⟨f₂, p₂, rfl, hf₂, hp₂⟩ := hw'.inv_mutBorrow
      have hwp := wfL_lm φ hD hwv.2.1 hcv.2.1
      have hwf := wfL_lm φ hD hwv.2.2 hcv.2.2.2
      have hnX := ExtLftCtx.NoForbidden.mutBorrow_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf) hnf' hnp
      have hwX : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f))
          ((BCL φ τ_p))).WellFormedL D Δ := by
        rw [Value.WellFormedL.mutBorrow_iff]
        exact ⟨(ExpandRel.self (Γ := Γ) _).compat_of_lm φ (ExpandRel.self (Γ := Γ) _) hwv.1.symm
          hwv.2.2 hwv.2.1 hcv.2.2.2 hcv.2.1 hD, hwf, hwp⟩
      have hcX : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f))
          ((BCL φ τ_p))).Closed :=
        ⟨hcv.2.2.1, closed_lm φ hcv.2.2.2, closed_lm φ hcv.2.1⟩
      exact .transRule
        (.resBorrowActivate rfl rfl hne hdead (hnf.mono Γ.seal_forbidden_subset))
        ((ExpandRel.mutBorrow_congr hnX hwX hcX hf₁ hp₁).layoutBoth hD
          (ExpandRel.mutBorrow_congr hnX hwX hcX hf₂ hp₂) hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hnf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    have key : (v' = .mutBorrow (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f)) ((BCL φ τ_p)) ∧
        w' = .resBorrow (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p)) (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f))) ∨
        (Γ.NoForbidden ((BCL φ τ_p)) ∧ Γ.NoForbidden ((BCL φ τ_f))) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₂.resBorrow_parts.2.1, h₂.resBorrow_parts.2.2.2⟩
      · exact Or.inr ⟨h₁.mutBorrow_parts.2.2, h₁.mutBorrow_parts.2.1⟩
    rcases key with ⟨rfl, rfl⟩ | ⟨hnp, hnf'⟩
    · exact .resBorrowRight rfl rfl hnf
    · obtain ⟨f₁, p₁, rfl, hf₁, hp₁⟩ := hv'.inv_mutBorrow
      obtain ⟨p₂, f₂, rfl, hp₂, hf₂⟩ := hw'.inv_resBorrow
      have hwp := wfL_lm φ hD hww.2.1 hcw.2.1
      have hwf := wfL_lm φ hD hww.2.2 hcw.2.2.2
      have hnX := ExtLftCtx.NoForbidden.resBorrow_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf.1) hnp
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf.2) hnf'
      have hwX : (Value.resBorrow (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p))
          (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f))).WellFormedL D Δ := by
        rw [Value.WellFormedL.resBorrow_iff]
        exact ⟨(ExpandRel.self (Γ := Γ) _).compat_of_lm φ (ExpandRel.self (Γ := Γ) _) hww.1
          hww.2.1 hww.2.2 hcw.2.1 hcw.2.2.2 hD, hwp, hwf⟩
      have hcX : (Value.resBorrow (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p))
          (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f))).Closed :=
        ⟨hcw.1, closed_lm φ hcw.2.1, hcw.2.2.1,
          closed_lm φ hcw.2.2.2⟩
      exact .transRule
        (.resBorrowRight rfl rfl
          ⟨hnf.1.mono Γ.seal_forbidden_subset, hnf.2.mono Γ.seal_forbidden_subset⟩)
        ((ExpandRel.resBorrow_congr hnX hwX hcX hp₁ hf₁).layoutBoth hD
          (ExpandRel.resBorrow_congr hnX hwX hcX hp₂ hf₂) hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf
      hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
    obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
    exact .resLoan rfl rfl hge hle hnf
      (ihp (ExtLftCtx.disj_seal Γ) hww.2.2.1 hwv.2.2.1 hcw.2.1 hcv.2.1 p₂ p₁
        (hp₂.mono Γ.seal_forbidden_subset) (hp₁.mono Γ.seal_forbidden_subset))
      (ihc hX hwv.2.2.2.1 hww.2.2.2.1 hcv.2.2.1 hcw.2.2.1 c₁ c₂ hc₁ hc₂)
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww.2.2.2.2 hcv.2.2.2.2 hcw.2.2.2.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf hX hwv
      hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    have hwm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
      Value.WellFormedL.mutBorrow_iff.mpr ⟨hwv.1, hwv.2.2.1, hwv.2.2.2.1⟩
    have hcm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
      ⟨hcv.1, hcv.2.1, hcv.2.2.1⟩
    have hwme := wfL_lm φ hD hwm hcm
    have hcme := closed_lm φ hcm
    simp only [LLBCA.BCValue.layoutMap] at hwme hcme
    obtain ⟨f₂, rfl, hf₂⟩ := hw'.inv_mutLoan
    have hrel : ∃ p₁ c₁ f₁, v' = .resLoan (α >>= fun a => pure (LftVar.free a)) p₁ c₁ (β >>= fun a => pure (LftVar.free a)) f₁ ∧
        ExpandRel D Δ Γ (.mutBorrow (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p))
          ((BCL φ τ_c))) (.mutBorrow (α >>= fun a => pure (LftVar.free a)) p₁ c₁) ∧
        ExpandRel D Δ Γ ((BCL φ τ_c)) c₁ ∧ ExpandRel D Δ Γ ((BCL φ τ_f)) f₁ := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · exact ⟨_, _, _, h₁, ExpandRel.self _, ExpandRel.self _, ExpandRel.self _⟩
      · obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
        obtain ⟨hα, hnp, hnc, -, -⟩ := h₁.resLoan_parts
        exact ⟨p₁, c₁, f₁, rfl, ExpandRel.mutBorrow_congr
          (ExtLftCtx.NoForbidden.mutBorrow_of hα hnp hnc) hwme hcme hp₁ hc₁, hc₁, hf₁⟩
    obtain ⟨p₁, c₁, f₁, rfl, hm₁, hc₁, hf₁⟩ := hrel
    exact .resLoanActivate rfl rfl hne hdead hle hnf
      (hc₁.compat_of_lm φ hf₁ hcf hwv.2.2.2.1 hwv.2.2.2.2 hcv.2.2.1 hcv.2.2.2.2 hD)
      (ihF hX hwm hcm _ (by simpa only [LLBCA.BCValue.layoutMap] using hm₁))
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww hcv.2.2.2.2 hcw.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf hX hwv hww hcv
      hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    have hpc' := (ExpandRel.self (Γ := Γ) _).compat_of_lm φ (ExpandRel.self (Γ := Γ) _) hpc hww.2.2.1
      hww.2.2.2.1 hcw.2.1 hcw.2.2.1 hD
    have hcf' := (ExpandRel.self (Γ := Γ) _).compat_of_lm φ (ExpandRel.self (Γ := Γ) _) hcf hww.2.2.2.1
      hww.2.2.2.2 hcw.2.2.1 hcw.2.2.2.2 hD
    have key : (v' = .mutLoan (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f)) ∧
        w' = .resLoan (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p)) ((BCL φ τ_c)) (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f))) ∨
        Γ.NoForbidden ((BCL φ τ_f)) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr h₂.resLoan_parts.2.2.2.2
      · exact Or.inr h₁.mutLoan_parts.2
    rcases key with ⟨rfl, rfl⟩ | hnf'
    · exact .resLoanDeadRight rfl rfl hne hdead hnf (hnfp.layoutMap φ) (hnfc.layoutMap φ)
        hpc' hcf'
    · obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
      have hnX := ExtLftCtx.NoForbidden.mutLoan_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf) hnf'
      have hwX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f))).WellFormedL D Δ := by
        rw [Value.WellFormedL.mutLoan_iff]
        exact wfL_lm φ hD hwv hcv.2
      have hcX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f))).Closed := ⟨hcv.1, closed_lm φ hcv.2⟩
      exact .transRule
        (hv'.layoutBoth hD (ExpandRel.mutLoan_congr hnX hwX hcX hf₂) hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
        (.resLoanDeadRight rfl rfl hne hdead (hnf.mono Γ.seal_forbidden_subset)
          ((hp₂.noForbidden (hnfp.layoutMap φ)).mono Γ.seal_forbidden_subset)
          ((hc₂.noForbidden (hnfc.layoutMap φ)).mono Γ.seal_forbidden_subset)
          (hp₂.compat_of_lm φ hc₂ hpc hww.2.2.1 hww.2.2.2.1 hcw.2.1 hcw.2.2.1 hD)
          (hc₂.compat_of_lm φ hf₂ hcf hww.2.2.2.1 hww.2.2.2.2 hcw.2.2.1 hcw.2.2.2.2 hD))
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_shrLoan
    exact .shrLoan rfl rfl hle hnf
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw.2 τ₁ τ₂
        (h₁.mono (Γ.restrict_forbidden_subset α)) (h₂.mono (Γ.restrict_forbidden_subset α)))
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hne hβ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .shrLoanSubsumed rfl rfl hne hβ hle hnf
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw τ₁ w'
        (h₁.mono (Γ.restrict_forbidden_subset α)) (hw'.mono (Γ.restrict_forbidden_subset α)))
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_box
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_box
    exact .box rfl rfl (ih hX hwv hww hcv hcw τ₁ τ₂ h₁ h₂)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ _ hc hfn ihF hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [LLBCA.BCValue.layoutMap] at hw'
    obtain ⟨b₂, rfl, hb₂⟩ := hw'.inv_bot
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    have hcomp : Compat D v₀ v' :=
      (compat_lm φ hD hwv hcv).trans (hv'.compat (wfL_lm φ hD hwv hcv) (closed_lm φ hcv))
    refine .bot rfl rfl (ihF hX hwv hcv v' hv')
      (hb₂.symm.trans ((compat_subst φ hD hww hcw).symm.trans (hc.trans hcomp))) ?_
    intro hm
    obtain ⟨τ'', rfl⟩ := hfn hm
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨b, rfl, -⟩ := hv'.inv_bot
    exact ⟨b, rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hne hdead _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    exact .mutLoanDeadLeft rfl rfl hne hdead (ih hX hwv hww hcv.2 hcw τ₁ w' h₁ hw')
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hne hdead _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .shrLoanDeadLeft rfl rfl hne hdead
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw τ₁ w'
        (h₁.mono (Γ.restrict_forbidden_subset α)) (hw'.mono (Γ.restrict_forbidden_subset α)))
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hne hnf _ _ ih ihF hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [LLBCA.BCValue.layoutMap] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .mutLoanRight rfl rfl hne hnf
      (ih (ExtLftCtx.disj_kill (ExtLftCtx.disj_seal Γ) α) hwv hww hcv hcw.2 v' τ₂
        (hv'.mono (Γ.sealKill_forbidden_subset α)) (h₂.mono (Γ.sealKill_forbidden_subset α)))
      (ihF hX hwv hcv v' hv')
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [LLBCA.BCValue.layoutMap] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .mutLoanSame rfl rfl hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv hcw.2 v' τ₂ (hv'.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [LLBCA.BCValue.layoutMap] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_shrLoan
    exact .shrLoanRight rfl rfl hnf
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv hcw.2 v' τ₂
        (hv'.mono (Γ.restrict_forbidden_subset α)) (h₂.mono (Γ.restrict_forbidden_subset α)))
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_tuple
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_tuple
    simp only [List.length_map] at hlen₁ hlen₂
    refine .tuple rfl rfl (by omega) hsplit (by omega) (fun i hi => ?_)
    have hi₀ : i < τs.length := by omega
    have hi₂ : i < τs₂.length := by omega
    have hF := hsplit.forbidden_subset i (by omega)
    have e₁ := h₁ i hi
    have e₂ := h₂ i hi₂
    simp only [List.getElem_map] at e₁ e₂
    exact ih i hi₀ (ExtLftCtx.disj_split hX hsplit i (by omega)) (hwv _ (List.getElem_mem hi₀))
      (hww _ (List.getElem_mem _)) (hcv _ (List.getElem_mem hi₀)) (hcw _ (List.getElem_mem _))
      _ _ (e₁.mono hF) (e₂.mono hF)
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_adt
    simp only [List.length_map] at hlen₁ hlen₂
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ ((BCL φ τs[j])) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have e₂ : ∀ j (hj : j < τs₂.length) (hj' : j < τs'.length),
        ExpandRel D Δ Γ ((BCL φ τs'[j])) τs₂[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₂ j hj
    refine .adt rfl rfl hd hlenα (by omega) hcomp hnfα (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_)
    · exact (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).1.layoutMap φ)
    · exact (e₂ j (by omega) (by omega)).noForbidden ((hnfτ j (by omega)).2.layoutMap φ)
    · have hj₀ : j < τs.length := by omega
      have hj₂ : j < τs'.length := by omega
      exact ih j hj₀ (ExtLftCtx.disj_seal Γ) (hwv.2 _ (List.getElem_mem hj₀))
        (hww.2 _ (List.getElem_mem hj₂)) (hcv.2 _ (List.getElem_mem hj₀))
        (hcw.2 _ (List.getElem_mem hj₂)) _ _
        ((e₁ j hj hj₀).mono Γ.seal_forbidden_subset)
        ((e₂ j (by omega) hj₂).mono Γ.seal_forbidden_subset)
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, ht₁⟩, hlen₁, h₁⟩ := hv'.inv_cons
    obtain ⟨ts₂, υs₂, rfl, ⟨hlt₂, ht₂⟩, hlen₂, h₂⟩ := hw'.inv_cons
    simp only [List.length_map] at hlen₁ hlen₂ hlt₁ hlt₂
    refine .cons rfl rfl (by omega) (fun j hj => ?_) (by omega) hsplit (by omega)
      (fun k hk => ?_)
    · have hj₀ : j < τs.length := by omega
      have hj₂ : j < τs'.length := by omega
      have e₁ := ht₁ j hj
      have e₂ := ht₂ j (by omega)
      simp only [List.getElem_map] at e₁ e₂
      exact e₁.symm.trans ((compat_subst φ hD (hwv.1 _ (List.getElem_mem hj₀))
        (hcv.1 _ (List.getElem_mem hj₀))).symm.trans ((hc j hj₀).trans
          ((compat_subst φ hD (hww.1 _ (List.getElem_mem hj₂))
            (hcw.1 _ (List.getElem_mem hj₂))).trans e₂)))
    · have hk₀ : k < υs.length := by omega
      have hk₂ : k < υs₂.length := by omega
      have hF := hsplit.forbidden_subset k (by omega)
      have f₁ := h₁ k hk
      have f₂ := h₂ k hk₂
      simp only [List.getElem_map] at f₁ f₂
      exact ih k hk₀ (ExtLftCtx.disj_split hX hsplit k (by omega))
        (hwv.2.2 _ (List.getElem_mem hk₀)) (hww.2.2 _ (List.getElem_mem _))
        (hcv.2 _ (List.getElem_mem hk₀)) (hcw.2 _ (List.getElem_mem _)) _ _ (f₁.mono hF)
        (f₂.mono hF)
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub
      hnodup hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwwA := hww
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, ht₁⟩, hlen₁, h₁⟩ := hv'.inv_cons
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_adt
    simp only [List.length_map] at hlen₁ hlen₂ hlt₁
    have e₂ : ∀ j (hj : j < τs₂.length) (hj' : j < τs'.length),
        ExpandRel D Δ Γ ((BCL φ τs'[j])) τs₂[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₂ j hj
    have hnτ : ∀ τ ∈ τs', Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hX₁ := ExtLftCtx.disj_withExists hX
      (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset))
    have hF : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk =>
      (hsplit.forbidden_subset k hk).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ γs.toFinset)
    have hFγ : ∀ k (hk : k < Γs.length), ∀ a, some a ∈ γs.map some → a ∉ Γs[k].forbidden := by
      intro k hk a ha hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      cases he
      exact ExtLftCtx.not_mem_forbidden_withExists_sdiff hX hsub hb
        (hsplit.forbidden_subset k hk hm)
    refine .consAdt rfl rfl hd hlenα (by omega) (fun j hj => ?_) hn hlenγ hsub hnodup hnfα
      (fun j hj => ?_) rfl (by omega) hsplit (by omega) (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by omega
      have hj₂ : j < τs'.length := by omega
      have e₁ := ht₁ j hj
      simp only [List.getElem_map] at e₁
      exact e₁.symm.trans ((compat_subst φ hD (hwv.1 _ (List.getElem_mem hj₀))
        (hcv.1 _ (List.getElem_mem hj₀))).symm.trans ((hc j hj₀).trans
        ((e₂ j (by omega) hj₂).compat_self_lm φ (hww.2 _ (List.getElem_mem hj₂))
          (hcw.2 _ (List.getElem_mem hj₂)) hD)))
    · exact (e₂ j hj (by omega)).noForbidden ((hnfτ j (by omega)).layoutMap φ)
    · have hk₀ : k < υs.length := by omega
      have hkΓ : k < Γs.length := by omega
      have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      have f₁ := h₁ k hk
      simp only [List.getElem_map] at f₁
      exact ih k hk₀ hkf (ExtLftCtx.disj_split hX₁ hsplit k hkΓ)
        (hwv.2.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_wellFormedL hD hd hwwA k hkf (Values.LC_iff.mpr hcw.2))
        (hcv.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hcw.2) k hkf)
        _ _ (f₁.mono (hF k hkΓ))
        (ExpandRel.fieldTypes_lm φ hD hd hn hwwA hcw.2 (by omega) e₂ hnτ (hF k hkΓ)
          (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF k hkΓ hm))
          (hFγ k hkΓ) k hkf hk')
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub
      hnodup hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwvA := hwv
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    obtain ⟨ts₂, υs₂, rfl, ⟨hlt₂, ht₂⟩, hlen₂, h₂⟩ := hw'.inv_cons
    simp only [List.length_map] at hlen₁ hlen₂ hlt₂
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ ((BCL φ τs[j])) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hX₁ := ExtLftCtx.disj_withExists hX
      (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset))
    have hF : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk =>
      (hsplit.forbidden_subset k hk).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ γs.toFinset)
    have hFγ : ∀ k (hk : k < Γs.length), ∀ a, some a ∈ γs.map some → a ∉ Γs[k].forbidden := by
      intro k hk a ha hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      cases he
      exact ExtLftCtx.not_mem_forbidden_withExists_sdiff hX hsub hb
        (hsplit.forbidden_subset k hk hm)
    refine .adtStruct rfl rfl hd hlenα hctor (by omega) (fun j hj => ?_) hlenγ hsub hnodup hnfα
      (fun j hj => ?_) rfl (by omega) hsplit (by omega) (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by omega
      have hj' : j < τs'.length := by omega
      have e₂ := ht₂ j (by omega)
      simp only [List.getElem_map] at e₂
      exact ((e₁ j hj hj₀).compat_self_lm φ (hwv.2 _ (List.getElem_mem hj₀))
        (hcv.2 _ (List.getElem_mem hj₀)) hD).symm.trans ((hc j hj₀).trans
          ((compat_subst φ hD (hww.1 _ (List.getElem_mem hj')) (hcw.1 _ (List.getElem_mem hj'))).trans
            e₂))
    · exact (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).layoutMap φ)
    · have hk₀ : k < υs.length := by omega
      have hkΓ : k < Γs.length := by omega
      have hkf : k < (T_d.fieldTypes 0 αs τs (γs.map some)).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      have f₂ := h₂ k hk
      simp only [List.getElem_map] at f₂
      exact ih k hk₀ hkf (ExtLftCtx.disj_split hX₁ hsplit k hkΓ)
        (TypeDecl.fieldTypes_wellFormedL hD hd hwvA k hkf (Values.LC_iff.mpr hcv.2))
        (hww.2.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hcv.2) k hkf)
        (hcw.2 _ (List.getElem_mem hk₀)) _ _
        (ExpandRel.fieldTypes_lm φ hD hd (by omega) hwvA hcv.2 (by omega) e₁ hnτ (hF k hkΓ)
          (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF k hkΓ hm))
          (hFγ k hkΓ) k hkf hk')
        (f₂.mono (hF k hkΓ))
  case fnPtr =>
    intro Γ Γ₁ Γ₂ Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hX hwv hww hcv hcw v' w' hv' hw'
    have hFs : Γ.seal.seal.forbidden ⊆ Γ.forbidden := by
      rw [ExtLftCtx.seal_seal]
      exact Γ.seal_forbidden_subset
    exact .transRule
      (hv'.layoutBoth hD (ExpandRel.of_lm φ hD hwv hcv hnf₀) (hnf₀.layoutMap φ)
        (wfL_lm φ hD hwv hcv) (closed_lm φ hcv) rfl Γ.seal_forbidden_subset Α m)
      (.transRule
        (ExtSubtype.fnPtr_transfer (Γx := Γ.seal.seal) hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive
          hC hsat hargs hret (Ctx.Le.refl _) hFs Α m)
        ((ExpandRel.of_lm φ hD hww hcw hnf₁).layoutBoth hD hw' (hnf₁.layoutMap φ)
          (wfL_lm φ hD hww hcw) (closed_lm φ hcw) rfl hFs Α m))
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ hne hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    rw [hv'.inv_symbolic, hw'.inv_lit]
    exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ hne h _ hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    rw [hv'.inv_symbolic, hw'.inv_symbolic]
    exact .symbolicSubtype rfl rfl hne h
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨a₀, a₁, rfl, h₀, h₁⟩ := hv'.inv_ifThenElse
    obtain ⟨b₀, b₁, rfl, h₀', h₁'⟩ := hw'.inv_ifThenElse
    exact .ifThenElse rfl rfl (ih₀ hX hwv.2.1 hww.2.1 hcv.1 hcw.1 a₀ b₀ h₀ h₀')
      (ih₁ hX hwv.2.2 hww.2.2 hcv.2 hcw.2 a₁ b₁ h₁ h₁')
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hsh _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .sharedShrLoanLeft rfl rfl hsh
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw τ₁ w'
        (h₁.mono (Γ.restrict_forbidden_subset α)) (hw'.mono (Γ.restrict_forbidden_subset α)))
  case sharedBot =>
    intro Γ Α m v₀ v₁ τ τ_p he₀ he₁ hsh hc hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [LLBCA.BCValue.layoutMap] at hw'
    obtain ⟨b₂, rfl, hb₂⟩ := hw'.inv_bot
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    have hcomp : Compat D v₀ v' :=
      (compat_lm φ hD hwv hcv).trans (hv'.compat (wfL_lm φ hD hwv hcv) (closed_lm φ hcv))
    exact .sharedBot rfl rfl hsh
      (hcomp.symm.trans (hc.trans ((compat_subst φ hD hww hcw).trans hb₂)))
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hsh hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [LLBCA.BCValue.layoutMap] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .sharedMutLoanRight rfl rfl hsh hnf
      (ih (ExtLftCtx.disj_kill (ExtLftCtx.disj_seal Γ) α) hwv hww hcv hcw.2 v' τ₂
        (hv'.mono (Γ.sealKill_forbidden_subset α)) (h₂.mono (Γ.sealKill_forbidden_subset α)))
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf
      hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
    obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
    exact .sharedResLoan rfl rfl hsh hge hle hnf
      (hp₁.compat_of_lm φ hp₂ hp hwv.2.2.1 hww.2.2.1 hcv.2.1 hcw.2.1 hD)
      (ihc hX hwv.2.2.2.1 hww.2.2.2.1 hcv.2.2.1 hcw.2.2.1 c₁ c₂ hc₁ hc₂)
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww.2.2.2.2 hcv.2.2.2.2 hcw.2.2.2.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hsh hdead hnf hpc hcf hX hwv hww hcv hcw v' w'
      hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    have key : (v' = .resLoan (α >>= fun a => pure (LftVar.free a)) ((BCL φ τ_p)) ((BCL φ τ_c)) (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f)) ∧
        w' = .mutLoan (β >>= fun a => pure (LftVar.free a)) ((BCL φ τ_f))) ∨ Γ.NoForbidden ((BCL φ τ_f)) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr h₂.mutLoan_parts.2
      · exact Or.inr h₁.resLoan_parts.2.2.2.2
    rcases key with ⟨rfl, rfl⟩ | hnf'
    · exact .sharedResLoanActivate rfl rfl hsh hdead hnf
        ((ExpandRel.self (Γ := Γ) _).compat_of_lm φ (ExpandRel.self (Γ := Γ) _) hpc hwv.2.2.1
          hwv.2.2.2.1 hcv.2.1 hcv.2.2.1 hD)
        ((ExpandRel.self (Γ := Γ) _).compat_of_lm φ (ExpandRel.self (Γ := Γ) _) hcf hwv.2.2.2.1
          hwv.2.2.2.2 hcv.2.2.1 hcv.2.2.2.2 hD)
    · obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
      have hnX := ExtLftCtx.NoForbidden.mutLoan_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf) hnf'
      have hwX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f))).WellFormedL D Δ := by
        rw [Value.WellFormedL.mutLoan_iff]
        exact wfL_lm φ hD hwv.2.2.2.2 hcv.2.2.2.2
      have hcX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          ((BCL φ τ_f))).Closed := ⟨hcv.2.2.2.1, closed_lm φ hcv.2.2.2.2⟩
      exact .transRule
        (.sharedResLoanActivate rfl rfl hsh hdead (hnf.mono Γ.seal_forbidden_subset)
          (hp₁.compat_of_lm φ hc₁ hpc hwv.2.2.1 hwv.2.2.2.1 hcv.2.1 hcv.2.2.1 hD)
          (hc₁.compat_of_lm φ hf₁ hcf hwv.2.2.2.1 hwv.2.2.2.2 hcv.2.2.1 hcv.2.2.2.2 hD))
        ((ExpandRel.mutLoan_congr hnX hwX hcX hf₁).layoutBoth hD hw' hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
  case mutBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hmρ hge hnf hcp _ ihc hX hwv hww hcv hcw
      v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, c₁, rfl, hp₁, hc₁⟩ := hv'.inv_mutBorrow
    obtain ⟨p₂, c₂, rfl, hp₂, hc₂⟩ := hw'.inv_mutBorrow
    exact .mutBorrowExists rfl rfl hmρ hge hnf
      (hp₁.compat_of_lm φ hp₂ hcp hwv.2.1 hww.2.1 hcv.2.1 hcw.2.1 hD)
      (ihc hX hwv.2.2 hww.2.2 hcv.2.2 hcw.2.2 c₁ c₂ hc₁ hc₂)
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hmρ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .sharedMutLoanExists rfl rfl hmρ hle hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv.2 hcw.2 τ₁ τ₂ (h₁.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hmρ hge hle hnf hcp _ _ ihc
      ihf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
    obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
    exact .sharedResLoanExists rfl rfl hmρ hge hle hnf
      (hp₁.compat_of_lm φ hp₂ hcp hwv.2.2.1 hww.2.2.1 hcv.2.1 hcw.2.1 hD)
      (ihc hX hwv.2.2.2.1 hww.2.2.2.1 hcv.2.2.1 hcw.2.2.1 c₁ c₂ hc₁ hc₂)
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww.2.2.2.2 hcv.2.2.2.2 hcw.2.2.2.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case sharedResBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hmρ hle hge hnf hcp hcf hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
    obtain ⟨p₂, f₂, rfl, hp₂, hf₂⟩ := hw'.inv_resBorrow
    exact .sharedResBorrowExists rfl rfl hmρ hle hge hnf
      (hp₁.compat_of_lm φ hp₂ hcp hwv.2.1 hww.2.1 hcv.2.1 hcw.2.1 hD)
      (hf₁.compat_of_lm φ hf₂ hcf hwv.2.2 hww.2.2 hcv.2.2.2 hcw.2.2.2 hD)
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ T T_d αs τs τf he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf hX hwv
      hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwe := wfL_lm φ hD hwv hcv
    have hce := closed_lm φ hcv
    have hwX := wfL_lm φ hD hww hcw
    have hcX := closed_lm φ hcw
    have hwvA := hwv
    simp only [LLBCA.BCValue.layoutMap] at hv' hw' hwe hce hwX hcX
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    simp only [List.length_map] at hlen₁
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ ((BCL φ τs[j])) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hnα : ∀ a, some a ∈ αs → a ∉ Γ.forbidden := ExtLftCtx.not_mem_of_notForbidden hnfα
    have hnγ : ∀ a, some a ∈ T_d.existsArgs 0 ρ → a ∉ Γ.forbidden :=
      ExtLftCtx.not_mem_forbidden_existsArgs hnfρ
    have hA : ExtSubtype D Δ Γ.seal Α m (.adt T (αs.map LftVar.ofOpt) τs₁)
        (.cons T 0 τs₁ (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ))) :=
      .sharedAdtStructView rfl rfl hmρ hd hctor hlenα (by omega)
        (fun i hi => (hnfα i hi).mono Γ.seal_forbidden_subset)
        (fun j hj => ((e₁ j hj (by omega)).noForbidden
          ((hnfτ j (by omega)).layoutMap φ)).mono Γ.seal_forbidden_subset)
        (hnfρ.mono Γ.seal_forbidden_subset) rfl
    have hw₁ := hv'.wf hwe
    have hc₁ := hv'.closed hce
    have hwb := (hA.wellFormedL_iff hD hc₁).mp hw₁
    have hcb := (hA.closed_iff hD).mp hc₁
    have hf : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length)
        (hk₁ : k < (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ)).length),
        ExpandRel D Δ Γ (BCL φ (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ))[k])
          (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ))[k] := fun k hk hk₁ =>
      ExpandRel.fieldTypes_lm φ hD hd (by omega) hwvA hcv.2 (by omega) e₁ hnτ subset_rfl hnα hnγ
        k hk hk₁
    have hnX : Γ.NoForbidden (.cons T 0 (τs.map (Value.substLifetimes φ))
        ((T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).map (BCL φ))) := by
      refine ExtLftCtx.NoForbidden.cons_of fun υ hυ => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hυ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      exact (ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hnτ k hk).layoutMap φ
    have hn₁ : ∀ τ ∈ τs₁, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).layoutMap φ)
    have hXb : ExpandRel D Δ Γ (.cons T 0 (τs.map (Value.substLifetimes φ))
        ((T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).map (BCL φ)))
        (.cons T 0 τs₁ (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ))) := by
      refine Or.inr ⟨.cons rfl rfl (by simp; omega) (fun i hi => ?_)
        (by simp [TypeDecl.fieldTypes]) (fun k hk => ?_), hnX,
        ExtLftCtx.NoForbidden.cons_of fun υ hυ => ?_, hcb, hwb⟩
      · have hi₀ : i < τs.length := by simpa using hi
        have hwi := (Value.WellFormedL.adt_iff.mp hwvA).2 _ (List.getElem_mem hi₀)
        have hci := hcv.2 _ (List.getElem_mem hi₀)
        simp only [List.getElem_map]
        exact (compat_subst φ hD hwi hci).symm.trans
          ((e₁ i (by omega) hi₀).compat_self_lm φ hwi hci hD)
      · have hk' : k < (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length := by
          simpa using hk
        simp only [List.getElem_map]
        exact (hf k hk' (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk')).layout
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hn₁ k hk
    exact .transRule hA (hXb.layoutBoth hD hw' hnX hwX hcX rfl Γ.seal_forbidden_subset Α m)
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ
      hnfρ hf hlenυ hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwwA := hww
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [LLBCA.BCValue.layoutMap] at hv' hw'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, ht₁⟩, hlen₁, h₁⟩ := hv'.inv_cons
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_adt
    simp only [List.length_map] at hlen₁ hlen₂ hlt₁
    have e₂ : ∀ j (hj : j < τs₂.length) (hj' : j < τs'.length),
        ExpandRel D Δ Γ ((BCL φ τs'[j])) τs₂[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₂ j hj
    have hnτ : ∀ τ ∈ τs', Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    refine .sharedConsAdtView rfl rfl hmρ hd hn hlenα (by omega) (fun j hj => ?_) hnfα
      (fun j hj => ?_) hnfρ rfl (by omega) hsplit (by omega) (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by omega
      have hj₂ : j < τs'.length := by omega
      have e₁ := ht₁ j hj
      simp only [List.getElem_map] at e₁
      exact e₁.symm.trans ((compat_subst φ hD (hwv.1 _ (List.getElem_mem hj₀))
        (hcv.1 _ (List.getElem_mem hj₀))).symm.trans ((hc j hj₀).trans
        ((e₂ j (by omega) hj₂).compat_self_lm φ (hww.2 _ (List.getElem_mem hj₂))
          (hcw.2 _ (List.getElem_mem hj₂)) hD)))
    · exact (e₂ j hj (by omega)).noForbidden ((hnfτ j (by omega)).layoutMap φ)
    · have hk₀ : k < υs.length := by omega
      have hkΓ : k < Γs.length := by omega
      have hkf : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      have hF := hsplit.forbidden_subset k hkΓ
      have f₁ := h₁ k hk
      simp only [List.getElem_map] at f₁
      exact ih k hk₀ hkf (ExtLftCtx.disj_split hX hsplit k hkΓ)
        (hwv.2.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_wellFormedL hD hd hwwA k hkf (Values.LC_iff.mpr hcw.2))
        (hcv.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hcw.2) k hkf)
        _ _ (f₁.mono hF)
        (ExpandRel.fieldTypes_lm φ hD hd hn hwwA hcw.2 (by omega) e₂ hnτ hF
          (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF hm))
          (fun a ha hm => ExtLftCtx.not_mem_forbidden_existsArgs hnfρ a ha (hF hm)) k hkf hk')
  case covariant =>
    intro Γ m τ τ' _ ih hX hwv hww hcv hcw v' w' hv' hw'
    exact .covariant (ih hX hwv hww hcv hcw v' w' hv' hw')
  case contravariant =>
    intro Γ m τ τ' _ ih hX hwv hww hcv hcw v' w' hv' hw'
    exact .contravariant (ih hX hww hwv hcw hcv w' v' hw' hv')
  case invariant =>
    intro Γ m τ τ' _ _ ih₁ ih₂ hX hwv hww hcv hcw v' w' hv' hw'
    exact .invariant (ih₁ hX hwv hww hcv hcw v' w' hv' hw') (ih₂ hX hww hwv hcw hcv w' v' hw' hv')
  case fVar =>
    intro Γ α Α inside v a hv htv hX hw hc v' hv'
    subst hv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    rw [hv'.inv_var]
    exact .var rfl htv
  case fBox =>
    intro Γ α Α inside v τ hv _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_box
    exact .box rfl (ih hX hw hc τ₁ h₁)
  case fLit =>
    intro Γ α Α inside v τ_lit hv hX hw hc v' hv'
    subst hv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    rw [hv'.inv_lit]
    exact .lit rfl
  case fShrBorrow =>
    intro Γ α Α inside v β τ hv hnf hX hw hc v' hv'
    subst hv
    have hnf' := hv'.noForbidden (hnf.layoutMap φ)
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, -⟩ := hv'.inv_shrBorrow
    exact .shrBorrow rfl hnf'
  case fBot =>
    intro Γ α Α inside v τ hv hX hw hc v' hv'
    subst hv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, -⟩ := hv'.inv_bot
    exact .bot rfl
  case fFnPtr =>
    intro Γ α Α inside v n C τs τ hv hnf hX hw hc v' hv'
    subst hv
    have hnf' := hv'.noForbidden (hnf.layoutMap φ)
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τs₁, τ₁, rfl⟩ := hv'.inv_fnPtr
    exact .fnPtr rfl hnf'
  case fTuple =>
    intro Γ α Α inside v τs Γs hv hsplit hlenΓ _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_tuple
    simp only [List.length_map] at hlen₁
    refine .tuple rfl hsplit (by omega) (fun i hi => ?_)
    have hi₀ : i < τs.length := by omega
    have hF := hsplit.forbidden_subset i (by omega)
    have e₁ := h₁ i hi
    simp only [List.getElem_map] at e₁
    exact ih i hi₀ (ExtLftCtx.disj_split hX hsplit i (by omega)) (hw _ (List.getElem_mem hi₀))
      (hc _ (List.getElem_mem hi₀)) _ (e₁.mono hF)
  case fMutLoan =>
    intro Γ α Α inside v β τ hv hnf _ hor ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    exact .mutLoan rfl hnf (ih (ExtLftCtx.disj_seal Γ) hw hc.2 τ₁ (h₁.mono Γ.seal_forbidden_subset))
      hor
  case fShrLoan =>
    intro Γ α Α inside v β τ hv hnf _ hor ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .shrLoan rfl hnf
      (ih (ExtLftCtx.disj_restrict hX β) hw hc.2 τ₁ (h₁.mono (Γ.restrict_forbidden_subset β))) hor
  case fMutBorrow =>
    intro Γ α Α inside v β τ_p τ_c hv hnf _ _ ihs ihf hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨p₁, c₁, rfl, hp₁, hc₁⟩ := hv'.inv_mutBorrow
    exact .mutBorrow rfl hnf
      (ihs (ExtLftCtx.disj_kill hX β) hw.2.2 hw.2.1 hc.2.2 hc.2.1 c₁ p₁
        (hc₁.mono (ExtLftCtx.forbidden_kill Γ β)) (hp₁.mono (ExtLftCtx.forbidden_kill Γ β)))
      (ihf hX hw.2.2 hc.2.2 c₁ hc₁)
  case fResBorrow =>
    intro Γ α Α inside v α' β τ_p τ_f hv _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    have hwm : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p).WellFormedL D Δ :=
      Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
    have hcm : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p).Closed :=
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    have hwme := wfL_lm φ hD hwm hcm
    have hcme := closed_lm φ hcm
    simp only [LLBCA.BCValue.layoutMap] at hwme hcme
    rcases hv'.eq_or_noForbidden with h₁ | h₁
    · subst h₁
      exact .resBorrow rfl (ih hX hwm hcm _ (by simp only [LLBCA.BCValue.layoutMap]; exact ExpandRel.self _))
    · obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
      obtain ⟨-, hnp, hβ, hnf⟩ := h₁.resBorrow_parts
      exact .resBorrow rfl (ih hX hwm hcm _ (by
        simpa only [LLBCA.BCValue.layoutMap] using ExpandRel.mutBorrow_congr
          (ExtLftCtx.NoForbidden.mutBorrow_of hβ hnf hnp) hwme hcme hf₁ hp₁))
  case fResLoan =>
    intro Γ α Α inside v α' β τ_p τ_c τ_f hv _ _ ih₁ ih₂ hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    have hwm : (Value.mutBorrow (α' >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
      Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
    have hcm : (Value.mutBorrow (α' >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hwl : (Value.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f).WellFormedL D Δ :=
      Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2
    have hcl : (Value.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f).Closed :=
      ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    have hwme := wfL_lm φ hD hwm hcm
    have hcme := closed_lm φ hcm
    have hwle := wfL_lm φ hD hwl hcl
    have hcle := closed_lm φ hcl
    simp only [LLBCA.BCValue.layoutMap] at hwme hcme hwle hcle
    rcases hv'.eq_or_noForbidden with h₁ | h₁
    · subst h₁
      exact .resLoan rfl (ih₁ hX hwm hcm _ (by simp only [LLBCA.BCValue.layoutMap]; exact ExpandRel.self _))
        (ih₂ hX hwl hcl _ (by simp only [LLBCA.BCValue.layoutMap]; exact ExpandRel.self _))
    · obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
      obtain ⟨hα, hnp, hnc, hβ, hnf⟩ := h₁.resLoan_parts
      exact .resLoan rfl
        (ih₁ hX hwm hcm _ (by
          simpa only [LLBCA.BCValue.layoutMap] using ExpandRel.mutBorrow_congr
            (ExtLftCtx.NoForbidden.mutBorrow_of hα hnp hnc) hwme hcme hp₁ hc₁))
        (ih₂ hX hwl hcl _ (by
          simpa only [LLBCA.BCValue.layoutMap] using ExpandRel.mutLoan_congr
            (ExtLftCtx.NoForbidden.mutLoan_of hβ hnf) hwle hcle hf₁))
  case fAdt =>
    intro Γ α Α inside v T T_d αs' τs hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    simp only [List.length_map] at hlen₁
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ ((BCL φ τs[j])) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    refine .adt rfl hd hlenα (by omega) hnfα
      (fun j hj => (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).layoutMap φ)) hlft
      (fun j hj hf => ?_)
    have hj₀ : j < τs.length := by omega
    exact ih j hj₀ hf (ExtLftCtx.disj_seal Γ) (hw.2 _ (List.getElem_mem hj₀))
      (hc.2 _ (List.getElem_mem hj₀)) _ ((e₁ j hj hj₀).mono Γ.seal_forbidden_subset)
  case fCons =>
    intro Γ α Α inside v T T_d n τs υs Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, -⟩, hlen₁, h₁⟩ := hv'.inv_cons
    simp only [List.length_map] at hlen₁ hlt₁
    refine .cons rfl hd (by omega) hn (by omega) hsplit (by omega) (fun k hk => ?_)
    have hk₀ : k < υs.length := by omega
    have hF := hsplit.forbidden_subset k (by omega)
    have e₁ := h₁ k hk
    simp only [List.getElem_map] at e₁
    exact ih k hk₀ (ExtLftCtx.disj_split hX hsplit k (by omega)) (hw.2.2 _ (List.getElem_mem hk₀))
      (hc.2 _ (List.getElem_mem hk₀)) _ (e₁.mono hF)
  case fConsExists =>
    intro Γ Γ' α Α inside v T T_d n τs υs γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit
      hlenΓ _ ih hX hw hc v' hv'
    subst hv hΓ
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, -⟩, hlen₁, h₁⟩ := hv'.inv_cons
    simp only [List.length_map] at hlen₁ hlt₁
    have hX' := ExtLftCtx.disj_extendC
      (ExtLftCtx.disj_withExists hX (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset)))
      (LftOptConstraint.leEach α γs)
    refine .consExists rfl hd (by omega) hn (by omega) hlenγ hsub hnodup rfl hsplit (by omega)
      (fun k hk => ?_)
    have hk₀ : k < υs.length := by omega
    have hF := (hsplit.forbidden_subset k (by omega)).trans
      (ExtLftCtx.forbidden_withExists_extendC Γ
        (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset)) _)
    have e₁ := h₁ k hk
    simp only [List.getElem_map] at e₁
    exact ih k hk₀ (ExtLftCtx.disj_split hX' hsplit k (by omega))
      (hw.2.2 _ (List.getElem_mem hk₀)) (hc.2 _ (List.getElem_mem hk₀)) _ (e₁.mono hF)
  case fStruct =>
    intro Γ α Α inside v T T_d αs' τs τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit
      hlenΓ _ ih hX hw hc v' hv'
    subst hv hf
    have hwA := hw
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    simp only [List.length_map] at hlen₁
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ ((BCL φ τs[j])) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hn₀ : 0 < T_d.constructors.length := by omega
    refine .struct rfl hd hlenα (by omega) hone hnoex hnfα
      (fun j hj => (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).layoutMap φ)) rfl
      hsplit hlenΓ (fun k hk hk' => ?_)
    have hkf : k < (T_d.fieldTypes 0 αs' τs []).length := by
      simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
      exact hk'
    have hF := hsplit.forbidden_subset k hk
    exact ih k hk hkf (ExtLftCtx.disj_split hX hsplit k hk)
      (TypeDecl.fieldTypes_wellFormedL hD hd hwA k hkf (Values.LC_iff.mpr hc.2))
      (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hc.2) k hkf) _
      (ExpandRel.fieldTypes_lm φ hD hd hn₀ hwA hc.2 (by omega) e₁ hnτ hF
        (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF hm))
        (fun a ha => absurd ha List.not_mem_nil) k hkf hk')
  case fSymbolic =>
    intro Γ α Α inside v s τ_lit hv hX hw hc v' hv'
    subst hv
    simp only [LLBCA.BCValue.layoutMap] at hv'
    rw [hv'.inv_symbolic]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ α Α inside v τ₀ τ₁ s hv _ _ ih₀ ih₁ hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [LLBCA.BCValue.layoutMap] at hv'
    obtain ⟨a₀, a₁, rfl, h₀, h₁⟩ := hv'.inv_ifThenElse
    exact .ifThenElse rfl (ih₀ hX hw.2.1 hc.1 a₀ h₀) (ih₁ hX hw.2.2 hc.2 a₁ h₁)

/-- **The layout map preserves extended subtyping** between structurally well-formed closed
    types, in a context whose bindable lifetimes are not consumed. -/
theorem ExtSubtype.layoutMapRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value}
    (φ : Lifetime → Lifetime)
    (h : ExtSubtype D Δ Γ Α m v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    ExtSubtype D Δ Γ Α m (BCL φ v) (BCL φ w) :=
  (layoutBlock hD φ).1 h hX hw ((h.wellFormedL_iff hD hcv).mp hw) hcv ((h.closed_iff hD).mp hcv)
    _ _ (ExpandRel.self _) (ExpandRel.self _)

/-- **The layout map preserves extended forgettability** of structurally well-formed closed
    types, in a context whose bindable lifetimes are not consumed. -/
theorem ExtForgettable.layoutMapRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool}
    {v : Value} (φ : Lifetime → Lifetime)
    (h : ExtForgettable D Δ Γ μ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    ExtForgettable D Δ Γ μ Α inside (BCL φ v) :=
  (layoutBlock hD φ).2 h hX hw hc _ (ExpandRel.self _)

end BorrowCheck.BC

end
