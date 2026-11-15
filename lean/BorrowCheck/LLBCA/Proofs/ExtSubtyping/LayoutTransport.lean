/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutTransport — layout absorption at the endpoints
  of extended subtyping (B1b).

  - `LLBCA.ExtSubtype.layoutRight`: `τ ≤ τ₁` and `τ₁ ≈ τ₂` give `τ ≤ τ₂` when `τ₁` avoids the
    forbidden lifetimes (`≈` is `Value.LayoutEquivalent`). Without that hypothesis the
    statement is false: ExtSubtype-ReservedBorrow-Activate (and three other rules) copy
    components of the source to the target without checking them, and a component with a
    forbidden lifetime cannot be related to a layout variant in a sealed context.
  The sealed premises are transported by ExtSubtype-Trans with
  `Value.LayoutEquivalent.toExtSeal` (`LLBCA.ExtSubtype.layoutRight_sealed`,
  `LLBCA.ExtSubtype.layoutLeft_sealed`); the premises in the context itself by recursion.
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Layout

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- The lifetimes of a component are lifetimes of the whole. -/
local macro "nf_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Value.lifetimes, Finset.mem_union, hx, true_or, or_true]))

theorem ExtLftCtx.seal_eq_self {S : ExtLftCtx} (hH : S.hide = ∅) (hR : S.reveal = ∅) :
    S.seal = S := by
  obtain ⟨ctx, hide, reveal, consumed⟩ := S
  simp only at hH hR
  subst hH hR
  simp [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists]

theorem ExtLftCtx.seal_seal (Γ : ExtLftCtx) : Γ.seal.seal = Γ.seal :=
  ExtLftCtx.seal_eq_self rfl rfl

theorem ExtLftCtx.forbidden_sealKill (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.seal.kill α).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simpa [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.kill, ExtLftCtx.seal] using hx

/-- **Layout absorption on the right in a sealed context**, by ExtSubtype-Trans. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.layoutRight_sealed
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {S : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ₁ τ₂ : Value}
    (hH : S.hide = ∅) (hR : S.reveal = ∅) (h : LLBCA.ExtSubtype μ D Δ S Α m τ τ₁)
    (he : Value.LayoutEquivalent D τ₁ τ₂) (hnf : S.NoForbidden τ₁)
    (hw₁ : τ₁.WellFormedV D Δ) (hw₂ : τ₂.WellFormedV D Δ) : LLBCA.ExtSubtype μ D Δ S Α m τ τ₂ := by
  have hS := ExtLftCtx.seal_eq_self hH hR
  have h' : LLBCA.ExtSubtype μ D Δ S.seal Α m τ τ₁ := by rw [hS]; exact h
  have he' : LLBCA.ExtSubtype μ D Δ S.seal Α m τ₁ τ₂ := by
    rw [hS]
    exact (he.toExtSeal hD m Δ S Α hH hR hw₁.closed hw₂.closed hw₁.toL hw₂.toL hnf).1
  exact .transRule h' he'

/-- **Layout absorption on the left in a sealed context**, by ExtSubtype-Trans. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.layoutLeft_sealed
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {S : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ₁ τ₂ : Value}
    (hH : S.hide = ∅) (hR : S.reveal = ∅) (h : LLBCA.ExtSubtype μ D Δ S Α m τ₁ τ)
    (he : Value.LayoutEquivalent D τ₁ τ₂) (hnf : S.NoForbidden τ₁)
    (hw₁ : τ₁.WellFormedV D Δ) (hw₂ : τ₂.WellFormedV D Δ) : LLBCA.ExtSubtype μ D Δ S Α m τ₂ τ := by
  have hS := ExtLftCtx.seal_eq_self hH hR
  have h' : LLBCA.ExtSubtype μ D Δ S.seal Α m τ₁ τ := by rw [hS]; exact h
  have he' : LLBCA.ExtSubtype μ D Δ S.seal Α m τ₂ τ₁ := by
    rw [hS]
    exact (he.toExtSeal hD m Δ S Α hH hR hw₁.closed hw₂.closed hw₁.toL hw₂.toL hnf).2
  exact .transRule he' h'

/-- A derivation in `Γ.seal` composed with a layout change on the right gives a derivation
    in `Γ` (ExtSubtype-Trans). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.transLayoutRight
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ₁ τ₂ : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ.seal Α m τ τ₁) (he : Value.LayoutEquivalent D τ₁ τ₂)
    (hnf : Γ.NoForbidden τ₁) (hw₁ : τ₁.WellFormedV D Δ) (hw₂ : τ₂.WellFormedV D Δ) :
    LLBCA.ExtSubtype μ D Δ Γ Α m τ τ₂ :=
  .transRule h (he.toExtSeal hD m Δ Γ.seal Α rfl rfl hw₁.closed hw₂.closed hw₁.toL hw₂.toL
    hnf.seal).1

/-- The component of a well-formed closed value is well formed and closed. -/
local macro "wfv_part " h:term : tactic =>
  `(tactic| exact Value.WellFormedL.toV $h (by lcv_close))

theorem ExtLftCtx.seal_forbidden_sub (Γ : ExtLftCtx) : Γ.seal.forbidden ⊆ Γ.forbidden :=
  fun x hx => by rwa [ExtLftCtx.seal_forbidden] at hx

theorem ExtLftCtx.sealKill_hide (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.seal.kill α).hide = ∅ := by
  simp [ExtLftCtx.kill, ExtLftCtx.seal]

theorem ExtLftCtx.sealKill_reveal (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.seal.kill α).reveal = ∅ := by
  simp [ExtLftCtx.kill, ExtLftCtx.seal]

/-! ### The field types at layout-equivalent type arguments -/

/-- The instantiated field types at layout-equivalent type arguments are layout
    equivalent, well formed, and avoid the forbidden lifetimes of a child context of a fold
    or unfold binding `γ⃗` (the existential lifetimes are not forbidden there). -/
theorem TypeDecl.fieldTypes_layout_ext {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs : List (Option Lifetime)} {τs ws : List Value} {γs : List (Option Lifetime)}
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedV D Δ)
    (hw' : (Value.adt T (αs.map LftVar.ofOpt) ws).WellFormedV D Δ)
    (hlen : τs.length = ws.length)
    (hr : ∀ i (hi : i < τs.length), Value.LayoutEquivalent D τs[i] ws[i])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    Value.LayoutEquivalent D (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs ws γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) ∧
      (T_d.fieldTypes n αs τs γs)[k].WellFormedV D Δ ∧
      ((T_d.fieldTypes n αs ws γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)).WellFormedV D Δ := by
  have hc := hw.closed
  have hc' := hw'.closed
  have hτc : ∀ v ∈ τs, v.Closed := Values.LC_iff.mp (by lcv_close)
  have hwc : ∀ v ∈ ws, v.Closed := Values.LC_iff.mp (by lcv_close)
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hτw⟩ := Value.WellFormedL.adt_iff.mp hw.toL
  obtain rfl := hd.unique hd'
  obtain ⟨-, hww⟩ := Value.WellFormedL.adt_iff.mp hw'.toL
  have hk' : k < (T_d.fieldTypes n αs ws γs).length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  refine ⟨TypeDecl.fieldTypes_layout_args hD hd hlenτ hlen
      (fun v hv => (hτw v hv).toV (hτc v hv)) hww hr k hk, ?_, ?_⟩
  · exact (TypeDecl.fieldTypes_wellFormedL hD hd hw.toL k hk (Values.LC_iff.mpr hτc)).toV
      (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk))
  · exact (TypeDecl.fieldTypes_wellFormedL hD hd hw'.toL k hk' (Values.LC_iff.mpr hwc)).toV
      (TypeDecl.fieldTypes_closed hD hd hwc _ (List.getElem_mem hk'))

/-- In a child of the split of `Γ[hide := Γ.hide ∖ γ⃗]` (ExtSubtype-Cons-Adt), the field types
    avoid the forbidden lifetimes when the lifetime and type arguments do in `Γ`. -/
theorem TypeDecl.fieldTypes_noForbidden_hide {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {Γ : ExtLftCtx} (ht : Γ.Tidy) {αs : List (Option Lifetime)} {τs : List Value}
    {γs : List Lifetime} (hγ : γs.toFinset ⊆ Γ.hide) {Γs : List ExtLftCtx}
    (hs : (Γ.withHide (Γ.hide \ γs.toFinset)).Split Γs) (k : Nat) (hk : k < Γs.length)
    (hτc : ∀ τ ∈ τs, τ.Closed)
    (hnα : ∀ i (hi : i < αs.length), Γ.NotForbidden αs[i])
    (hnτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j])
    {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs (γs.map some)) : Γs[k].NoForbidden τ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  have hxF : x ∈ (Γ.withHide (Γ.hide \ γs.toFinset)).forbidden :=
    ExtLftCtx.Split.forbidden_sub hs k hk hx₂
  have hxΓ : x ∈ Γ.forbidden := by
    simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withHide, Finset.mem_union,
      Finset.mem_sdiff] at hxF ⊢
    tauto
  rcases TypeDecl.fieldTypes_lifetimes hD hd hτc hτ hx₁ with h | h | ⟨τ', hτ', h⟩
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact hnα i hi x he hxΓ
  · simp only [List.mem_map, Option.some.injEq, exists_eq_right] at h
    have hH : x ∈ Γ.hide := hγ (List.mem_toFinset.mpr h)
    simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withHide, Finset.mem_union,
      Finset.mem_sdiff, List.mem_toFinset] at hxF
    rcases hxF with (hxF | hxF) | hxF
    · exact hxF.2 h
    · exact ht.hideReveal x hH hxF
    · exact ht.existsConsumed x (Finset.mem_union_left _ hH) hxF
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ'
    exact Finset.eq_empty_iff_forall_notMem.mp (hnτ j hj) x (Finset.mem_inter.mpr ⟨h, hxΓ⟩)

/-- In a child of the split of `Γ[reveal := Γ.reveal ∖ γ⃗]` (ExtSubtype-Adt-Struct), the field
    types avoid the forbidden lifetimes when the lifetime and type arguments do in `Γ`. -/
theorem TypeDecl.fieldTypes_noForbidden_reveal {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {Γ : ExtLftCtx} (ht : Γ.Tidy) {αs : List (Option Lifetime)} {τs : List Value}
    {γs : List Lifetime} (hγ : γs.toFinset ⊆ Γ.reveal) {Γs : List ExtLftCtx}
    (hs : (Γ.withReveal (Γ.reveal \ γs.toFinset)).Split Γs) (k : Nat) (hk : k < Γs.length)
    (hτc : ∀ τ ∈ τs, τ.Closed)
    (hnα : ∀ i (hi : i < αs.length), Γ.NotForbidden αs[i])
    (hnτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j])
    {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs (γs.map some)) : Γs[k].NoForbidden τ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  have hxF : x ∈ (Γ.withReveal (Γ.reveal \ γs.toFinset)).forbidden :=
    ExtLftCtx.Split.forbidden_sub hs k hk hx₂
  have hxΓ : x ∈ Γ.forbidden := by
    simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withReveal, Finset.mem_union,
      Finset.mem_sdiff] at hxF ⊢
    tauto
  rcases TypeDecl.fieldTypes_lifetimes hD hd hτc hτ hx₁ with h | h | ⟨τ', hτ', h⟩
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact hnα i hi x he hxΓ
  · simp only [List.mem_map, Option.some.injEq, exists_eq_right] at h
    have hR : x ∈ Γ.reveal := hγ (List.mem_toFinset.mpr h)
    simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withReveal, Finset.mem_union,
      Finset.mem_sdiff, List.mem_toFinset] at hxF
    rcases hxF with (hxF | hxF) | hxF
    · exact ht.hideReveal x hxF hR
    · exact hxF.2 h
    · exact ht.existsConsumed x (Finset.mem_union_right _ hR) hxF
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ'
    exact Finset.eq_empty_iff_forall_notMem.mp (hnτ j hj) x (Finset.mem_inter.mpr ⟨h, hxΓ⟩)

/-- Layout absorption on the right for the variance-indexed judgement in a sealed context. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.layoutRight_sealed
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ₁ τ₂ : Value}
    (h : LLBCA.ExtSubtypeV μ D Δ Γ.seal m p τ τ₁) (he : Value.LayoutEquivalent D τ₁ τ₂)
    (hnf : Γ.seal.NoForbidden τ₁) (hw₁ : τ₁.WellFormedV D Δ) (hw₂ : τ₂.WellFormedV D Δ) :
    LLBCA.ExtSubtypeV μ D Δ Γ.seal m p τ τ₂ := by
  cases h with
  | covariant hs => exact .covariant (hs.layoutRight_sealed hD rfl rfl he hnf hw₁ hw₂)
  | contravariant hs => exact .contravariant (hs.layoutLeft_sealed hD rfl rfl he hnf hw₁ hw₂)
  | invariant hs hs' =>
      exact .invariant (hs.layoutRight_sealed hD rfl rfl he hnf hw₁ hw₂)
        (hs'.layoutLeft_sealed hD rfl rfl he hnf hw₁ hw₂)

/-! ### Exact layout absorption on the right -/

open ExtLftCtx in
/-- **Layout absorption on the right.** `Γ ⊢ τ ≤ τ₁` and `τ₁ ≈ τ₂` give `Γ ⊢ τ ≤ τ₂`, when
    `τ₁` avoids the forbidden lifetimes of `Γ` (see the module comment). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.layoutRight
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ₁ : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ₁) : ∀ ⦃τ₂ : Value⦄, Value.LayoutEquivalent D τ₁ τ₂ →
      Γ.Tidy → Γ.NoForbidden τ₁ → τ₁.WellFormedV D Δ → τ₂.WellFormedV D Δ →
      LLBCA.ExtSubtype μ D Δ Γ Α m τ τ₂ := by
  match h with
  | .refl h₀ h₁ hnfτ =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀ h₁
      exact .transLayoutRight hD (.refl rfl rfl hnfτ.seal) he hnf hw₁ hw₂
  | .literalValue h₀ h₁ =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      rw [he.lit_inv]
      exact .literalValue h₀ rfl
  | .transRule h₀ h₁ =>
      have ih_h₁ := h₁.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .transRule h₀ (ih_h₁ he ht.toSeal hnf.seal hw₁ hw₂)
  | .mutBorrow h₀ h₁ hle hnfαβ hp hc =>
      have ih_hc := hc.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨p', c', rfl, ep, ec⟩ := he.mutBorrow_inv
      have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
      exact .mutBorrow h₀ rfl hle hnfαβ
        (hp.layoutLeft_sealed hD rfl rfl ep (hnf.seal.mono (by nf_sub))
          (hl₁.2.1.toV (by lcv_close)) (hl₂.2.1.toV (by lcv_close)))
        (ih_hc ec (ht.sealIfDead _ _ _) ((hnf.mono (by nf_sub)).sealIfDead _ _ _)
          (hl₁.2.2.toV (by lcv_close)) (hl₂.2.2.toV (by lcv_close)))
  | .shrBorrow h₀ h₁ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.shrBorrow_inv
      have hl₁ := Value.WellFormedL.shrBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.shrBorrow_iff.mp hw₂.toL
      exact .shrBorrow h₀ rfl hle hnfαβ (hs.layoutRight_sealed hD rfl rfl ea
        (hnf.seal.mono (by nf_sub)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .mutLoan h₀ h₁ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.mutLoan_inv
      have hl₁ := Value.WellFormedL.mutLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutLoan_iff.mp hw₂.toL
      exact .mutLoan h₀ rfl hle hnfαβ (hs.layoutRight_sealed hD rfl rfl ea
        (hnf.seal.mono (by nf_sub)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .resBorrow h₀ h₁ ha hb hnfαβ hp hf =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨p', f', rfl, ep, ef⟩ := he.resBorrow_inv
      have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resBorrow_iff.mp hw₂.toL
      exact .resBorrow h₀ rfl ha hb hnfαβ
        (hp.layoutRight_sealed hD rfl rfl ep (hnf.seal.mono (by nf_sub))
          (hl₁.2.1.toV (by lcv_close)) (hl₂.2.1.toV (by lcv_close)))
        (hf.layoutLeft_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.toV (by lcv_close)) (hl₂.2.2.toV (by lcv_close)))
  | .resBorrowActivate h₀ h₁ hm hd hnfβ =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .transLayoutRight hD (.resBorrowActivate h₀ h₁ hm hd
        (hnfβ.mono (seal_forbidden_sub Γ))) he hnf hw₁ hw₂
  | .resBorrowRight h₀ h₁ hnfαβ =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .transLayoutRight hD (.resBorrowRight h₀ h₁
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩)
        he hnf hw₁ hw₂
  | .resLoan h₀ h₁ ha hb hnfαβ hp hc hf =>
      have ih_hc := hc.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨p', c', f', rfl, ep, ec, ef⟩ := he.resLoan_inv
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .resLoan h₀ rfl ha hb hnfαβ
        (hp.layoutLeft_sealed hD rfl rfl ep (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.1.toV (by lcv_close)) (hl₂.2.2.1.toV (by lcv_close)))
        (ih_hc ec (ht.sealIfDead _ _ _) ((hnf.mono (by nf_sub)).sealIfDead _ _ _)
          (hl₁.2.2.2.1.toV (by lcv_close)) (hl₂.2.2.2.1.toV (by lcv_close)))
        (hf.layoutRight_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.2.2.toV (by lcv_close)) (hl₂.2.2.2.2.toV (by lcv_close)))
  | .resLoanActivate h₀ h₁ hm hd hle hnfβ hcf hfg hf =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨f', rfl, ef⟩ := he.mutLoan_inv
      have hl₁ := Value.WellFormedL.mutLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutLoan_iff.mp hw₂.toL
      exact .resLoanActivate h₀ rfl hm hd hle hnfβ hcf hfg
        (hf.layoutRight_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub))
          (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .resLoanDeadRight h₀ h₁ hm hd hnfβ hnp hnc hpc hcf =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .transLayoutRight hD (.resLoanDeadRight h₀ h₁ hm hd
        (hnfβ.mono (seal_forbidden_sub Γ)) hnp.seal hnc.seal hpc hcf) he hnf hw₁ hw₂
  | .shrLoan h₀ h₁ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.shrLoan_inv
      have hl₁ := Value.WellFormedL.shrLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.shrLoan_iff.mp hw₂.toL
      exact .shrLoan h₀ rfl hle hnfαβ (hs.layoutRight_sealed hD rfl rfl ea
        (hnf.seal.mono (by nf_sub)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      exact .shrLoanSubsumed h₀ rfl hm hβ hle hnfαβ
        (hs.layoutRight_sealed hD rfl rfl he hnf.seal hw₁ hw₂)
  | .box h₀ h₁ hs =>
      have ih_hs := hs.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.box_inv
      have hl₁ := Value.WellFormedL.box_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.box_iff.mp hw₂.toL
      exact .box h₀ rfl (ih_hs ea ht (hnf.mono (by nf_sub))
        (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .bot h₀ h₁ hf hc hm =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨b', rfl, eb⟩ := he.bot_inv
      exact .bot h₀ rfl hf (eb.symm.trans hc) hm
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      exact .mutLoanDeadLeft h₀ rfl hm hd (ih_hs he ht hnf hw₁ hw₂)
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      exact .shrLoanDeadLeft h₀ rfl hm hd (hs.layoutRight_sealed hD rfl rfl he hnf.seal hw₁ hw₂)
  | .mutLoanRight h₀ h₁ hm hnfα hs hf =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.mutLoan_inv
      have hl₁ := Value.WellFormedL.mutLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutLoan_iff.mp hw₂.toL
      exact .mutLoanRight h₀ rfl hm hnfα (hs.layoutRight_sealed hD (sealKill_hide Γ _)
        (sealKill_reveal Γ _) ea ((hnf.mono (by nf_sub)).of_forbidden_sub
          (forbidden_sealKill Γ _)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close))) hf
  | .mutLoanSame h₀ h₁ hnfα hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.mutLoan_inv
      have hl₁ := Value.WellFormedL.mutLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutLoan_iff.mp hw₂.toL
      exact .mutLoanSame h₀ rfl hnfα (hs.layoutRight_sealed hD rfl rfl ea
        (hnf.seal.mono (by nf_sub)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .shrLoanRight h₀ h₁ hnfα hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.shrLoan_inv
      have hl₁ := Value.WellFormedL.shrLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.shrLoan_iff.mp hw₂.toL
      exact .shrLoanRight h₀ rfl hnfα (hs.layoutRight_sealed hD rfl rfl ea
        (hnf.seal.mono (by nf_sub)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .tuple h₀ h₁ hlen hsplit hlenΓ hall =>
      have ih_all := fun i hi => (hall i hi).layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.tuple_inv
      have hl₁ := Value.WellFormedL.tuple_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
      refine .tuple h₀ rfl (hlen.trans hlenw) hsplit hlenΓ fun i hi => ?_
      have hi' : i < _ := hlen ▸ hi
      have hm₁ := List.getElem_mem hi'
      have hm₂ := List.getElem_mem (hlenw ▸ hi')
      exact ih_all i hi (hr i hi') (ht.split_child hsplit i (by omega))
        ((hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hm₁, hx⟩)).of_forbidden_sub
          (Split.forbidden_sub hsplit i (by omega)))
        ((hl₁ _ hm₁).toV (by lcv_close)) ((hl₂ _ hm₂).toV (by lcv_close))
  | .adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ hτ =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      have hwj : ∀ j (hj : j < _), _ ∧ _ := fun j (hj : j < _) =>
        ⟨(hl₁ _ (List.getElem_mem hj)).toV (by lcv_close),
          (hl₂ _ (List.getElem_mem (hlenw ▸ hj))).toV (by lcv_close)⟩
      refine .adt h₀ rfl hd hlenα (hlenτ.trans hlenw) hα hnfα
        (fun j hj => ⟨(hnfτ j hj).1, ((hr j (hlenτ ▸ hj)).noForbidden_iff Γ).mp (hnfτ j hj).2⟩)
        fun j hj => ?_
      have hj' : j < _ := hlenτ ▸ hj
      have hnj := (hnfτ j hj).2.seal
      exact (hτ j hj).layoutRight_sealed hD (hr j hj') hnj (hwj j hj').1 (hwj j hj').2
  | .symbolicElim h₀ h₁ hm =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₁
      rw [he.lit_inv]
      exact .symbolicElim h₀ rfl hm
  | .symbolicSubtype h₀ h₁ hm hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₁
      rw [he.symbolic_inv]
      exact .symbolicSubtype h₀ rfl hm hs
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih₀ := hs₀.layoutRight hD
      have ih₁ := hs₁.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', b', rfl, ea, eb⟩ := he.ifThenElse_inv
      have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
      exact .ifThenElse h₀ rfl
        (ih₀ ea ht (hnf.mono (by nf_sub)) (hl₁.2.1.toV (by lcv_close))
          (hl₂.2.1.toV (by lcv_close)))
        (ih₁ eb ht (hnf.mono (by nf_sub)) (hl₁.2.2.toV (by lcv_close))
          (hl₂.2.2.toV (by lcv_close)))
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₁
      exact .sharedShrLoanLeft hm h₀ rfl (hs.layoutRight_sealed hD rfl rfl he hnf.seal hw₁ hw₂)
  | .sharedBot hm h₀ h₁ hc =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₁
      obtain ⟨b', rfl, eb⟩ := he.bot_inv
      exact .sharedBot hm h₀ rfl (hc.trans eb)
  | .sharedMutLoanRight hm h₀ h₁ hnfα hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨a', rfl, ea⟩ := he.mutLoan_inv
      have hl₁ := Value.WellFormedL.mutLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutLoan_iff.mp hw₂.toL
      exact .sharedMutLoanRight hm h₀ rfl hnfα (hs.layoutRight_sealed hD (sealKill_hide Γ _)
        (sealKill_reveal Γ _) ea ((hnf.mono (by nf_sub)).of_forbidden_sub
          (forbidden_sealKill Γ _)) (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .sharedResLoan hm h₀ h₁ ha hb hnfαβ hcp hc hf =>
      have ih_hc := hc.layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨p', c', f', rfl, ep, ec, ef⟩ := he.resLoan_inv
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .sharedResLoan hm h₀ rfl ha hb hnfαβ
        (hcp.trans (ep.compatV hD hl₁.2.2.1 (hl₂.2.2.1.toV (by lcv_close))))
        (ih_hc ec (ht.sealIfDead _ _ _) ((hnf.mono (by nf_sub)).sealIfDead _ _ _)
          (hl₁.2.2.2.1.toV (by lcv_close)) (hl₂.2.2.2.1.toV (by lcv_close)))
        (hf.layoutRight_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.2.2.toV (by lcv_close)) (hl₂.2.2.2.2.toV (by lcv_close)))
  | .sharedResLoanActivate hm h₀ h₁ hd hnfβ hpc hcf =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutRight hD (.sharedResLoanActivate hm h₀ h₁ hd
        (hnfβ.mono (seal_forbidden_sub Γ)) hpc hcf) he hnf hw₁ hw₂
  | .cons h₀ h₁ hlenτ hct hlenυ hsplit hlenΓ hall =>
      have ih_all := fun k hk => (hall k hk).layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .cons h₀ rfl (hlenτ.trans hlenu) (fun j hj => (hct j hj).trans (hcu j (hlenτ ▸ hj)))
        (hlenυ.trans hlenw) hsplit hlenΓ fun k hk => ?_
      have hk' : k < _ := hlenυ ▸ hk
      have hm₁ := List.getElem_mem hk'
      have hm₂ := List.getElem_mem (hlenw ▸ hk')
      exact ih_all k hk (hr k hk') (ht.split_child hsplit k (by omega))
        ((hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hm₁, hx⟩)).of_forbidden_sub
          (Split.forbidden_sub hsplit k (by omega)))
        ((hl₁.2.2 _ hm₁).toV (by lcv_close)) ((hl₂.2.2 _ hm₂).toV (by lcv_close))
  | @LLBCA.ExtSubtype.consAdt _ _ _ _ _ _ _ _ _ T_d n αs' _ τs' υs _ γs _ h₀ h₁ hd hlenα hlenτ hct hn hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_all := fun k hk hk' => (hall k hk hk').layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁ hτf
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      have hτc : ∀ τ ∈ τs', τ.Closed := Values.LC_iff.mp (by lcv_close)
      have hlenf : ∀ ws' : List Value, (T_d.fieldTypes n αs' ws' (γs.map some)).length =
          (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
        intro ws'
        simp only [TypeDecl.fieldTypes, List.length_map]
      have hts : (Γ.withHide (Γ.hide \ γs.toFinset)).Tidy := ht.withHide Finset.sdiff_subset
      refine .consAdt h₀ rfl hd hlenα (hlenτ.trans hlenw)
        (fun j hj => (hct j hj).trans ((hr j (hlenτ ▸ hj)).compatV hD
          (hl₁ _ (List.getElem_mem _)) ((hl₂ _ (List.getElem_mem _)).toV (by lcv_close))))
        hn hγlen hγ hnd hnα
        (fun j hj => ((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnτ j (hlenw ▸ hj)))
        rfl hlenυ hsplit hlenΓ fun k hk hk' => ?_
      have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := hlenf ws ▸ hk'
      obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_layout_ext hD hd hw₁ hw₂ hlenw hr k hkf
      exact ih_all k hk hkf ek (hts.split_child hsplit k (by omega))
        (TypeDecl.fieldTypes_noForbidden_hide hD hd ht hγ hsplit k (by omega) hτc
          (fun i hi => hnα i hi) (fun j hj => hnτ j hj) (List.getElem_mem hkf)) wk₁ wk₂
  | @LLBCA.ExtSubtype.adtStruct _ _ _ _ _ _ _ _ _ _ _ _ _ υs _ γs _ h₀ h₁ hd hlenα hn1 hlenτ hct hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_all := fun k hk hk' => (hall k hk hk').layoutRight hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₁
      obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      have hts : (Γ.withReveal (Γ.reveal \ γs.toFinset)).Tidy :=
        ht.withReveal Finset.sdiff_subset
      refine .adtStruct h₀ rfl hd hlenα hn1 (hlenτ.trans hlenu)
        (fun j hj => (hct j hj).trans (hcu j (hlenτ ▸ hj))) hγlen hγ hnd hnα hnτ hτf
        (hlenw ▸ hlenυ) hsplit (hlenΓ.trans hlenw) fun k hk hk' => ?_
      have hk₁ : k < υs.length := hlenw ▸ hk
      have hm₁ := List.getElem_mem hk₁
      have hm₂ := List.getElem_mem hk
      exact ih_all k hk₁ hk' (hr k hk₁) (hts.split_child hsplit k (by omega))
        ((hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hm₁, hx⟩)).of_forbidden_sub
          fun x hx => by
            have hx' := Split.forbidden_sub hsplit k (by omega) hx
            simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withReveal,
              Finset.mem_union, Finset.mem_sdiff] at hx' ⊢
            tauto)
        ((hl₁.2.2 _ hm₁).toV (by lcv_close)) ((hl₂.2.2 _ hm₂).toV (by lcv_close))
  | .fnPtr hnf₀ hnf₁ hγ hΓ' hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst hΓ'
      have hseal : LLBCA.ExtSubtype μ D Δ Γ.seal Α m _ _ :=
        .fnPtr (hnf₀.of_forbidden_sub (seal_forbidden_sub Γ))
          (hnf₁.of_forbidden_sub (seal_forbidden_sub Γ)) (by rwa [ht.seal_lifetimes])
          (by rw [seal_seal]) hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret
      exact .transLayoutRight hD hseal he hnf hw₁ hw₂

end BorrowCheck.BC

end
