module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldsEraseTypes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreRevealed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2

/-!
# The outer-class kill-steps of a layout restore

LayoutRestore retargets each outer binding `v` to a value `w` with the erasure of `v` and
layout-equivalent stored types (`Value.PathLE`), possibly cleaned up to `w.strictView`
(`KeptBinding`). Every mutable borrow of the target is then a borrow of `v`, at a path of the same
visibility and with the same folded ancestors, whose promise and content views are
layout-equivalent to the target's (`Value.layoutKeptBorrow`). The source's `frozen_kill_steps`
therefore transport, through R19.2's subtyping of layout-equivalent types both ways
(`RetargetedBindings.OuterClassKillStepsOn.of_layout`, `reports/bc3-hcs-design-v17.md` R24.2,
consumer (iii-b)). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The strict view is the drop of the hidden shared loans at `∅` -/

mutual
theorem Value.strictView_eq_dropDeadHidden : ∀ v : Value, v.strictView = v.dropDeadHidden
  | .tuple vs => by
      simp only [Value.strictView, Value.dropDeadHidden, Values.strictView_eq_dropDeadHidden vs]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.strictView, Value.dropDeadHidden, Values.strictView_eq_dropDeadHidden vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.strictView, Value.dropDeadHidden, Values.strictView_eq_dropDeadHidden vs]
  | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c | .box c | .bot (some c) _
  | .ifThenElse _ _ c _ _ | .resLoan _ _ _ _ _ c _ _ _ _ _ | .shrLoan false _ none c
  | .shrLoan false _ (some _) c | .shrLoan true _ _ c
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.strictView, Value.dropDeadHidden, Value.strictView_eq_dropDeadHidden c]
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none
  | .resBorrow .. | .cyclicResBorrow ..
  | .cyclicResLoan .. | .bot none _ | .fnPtr .. => by
      simp only [Value.strictView, Value.dropDeadHidden]

theorem Values.strictView_eq_dropDeadHidden :
    ∀ vs : List Value, Values.strictView vs = Values.dropDeadHidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.strictView, Values.dropDeadHidden, Value.strictView_eq_dropDeadHidden v,
        Values.strictView_eq_dropDeadHidden vs]
end

/-! ### Positions across an erasure of the stored types -/

theorem Value.eraseTypes_upToFoldedChildAt_isSome (v : Value) (e : PathElem) :
    (v.eraseTypes.upToFoldedChildAt e).isSome = (v.upToFoldedChildAt e).isSome := by
  cases v with
  | adt T n cons => cases cons with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.upToFoldedChildAt,
      Values.eraseTypes_eq_map]
  | resLoan res => cases res with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.upToFoldedChildAt]
  | tuple | variants => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.upToFoldedChildAt, Values.eraseTypes_eq_map]
  | bot o => cases o with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.upToFoldedChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.upToFoldedChildAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.upToFoldedChildAt]

private theorem visibleAlong_of_eraseRel :
    ∀ {P : PathElems} {x y : Value}, x.EraseRel y → x.VisibleAlong P → y.VisibleAlong P
  | [], _, _, _, _ => Value.visibleAlong_nil _
  | e :: P, x, y, h, hv => by
      rcases h with rfl | h
      · exact hv
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨d, hd, hdc⟩ :=
        Value.childAt_of_eraseTypes h.symm (Value.childAt_of_visibleChildAt hc)
      have hs : (y.visibleChildAt e).isSome = true := by
        rw [← Value.eraseTypes_visibleChildAt_isSome y e, ← h,
          Value.eraseTypes_visibleChildAt_isSome x e, hc]
        rfl
      obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hs
      obtain rfl : d' = d := Option.some.inj ((Value.childAt_of_visibleChildAt hd').symm.trans hd)
      exact Value.visibleAlong_cons.mpr ⟨d', hd', visibleAlong_of_eraseRel hdc.symm hcv⟩

private theorem visibleAlongUpToFolded_of_eraseRel :
    ∀ {P : PathElems} {x y : Value}, x.EraseRel y → x.VisibleAlongUpToFolded P →
      y.VisibleAlongUpToFolded P
  | [], _, _, _, _ => Value.visibleAlongUpToFolded_nil _
  | e :: P, x, y, h, hv => by
      rcases h with rfl | h
      · exact hv
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlongUpToFolded_cons.mp hv
      obtain ⟨d, hd, hdc⟩ :=
        Value.childAt_of_eraseTypes h.symm (Value.childAt_of_upToFoldedChildAt hc)
      have hs : (y.upToFoldedChildAt e).isSome = true := by
        rw [← Value.eraseTypes_upToFoldedChildAt_isSome y e, ← h,
          Value.eraseTypes_upToFoldedChildAt_isSome x e, hc]
        rfl
      obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hs
      obtain rfl : d' = d :=
        Option.some.inj ((Value.childAt_of_upToFoldedChildAt hd').symm.trans hd)
      exact Value.visibleAlongUpToFolded_cons.mpr
        ⟨d', hd', visibleAlongUpToFolded_of_eraseRel hdc.symm hcv⟩

theorem Value.EraseRel.visibleAlong_iff {x y : Value} (h : x.EraseRel y) (P : PathElems) :
    x.VisibleAlong P ↔ y.VisibleAlong P :=
  ⟨visibleAlong_of_eraseRel h, visibleAlong_of_eraseRel h.symm⟩

/-- A folded value read in `x` is read, with the same fields, in a value related by the
    erasure. -/
private theorem read_adt_of_eraseRel {x y : Value} (h : x.EraseRel y) {Q : PathElems} {T : String}
    {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : Read x Q (.adt T n false αs τs υs ηs ζ φ)) :
    ∃ τs₀, Read y Q (.adt T n false αs τs₀ υs ηs ζ φ) := by
  obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes h.symm hr
  rcases huu with rfl | huu
  · exact ⟨τs, hu⟩
  · obtain ⟨τs₀, rfl⟩ := Value.eq_adt_of_eraseTypes huu
    exact ⟨τs₀, hu⟩

theorem Value.EraseRel.insideFoldedHidingAlong {x y : Value} (h : x.EraseRel y) {P : PathElems}
    {a : Lifetime} (hi : x.InsideFoldedHidingAlong P a) : y.InsideFoldedHidingAlong P a := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := hi
  obtain ⟨τs₀, hr'⟩ := read_adt_of_eraseRel h hr
  exact ⟨Q, e, S, T, n, αs, τs₀, υs, ηs, ζ, φ, hP, hr', hη⟩

theorem Value.EraseRel.insideFoldedNotHidingAlong {x y : Value} (h : x.EraseRel y)
    {P : PathElems} {a : Lifetime} (hi : x.InsideFoldedNotHidingAlong P a) :
    y.InsideFoldedNotHidingAlong P a := by
  obtain ⟨Q, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvQ, hrQ, hη, hυ, hvυ⟩ := hi
  obtain ⟨τs₀, hr'⟩ := read_adt_of_eraseRel h hrQ
  exact ⟨Q, k, S, T, n, αs, τs₀, υs, ηs, ζ, φ, υ, hP, visibleAlongUpToFolded_of_eraseRel h hvQ,
    hr', hη, hυ, hvυ⟩

/-! ### The borrows of a restored value -/

/-- A mutable borrow of `w.strictView` is one of `w`, at a corresponding path of the same
    visibility, with the same folded ancestors (`DropCorr`). -/
private theorem strictView_mutBorrow_corr {w : Value} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c' : Value}
    (hr : Read w.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) :
    ∃ Q c, Read w Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ c.toBC = c'.toBC ∧
      (w.VisibleAlong Q ↔ w.strictView.VisibleAlong P) ∧
      (∀ a, w.InsideFoldedHidingAlong Q a → w.strictView.InsideFoldedHidingAlong P a) ∧
      (w.strictView.InsideFoldedNotHidingAlong P α₀ → w.InsideFoldedNotHidingAlong Q α₀) := by
  rw [Value.strictView_eq_dropDeadHidden] at hr ⊢
  obtain ⟨Q, u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr P hr
  obtain ⟨c, rfl, hcc⟩ : ∃ c, u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c', hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, (Value.toBC_dropDeadHidden _).symm⟩
      | shrLoan vis ℓ' a x =>
          cases vis with
          | true => simp [Value.dropDeadHidden] at hu
          | false =>
              cases a with
              | none => exact absurd rfl (hx ℓ' x)
              | some => simp [Value.dropDeadHidden] at hu
      | bot o =>
          cases o with
          | none => simp [Value.dropDeadHidden] at hu
          | some => simp [Value.dropDeadHidden] at hu
      | deadMutBorrow _ _ _ _ _ o =>
          cases o with
          | none => simp [Value.dropDeadHidden] at hu
          | some => simp [Value.dropDeadHidden] at hu
      | deadShrBorrow _ _ _ o =>
          cases o with
          | none => simp [Value.dropDeadHidden] at hu
          | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  exact ⟨Q, c, hr', hcc, hcorr.visibleAlong_iff, fun a ha => hcorr.insideFoldedHidingAlong ha,
    hcorr.insideFoldedNotHidingAlong⟩

/-- **The borrows of a restored value** (`reports/bc3-hcs-design-v17.md` R19.2, R24.2 (iii-b)):
    a mutable borrow of `t`, which is `w` or `w.strictView` for a `w` with the erasure of `v` and
    layout-equivalent stored types (`Value.PathLE`), is a borrow of `v` with the same loan and
    lifetimes, at a path of the same visibility and with the same folded ancestors, whose promise
    and content views are layout-equivalent to the target's. -/
theorem Value.layoutKeptBorrow {D : BC.DeclCtx} {v w t : Value} (hew : w.eraseTypes = v.eraseTypes)
    (ht : t = w ∨ t = w.strictView) (hpl : Value.PathLE D v w) {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c' : Value}
    (hr : Read t P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) :
    ∃ Q τ_p_0s τ_ps c, Read v Q (.mutBorrow ℓ α₀ α τ_p_0s τ_ps c) ∧
      (v.VisibleAlong Q ↔ t.VisibleAlong P) ∧
      BC.Ty.LayoutEquivalent D τ_ps τ_p ∧ BC.Ty.LayoutEquivalent D c.toBC c'.toBC ∧
      (∀ a, v.InsideFoldedHidingAlong Q a → t.InsideFoldedHidingAlong P a) ∧
      (t.InsideFoldedNotHidingAlong P α₀ → v.InsideFoldedNotHidingAlong Q α₀) := by
  obtain ⟨Q, c₁, hrw, hc₁, hvis, hH, hNH⟩ : ∃ Q c₁,
      Read w Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c₁) ∧ c₁.toBC = c'.toBC ∧
      (w.VisibleAlong Q ↔ t.VisibleAlong P) ∧
      (∀ a, w.InsideFoldedHidingAlong Q a → t.InsideFoldedHidingAlong P a) ∧
      (t.InsideFoldedNotHidingAlong P α₀ → w.InsideFoldedNotHidingAlong Q α₀) := by
    rcases ht with rfl | rfl
    · exact ⟨P, c', hr, rfl, Iff.rfl, fun _ h => h, id⟩
    · exact strictView_mutBorrow_corr hr
  have hvw : v.EraseRel w := .inr hew.symm
  obtain ⟨x, hx, hle⟩ := hpl Q _ hrw
  obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hvw hrw
  obtain rfl := Read.det hx hu
  obtain ⟨τ_p_0s, τ_ps, c, rfl⟩ : ∃ τ_p_0s τ_ps c, x = .mutBorrow ℓ α₀ α τ_p_0s τ_ps c := by
    rcases huu with rfl | huu
    · exact ⟨_, _, _, rfl⟩
    · cases x with
      | mutBorrow =>
          simp only [Value.eraseTypes, Value.mutBorrow.injEq] at huu
          obtain ⟨rfl, rfl, rfl, -⟩ := huu
          exact ⟨_, _, _, rfl⟩
      | adt _ _ cons =>
          cases cons with
          | true => simp [Value.eraseTypes] at huu
          | false => simp [Value.eraseTypes] at huu
      | bot o =>
          cases o with
          | none => simp [Value.eraseTypes] at huu
          | some => simp [Value.eraseTypes] at huu
      | deadMutBorrow _ _ _ _ _ o =>
          cases o with
          | none => simp [Value.eraseTypes] at huu
          | some => simp [Value.eraseTypes] at huu
      | deadShrBorrow _ _ _ o =>
          cases o with
          | none => simp [Value.eraseTypes] at huu
          | some => simp [Value.eraseTypes] at huu
      | _ => simp [Value.eraseTypes] at huu
  simp only [Value.toBC] at hle
  obtain ⟨p', c'', he, hlp, hlc⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
  simp only [BC.Ty.mutBorrow.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  refine ⟨Q, τ_p_0s, τ_ps, c, hx, (hvw.visibleAlong_iff Q).trans hvis, hlp, hc₁ ▸ hlc,
    fun a ha => hH a (hvw.insideFoldedHidingAlong ha),
    fun h => hvw.symm.insideFoldedNotHidingAlong (hNH h)⟩

/-! ### The outer-class kill-steps -/

variable {D : BC.DeclCtx}

/-- **`RetargetedBindings.OuterClassKillStepsOn` for a layout restore**
    (`reports/bc3-hcs-design-v17.md` R19.2, R24.2 (iii-b)): every binding of `S` is retargeted to
    a value `w`, or its strict view, with the erasure of the source and layout-equivalent stored
    types. The borrow is then a source borrow with the same folded ancestors
    (`Value.layoutKeptBorrow`), whose `frozen_kill_steps` (v1 and v2) transport, and the
    layout-equivalent promise and content views are subtypes of each other both ways
    (`BC.Ty.LayoutEquivalent.restoreFacts`). -/
theorem RetargetedBindings.OuterClassKillStepsOn.of_layout {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {S : Finset Nat}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hlay : ∀ i ∈ S, ∀ b v v', Ω.bindings[i]? = some (b, v) → Ω'.bindings[i]? = some (b, v') →
      ∃ w : Value, w.eraseTypes = v.eraseTypes ∧ (v' = w ∨ v' = w.strictView) ∧
        Value.PathLE D v w)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S := by
  intro π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ _
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hu]
    exact BC.Ctx.Le.refl _
  obtain ⟨hhid, -, -⟩ := hbindings.hiddenWf_selfref (hconsΩ₀ ▸ hinv.hiddenWf)
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hb, -⟩ := List.Forall₂.exists_of_getElem?_right hbindings.forall₂ htgt
  simp only at hb
  subst hb
  obtain ⟨w, hew, ht, hpl⟩ := hlay pos hpos b₀ v v' hsrc htgt
  obtain ⟨Q, τ_p_0s, τ_ps, c, hrQ, hvis, hlp, hlc, hH, hNH⟩ := Value.layoutKeptBorrow hew ht hpl hrd
  have hnvis : ¬ Ω.VisiblePath ⟨pos, Q⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact hnv ⟨x, v', htgt, hvis.mp hvu⟩
  have hk : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, α, τ_p_0s, τ_ps, c.toBC⟩ := by
    refine ⟨b₀, v, v', hsrc, htgt, Q, c, hrQ, ?_, rfl, hH, fun hc => ?_⟩
    · cases b₀ with
      | anon => exact .inl rfl
      | named x => exact .inr fun h => hnvis ⟨x, v, hsrc, h⟩
    · obtain ⟨x, u, hu, hiu⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
      change Ω'.bindings[pos]? = _ at hu
      rw [htgt] at hu
      cases hu
      exact .inr (hNH hiu)
  -- the source node's promise and content views are well formed
  have hmem : (b₀, v) ∈ Ω.bindings := List.mem_of_getElem? hsrc
  obtain ⟨Α', hwn⟩ := (hwal.bindingsWf _ hmem).read hrQ hD
  obtain ⟨-, -, -, hwc, hwp⟩ := hwn
  have hwcBC : c.toBC.WellFormed D Δ.toBC := hwc.toBC.toWF hwc.bcWellFormed.toBC_closed
  have hconv : ∀ Ξ, HasType D Δ Ξ ∅ c τ_ps → HasType D Δ Ξ ∅ w' τ_p := by
    intro Ξ h
    unfold HasType at h ⊢
    have h₁ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwcBC hlc).2 Ξ ∅ .regular).2
    have h₂ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwp hlp).2 Ξ ∅ .regular).1
    exact BC.Subtype.trans (BC.Subtype.trans h₁ h) h₂
  have hpos₀ : Ω.curFrame.bindings.length ≤ pos := by
    unfold Env.OutsideCurFrame at hout
    rw [hcur] at hout
    exact hout
  refine ⟨fun hfr hex => ?_, fun a ha hαh hfr => ?_⟩
  · obtain ⟨hlive, hkill⟩ := (show Env.FrozenKillStepsV1 D Δ Γ Ω from
      hconsΩ₀ ▸ hinv.frozenKillSteps.1).of_keptFrom (w' := c) hhid hbindings.anchors_eq hle hcur
      (.inr ⟨hout, fun hm => (Finset.mem_union.mp hm).elim hfr hα₀⟩) hex hk
    exact ⟨fun hc => hconv _ (hlive hc), fun hα => hconv _ (hkill hα)⟩
  · subst ha
    have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
      have h := hinv.frozenKillSteps2.real
      simpa only [Env.consAnonList_nil] using h.1
    have hk₀ := hv2.2 ⟨pos, Q⟩ ℓ α₀ a τ_p_0s τ_ps c
      ⟨.base (by simp [Env.lookup, hsrc]) hrQ, hnvis, hpos₀,
        by rwa [← hbindings.hidden_eq], by rwa [← hbindings.hidden_eq], hfr⟩
    rw [hbindings.hctx_eq hu]
    exact hconv _ hk₀

/-- **`Env.SimKitKS` across a layout restore** (m221I, ported m223A): no row
    `Env.SimKitOpen.subtypeRetargetKS`. A layout restore does not narrow: by `Value.layoutKeptBorrow`
    every non-visible target borrow is a source borrow with a layout-equivalent promise and content
    view, and layout-equivalent types are subtypes of each other both ways
    (`BC.Ty.LayoutEquivalent.restoreFacts`); the two KS clauses then transport by
    `Env.OuterProtKillForms.form_of_keptFrom_m193C` / `Env.FksViewKillProt.form_of_keptFrom_m193C`. -/
theorem RetargetedBindings.simKitKS_of_layout_m221I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hlay : ∀ (i : Nat) (b : Binder) (v v' : Value), Ω.bindings[i]? = some (b, v) →
      Ω'.bindings[i]? = some (b, v') →
      ∃ w : Value, w.eraseTypes = v.eraseTypes ∧ (v' = w ∨ v' = w.strictView) ∧
        Value.PathLE D v w)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimKitKS D Δ Γ [] Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hu]
    exact BC.Ctx.Le.refl _
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hbindings.hidden_eq]
  have hopK : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hfvK : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  /- every non-visible borrow of the target is kept from a source borrow with layout-equivalent
     promise and content view -/
  have hkey : ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      ∃ (τ_p_0s τ_ps : BC.Ty) (c : Value),
        Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0s, τ_ps, c.toBC⟩ ∧
        ∀ Ξ, HasType D Δ Ξ ∅ c τ_ps → HasType D Δ Ξ ∅ w' τ_p := by
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv
    obtain ⟨pos, P'⟩ := π'
    obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
        Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl hrd =>
          obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
          simp only at hv
          subst hv
          exact ⟨b, v', htgt, hrd⟩
    obtain ⟨⟨b₀, v⟩, hsrc, hb, -⟩ := List.Forall₂.exists_of_getElem?_right hbindings.forall₂ htgt
    simp only at hb
    subst hb
    obtain ⟨w, hew, ht, hpl⟩ := hlay pos b₀ v v' hsrc htgt
    obtain ⟨Q, τ_p_0s, τ_ps, c, hrQ, hvis, hlp, hlc, hHf, hNH⟩ :=
      Value.layoutKeptBorrow hew ht hpl hrd
    have hnvis : ¬ Ω.VisiblePath ⟨pos, Q⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      change Ω.bindings[pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      exact hnv ⟨x, v', htgt, hvis.mp hvu⟩
    have hk : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, some a, τ_p_0s, τ_ps, c.toBC⟩ := by
      refine ⟨b₀, v, v', hsrc, htgt, Q, c, hrQ, ?_, rfl, hHf, fun hc => ?_⟩
      · cases b₀ with
        | anon => exact .inl rfl
        | named x => exact .inr fun h => hnvis ⟨x, v, hsrc, h⟩
      · obtain ⟨x, u, hu, hiu⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
        change Ω'.bindings[pos]? = _ at hu
        rw [htgt] at hu
        cases hu
        exact .inr (hNH hiu)
    have hmem : (b₀, v) ∈ Ω.bindings := List.mem_of_getElem? hsrc
    obtain ⟨Α', hwn⟩ := (hwal.bindingsWf _ hmem).read hrQ hD
    obtain ⟨-, -, -, hwc, hwp⟩ := hwn
    have hwcBC : c.toBC.WellFormed D Δ.toBC := hwc.toBC.toWF hwc.bcWellFormed.toBC_closed
    refine ⟨τ_p_0s, τ_ps, c, hk, fun Ξ h => ?_⟩
    unfold HasType at h ⊢
    have h₁ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwcBC hlc).2 Ξ ∅ .regular).2
    have h₂ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwp hlp).2 Ξ ∅ .regular).1
    exact BC.Subtype.trans (BC.Subtype.trans h₁ h) h₂
  refine ⟨?_, ?_, ?_⟩
  · simp only [Env.consAnonList_nil]
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr hex ho hnv hh hp hfz
    obtain ⟨τ_p_0s, τ_ps, c, hk, hconv⟩ := hkey π' ℓ α₀ a τ_p_0 τ_p w' hr hnv
    exact hconv _ (Env.OuterProtKillForms.form_of_keptFrom_m193C (w' := c) hopK hH
      hbindings.anchors_eq hle hcur hex ho hh hp hfz hk)
  · simp only [Env.consAnonList_nil]
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv ho hh hah haf
    obtain ⟨τ_p_0s, τ_ps, c, hk, hconv⟩ := hkey π' ℓ α₀ a τ_p_0 τ_p w' hr hnv
    exact hconv _ (Env.FksViewKillProt.form_of_keptFrom_m193C (w' := c) hfvK hH
      hle hcur ho hh hah haf hk)
  · /- round m287A: P2-K-H, as F-OUT2 -/
    simp only [Env.consAnonList_nil]
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr ho hnv ha hp hfz hne
    obtain ⟨τ_p_0s, τ_ps, c, hk, hconv⟩ := hkey π' ℓ α₀ a τ_p_0 τ_p w' hr hnv
    exact hconv _ (Env.OuterProtKillFormsH_m281I.form_of_keptFrom_m287A (w' := c)
      (show Env.OuterProtKillFormsH_m281I D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH) hH
      hbindings.anchors_eq hle hcur ho ha hp hfz hne hk)

/-- **F‴ₕ across a layout restore**: every non-visible target borrow is a source borrow with a
    layout-equivalent promise and content view (`Value.layoutKeptBorrow`,
    `BC.Ty.LayoutEquivalent.restoreFacts`), keeping hiding folds and anchors. -/
theorem RetargetedBindings.fksViewHidUnprot_of_layout {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlay : ∀ (i : Nat) (b : Binder) (v v' : Value), Ω.bindings[i]? = some (b, v) →
      Ω'.bindings[i]? = some (b, v') →
      ∃ w : Value, w.eraseTypes = v.eraseTypes ∧ (v' = w ∨ v' = w.strictView) ∧
        Value.PathLE D v w)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hbindings.hctx_eq hU
  have hA : Ω'.anchors = Ω.anchors := hbindings.anchors_eq
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hA]
  have hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
  intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hne hnp
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hb, -⟩ := List.Forall₂.exists_of_getElem?_right hbindings.forall₂ htgt
  simp only at hb
  subst hb
  obtain ⟨w, hew, ht, hpl⟩ := hlay pos b₀ v v' hsrc htgt
  obtain ⟨Q, τ_p_0s, τ_ps, c, hrQ, hvis, hlp, hlc, hHf, -⟩ :=
    Value.layoutKeptBorrow hew ht hpl hrd
  have hnvis : ¬ Ω.VisiblePath ⟨pos, Q⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact hnv ⟨x, v', htgt, hvis.mp hvu⟩
  have hT : ∀ β, Ω.InsideFoldedHiding ⟨pos, Q⟩ β → Ω'.InsideFoldedHiding ⟨pos, P'⟩ β := by
    intro β hi
    obtain ⟨b₁, u, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
    change Ω.bindings[pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hHf β hiu⟩
  have hexBack : ∀ {y : Lifetime}, ¬ Ω'.InsideFoldedHidingChain ⟨pos, P'⟩ y →
      ¬ Ω.InsideFoldedHidingChain ⟨pos, Q⟩ y := by
    intro y hex hi
    refine hex ?_
    rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
    · exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inl (hT y hi))
    · have hi' := hT η hi
      have hηh : η ∈ Ω'.hidden := by
        obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, -, -, hr, hm⟩ := hi'
        exact EnvRead.hidden_subset hr η (by simp [Value.hidden, hm])
      exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
        Env.chain_of_hidden (fun p hp => by rw [hA]; exact hp)
          (fun z₁ z₂ h _ => Env.mem_hidden_of_mem_anchors (by rw [hA]; exact h)) hη hηh, hi'⟩)
  have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨pos, Q⟩ α₀) ∨
      (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨pos, Q⟩ a) :=
    hnp.imp
      (fun ⟨hh, hp, hex⟩ => ⟨by rwa [← hbindings.hidden_eq], hP ▸ hp, hexBack hex⟩)
      (fun ⟨hh, hp, hex⟩ => ⟨by rwa [← hbindings.hidden_eq], hP ▸ hp, hexBack hex⟩)
  have hk := hfv ⟨pos, Q⟩ ℓ α₀ a τ_p_0s τ_ps c (.base (by simp [Env.lookup, hsrc]) hrQ) hnvis hne hnp₀
  have hmem : (b₀, v) ∈ Ω.bindings := List.mem_of_getElem? hsrc
  obtain ⟨Α', hwn⟩ := (hwal.bindingsWf _ hmem).read hrQ hD
  obtain ⟨-, -, -, hwc, hwp⟩ := hwn
  have hwcBC : c.toBC.WellFormed D Δ.toBC := hwc.toBC.toWF hwc.bcWellFormed.toBC_closed
  rw [hW]
  unfold HasType at hk ⊢
  have h₁ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwcBC hlc).2 ((Env.hctx Γ Ω).killOpt (some a))
    ∅ .regular).2
  have h₂ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwp hlp).2 ((Env.hctx Γ Ω).killOpt (some a))
    ∅ .regular).1
  exact BC.Subtype.trans (BC.Subtype.trans h₁ hk) h₂

end BorrowCheck.LLBCA

end
