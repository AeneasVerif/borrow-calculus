/-
  BorrowCheck.BC.Proofs.ExtSnapErase — the shared-loan erasure `SnapErasure`
  (BC/Proofs/SnapErase.lean) pulled back along regular-mode extended subtyping in `ext(Γ)`.

  The erasure itself is value-level and reused as is. The extended counterparts of the
  subtyping-specific results of SnapErase.lean are:

    * `SnapErasure.soundExt` / `SnapErasure.leExt` (soundness, through `Subtype.toExt`);
    * `SnapErasure.extForgettable` — an erasure keeps extended forgettability in `ext(Γ)`;
    * `ExtForgettable.snapErasure` — a value forgettable at `A` erases, at `F`, to a value
      forgettable at the residual `G`;
    * `SnapErasure.pullback_substDeclExt` — the erasure pullback inside a declared field type;
    * `ExtSubtype.erasure_pullback` — an erasure of the target of a regular-mode derivation in a
      context which neither binds nor consumes a lifetime lifts to an erasure of its source;
    * `ExtSubtype.guidedErase` — the extended counterpart of `Subtype.guidedErase`.

  Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.BC.Proofs.ExtTransFree

@[expose] public section

namespace BorrowCheck.BC

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **Soundness in `ext(Γ)`**: an erasure of a well-formed value is a regular-mode extended
    subtyping at the erased index. -/
theorem soundExt (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    ExtSubtype D Δ (.ext Γ) F .regular x x' :=
  (h.sound hD hw).toExt

/-- An erasure of a well-formed value is below it, in every `ext(Γ')` and at every index. -/
theorem leExt (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) (Γ' : LftCtx) (G : LftSet) :
    ExtSubtype D Δ (.ext Γ') G .regular x' x :=
  (h.le hD hw Γ' G).toExt

/-- **Erasure keeps extended forgettability** in `ext(Γ)`: a dropped shared loan only removes
    an obligation, and the fields of an unfolded ADT are forgettable whenever the ADT is
    (`TypeDecl.fieldTypes_extForgettable`). -/
theorem extForgettable (hD : D.WellFormed) {Γe : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γe F x x') :
    ∀ {Γ : LftCtx} {μ : Option Lifetime} {A : LftSet} {ins : Bool}, x.WellFormed D Δ →
      ExtForgettable D Δ (.ext Γ) μ A ins x → ExtForgettable D Δ (.ext Γ) μ A ins x' := by
  induction h with
  | refl => exact fun _ hf => hf
  | @tuple F xs xs' hlen _ ih =>
      intro Γ μ A ins hw hf
      have hws := Value.WellFormed.tuple_iff.mp hw
      cases hf with
      | tuple he hsplit hlenΓ hall =>
          injection he
          subst_free
          refine .tuple rfl (ExtLftCtx.split_replicate rfl (List.length xs')) List.length_replicate fun i hi => ?_
          rw [List.getElem_replicate]
          have h₁ := hall i (by omega)
          rw [(show (ExtLftCtx.ext Γ).Plain from ⟨rfl, rfl⟩).split_eq hsplit i (by omega)] at h₁
          exact ih i (by omega) (hws _ (List.getElem_mem _)) h₁
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hce ih =>
      intro Γ μ A ins hw hf
      have hwc := (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1
      cases hf with
      | mutBorrow he hnf hs hfc =>
          injection he
          subst_free
          refine .mutBorrow rfl hnf ?_ (ih hwc hfc)
          rw [ExtLftCtx.kill_ext] at hs ⊢
          exact ExtSubtype.trans_ext (hce.leExt hD hwc _ _) hs
      | _ => simp only [reduceCtorEq] at *
  | mutLoan _ ih =>
      intro Γ μ A ins hw hf
      cases hf with
      | mutLoan he hnf hfτ hd =>
          injection he
          subst_free
          rw [ExtLftCtx.seal_ext] at hfτ
          refine .mutLoan rfl hnf ?_ hd
          rw [ExtLftCtx.seal_ext]
          exact ih (Value.WellFormed.mutLoan_iff.mp hw).1 hfτ
      | _ => simp only [reduceCtorEq] at *
  | shrLoanKeep _ ih =>
      intro Γ μ A ins hw hf
      cases hf with
      | shrLoan he hnf hfτ hd =>
          injection he
          subst_free
          rw [ExtLftCtx.restrict_ext] at hfτ
          refine .shrLoan rfl hnf ?_ hd
          rw [ExtLftCtx.restrict_ext]
          exact ih (Value.WellFormed.shrLoan_iff.mp hw).1 hfτ
      | _ => simp only [reduceCtorEq] at *
  | shrLoanDrop _ _ ih =>
      intro Γ μ A ins hw hf
      cases hf with
      | shrLoan he hnf hfτ hd =>
          injection he
          subst_free
          rw [ExtLftCtx.restrict_ext] at hfτ
          exact (ih (Value.WellFormed.shrLoan_iff.mp hw).1 hfτ).change_alpha_insert hd
            (Finset.Subset.refl _)
      | _ => simp only [reduceCtorEq] at *
  | resBorrow hpe ih =>
      intro Γ μ A ins hw hf
      have hwp := (Value.WellFormed.resBorrow_iff.mp hw).2.1
      cases hf with
      | resBorrow he hfm =>
          injection he
          subst_free
          cases hfm with
          | mutBorrow he' hnf hs hfp =>
              injection he'
              subst_free
              refine .resBorrow rfl (.mutBorrow rfl hnf ?_ (ih hwp hfp))
              rw [ExtLftCtx.kill_ext] at hs ⊢
              exact ExtSubtype.trans_ext (hpe.leExt hD hwp _ _) hs
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | resLoan hce hfe ihc ihf =>
      intro Γ μ A ins hw hf
      obtain ⟨-, -, -, hwc, hwf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
      cases hf with
      | resLoan he hfm hfl =>
          injection he
          subst_free
          refine .resLoan rfl ?_ ?_
          · cases hfm with
            | mutBorrow he' hnf hs hfc =>
                injection he'
                subst_free
                refine .mutBorrow rfl hnf ?_ (ihc hwc hfc)
                rw [ExtLftCtx.kill_ext] at hs ⊢
                exact ExtSubtype.trans_ext (hce.leExt hD hwc _ _) hs
            | _ => simp only [reduceCtorEq] at *
          · cases hfl with
            | mutLoan he' hnf hfτ hd =>
                injection he'
                subst_free
                rw [ExtLftCtx.seal_ext] at hfτ
                refine .mutLoan rfl hnf ?_ hd
                rw [ExtLftCtx.seal_ext]
                exact ihf hwf hfτ
            | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | box _ ih =>
      intro Γ μ A ins hw hf
      cases hf with
      | box he hfτ =>
          injection he
          subst_free
          exact .box rfl (ih (Value.WellFormed.box_iff.mp hw) hfτ)
      | _ => simp only [reduceCtorEq] at *
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro Γ μ A ins hw hf
      have hwa := Value.WellFormed.adt_iff.mp hw
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := []) hD hd hw
      have hfields : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs []).length),
          ExtForgettable D Δ (.ext Γ) μ A ins (T_d.fieldTypes 0 αs τs [])[k] := by
        cases hf with
        | adt he hd' hlenα' hlenτ' _ _ hlft hfg =>
            injection he with hT hα hτ
            subst hT hτ
            have hα' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hα
            subst hα'
            obtain rfl := hd.unique hd'
            intro k hk
            rw [ExtLftCtx.seal_ext] at hfg
            exact (TypeDecl.fieldTypes_extForgettable hD hd hlenτ'.symm hwa.2.1 hlft hfg 0 hex
              (List.getElem_mem hk)).lift_plain hD ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Ctx.Le.refl _)
              (hfw k hk) (fun _ hβ => absurd hβ (Finset.notMem_empty _))
        | struct he hd' _ _ _ _ _ _ hτf hsplit hlenΓ hall =>
            injection he with hT hα hτ
            subst hT hτ
            have hα' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hα
            subst hα'
            obtain rfl := hd.unique hd'
            subst hτf
            intro k hk
            have hk' : k < (T_d.ctor 0).fields.length := by
              simpa [TypeDecl.fieldTypes] using hk
            have h₁ := hall k (by omega) hk
            rwa [(show (ExtLftCtx.ext Γ).Plain from ⟨rfl, rfl⟩).split_eq hsplit k (by omega)] at h₁
        | _ => simp only [reduceCtorEq] at *
      obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
      obtain rfl := hd.unique hd₁
      refine .cons rfl hd hlenτd (by omega) (by rw [← hlen]; simp [TypeDecl.fieldTypes])
        (ExtLftCtx.split_replicate rfl υs.length) (by simp) fun k hk => ?_
      rw [List.getElem_replicate]
      exact ih k (by omega) (hfw k (by omega)) (hfields k (by omega))
  | @cons F T n τs υs υs' hlen _ ih =>
      intro Γ μ A ins hw hf
      have hwc := (Value.WellFormed.cons_iff.mp hw).2.2
      obtain ⟨T_d, hd, hlenτ, hn, hlenυ, hall⟩ := ExtForgettable.cons_inv_plain ⟨rfl, rfl⟩ hf
      refine .cons rfl hd hlenτ hn (by omega) (ExtLftCtx.split_replicate rfl (List.length υs')) (by simp)
        fun k hk => ?_
      rw [List.getElem_replicate]
      exact ih k (by omega) (hwc _ (List.getElem_mem _)) (hall k (by omega))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro Γ μ A ins hw hf
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      cases hf with
      | ifThenElse he h₀ h₁ =>
          injection he
          subst_free
          exact .ifThenElse rfl (ih₀ hw₀ h₀) (ih₁ hw₁ h₁)
      | _ => simp only [reduceCtorEq] at *

end SnapErasure

/-- **FT in `ext(Γ)`.** A value forgettable at `A` in a context which neither binds nor
    consumes a lifetime erases, at `F`, to a value forgettable at the residual `G`, when `A` is
    covered by `F ∪ G`. -/
theorem ExtForgettable.snapErasure {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {A : LftSet} {ins : Bool} {x : Value}
    (h : ExtForgettable D Δ Γ μ A ins x) (hP : Γ.Plain) {F G : LftSet}
    (hc : LftCovers Γ.ctx A F G) :
    ∃ x', SnapErasure D Γ.ctx F x x' ∧ ExtForgettable D Δ Γ μ G ins x' := by
  revert hP F G
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ A ins x _ => Γ.Plain → ∀ {F G : LftSet}, LftCovers Γ.ctx A F G →
      ∃ x', SnapErasure D Γ.ctx F x x' ∧ ExtForgettable D Δ Γ μ G ins x')
    (t := h)
  case var =>
    intro _ _ _ _ _ _ hv htv _ F G _
    exact ⟨_, .refl, .var hv htv⟩
  case box =>
    intro _ _ _ _ _ _ hv hf _ _ F G _
    exact ⟨_, .refl, .box hv hf.change_alpha_inside⟩
  case lit =>
    intro _ _ _ _ _ _ hv _ F G _
    exact ⟨_, .refl, .lit hv⟩
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ F G _
    exact ⟨_, .refl, .shrBorrow hv hnf⟩
  case bot =>
    intro _ _ _ _ _ _ hv _ F G _
    exact ⟨_, .refl, .bot hv⟩
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ F G _
    exact ⟨_, .refl, .fnPtr hv hnf⟩
  case tuple =>
    intro Γ μ' A' ins' _ τs Γs hv hsplit hlenΓ _ ih hP F G hc
    subst hv
    obtain ⟨ys, hys, hQ⟩ := SnapErasure.exists_list (n := τs.length)
      (P := fun i y => ∀ hi : i < τs.length, SnapErasure D Γ.ctx F τs[i] y ∧
        ExtForgettable D Δ (Γs[i]'(by omega)) μ' G ins' y)
      (fun i hi => by
        have hc' : LftCovers (Γs[i]'(by omega)).ctx A' F G := by
          rw [hsplit.ctx_eq i (by omega)]
          exact hc
        obtain ⟨y, hy, hf⟩ := ih i hi (hP.split hsplit i (by omega)) hc'
        rw [hsplit.ctx_eq i (by omega)] at hy
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hQ i (by omega) hi).1),
      .tuple rfl hsplit (by omega) (fun i hi => (hQ i hi (by omega)).2)⟩
  case mutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hP F G hc
    subst hv
    obtain ⟨τ', hτ, hf⟩ := ih hP.sealed hc
    exact ⟨_, .mutLoan hτ, .mutLoan rfl hnf hf hor⟩
  case shrLoan =>
    intro Γ _ _ _ _ β _ hv hnf _ hor ih hP F G hc
    subst hv
    /- A kept loan stays in the residual index; an erased one is covered by `F`. -/
    rcases hor with hins | hdead | ⟨γ, hγ, -, hle⟩
    case inl =>
      obtain ⟨τ', hτ, hf⟩ := ih (hP.restrict β) (hc.insert_keep _)
      exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hnf hf (Or.inl hins)⟩
    case inr.inl =>
      obtain ⟨τ', hτ, hf⟩ := ih (hP.restrict β) (hc.insert_keep _)
      exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hnf hf (Or.inr (Or.inl hdead))⟩
    case inr.inr =>
      rcases hc γ hγ with ⟨c, hc', hγc⟩ | ⟨c, hc', hγc⟩
      case inl =>
        obtain ⟨τ', hτ, hf⟩ := ih (hP.restrict β) (hc.insert_drop ⟨c, hc', .trans hle hγc⟩)
        rw [hP.restrict_eq β] at hf
        exact ⟨τ', .shrLoanDrop ⟨c, hc', .trans hle hγc⟩ hτ, hf⟩
      case inr =>
        obtain ⟨τ', hτ, hf⟩ := ih (hP.restrict β) (hc.insert_keep _)
        exact ⟨_, .shrLoanKeep hτ,
          .shrLoan rfl hnf hf (Or.inr (Or.inr ⟨c, hc', hP.notForbidden c, .trans hle hγc⟩))⟩
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hsub hf _ _ F G _
    exact ⟨_, .refl, .mutBorrow hv hnf hsub hf.change_alpha_inside⟩
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hP F G hc
    subst hv
    obtain ⟨m, hm, hf⟩ := ih hP hc
    obtain ⟨p', rfl, hp⟩ := hm.inv_mutBorrow
    exact ⟨_, .resBorrow hp, .resBorrow rfl hf⟩
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ihc ihf hP F G hc
    subst hv
    obtain ⟨m, hm, hfm⟩ := ihc hP hc
    obtain ⟨c', rfl, hc'⟩ := hm.inv_mutBorrow
    obtain ⟨l, hl, hfl⟩ := ihf hP hc
    obtain ⟨f', rfl, hf'⟩ := hl.inv_mutLoan
    exact ⟨_, .resLoan hc' hf', .resLoan rfl hfm hfl⟩
  case adt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft hforg _ _ F G _
    exact ⟨_, .refl, .adt hv hd hlenα hlenτ hnfα hnfτ hlft hforg⟩
  case cons =>
    intro Γ μ' A' ins' _ T _ n τs υs Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hP F G hc
    subst hv
    obtain ⟨ys, hys, hQ⟩ := SnapErasure.exists_list (n := υs.length)
      (P := fun k y => ∀ hk : k < υs.length, SnapErasure D Γ.ctx F υs[k] y ∧
        ExtForgettable D Δ (Γs[k]'(by omega)) μ' G ins' y)
      (fun k hk => by
        have hc' : LftCovers (Γs[k]'(by omega)).ctx A' F G := by
          rw [hsplit.ctx_eq k (by omega)]
          exact hc
        obtain ⟨y, hy, hf⟩ := ih k hk (hP.split hsplit k (by omega)) hc'
        rw [hsplit.ctx_eq k (by omega)] at hy
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hQ k (by omega) hk).1),
      .cons rfl hd hlenτ hn (by omega) hsplit (by omega) (fun k hk => (hQ k hk (by omega)).2)⟩
  case consExists =>
    intro Γ _ μ A' ins' _ T _ n τs υs γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _
      ih hP F G hc
    subst hv hΓ
    have hγs : γs = [] := by
      rw [hP.1] at hsub
      exact List.eq_nil_iff_forall_not_mem.mpr
        (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hP' := hP.extendC_withExists ([] : List Lifetime).toFinset (LftOptConstraint.leEach μ [])
    have hctx : ∀ k (hk : k < Γs.length), (Γs[k]).ctx = Γ.ctx := fun k hk =>
      (hsplit.ctx_eq k hk).trans (ExtLftCtx.ctx_extendC_leEach_nil _ _ _)
    obtain ⟨ys, hys, hQ⟩ := SnapErasure.exists_list (n := υs.length)
      (P := fun k y => ∀ hk : k < υs.length, SnapErasure D Γ.ctx F υs[k] y ∧
        ExtForgettable D Δ (Γs[k]'(by omega)) μ G ins' y)
      (fun k hk => by
        have hc' : LftCovers (Γs[k]'(by omega)).ctx A' F G := by
          rw [hctx k (by omega)]
          exact hc
        obtain ⟨y, hy, hf⟩ := ih k hk (hP'.split hsplit k (by omega)) hc'
        rw [hctx k (by omega)] at hy
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hQ k (by omega) hk).1),
      .consExists rfl hd hlenτ hn (by omega) hlenγ hsub hnodup rfl hsplit (by omega)
        (fun k hk => (hQ k hk (by omega)).2)⟩
  case struct =>
    intro Γ μ' A' ins' _ T T_d αs τs τf Γs hv hd hlenα hlenτ hone hex hnfα hnfτ hτf hsplit hlenΓ _
      ih hP F G hc
    subst hv hτf
    have hlf : (T_d.fieldTypes 0 αs τs []).length = (T_d.ctor 0).fields.length := by
      simp [TypeDecl.fieldTypes]
    obtain ⟨ys, hys, hQ⟩ := SnapErasure.exists_list
      (n := (T_d.fieldTypes 0 αs τs []).length)
      (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs []).length,
        SnapErasure D Γ.ctx F (T_d.fieldTypes 0 αs τs [])[k] y ∧
          ExtForgettable D Δ (Γs[k]'(by omega)) μ' G ins' y)
      (fun k hk => by
        have hc' : LftCovers (Γs[k]'(by omega)).ctx A' F G := by
          rw [hsplit.ctx_eq k (by omega)]
          exact hc
        obtain ⟨y, hy, hf⟩ := ih k (by omega) hk (hP.split hsplit k (by omega)) hc'
        rw [hsplit.ctx_eq k (by omega)] at hy
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    exact ⟨.cons T 0 τs ys,
      .unfold hd hone hex hlenα.symm hys.symm (fun k hk => (hQ k (by omega) hk).1),
      .cons rfl hd hlenτ (by omega) (by omega) hsplit (by omega)
        (fun k hk => (hQ k (by omega) (by omega)).2)⟩
  case symbolic =>
    intro _ _ _ _ _ _ _ hv _ F G _
    exact ⟨_, .refl, .symbolic hv⟩
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hP F G hc
    subst hv
    obtain ⟨τ₀, h₀, hf₀⟩ := ih₀ hP hc
    obtain ⟨τ₁, h₁, hf₁⟩ := ih₁ hP hc
    exact ⟨_, .ifThenElse h₀ h₁, .ifThenElse rfl hf₀ hf₁⟩

/-! ### Regular-mode congruences in `ext(Γ)` at an arbitrary index -/

section ExtCongr

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

private theorem nfX (α : Option Lifetime) : (ExtLftCtx.ext Γ).NotForbidden α :=
  ExtLftCtx.notForbidden_ext Γ α

private theorem nFX (τ : Value) : (ExtLftCtx.ext Γ).NoForbidden τ :=
  ExtLftCtx.noForbidden_ext Γ τ

private theorem ofE {Α : LftSet} {a b : Value} (h : ExtSubtype D Δ (.ext Γ) ∅ .regular a b) :
    ExtSubtype D Δ (.ext Γ) Α .regular a b :=
  h.retarget_alpha_ext (fun _ hβ => absurd hβ (Finset.notMem_empty _))

private theorem mbX {Α : LftSet} {α β : Option Lifetime} {p p' c c' : Value}
    (hge : LftGe Γ α β) (hp : ExtSubtype D Δ (.ext Γ) ∅ .regular p' p)
    (hc : ExtSubtype D Δ (.ext Γ) (LftSet.filterLe Γ α Α) .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.mutBorrow α p c) (.mutBorrow β p' c') := by
  refine .mutBorrow rfl rfl hge ⟨nfX _, nfX _⟩ ?_ hc
  rw [ExtLftCtx.seal_ext]
  exact hp

private theorem mlX {Α : LftSet} {α β : Option Lifetime} {c c' : Value}
    (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) Α .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.mutLoan α c) (.mutLoan β c') := by
  refine .mutLoan rfl rfl hle ⟨nfX _, nfX _⟩ ?_
  rw [ExtLftCtx.seal_ext]
  exact hc

private theorem slX {Α : LftSet} {α β : Option Lifetime} {c c' : Value}
    (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) (insert β Α) .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.shrLoan α c) (.shrLoan β c') := by
  refine .shrLoan rfl rfl hle ⟨nfX _, nfX _⟩ ?_
  rw [ExtLftCtx.restrict_ext]
  exact hc

private theorem slSubX {Α : LftSet} {α β : Option Lifetime} {c c' : Value}
    (hβ : β ∈ Α) (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) Α .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.shrLoan α c) c' := by
  refine .shrLoanSubsumed rfl rfl (by decide) hβ hle ⟨nfX _, nfX _⟩ ?_
  rw [ExtLftCtx.restrict_ext]
  exact hc

private theorem slDeadX {Α : LftSet} {α : Option Lifetime} {c c' : Value}
    (hd : LftDead Γ α) (hc : ExtSubtype D Δ (.ext Γ) Α .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.shrLoan α c) c' := by
  refine .shrLoanDeadLeft rfl rfl (by decide) hd ?_
  rw [ExtLftCtx.restrict_ext]
  exact hc

private theorem slRightX {Α : LftSet} {α : Option Lifetime} {c c' : Value}
    (hc : ExtSubtype D Δ (.ext Γ) (insert α Α) .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular c (.shrLoan α c') := by
  refine .shrLoanRight rfl rfl (nfX _) ?_
  rw [ExtLftCtx.restrict_ext]
  exact hc

private theorem rbX {Α : LftSet} {α α' β β' : Option Lifetime} {p p' f f' : Value}
    (hα : LftLe Γ α α') (hβ : LftGe Γ β β')
    (hp : ExtSubtype D Δ (.ext Γ) (LftSet.filterLe Γ β Α) .regular p p')
    (hf : ExtSubtype D Δ (.ext Γ) ∅ .regular f' f) :
    ExtSubtype D Δ (.ext Γ) Α .regular (.resBorrow α p β f) (.resBorrow α' p' β' f') := by
  refine .resBorrow rfl rfl hα hβ ⟨nfX _, nfX _, nfX _, nfX _⟩ ?_ ?_
  · rw [ExtLftCtx.seal_ext]
    exact hp
  · rw [ExtLftCtx.seal_ext]
    exact hf

private theorem rlX {Α : LftSet} {α α' β β' : Option Lifetime} {p p' c c' f f' : Value}
    (hα : LftGe Γ α α') (hβ : LftLe Γ β β')
    (hp : ExtSubtype D Δ (.ext Γ) ∅ .regular p' p)
    (hc : ExtSubtype D Δ (.ext Γ) (LftSet.filterLe Γ α Α) .regular c c')
    (hf : ExtSubtype D Δ (.ext Γ) Α .regular f f') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.resLoan α p c β f) (.resLoan α' p' c' β' f') := by
  refine .resLoan rfl rfl hα hβ ⟨nfX _, nfX _, nfX _, nfX _⟩ ?_ hc ?_
  · rw [ExtLftCtx.seal_ext]
    exact hp
  · rw [ExtLftCtx.seal_ext]
    exact hf

private theorem boxX {Α : LftSet} {c c' : Value} (hc : ExtSubtype D Δ (.ext Γ) Α .regular c c') :
    ExtSubtype D Δ (.ext Γ) Α .regular (.box c) (.box c') :=
  .box rfl rfl hc

private theorem tupleX {Α : LftSet} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), ExtSubtype D Δ (.ext Γ) Α .regular τs[i] τs'[i]) :
    ExtSubtype D Δ (.ext Γ) Α .regular (.tuple τs) (.tuple τs') :=
  .tuple rfl rfl hlen (ExtLftCtx.split_replicate rfl τs.length) List.length_replicate
    fun i hi => by
      rw [List.getElem_replicate]
      exact h i hi

private theorem consX {Α : LftSet} {U : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length) (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), ExtSubtype D Δ (.ext Γ) Α .regular υs[k] υs'[k]) :
    ExtSubtype D Δ (.ext Γ) Α .regular (.cons U n τs υs) (.cons U n τs' υs') :=
  .cons rfl rfl hlenτ hτ hlen (ExtLftCtx.split_replicate rfl υs.length) List.length_replicate
    fun k hk => by
      rw [List.getElem_replicate]
      exact h k hk

private theorem iteX {Α : LftSet} {s : SymbolId} {a₀ a₁ b₀ b₁ : Value}
    (h₀ : ExtSubtype D Δ (.ext Γ) Α .regular a₀ b₀)
    (h₁ : ExtSubtype D Δ (.ext Γ) Α .regular a₁ b₁) :
    ExtSubtype D Δ (.ext Γ) Α .regular (.ifThenElse s a₀ a₁) (.ifThenElse s b₀ b₁) :=
  .ifThenElse rfl rfl h₀ h₁

private theorem consAdtX {Α : LftSet} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hlenυ : υs.length = (T_d.ctor n).fields.length)
    (h : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' []).length),
      ExtSubtype D Δ (.ext Γ) Α .regular υs[k] (T_d.fieldTypes n αs' τs' [])[k]) :
    ExtSubtype D Δ (.ext Γ) Α .regular (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') :=
  .consAdt (γs := []) rfl rfl hd hlenα hlenτ hc hn (by simp [hex]) (by simp) List.nodup_nil
    (fun _ _ => nfX _) (fun _ _ => nFX _) rfl hlenυ
    (by rw [ExtLftCtx.ext_withExists_nil]; exact ExtLftCtx.split_replicate rfl υs.length)
    List.length_replicate fun k hk hk' => by
      rw [List.getElem_replicate]
      exact h k hk hk'

end ExtCongr

/-! ### Erasure inside a declared field type -/

/-- No declared type is a conditional. -/
private theorem WfVariance.not_ifThenElse {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {s : SymbolId} {a b : Value} :
    ¬ WfVariance D p T_d (.ifThenElse s a b) := by
  intro h
  cases h with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- An instantiated declared binder, read in the lifted form of a borrow. -/
private theorem substLftVar_name (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      (T_d.lftArg αs a >>= fun β => pure (LftVar.free β)) := by
  exact TypeDecl.substLftVar_bind T_d αs (some a)

private theorem substLftVar_name_eq {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {a : Lifetime} {αt : Option Lifetime}
    (h : T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      (αt >>= fun β => pure (LftVar.free β))) :
    αt = T_d.lftArg αs a := by
  rw [substLftVar_name, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt] at h
  exact (LftVar.ofOpt_inj.mp h).symm

private theorem SnapErasure.pullback_varExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ ExtSubtype D Δ (.ext Γ) G .regular a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t')
    {i : Nat} (hi : i < T_d.typeVars.length) (hle : .covariant ≤ (T_d.typeVars[i]).variance)
    (hf : (Value.var (T_d.typeVars[i]).name).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂
        ((Value.var (T_d.typeVars[i]).name).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      ExtSubtype D Δ (.ext Γ) G .regular e t' := by
  subst hf
  simp only [tyD] at hargs
  simp only [Value.substDecl] at E ⊢
  obtain ⟨a', ha, hs⟩ := hargs i hi hle F₁ G t' E
  exact ⟨a', ha.mono hF, hs⟩

/-- The type-variable case of `SnapErasure.pullback_substDeclExt`, read off the
    well-formedness bundle of the declared type. -/
private theorem SnapErasure.pullback_var_wfExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ ExtSubtype D Δ (.ext Γ) G .regular a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') {a : String}
    (hv : WfDeclTy D .covariant T_d (.var a))
    (hf : (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ x ∈ F₁, LftSubsumed Γ F₂ x) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂ ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      ExtSubtype D Δ (.ext Γ) G .regular e t' := by
  cases hv.variance with
  | var hi heq hname hle =>
      cases heq
      subst hname
      exact SnapErasure.pullback_varExt hargs E hi hle hf hF G
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- **Erasure pullback inside a declared type (SP), in `ext(Γ)`.** Given the header comparison
    of two instantiations `(αs, τs)` and `(αs', τs')` of `T_d` and a pullback for
    the covariantly used type arguments, an erasure of the target instantiation
    of a declared type `f` lifts to an erasure of its source instantiation.
    `SnapErasure` has no function-pointer rule: a function pointer is only
    reached by `refl`. -/
theorem SnapErasure.pullback_substDeclExt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOkC D T_d Δ τs τs')
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      ExtSubtypeV D Δ (.ext Γ) .regular p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (f.substDecl T_d (αs'.map LftVar.ofOpt) τs'))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ ExtSubtype D Δ (.ext Γ) G .regular a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') :
    ∀ {f : Value}, f.substDecl T_d (αs'.map LftVar.ofOpt) τs' = t →
      WfDeclTy D .covariant T_d f →
      ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → ∀ (G : LftSet),
      ∃ e, SnapErasure D Γ F₂ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
        ExtSubtype D Δ (.ext Γ) G .regular e t' := by
  induction E with
  | refl =>
      intro f hf hv F₂ _ G
      subst hf
      exact ⟨_, .refl, ofE (hsub hv).cov⟩
  | @tuple F₁ xs xs' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.tuple hlen h) hv hf hF G
      | tuple fs =>
          simp only [Value.substDecl, Value.tuple.injEq] at hf
          subst hf
          have hfs := hv.tuple_inv
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
              ExtSubtype D Δ (.ext Γ) G .regular e (xs'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                (hfs k hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Value.substDecl]
          refine ⟨.tuple es, .tuple (by simpa using hes.symm) (fun k hk => ?_),
            tupleX (by simp at hlen; omega) (fun k hk => ?_)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · exact (hP k (by omega) (by omega)).2
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @mutBorrow F₁ αt pt ct ct' hc ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.mutBorrow hc) hv hf hF G
      | mutBorrow α fp fc =>
          obtain ⟨i, hi, hα, hle, hgc⟩ := hv.mutBorrow_inv
          have hgp := hv.mutBorrow_inv_promise
          subst hα
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          obtain ⟨hαt, rfl, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          have hle' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          obtain ⟨e, he, hs⟩ := ih rfl hgc (SnapErasure.filterLe_subsumed hle' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutBorrow he,
            mbX hle' (hsub hgp).contra hs⟩
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @mutLoan F₁ αt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.mutLoan h) hv hf hF G
      | mutLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.mutLoan_inv
          subst hα
          simp only [Value.substDecl, Value.mutLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutLoan he, mlX (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @shrLoanKeep F₁ δt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.shrLoanKeep h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF (insert (T_d.lftArg αs' (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .shrLoanKeep he, slX (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @shrLoanDrop F₁ δt τt τt' hδ h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.shrLoanDrop hδ h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          obtain ⟨γ, hγ, hδγ⟩ := hδ
          obtain ⟨γ', hγ', hγγ'⟩ := hF γ hγ
          have hle' : LftLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name)
              (T_d.lftArg αs' (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨e, .shrLoanDrop ⟨γ', hγ', (hle'.trans hδγ).trans hγγ'⟩ he, hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @resBorrow F₁ αt βt pt pt' ft hp ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.resBorrow hp) hv hf hF G
      | resBorrow α fp β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hff⟩ := hv.resBorrow_invTF
          subst hα hβ
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          obtain ⟨hαt, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hβ' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[j]).name)
              (T_d.lftArg αs (T_d.lifetimes[j]).name) := LftComp.of_le hβle (hlft j hj)
          obtain ⟨e, he, hs⟩ := ih rfl hfp (SnapErasure.filterLe_subsumed hβ' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[j]).name) G)
          simp only [Value.substDecl, substLftVar_name]
          exact ⟨_, .resBorrow he, rbX (LftComp.of_le hαle (hlft i hi)) hβ' hs
            (hsub hff).contra⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @resLoan F₁ αt βt pt ct ct' ft ft' hc hf' ihc ihf =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.resLoan hc hf') hv hf hF G
      | resLoan α fp fc β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hfc, hff⟩ := hv.resLoan_invTF
          subst hα hβ
          simp only [Value.substDecl, Value.resLoan.injEq] at hf
          obtain ⟨hαt, rfl, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hα' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hαle (hlft i hi)
          obtain ⟨ec, hec, hsc⟩ := ihc rfl hfc (SnapErasure.filterLe_subsumed hα' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          obtain ⟨ef, hef, hsf⟩ := ihf rfl hff hF G
          simp only [Value.substDecl, substLftVar_name]
          exact ⟨_, .resLoan hec hef, rlX hα' (LftComp.of_le hβle (hlft j hj))
            (hsub hfp).contra hsc hsf⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @box F₁ τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.box h) hv hf hF G
      | box f₀ =>
          simp only [Value.substDecl, Value.box.injEq] at hf
          subst hf
          obtain ⟨e, he, hs⟩ := ih rfl hv.box_inv hF G
          simp only [Value.substDecl]
          exact ⟨_, .box he, boxX hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @unfold F₁ U U_d βt υt ws hd hone hex hlenα hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.unfold hd hone hex hlenα hlen h) hv hf hF G
      | adt U₀ cs₀ υs₀ =>
          have hvv := hv.variance
          cases hvv with
          | @adt _ _ _ U₁ U_d₀ βs₀ υs₁ heq hd₀ hlenα₀ hlenτ₀ _ _ =>
              injection heq with hU hcs hυs
              subst hU hcs hυs
              simp only [Value.substDecl, Value.adt.injEq, TypeDecl.map_substLftVar_ofOpt] at hf
              obtain ⟨rfl, hβ, rfl⟩ := hf
              have hβ' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hβ
              subst hβ'
              obtain rfl := hd.unique hd₀
              have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
              have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
                  (U_d.fieldTypes 0 βs υs []).length = (U_d.ctor 0).fields.length := by
                simp [TypeDecl.fieldTypes]
              obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list
                (n := (U_d.fieldTypes 0 βs₀ υs₀ []).length)
                (P := fun k e => ∀ hk : k < (U_d.fieldTypes 0 βs₀ υs₀ []).length,
                  SnapErasure D Γ F₂
                    ((U_d.fieldTypes 0 βs₀ υs₀ [])[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
                  ExtSubtype D Δ (.ext Γ) G .regular e (ws[k]'(by rw [← hlen, hlf]; rw [hlf] at hk; exact hk)))
                (fun k hk => by
                  obtain ⟨e, he, hs⟩ := ih k (by rw [hlf]; rw [hlf] at hk; exact hk)
                    (TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk)
                    (WfDeclTy.fieldType hD hd hv hex hk) hF G
                  exact ⟨e, fun _ => ⟨he, hs⟩⟩)
              have hwα := Value.WellFormed.adt_iff.mp hv.wf
              simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
              refine ⟨.cons U₀ 0 (υs₀.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
                .unfold hd hone hex (by simp only [List.length_map]; exact hlenα₀.symm)
                  (by simp only [hes, hlf]) (fun k hk => ?_),
                consX (by simp) (fun j hj => ?_)
                  (by simp only [hes, hlf, ← hlen])
                  (fun k hk => (hP k (by omega) (by omega)).2)⟩
              · have hk' : k < (U_d.fieldTypes 0 βs₀ υs₀ []).length := by
                  rw [hlf]; rw [hlf] at hk; exact hk
                have hgt := TypeDecl.fieldTypes_substDecl_getElem (γs := []) (T_d := T_d)
                  (αs := αs) (τs := τs) hD hd hυ hk'
                simp only [List.map_nil] at hgt
                rw [← hgt]
                exact (hP k (by omega) hk').1
              · simp only [List.length_map] at hj
                simp only [List.getElem_map]
                exact Value.compat_substDecl hok.toSubstWfOk
                  (hwα.2.1 _ (List.getElem_mem hj)).toLayoutBound
          | lit heq => cases heq
          | var _ heq => cases heq
          | tuple heq => cases heq
          | mutBorrow heq => cases heq
          | shrBorrow heq => cases heq
          | mutLoan heq => cases heq
          | resBorrow heq => cases heq
          | resLoan heq => cases heq
          | shrLoan heq => cases heq
          | box heq => cases heq
          | cons heq => cases heq
          | fnPtr heq => cases heq
          | bot heq => cases heq
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @cons F₁ U n υt ws ws' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.cons hlen h) hv hf hF G
      | cons U₀ n₀ us fs =>
          simp only [Value.substDecl, Value.cons.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          obtain ⟨hargsW, hfs⟩ := hv.cons_inv
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
              ExtSubtype D Δ (.ext Γ) G .regular e (ws'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                (hfs k hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Value.substDecl]
          refine ⟨.cons U₀ n₀ (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
            .cons (by simpa using hes.symm) (fun k hk => ?_),
            consX (by simp) (fun j hj => ?_) (by simp at hlen; omega)
              (fun k hk => (hP k (by omega) (by omega)).2)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Value.compat_substDecl hok.toSubstWfOk (hargsW _ (List.getElem_mem hj)).toBound
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @ifThenElse F₁ s τ₀ τ₁ τ₀' τ₁' h₀ h₁ _ _ =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfExt hargs (.ifThenElse h₀ h₁) hv hf hF G
      | ifThenElse _ _ _ => exact absurd hv.variance WfVariance.not_ifThenElse
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ => simp [Value.substDecl] at hf

/-! ### The pullback -/

/-- The erasure pullback at an index in `ext(Γ)`: an erasure of the target at `F` lifts to an
    erasure of the source at `F`, the two being related at `G`, whenever the index is covered
    by `F ∪ G`. Proof-only. -/
private abbrev PullAtE (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : LftSet)
    (x y : Value) : Prop :=
  ∀ (F G : LftSet) (y' : Value), LftCovers Γ A F G → SnapErasure D Γ F y y' →
    ∃ x', SnapErasure D Γ F x x' ∧ ExtSubtype D Δ (.ext Γ) G .regular x' y'

/-- The variance-indexed form of `PullAtE` (at the empty index). Proof-only. -/
private abbrev PullVE (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (x y : Value) : Prop :=
  p ≠ .contravariant → ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F y b' →
    ∃ a', SnapErasure D Γ F x a' ∧ ExtSubtype D Δ (.ext Γ) G .regular a' b'

/-- The pullback of a covariantly used `fnptr`-mode ADT argument, through the plain pullback
    (`ExtSubtypeV.fnptr_toPlain`, `Subtype.erasure_pullback`). -/
private theorem ExtSubtypeV.fnptr_pullVE {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (h : ExtSubtypeV D Δ (.ext Γ) .fnptr p a b) : PullVE D Δ Γ p a b := by
  intro hnc F G b' hE
  cases h.fnptr_toPlain with
  | covariant h =>
      obtain ⟨a', ha, hs⟩ := Subtype.erasure_pullback hD h.fnptr_toRegular hwa LftCovers.empty hE
      exact ⟨a', ha, hs.toExt⟩
  | contravariant _ => exact absurd rfl hnc
  | invariant h _ =>
      obtain ⟨a', ha, hs⟩ := Subtype.erasure_pullback hD h.fnptr_toRegular hwa LftCovers.empty hE
      exact ⟨a', ha, hs.toExt⟩

set_option maxHeartbeats 1000000 in
/-- The erasure pullback, by induction on the extended derivation in a context which neither
    binds nor consumes a lifetime, at the regular mode. ExtSubtype-Trans composes the two
    pullbacks; the shared-mode, -Exists and -View rules are excluded by the mode. -/
private theorem ExtSubtype.erasure_pullbackAux {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : ExtLftCtx} {A : LftSet} {m : ExtSubtypeMode} {x y : Value}
    (h : ExtSubtype D Δ Γ A m x y) :
    m = .regular → Γ.Plain → x.WellFormed D Δ → y.WellFormed D Δ → PullAtE D Δ Γ.ctx A x y := by
  apply ExtSubtype.recAll
    (motive_1 := fun Γ A m x y _ =>
      m = .regular → Γ.Plain → x.WellFormed D Δ → y.WellFormed D Δ → PullAtE D Δ Γ.ctx A x y)
    (motive_2 := fun Γ m p x y _ =>
      m = .regular → Γ.Plain → x.WellFormed D Δ → y.WellFormed D Δ → PullVE D Δ Γ.ctx p x y)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    intro F G y' _ hE
    exact ⟨y', hE, ExtSubtype.refl_ext _⟩
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _
    subst he₁
    intro F G y' _ hE
    rw [hE.inv_lit]
    exact ⟨_, .refl, .literalValue he₀ rfl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ _ ih₀ ih₁ hm hP hwa hwb
    have hw₁ := h₀.wf_fwd hD hwa
    intro F G y' hc hE
    obtain ⟨m', hm', hs₂⟩ := ih₁ hm hP.sealed hw₁ hwb F G y' hc hE
    obtain ⟨x', hx, hs₁⟩ := ih₀ hm hP.sealed hwa hw₁ F G m' hc hm'
    exact ⟨x', hx, ExtSubtype.trans_ext hs₁ hs₂⟩
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ hp _ _ ihc hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [ExtLftCtx.seal_ext] at hp
    rw [Value.WellFormed.mutBorrow_iff] at hwa hwb
    intro F G y' hc hE
    obtain ⟨c'', rfl, hc''⟩ := hE.inv_mutBorrow
    obtain ⟨cx, hcx, hs⟩ := ihc rfl hP hwa.2.2.1 hwb.2.2.1 _ _ c'' (hc.filterLe _)
      (hc''.lift hge)
    exact ⟨_, .mutBorrow hcx, mbX hge hp hs⟩
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge hnf hs _ hm hP _ _
    subst he₁ hm
    intro F G y' _ hE
    rw [hE.inv_shrBorrow]
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    exact ⟨_, .refl, .shrBorrow he₀ rfl hge hnf hs⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [Value.WellFormed.mutLoan_iff] at hwa hwb
    intro F G y' hc hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
    obtain ⟨x', hx, hs⟩ := ih rfl hP.sealed hwa.1 hwb.1 F G τ'' hc he
    exact ⟨_, .mutLoan hx, mlX hle hs⟩
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hle hge _ _ hf ihp _ hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [ExtLftCtx.seal_ext] at hf
    rw [Value.WellFormed.resBorrow_iff] at hwa hwb
    intro F G y' hc hE
    obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
    obtain ⟨px, hpx, hs⟩ := ihp rfl hP.sealed hwa.2.1 hwb.2.1 _ _ p'' (hc.filterLe _)
      (hp''.lift hge)
    exact ⟨_, .resBorrow hpx, rbX hle hge hs hf⟩
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hd hnf _ hP _ _
    subst he₀ he₁
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' _ hE
    obtain ⟨p'', rfl, hp''⟩ := hE.inv_mutBorrow
    exact ⟨_, .resBorrow hp'', .resBorrowActivate rfl rfl (by decide) hd hnf⟩
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hnf _ hP _ _
    subst he₀ he₁
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' _ hE
    obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
    exact ⟨_, .mutBorrow hp'', .resBorrowRight rfl rfl hnf⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge hle _ hp _ _ _ ihc ihf
      hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [ExtLftCtx.seal_ext] at hp
    rw [Value.WellFormed.resLoan_iff] at hwa hwb
    intro F G y' hc hE
    obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
    obtain ⟨cx, hcx, hsc⟩ := ihc rfl hP hwa.2.2.2.1 hwb.2.2.2.1 _ _ c'' (hc.filterLe _)
      (hc''.lift hge)
    obtain ⟨fx, hfx, hsf⟩ := ihf rfl hP.sealed hwa.2.2.2.2.1 hwb.2.2.2.2.1 F G f'' hc hf''
    exact ⟨_, .resLoan hcx hfx, rlX hge hle hp hsc hsf⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ hd hle hnf hcf hguard _ _ ihf hm hP hwa
      hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [Value.WellFormed.resLoan_iff] at hwa
    rw [Value.WellFormed.mutLoan_iff] at hwb
    intro F G y' hc hE
    obtain ⟨f'', rfl, hf''⟩ := hE.inv_mutLoan
    obtain ⟨fx, hfx, hsf⟩ := ihf rfl hP.sealed hwa.2.2.2.2.1 hwb.1 F G f'' hc hf''
    refine ⟨_, .resLoan .refl hfx, .resLoanActivate rfl rfl (by decide) hd hle hnf
      (hcf.trans (hfx.compat hD hwa.2.2.2.2.1)) hguard ?_⟩
    rw [ExtLftCtx.seal_ext]
    exact hsf
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ hd hnf _ _ hpc hcf _ hP _ hwb
    subst he₀ he₁
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [Value.WellFormed.resLoan_iff] at hwb
    intro F G y' _ hE
    obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
    have hcc := hc''.compat hD hwb.2.2.2.1
    exact ⟨_, .mutLoan hf'', .resLoanDeadRight rfl rfl (by decide) hd hnf (nFX _) (nFX _)
      (hpc.trans hcc) (hcc.symm.trans (hcf.trans (hf''.compat hD hwb.2.2.2.2.1)))⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [Value.WellFormed.shrLoan_iff] at hwa hwb
    intro F G y' hc hE
    rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
    case inl =>
      obtain ⟨x', hx, hs⟩ := ih rfl (hP.restrict α) hwa.1 hwb.1 F _ τ'' (hc.insert_keep _) he
      exact ⟨_, .shrLoanKeep hx, slX hle hs⟩
    case inr =>
      obtain ⟨x', hx, hs⟩ := ih rfl (hP.restrict α) hwa.1 hwb.1 F G y' (hc.insert_drop hsub) he
      obtain ⟨γ, hγ, hβγ⟩ := hsub
      exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle hβγ⟩ hx, hs⟩
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hmem hle _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' hc hE
    obtain ⟨x', hx, hs⟩ := ih rfl (hP.restrict α) (Value.WellFormed.shrLoan_iff.mp hwa).1 hwb
      F G y' hc hE
    rcases hc _ hmem with ⟨γ, hγ, hβγ⟩ | ⟨γ, hγ, hβγ⟩
    case inl => exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle hβγ⟩ hx, hs⟩
    case inr => exact ⟨_, .shrLoanKeep hx, slSubX hγ (.trans hle hβγ) hs⟩
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hm hP hwa hwb
    subst he₀ he₁
    intro F G y' hc hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_box
    obtain ⟨x', hx, hs⟩ := ih hm hP (Value.WellFormed.box_iff.mp hwa)
      (Value.WellFormed.box_iff.mp hwb) F G τ'' hc he
    exact ⟨_, .box hx, boxX hs⟩
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ hforg hcomp _ _ _ hP hwa _
    subst he₀ he₁
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' hc hE
    rw [hE.inv_bot]
    obtain ⟨x', hx, hfx⟩ := hforg.snapErasure hP hc
    exact ⟨x', hx, .bot rfl rfl hfx (hcomp.trans (hx.compat hD hwa)) (fun h => by cases h)⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' hc hE
    obtain ⟨x', hx, hs⟩ := ih rfl hP (Value.WellFormed.mutLoan_iff.mp hwa).1 hwb F G y' hc hE
    exact ⟨_, .mutLoan hx, .mutLoanDeadLeft rfl rfl (by decide) hdead hs⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' hc hE
    obtain ⟨x', hx, hs⟩ := ih rfl (hP.restrict α) (Value.WellFormed.shrLoan_iff.mp hwa).1 hwb
      F G y' hc hE
    exact ⟨_, .shrLoanKeep hx, slDeadX hdead hs⟩
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hnf _ hforg ih _ hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    have hwτ' := (Value.WellFormed.mutLoan_iff.mp hwb).1
    intro F G y' hc hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
    obtain ⟨τ₁, he₁, hs₁⟩ := he.transfer_kill hD α hwτ'
    obtain ⟨x₁, hx₁, hs⟩ := ih rfl (hP.sealed.kill α) hwa hwτ' F G τ₁ (hc.kill α) he₁
    obtain ⟨x', hx', hs'⟩ := hx₁.transfer_unkill hD α hwa
    have hfx : ExtForgettable D Δ (.ext Γ₀) none G true x' :=
      (hx'.extForgettable hD hwa hforg).change_alpha_inside
    refine ⟨x', hx', .mutLoanRight rfl rfl (by decide) hnf ?_ hfx⟩
    rw [ExtLftCtx.seal_ext, ExtLftCtx.kill_ext]
    exact ExtSubtype.trans_ext (hs' G).toExt (ExtSubtype.trans_ext hs (hs₁ G).toExt)
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' hc hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
    obtain ⟨x', hx, hs⟩ := ih rfl hP.sealed hwa (Value.WellFormed.mutLoan_iff.mp hwb).1
      F G τ'' hc he
    refine ⟨x', hx, .mutLoanSame rfl rfl hnf ?_⟩
    rw [ExtLftCtx.seal_ext]
    exact hs
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    have hwτ' := (Value.WellFormed.shrLoan_iff.mp hwb).1
    intro F G y' hc hE
    rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
    case inl =>
      obtain ⟨x', hx, hs⟩ := ih rfl (hP.restrict α) hwa hwτ' F _ τ'' (hc.insert_keep _) he
      exact ⟨x', hx, slRightX hs⟩
    case inr =>
      exact ih rfl (hP.restrict α) hwa hwτ' F G y' (hc.insert_drop hsub) he
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hm hP hwa hwb
    subst he₀ he₁
    have hwτ := Value.WellFormed.tuple_iff.mp hwa
    have hwτ' := Value.WellFormed.tuple_iff.mp hwb
    intro F G y' hc hE
    obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
    obtain ⟨xs, hxs, hQ⟩ := SnapErasure.exists_list (n := τs.length)
      (P := fun i x => ∀ hi : i < τs.length, SnapErasure D Γ.ctx F τs[i] x ∧
        ExtSubtype D Δ (.ext Γ.ctx) G .regular x (ys[i]'(by omega)))
      (fun i hi => by
        have hi' : i < Γs.length := by omega
        have hctx := hsplit.ctx_eq i hi'
        have ih' := ih i hi hm (hP.split hsplit i hi') (hwτ _ (List.getElem_mem hi))
          (hwτ' _ (List.getElem_mem (by omega)))
        rw [hctx] at ih'
        obtain ⟨x, hx, hs⟩ := ih' F G _ hc (he i (by omega))
        exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
    exact ⟨.tuple xs, .tuple hxs.symm (fun i hi => (hQ i (by omega) hi).1),
      tupleX (by omega) (fun i hi => (hQ i hi (by omega)).2)⟩
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ _ ih hm hP
      hwa hwb
    subst he₀ he₁
    obtain ⟨-, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
    obtain ⟨-, -, hwυ'⟩ := Value.WellFormed.cons_iff.mp hwb
    intro F G y' hc hE
    obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
    obtain ⟨xs, hxs, hQ⟩ := SnapErasure.exists_list (n := υs.length)
      (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ.ctx F υs[k] x ∧
        ExtSubtype D Δ (.ext Γ.ctx) G .regular x (ys[k]'(by omega)))
      (fun k hk => by
        have hk' : k < Γs.length := by omega
        have hctx := hsplit.ctx_eq k hk'
        have ih' := ih k hk hm (hP.split hsplit k hk') (hwυ _ (List.getElem_mem hk))
          (hwυ' _ (List.getElem_mem (by omega)))
        rw [hctx] at ih'
        obtain ⟨x, hx, hs⟩ := ih' F G _ hc (he k (by omega))
        exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
    exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hQ k (by omega) hk).1),
      consX hlenτ hcompat (by omega) (fun k hk => (hQ k hk (by omega)).2)⟩
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcompat hn hlenγ
      hsub _ _ _ hf hlenυ hsplit hlenΓ _ ih hm hP hwa hwb
    subst he₀ he₁
    rw [hP.1] at hsub
    have hγs : γs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hex : T_d.ctorExists n = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
    have hP' := hP.withExists_diff ([] : List Lifetime).toFinset
    obtain ⟨-, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
    simp only [List.map_nil] at hf
    subst hf
    have hfw := TypeDecl.fieldTypes_wellFormed (n := n) (γs := []) hD hd hwb
    have hlenf : υs.length = (T_d.fieldTypes n αs' τs' []).length := by
      rw [hlenυ]
      simp [TypeDecl.fieldTypes]
    have hpull : ∀ k (hk : k < υs.length) (F G : LftSet) (y' : Value), LftCovers Γ.ctx Α F G →
        SnapErasure D Γ.ctx F (T_d.fieldTypes n αs' τs' [])[k] y' →
        ∃ x', SnapErasure D Γ.ctx F υs[k] x' ∧ ExtSubtype D Δ (.ext Γ.ctx) G .regular x' y' := by
      intro k hk F G y' hc hE
      have hk' : k < Γs.length := by omega
      have hctx := hsplit.ctx_eq k hk'
      have ih' := ih k hk (by omega) hm (hP'.split hsplit k hk') (hwυ _ (List.getElem_mem hk))
        (hfw k (by omega))
      rw [hctx] at ih'
      exact ih' F G y' hc hE
    intro F G y' hc hE
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, -, hlenα', rfl, hlen, he⟩
    case inl =>
      obtain ⟨xs, hxs, hQ⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ.ctx F υs[k] x ∧
          ExtSubtype D Δ (.ext Γ.ctx) G .regular x
            ((T_d.fieldTypes n αs' τs' [])[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := hpull k hk F G _ hc .refl
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hQ k (by omega) hk).1),
        consAdtX hd hlenα hlenτ hcompat hn hex (by omega)
          (fun k hk _ => (hQ k hk (by omega)).2)⟩
    case inr =>
      obtain rfl := hd.unique hd'
      obtain rfl : n = 0 := by omega
      obtain ⟨xs, hxs, hQ⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ.ctx F υs[k] x ∧
          ExtSubtype D Δ (.ext Γ.ctx) G .regular x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := hpull k hk F G _ hc (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs, .cons hxs.symm (fun k hk => (hQ k (by omega) hk).1),
        consX hlenτ hcompat (by omega) (fun k hk => (hQ k hk (by omega)).2)⟩
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hcompat hlenγ
      hsub _ _ _ hf hlenυ hsplit hlenΓ _ ih hm hP hwa hwb
    subst he₀ he₁
    rw [hP.1] at hsub
    have hγs : γs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hex : T_d.ctorExists 0 = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
    have hP' := hP.withExists_diff ([] : List Lifetime).toFinset
    obtain ⟨-, -, hwυ'⟩ := Value.WellFormed.cons_iff.mp hwb
    simp only [List.map_nil] at hf
    subst hf
    have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := []) hD hd hwa
    have hlenf : (T_d.fieldTypes 0 αs τs []).length = υs.length := by
      rw [hlenυ]
      simp [TypeDecl.fieldTypes]
    intro F G y' hc hE
    obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
    obtain ⟨xs, hxs, hQ⟩ := SnapErasure.exists_list (n := (T_d.fieldTypes 0 αs τs []).length)
      (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs []).length,
        SnapErasure D Γ.ctx F (T_d.fieldTypes 0 αs τs [])[k] x ∧
          ExtSubtype D Δ (.ext Γ.ctx) G .regular x (ys[k]'(by omega)))
      (fun k hk => by
        have hk₀ : k < υs.length := by omega
        have hk' : k < Γs.length := by omega
        have hctx := hsplit.ctx_eq k hk'
        have ih' := ih k hk₀ hk hm (hP'.split hsplit k hk') (hfw k hk)
          (hwυ' _ (List.getElem_mem hk₀))
        rw [hctx] at ih'
        obtain ⟨x, hx, hs⟩ := ih' F G _ hc (he k (by omega))
        exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
    exact ⟨.cons T 0 τs xs,
      .unfold hd hctor hex hlenα hxs.symm (fun k hk => (hQ k (by omega) hk).1),
      consX hlenτ hcompat (by omega) (fun k hk => (hQ k hk (by omega)).2)⟩
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ h ih hm hP
      hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' hc hE
    rcases hE.inv_adt with rfl | ⟨T_d', υs, hd', hone, hex, hlenα', rfl, hlen, he⟩
    case inl =>
      exact ⟨_, .refl, .adt rfl rfl hd hlenα hlenτ hcomp hnfα hnfτ h⟩
    case inr =>
      obtain rfl := hd.unique hd'
      have hwa' := Value.WellFormed.adt_iff.mp hwa
      have hwb' := Value.WellFormed.adt_iff.mp hwb
      obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa'.1
      obtain rfl := hd.unique hd₁
      have hargs := hwa'.2.1
      have hargs' := hwb'.2.1
      have hcons := hD.consistent hd
      have hR : ∀ j (hj : j < τs.length),
          ExtSubtypeV D Δ (.ext Γ₀) (T_d.extAdtMode j .regular) (T_d.tyVarVariance j)
            τs[j] τs'[j] := by
        intro j hj
        have hj' := h j hj
        rw [ExtLftCtx.seal_ext] at hj'
        exact hj'
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
        simp only [List.getElem_map]
        exact (hR j (by simpa using hj)).toShape
      have hok : SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hlenτd, hlenτd.trans hlenτ, fun v hv => (hargs v hv).toL,
          fun v hv => (hargs' v hv).toL, hshape, fun v hv => (hargs v hv).toLayout.closed _,
          fun v hv => (hargs' v hv).toLayout.closed _⟩
      have hokC : SubstWfOkC D T_d Δ τs τs' :=
        SubstWfOkC.of_positional hok hargs hargs' hcons.2.2.2.2.2.2.1
      have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.2.1 hlenα hcomp
      have hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
          ExtSubtypeV D Δ (.ext Γ₀) .regular p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
        fun hv => hv.variance.extSubstDeclRegular (fun a ha => hv.fnv a ha) hshape hlftB
          (TypeDecl.tyArg_extBridgeR hcons.2.2.2.2.2.2.1 hlenτ hR _) hokC hv.wf hv.arity
          hv.noEmpty
      have hargsD : ∀ j (hj : j < T_d.typeVars.length),
          .covariant ≤ (T_d.typeVars[j]).variance →
          ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ₀ F (tyD T_d τs' j hj) b' →
          ∃ a', SnapErasure D Γ₀ F (tyD T_d τs j hj) a' ∧
            ExtSubtype D Δ (.ext Γ₀) G .regular a' b' := by
        intro j hj hle F G b' hE
        simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.2.1 hj,
          List.getElem?_eq_getElem (show j < τs.length by omega),
          List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some] at hE ⊢
        have hnc : T_d.tyVarVariance j ≠ .contravariant := by
          intro hq
          rw [TypeDecl.tyVarVariance_getElem hj] at hq
          rw [hq] at hle
          exact (Variance.le_elim hle).elim (fun h => nomatch h) (fun h => nomatch h)
        have hwj := hargs _ (List.getElem_mem (show j < τs.length by omega))
        have hwj' := hargs' _ (List.getElem_mem (show j < τs'.length by omega))
        by_cases hcall : T_d.callable[j]? = some true
        case pos =>
          have hj' := hR j (by omega)
          unfold TypeDecl.extAdtMode at hj'
          rw [if_pos hcall] at hj'
          exact ExtSubtypeV.fnptr_pullVE hD hwj hj' hnc F G b' hE
        case neg =>
          have hM : T_d.extAdtMode j ExtSubtypeMode.regular.strict = .regular := by
            unfold TypeDecl.extAdtMode
            rw [if_neg hcall]
            rfl
          exact ih j (by omega) hM ⟨rfl, rfl⟩ hwj hwj' hnc F G b' hE
      have hn : 0 < T_d.constructors.length := by omega
      have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
          (T_d.fieldTypes 0 βs υs []).length = (T_d.ctor 0).fields.length := by
        simp [TypeDecl.fieldTypes]
      obtain ⟨xs, hxs, hQ⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).fields.length)
        (P := fun k x => ∀ hk : k < (T_d.ctor 0).fields.length,
          SnapErasure D Γ₀ F
            (((T_d.ctor 0).fields[k]).substDecl T_d (αs.map LftVar.ofOpt) τs) x ∧
          ExtSubtype D Δ (.ext Γ₀) G .regular x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
        (fun k hk => by
          have hv : WfDeclTy D .covariant T_d ((T_d.ctor 0).fields[k]) :=
            ⟨hD.wfVarianceCond hd _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk),
              hD.ctor_wellFormed hd 0 (List.getElem_mem hk),
              hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk),
              hD.ctor_lftScoped hd 0 hex (List.getElem_mem hk),
              hD.ctor_fnVars hd 0 (List.getElem_mem hk)⟩
          obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDeclExt hD hokC hlftB hsub hargsD
            (he k (by rw [hlf]; exact hk))
            (by simp [TypeDecl.fieldTypes_of_ctorExists_nil hex]) hv
            SnapErasure.subsumed_self G
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      refine ⟨.cons T 0 τs xs, .unfold hd hone hex (by omega) (by rw [hxs, hlf])
        (fun k hk => ?_), consX hlenτ (fun j hj => ?_)
          (by rw [hxs, ← hlen, hlf]) (fun k hk => (hQ k hk (by omega)).2)⟩
      · rw [hlf] at hk
        simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex, List.getElem_map]
        exact (hQ k (by omega) hk).1
      · exact Compat.ofShapeRec (hargs _ (List.getElem_mem hj)).toL
          (hargs' _ (List.getElem_mem _)).toL (hargs _ (List.getElem_mem hj)).closed
          (hargs' _ (List.getElem_mem _)).closed (hR j hj).toShape
  case fnPtr =>
    intro Γ Γ' Γ'' Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf hnf' hγ hΓ' hv₀ hv₁
      hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hm hP _ _
    subst hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    intro F G y' _ hE
    have hv₁' := hv₁
    unfold Value.replaceDead at hv₁'
    obtain ⟨_, _, _, hw₁⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁'
    rw [hw₁] at hE
    rw [hE.inv_fnPtr, ← hw₁]
    exact ⟨_, .refl, .fnPtr (Α := G) hnf hnf' hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen
      hιlive hC hsat hargs hret⟩
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
    subst he₁
    intro F G y' _ hE
    rw [hE.inv_lit]
    exact ⟨_, .refl, .symbolicElim he₀ rfl (by decide)⟩
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ _ _ ih hm hP _ _
    subst he₁ hm
    intro F G y' hc hE
    rw [hE.inv_symbolic]
    obtain ⟨l, hl, hs⟩ := ih rfl hP (Value.WellFormed.lit_iff.mpr trivial)
      (Value.WellFormed.lit_iff.mpr trivial) F G _ hc .refl
    rw [hl.inv_lit] at hs
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    exact ⟨_, .refl, .symbolicSubtype he₀ rfl (by decide) hs⟩
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hm hP hwa hwb
    subst he₀ he₁
    rw [Value.WellFormed.ifThenElse_iff] at hwa hwb
    intro F G y' hc hE
    obtain ⟨u₀, u₁, rfl, h₀, h₁⟩ := hE.inv_ifThenElse
    obtain ⟨x₀, hx₀, hs₀⟩ := ih₀ hm hP hwa.2.1 hwb.2.1 F G _ hc h₀
    obtain ⟨x₁, hx₁, hs₁⟩ := ih₁ hm hP hwa.2.2 hwb.2.2 F G _ hc h₁
    exact ⟨_, .ifThenElse hx₀ hx₁, iteX hs₀ hs₁⟩
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case covariant =>
    intro _ _ _ _ _ ih hm hP hwa hwb _ F G b' hE
    exact ih hm hP hwa hwb F G b' LftCovers.empty hE
  case contravariant =>
    intro _ _ _ _ _ _ _ _ _ _ hq
    exact absurd rfl hq
  case invariant =>
    intro _ _ _ _ _ _ ih _ hm hP hwa hwb _ F G b' hE
    exact ih hm hP hwa hwb F G b' LftCovers.empty hE
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fConsExists => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **Erasure pullback in `ext(Γ)`**: an erasure at `F` of the target of a regular-mode extended
    subtyping derivation with a well-formed source lifts to an erasure of its source at `F`, the
    two being related at `G`, whenever the index is covered by `F ∪ G`. -/
theorem ExtSubtype.erasure_pullback {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A : LftSet} {x y : Value} (h : ExtSubtype D Δ (.ext Γ) A .regular x y)
    (hw : x.WellFormed D Δ) {F G : LftSet} {y' : Value}
    (hc : LftCovers Γ A F G) (hE : SnapErasure D Γ F y y') :
    ∃ x', SnapErasure D Γ F x x' ∧ ExtSubtype D Δ (.ext Γ) G .regular x' y' :=
  h.erasure_pullbackAux hD rfl ⟨rfl, rfl⟩ hw (h.wf_fwd hD hw) F G y' hc hE

/-- **Guided erasure in `ext(Γ)`**: the extended counterpart of `Subtype.guidedErase`
    (SnapErase.lean). A content relaxation `τ ≤_F σ` factors through an erasure `e` of `τ`
    with `e ≤_∅ σ`, and `e` mentions no lifetime `τ` does not. -/
theorem ExtSubtype.guidedErase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {F : LftSet}
    {τ σ : Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) F .regular τ σ) :
    ∃ e, ExtSubtype D Δ (.ext Γ) F .regular τ e ∧ ExtSubtype D Δ (.ext Γ) ∅ .regular e σ ∧
      (∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ') ∧
      e.lifetimes ⊆ τ.lifetimes := by
  obtain ⟨e, he, hs⟩ := h.erasure_pullback hD hw
    (fun a ha => Or.inl (SnapErasure.subsumed_self a ha)) .refl
  exact ⟨e, he.soundExt hD hw, hs, he.allValidLifetimes hD, he.lifetimes_subset⟩


end BorrowCheck.BC

end
