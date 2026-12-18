module

public import BorrowCheck.BL.Spec.HerBudgetLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The budgeted judgements at `LeHf` by strong induction on the budget and induction on BC's derivations: the
    twin of `ForgBudgetSound.lean`, with the frozen halves. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Defs
variable (W A : Type) [Worlds W A] (D : DeclCtx) (G GF : Rel W A BCLeaf Shape) (n : Nat) (Δ : TyVarCtx)

def SubVGH (Γ : LftCtx) : Variance → Ty → Ty → Prop
  | .covariant, τ, τ' => SubGH W A D G GF n Δ Γ ∅ τ τ'
  | .contravariant, τ, τ' => SubGH W A D G GF n Δ Γ ∅ τ' τ
  | .invariant, τ, τ' => SubGH W A D G GF n Δ Γ ∅ τ τ' ∧ SubGH W A D G GF n Δ Γ ∅ τ' τ

end Defs

variable {W A : Type} [Worlds W A] {D : DeclCtx} {G GF : Rel W A BCLeaf Shape}

section AdtN
variable {D : DeclCtx} {G GF : Rel W A BCLeaf Shape} {n : Nat} {Δ : TyVarCtx}

theorem silB_candLeafH {G : Rel W A BCLeaf Shape} : SilB (CandLeafH G) := by
  rintro w x y (⟨-, p⟩ | g) u hu hs
  · exact (p u hu).1 hs
  · exact silent_of_leHf (leHf_mono g hu) hs

theorem holB_candLeafH {G : Rel W A BCLeaf Shape} : HolB (CandLeafH G) := by
  rintro w x y (⟨-, p⟩ | g) u hu hs
  · exact (p u hu).2 hs
  · exact hollow_of_leHf (leHf_mono g hu) hs

/-- What the bounded `Subtype-Adt` asks of an argument pair from `w` on. -/
def ArgSH (D : DeclCtx) (G GF : Rel W A BCLeaf Shape) (n : Nat) (w : W) (x y : Sh A) : Prop :=
  w ⊩ x ≤ʳ y ∧ (∀ k, k ≤ n → ∀ v, w ≤ v → PaysN (UptoO LeHf (CandH D G) v) (dead v) k x y) ∧
    FrH D G GF n w x y ∧ ∀ v, w ≤ v → G v x y ∧ HeadSO LeHf (CandH D G) v x y

def ArgLeafH (D : DeclCtx) (G GF : Rel W A BCLeaf Shape) (n : Nat) (w : W) : Rel W A BCLeaf Shape := fun v x y =>
  w ≤ v ∧ CandLeafH G v x y ∧ ArgSH D G GF n w x y

theorem argSH_of_subGH {Γ : LftCtx} {τ τ' : Ty} (h : SubGH W A D G GF n Δ Γ ∅ τ τ') {ι : Interp A} {w : W}
    (ha : ArgsH W A D G n Δ ι w) (hm : Models ι.lft Γ w) : ArgSH D G GF n w (shareIn ι τ) (shareIn ι τ') :=
  ⟨(h ι w ha hm).1, (h ι w ha hm).2.1, (h ι w ha hm).2.2.1.2, fun v hv => (h ι w ha hm).2.2.2 v hv (by simp)⟩

theorem candLeafH_of_argSH {w v : W} {x y : Sh A} (hv : w ≤ v) (h : ArgSH D G GF n w x y) : CandLeafH G v x y :=
  candLeafH_of_headS (h.2.2.2 v hv).1 (h.2.2.2 v hv).2

variable [Kill W A] [AdtsDecls D] (hD : D.WellFormed)
include hD

/-- **`Subtype-Adt` with budgets**: the argument pairs at the leaves of `Cg`, the dues at every budget by
    `Cg.paysXN`, the heads by the declared fields with their summaries. -/
theorem subGH_adt {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (e₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs)
    (e₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hd : D.HasTypeDecl T T_d) (hlenα : αs.length = αs'.length)
    (hlenτ : τs.length = τs'.length) (hl : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hvg : ∀ j (hj : j < τs.length), SubVGH W A D G GF n Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) {m : SubtypeMode}
    (hder : ∀ j (hj : j < τs.length), SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hw : v₀.WellFormed D Δ) (hw' : v₁.WellFormed D Δ)
    (hGf : ∀ {τ τ' : Ty}, SubtypeM D Δ Γ ∅ .fnptr τ τ' → τ.WellFormed D Δ → InGH W A D G n Δ Γ ∅ τ τ')
    (hGfF : ∀ {τ τ' : Ty}, SubtypeM D Δ Γ ∅ .fnptr τ τ' → τ.WellFormed D Δ → InFH W A D G GF n Δ Γ ∅ τ τ') :
    SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hlenτd : τs.length = T_d.typeVars.length := by
    obtain ⟨⟨T_d₁, hd₁, -, h⟩, -⟩ := Ty.WellFormed.adt_iff.mp hw
    obtain rfl := hd.unique hd₁; exact h.symm
  have hlenτd' : τs'.length = T_d.typeVars.length := hlenτ ▸ hlenτd
  have hfA : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      (q ≠ .contravariant → ArgSH D G GF n w (shareIn ι (F.subst (T_d.substParams αs τs)))
        (shareIn ι (F.subst (T_d.substParams αs' τs')))) ∧
      (q ≠ .covariant → ArgSH D G GF n w (shareIn ι (F.subst (T_d.substParams αs' τs')))
        (shareIn ι (F.subst (T_d.substParams αs τs)))) := fun {q F} hF hfn => by
    have hS := fnInst_sub hD hd hlenα hlenτ hl hder hw hw' hF hfn
    have fi : ∀ {αs : List (Option Lifetime)} {τs : List Ty},
        ∃ n C τs₁ τ, F.subst (T_d.substParams αs τs) = .fnPtr n C τs₁ τ := fun {_ _} => by
      obtain ⟨n, C, fs, f₀, rfl⟩ := hfn
      simp only [Ty.subst]; exact ⟨_, _, _, _, rfl⟩
    have w₁ := adtInst_wf hD hd hw hF.wf
    have w₂ := adtInst_wf hD hd hw' hF.wf
    have go : ∀ {x y : Ty}, SubtypeM D Δ Γ ∅ .fnptr x y → x.WellFormed D Δ →
        (∃ n C τs τ, x = .fnPtr n C τs τ) → (∃ n C τs τ, y = .fnPtr n C τs τ) →
        ArgSH D G GF n w (shareIn ι x) (shareIn ι y) := fun h hx fx fy =>
      argSH_of_subGH (subGH_fnPtr hD fx fy h hx (hGf h hx) (hGfF h hx)) ha hm
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · cases hS with
      | covariant h => exact go h w₁ fi fi
      | invariant h _ => exact go h w₁ fi fi
      | contravariant _ => exact absurd rfl hq
    · cases hS with
      | contravariant h => exact go h w₂ fi fi
      | invariant _ h => exact go h w₂ fi fi
      | covariant _ => exact absurd rfl hq
  have hargs : ∀ j (hj : j < τs.length),
      (T_d.tyVarVariance j ≠ .contravariant → ArgSH D G GF n w (shareIn ι τs[j]) (shareIn ι τs'[j])) ∧
      (T_d.tyVarVariance j ≠ .covariant → ArgSH D G GF n w (shareIn ι τs'[j]) (shareIn ι τs[j])) := by
    intro j hj
    have h := hvg j hj
    revert h
    generalize T_d.tyVarVariance j = q
    intro h
    cases q with
    | covariant => exact ⟨fun _ => argSH_of_subGH h ha hm, fun e => (e rfl).elim⟩
    | contravariant => exact ⟨fun e => (e rfl).elim, fun _ => argSH_of_subGH h ha hm⟩
    | invariant => exact ⟨fun _ => argSH_of_subGH h.1 ha hm, fun _ => argSH_of_subGH h.2 ha hm⟩
  have hs : τs.map ι.shapeOf = τs'.map ι.shapeOf := List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => by
    have hj : j < τs.length := by simpa using h₁
    simp only [List.getElem_map]
    by_cases hv : T_d.tyVarVariance j = .contravariant
    · exact (shapeOf_of_leR ((hargs j hj).2 (by rw [hv]; decide)).1).symm
    · exact shapeOf_of_leR ((hargs j hj).1 hv).1
  have eL : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F →
      shareR (declLft T_d (ι.lft none) (declLfts (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs)))
        (declShp T_d (τs'.map ι.shapeOf)) (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
        (declTy T_d (τs'.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) F =
      shareIn ι (F.subst (T_d.substParams αs τs)) := fun hF => by
    rw [← hs]; exact declTemplate_eq hlenτd hF.wf hF.variance.symbolicIds_eq_empty
  have eR : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F →
      shareR (declLft T_d (ι.lft none) (declLfts (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs')))
        (declShp T_d (τs'.map ι.shapeOf)) (declCk T_d (ι.argSks τs')) (declCa T_d (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs'))
        (declTy T_d (τs'.map ι.shapeOf) (τs'.map (shareIn ι))) (fun _ _ => default) F =
      shareIn ι (F.subst (T_d.substParams αs' τs')) := fun hF =>
    declTemplate_eq hlenτd' hF.wf hF.variance.symbolicIds_eq_empty
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_adt', shareIn_adt', hs] at hin' hinF' ⊢
  have hα : ∀ i (h₁ : i < (αs.map ι.lft).length) (h₂ : i < (αs'.map ι.lft).length),
      AtomV (T_d.lftVariance i) w (αs.map ι.lft)[i] (αs'.map ι.lft)[i] := fun i h₁ h₂ => by
    simpa using atomV_of_lftComp hm (hl i (by simpa using h₁))
  have hp : ∀ {τs : List Ty}, ∀ σ ∈ τs.map (shareIn ι), σ.pinOf = Option.none := fun σ hσ => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ
    exact pinOf_shareIn ι τ
  have hlα' : (αs.map ι.lft).length = (αs'.map ι.lft).length := by simp [hlenα]
  have hlσ : (τs.map (shareIn ι)).length = (τs'.map (shareIn ι)).length := by simp [hlenτ]
  have hsil : SilB (ArgLeafH D G GF n w) := fun v x y h => silB_candLeafH v x y h.2.1
  have hhol : HolB (ArgLeafH D G GF n w) := fun v x y h => holB_candLeafH v x y h.2.1
  have hX : ∀ v x y, Cg D (ArgLeafH D G GF n w) v x y → CandH D G v x y :=
    fun _ _ _ g => .inr (Cg.imp silB_candLeafH holB_candLeafH (fun _ _ h => h.2.1) g)
  have hmono : ∀ v v' x y, v ≤ v' → ArgLeafH D G GF n w v x y → ArgLeafH D G GF n w v' x y := by
    rintro v v' x y hv ⟨hw, -, hA⟩
    exact ⟨hw.trans hv, candLeafH_of_argSH (hw.trans hv) hA, hA⟩
  have hlay : ∀ v x y, ArgLeafH D G GF n w v x y → x.layout = y.layout := fun _ _ _ h => layout_eq_of_leR h.2.2.1
  have hbG : ∀ v x y, ArgLeafH D G GF n w v x y → ∀ u, v ≤ u → x.Gap (dead u) → y.Gap (dead u) := by
    rintro v x y ⟨hv, -, hA⟩ u hu gx
    by_contra gy
    exact ((hA.2.2.2 u (hv.trans hu)).2.summ le_rfl).2.2 gy gx
  have hfL : ∀ v, w ≤ v → ∀ j (h₁ : j < (τs.map (shareIn ι)).length) (h₂ : j < (τs'.map (shareIn ι)).length),
      T_d.tyVarVariance j ≠ .contravariant → Cg D (ArgLeafH D G GF n w) v (τs.map (shareIn ι))[j] (τs'.map (shareIn ι))[j] :=
    fun v hv j h₁ h₂ hq => .base (by
      have hj : j < τs.length := by simpa using h₁
      have hA := (hargs j hj).1 hq
      simp only [List.getElem_map]
      exact ⟨hv, candLeafH_of_argSH hv hA, hA⟩)
  have hbL : ∀ v, w ≤ v → ∀ j (h₁ : j < (τs.map (shareIn ι)).length) (h₂ : j < (τs'.map (shareIn ι)).length),
      T_d.tyVarVariance j ≠ .covariant → Cg D (ArgLeafH D G GF n w) v (τs'.map (shareIn ι))[j] (τs.map (shareIn ι))[j] :=
    fun v hv j h₁ h₂ hq => .base (by
      have hj : j < τs.length := by simpa using h₁
      have hA := (hargs j hj).2 hq
      simp only [List.getElem_map]
      exact ⟨hv, candLeafH_of_argSH hv hA, hA⟩)
  have N := declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)
  have N' := declLfts_app (l := αs'.map ι.lft) (argAtoms_length ι τs')
  have hlα : (declLfts (BCLeaf.args (ι.argSks τs)).argSks (αs.map ι.lft ++ ι.argAtoms τs)).length =
      (declLfts (BCLeaf.args (ι.argSks τs')).argSks (αs'.map ι.lft ++ ι.argAtoms τs')).length := by
    simp only [BCLeaf.argSks]; rw [N.1, N'.1]; exact hlα'
  have hα' : ∀ i (h₁ : i < (declLfts (BCLeaf.args (ι.argSks τs)).argSks (αs.map ι.lft ++ ι.argAtoms τs)).length)
      (h₂ : i < (declLfts (BCLeaf.args (ι.argSks τs')).argSks (αs'.map ι.lft ++ ι.argAtoms τs')).length),
      AtomV (T_d.lftVariance i) w (declLfts (BCLeaf.args (ι.argSks τs)).argSks (αs.map ι.lft ++ ι.argAtoms τs))[i]
        (declLfts (BCLeaf.args (ι.argSks τs')).argSks (αs'.map ι.lft ++ ι.argAtoms τs'))[i] := by
    simp only [BCLeaf.argSks, N.1, N'.1]; exact hα
  have cg : Cg D (ArgLeafH D G GF n w) w
      (.nom (.adt T (τs'.map ι.shapeOf)) (.args (ι.argSks τs)) (ι.lft none :: (αs.map ι.lft ++ ι.argAtoms τs))
        (τs.map (shareIn ι)))
      (.nom (.adt T (τs'.map ι.shapeOf)) (.args (ι.argSks τs')) (ι.lft none :: (αs'.map ι.lft ++ ι.argAtoms τs'))
        (τs'.map (shareIn ι))) :=
    .nomV hd N.2 N'.2 hlα hlσ (fun i h₁ h₂ _ => hα' i h₁ h₂) (hfL w le_rfl) (hbL w le_rfl) hp hp
      (fun q F hF hfn hq => (congrArg₂ (Cg D (ArgLeafH D G GF n w) w) (eL hF) (eR hF)).mpr
        (.base (let A := (hfA hF hfn).1 hq; ⟨le_rfl, candLeafH_of_argSH le_rfl A, A⟩)))
      (fun q F hF hfn hq => (congrArg₂ (Cg D (ArgLeafH D G GF n w) w) (eR hF) (eL hF)).mpr
        (.base (let A := (hfA hF hfn).2 hq; ⟨le_rfl, candLeafH_of_argSH le_rfl A, A⟩)))
  have hR : w ⊩ Share.nom (.adt T (τs'.map ι.shapeOf)) (.args (ι.argSks τs))
        (ι.lft none :: (αs.map ι.lft ++ ι.argAtoms τs)) (τs.map (shareIn ι)) ≤ʳ
      .nom (.adt T (τs'.map ι.shapeOf)) (.args (ι.argSks τs')) (ι.lft none :: (αs'.map ι.lft ++ ι.argAtoms τs'))
        (τs'.map (shareIn ι)) :=
    nom_leR_nom hD hd N.2 N'.2 hlα hlσ hα' (fun j h₁ h₂ hq => by
        simpa using ((hargs j (by simpa using h₁)).1 hq).1)
      (fun j h₁ h₂ hq => by simpa using ((hargs j (by simpa using h₁)).2 hq).1) hp hp
      (fun q F hF hfn hq => (congrArg₂ (fun x y => w ⊩ x ≤ʳ y) (eL hF) (eR hF)).mpr ((hfA hF hfn).1 hq).1)
      (fun q F hF hfn hq => (congrArg₂ (fun x y => w ⊩ x ≤ʳ y) (eR hF) (eL hF)).mpr ((hfA hF hfn).2 hq).1)
  refine ⟨hR, fun k hk v hv _ _ _ _ ho => Cg.paysZN (N := k) hD
    (fun w' v' x y hv' g => .single (.inl ⟨v', le_rfl, hX v' x y (g.future (fun x y g' => hmono _ _ x y hv' g') hv')⟩))
    (fun _ _ => uptoH_refl) hlay
    (fun w' x y h v' hv' k' hk' => h.2.2.2.1 k' (hk'.trans hk) v' (h.1.trans hv')) hv ho le_rfl cg,
    ⟨hinF', Cg.stepFX hD (X := UpSO LeHf (CandH D G)) (Y := UpF D G GF)
      (fun v x y g => ⟨.single (.inl ⟨v, le_rfl, hX v x y g⟩), Cg.layout_eq (hlay v) g, Cg.silent hsil hhol g v le_rfl,
        fun hc gx => hc (Cg.gap hD hsil hhol hbG le_rfl gx g)⟩)
      (fun v x y g => upF_of_candF (Cg.leR hD (fun _ _ _ h => leR_mono h.2.2.1 h.1) hmono g) (Fc.base (.inr (hX v x y g))))
      (fun _ _ => upS_refl) (fun _ _ => upF_refl) hmono (fun _ _ _ h => leR_mono h.2.2.1 h.1)
      (fun _ _ _ h => h.2.2.2.2.1.future h.1)
      (fun x y g v hv k hk u hu _ _ _ _ ho => Cg.paysZN (N := n) hD
        (fun w' v' x y hv' g => .single (.inl ⟨v', le_rfl, hX v' x y (g.future (fun x y g' => hmono _ _ x y hv' g') hv')⟩))
        (fun _ _ => uptoH_refl) hlay
        (fun w' x y h v' hv' k' hk' => h.2.2.2.1 k' hk' v' (h.1.trans hv')) (hv.trans hu) ho hk g) cg⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, fun u hu => ⟨?_, leR_iff.1 hR u (hv.trans hu)⟩⟩⟩
  have hu' : w ≤ u := hv.trans hu
  simp only [Share.hd, List.cons_append, unfoldEx_adt hd]
  exact nomAlts_match ((fieldsVEx (bs := ArgLeafH D G GF n w) hD hd N.2 N'.2 hlα hlσ
    (fun i h₁ h₂ _ => (hα' i h₁ h₂).future hu')
    (hfL u hu') (hbL u hu') hp hp (fun q F hF hfn hq => (congrArg₂ (Cg D (ArgLeafH D G GF n w) u) (eL hF) (eR hF)).mpr
      (.base (let A := (hfA hF hfn).1 hq; ⟨hu', candLeafH_of_argSH hu' A, A⟩)))
    (fun q F hF hfn hq => (congrArg₂ (Cg D (ArgLeafH D G GF n w) u) (eR hF) (eL hF)).mpr
      (.base (let A := (hfA hF hfn).2 hq; ⟨hu', candLeafH_of_argSH hu' A, A⟩)))).imp fun _ _ h => ⟨h.1, h.2.imp fun hm f γs =>
      (f γs).imp fun x y g =>
        ⟨.single (.inl ⟨u, le_rfl, hX u x y g⟩), Cg.layout_eq (hlay u) g, Cg.silent hsil hhol g u le_rfl,
          fun hc gx => hc (Cg.gap hD hsil hhol hbG le_rfl gx g)⟩⟩)

end AdtN

/-- **`Forgettable-Adt` with a budget**: completeness from the forgettable arguments at the owned positions; the dues
    at budget `k + 1` from the declaration's field derivations at budget `k` (the outer hypothesis `OH`), the
    arguments certified by their own derivations (`ForgCert.typed`). -/
theorem forgGH_adt [AdtsDecls D] (hD : D.WellFormed) {n : Nat} {Δ : TyVarCtx}
    (OH : ∀ k, k < n → ∀ (Δ' : TyVarCtx) (Γ' : LftCtx) (φ : Ty), Forgettable D Δ' Γ' ∅ false φ →
      φ.WellFormed D Δ' → ForgGH W A D G k Δ' Γ' ∅ false φ)
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Ty} (e : v = .adt T (αs.map LftVar.ofOpt) τs) (hw : v.WellFormed D Δ) (hd : D.HasTypeDecl T T_d)
    (hlτ : T_d.typeVars.length = τs.length) (hl : AdtLftForgettable D Γ T αs)
    (hder : ∀ j (hj : j < τs.length), T_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (ih : ∀ j (hj : j < τs.length), T_d.varIsForget j = true → ForgGH W A D G n Δ Γ ∅ false τs[j]) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  have hwτ := (Ty.WellFormed.adt_iff.1 hw).2.1
  intro ι w ha hm
  refine ⟨fun v hv => ?_, fun _ u hu _ => ?_⟩
  · cases n with
    | zero => exact fun o ho => absurd ho not_dueN_zero_adt
    | succ k =>
      refine fieldPay_succ_of (R := fun v => UptoO LeHf (CandH D G) v) hD (fun n w x => ArgNH D (fun v => UptoO LeHf (CandH D G) v) n w x)
        (fun _ _ _ h => h.down (Nat.le_succ _)) (fun Δ' Γ' φ ι' w' hφ hwφ hfin' hR' hm' hA v hv =>
        (OH k (Nat.lt_succ_self k) Δ' Γ' φ hφ hwφ ι' w' ⟨hA, hfin', hR'⟩ hm').1 v hv) hd hlτ hl hm ha.2.1 ha.2.2 hwτ
        (fun j hj hf => ?_) v hv
      exact ⟨.typed (hder j hj hf) (hwτ _ (List.getElem_mem hj)) ha.2.1 ha.2.2 hm fun a ha' => (ha.1 a ha').1, fun v hv =>
        ⟨(ih j hj hf ι w ha hm).2 rfl v hv (by simp), (ih j hj hf ι w ha hm).1 v hv⟩⟩
  · have hcp : Cp D u (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) := by
      rw [shareIn_adt']
      refine .nom hd (by simp [hlτ]) (Worlds.dead_mono hu (hm.dead (LftDead.emptyDead rfl))) fun j hj ho => ?_
      have hj' : j < τs.length := by simpa using hj
      obtain ⟨hjU, n', k, υ, hυ, r⟩ := ho
      have hf := OwnedVar.forget hD hd ⟨hjU, n', k, υ, hυ, r.rch⟩
      simp only [List.getElem_map]
      exact .base ((ih j hj' hf ι w ha hm).2 rfl u hu (by simp))
    exact hcp.complete hD

variable [Kill W A] [AdtsDecls D] (hD : D.WellFormed) (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y)
  (hmonoF : ∀ w v x y, w ≤ v → GF w x y → GF v x y) {n : Nat} {Δ : TyVarCtx}
  (hG : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}, SubtypeM D Δ Γ Α m τ τ' → m ≠ .shared →
    τ.WellFormed D Δ → InGH W A D G n Δ Γ Α τ τ')
  (hGF : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}, SubtypeM D Δ Γ Α m τ τ' → m ≠ .shared →
    τ.WellFormed D Δ → InFH W A D G GF n Δ Γ Α τ τ')
  (hT : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {α : Option LftVar} {τ_p τ_c : Ty},
    Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c) → (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ →
    TopGH W A D G n Δ Γ τ_c)
  (OH : ∀ k, k < n → ∀ (Δ' : TyVarCtx) (Γ' : LftCtx) (φ : Ty), Forgettable D Δ' Γ' ∅ false φ →
      φ.WellFormed D Δ' → ForgGH W A D G k Δ' Γ' ∅ false φ) (hfinΔ : Δ.names.Finite)
include hD hmono hmonoF hG hGF hT OH hfinΔ

theorem subGH_sound_wf {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α m τ τ') (hm : m ≠ .shared)
    (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ) : SubGH W A D G GF n Δ Γ Α τ τ' := by
  refine SubtypeM.rec (motive_1 := fun Γ Α m a b _ => m ≠ .shared → a.WellFormed D Δ → b.WellFormed D Δ → SubGH W A D G GF n Δ Γ Α a b)
    (motive_2 := fun Γ m v a b _ => m ≠ .shared → a.WellFormed D Δ → b.WellFormed D Δ → SubVGH W A D G GF n Δ Γ v a b)
    (motive_3 := fun Γ Α inside a _ => a.WellFormed D Δ → ForgGH W A D G n Δ Γ Α inside a)
    ?s_refl ?s_trans ?s_literalValue ?s_mutBorrow ?s_shrBorrow ?s_resBorrow ?s_resBorrowActivate ?s_resBorrowRight ?s_mutLoan ?s_shrLoan ?s_shrLoanSubsumed ?s_resLoan ?s_resLoanActivate ?s_resLoanDeadRight ?s_box ?s_bot ?s_mutBorrowDeadRight ?s_shrBorrowDeadRight ?s_mutLoanDeadLeft ?s_mutLoanRightForget ?s_mutLoanRight ?s_shrLoanDeadLeft ?s_shrLoanRight ?s_tuple ?s_adt ?s_cons ?s_consAdt ?s_adtStruct ?s_fnPtr ?s_symbolicElim ?s_symbolicSubtype ?s_ifThenElse ?s_variants ?s_consVariants ?s_variantsCons ?s_variantsAdt ?s_sharedBot ?s_sharedMutBorrowDeadRight ?s_sharedShrBorrowDeadRight ?s_sharedMutLoanRight ?s_sharedShrLoanLeft ?s_sharedResLoan ?s_sharedResLoanActivate ?v_covariant ?v_contravariant ?v_invariant ?f_subtype ?f_var ?f_box ?f_lit ?f_bot ?f_fnPtr ?f_tuple ?f_mutBorrow ?f_shrBorrow ?f_resBorrow ?f_mutLoan ?f_shrLoan ?f_resLoan ?f_adt ?f_cons ?f_struct ?f_symbolic ?f_ifThenElse ?f_variants h hm hw hw'
  case s_refl =>
    intro _ Α _ _ hm ha hb
    exact subGH_refl (hG .refl hm ha) (hGF (Α := Α) .refl hm ha)
  case s_trans =>
    intro _ _ _ _ _ _ p0 p1 ih0 ih1 hm ha hb
    exact subGH_trans (ih0 (by mode_ns) ha (p0.wf_fwd hD ha)) (ih1 (by mode_ns) (p0.wf_fwd hD ha) hb) (hG (.trans p0 p1) hm ha) (hGF (.trans p0 p1) hm ha)
  case s_literalValue =>
    intro _ _ _ _ _ _ p0 p1 hm ha hb
    exact subGH_literalValue p0 p1 (hG (.literalValue p0 p1) hm ha) (hGF (.literalValue p0 p1) hm ha)
  case s_mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih3 ih4 hm ha hb
    exact subGH_mutBorrow hmono hmonoF p0 p1 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutBorrow p0 p1 p2 p3 p4) hm ha) (hGF (.mutBorrow p0 p1 p2 p3 p4) hm ha)
  case s_shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_shrBorrow p0 p1 p2 (subtype_subR hD hfinΔ p3 (Ty.WellFormed.shrBorrow_iff.1 (p0 ▸ ha)).1) (hG (.shrBorrow p0 p1 p2 p3) hm ha) (hGF (.shrBorrow p0 p1 p2 p3) hm ha)
  case s_resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih4 ih5 hm ha hb
    exact subGH_resBorrow hmono hmonoF p0 p1 p2 p3 (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (ih5 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.resBorrow p0 p1 p2 p3 p4 p5) hm ha) (hGF (.resBorrow p0 p1 p2 p3 p4 p5) hm ha)
  case s_resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 hm ha hb
    exact subGH_resBorrowActivate p0 p1 p3 (hG (.resBorrowActivate p0 p1 p2 p3) hm ha) (hGF (.resBorrowActivate p0 p1 p2 p3) hm ha)
  case s_resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 hm ha hb
    exact subGH_resBorrowRight p0 p1 (hG (.resBorrowRight p0 p1) hm ha) (hGF (.resBorrowRight p0 p1) hm ha)
  case s_mutLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_mutLoan hmono p0 p1 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutLoan p0 p1 p2 p3) hm ha) (hGF (.mutLoan p0 p1 p2 p3) hm ha)
  case s_shrLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_shrLoan p0 p1 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoan p0 p1 p2 p3) hm ha) (hGF (.shrLoan p0 p1 p2 p3) hm ha)
  case s_shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih4 hm ha hb
    exact subGH_shrLoanSubsumed p0 p2 p3 (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoanSubsumed p0 p1 p2 p3 p4) hm ha) (hGF (.shrLoanSubsumed p0 p1 p2 p3 p4) hm ha)
  case s_resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 ih4 ih5 ih6 hm ha hb
    exact subGH_resLoan' hmono hmonoF p0 p1 p2 p3 (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (ih5 (by mode_ns) (by wf_tac) (by wf_tac)) (ih6 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.resLoan p0 p1 p2 p3 p4 p5 p6) hm ha) (hGF (.resLoan p0 p1 p2 p3 p4 p5 p6) hm ha)
  case s_resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 hm ha hb
    refine subGH_resLoanActivate p0 p1 p3 p4 (ih5 ?_) (hT p5 ?_) (hG (.resLoanActivate p0 p1 p2 p3 p4 p5) hm ha) (hGF (.resLoanActivate p0 p1 p2 p3 p4 p5) hm ha) <;>
    · subst p0; have h' := Ty.WellFormed.resLoan_iff.1 ha
      exact Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.1⟩
  case s_resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 hm ha hb
    exact subGH_resLoanDeadRight p0 p1 p3 p5 (hG (.resLoanDeadRight p0 p1 p2 p3 p4 p5) hm ha) (hGF (.resLoanDeadRight p0 p1 p2 p3 p4 p5) hm ha)
  case s_box =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2 hm ha hb
    subst p0 p1; exact subGH_box hmono hmonoF (ih2 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.box rfl rfl p2) hm ha) (hGF (.box rfl rfl p2) hm ha)
  case s_bot =>
    intro _ _ _ _ _ _ p0 p1 p2 p3 ih1 hm ha hb
    exact subGH_bot p0 (ih1 (by wf_tac)) p2 (hG (.bot p0 p1 p2 p3) hm ha) (hGF (.bot p0 p1 p2 p3) hm ha)
  case s_mutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih3 hm ha hb
    exact subGH_mutBorrowDeadRight p0 p2 (ih3 (by wf_tac)) p5 (hG (.mutBorrowDeadRight p0 p1 p2 p3 p4 p5) hm ha) (hGF (.mutBorrowDeadRight p0 p1 p2 p3 p4 p5) hm ha)
  case s_shrBorrowDeadRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih3 hm ha hb
    exact subGH_shrBorrowDeadRight p0 p2 (ih3 (by wf_tac)) p4 (hG (.shrBorrowDeadRight p0 p1 p2 p3 p4) hm ha) (hGF (.shrBorrowDeadRight p0 p1 p2 p3 p4) hm ha)
  case s_mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_mutLoanDeadLeft p0 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutLoanDeadLeft p0 p1 p2 p3) hm ha) (hGF (.mutLoanDeadLeft p0 p1 p2 p3) hm ha)
  case s_mutLoanRightForget =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih2 ih3 hm ha hb
    exact subGH_mutLoanRightForget p0 (ih2 (by mode_ns) (by wf_tac) (by wf_tac)) (ih3 (by wf_tac)) (hG (.mutLoanRightForget p0 p1 p2 p3) hm ha) (hGF (.mutLoanRightForget p0 p1 p2 p3) hm ha)
  case s_mutLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 ih1 hm ha hb
    exact subGH_mutLoanRight p0 (ih1 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutLoanRight p0 p1) hm ha) (hGF (.mutLoanRight p0 p1) hm ha)
  case s_shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_shrLoanDeadLeft p0 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoanDeadLeft p0 p1 p2 p3) hm ha) (hGF (.shrLoanDeadLeft p0 p1 p2 p3) hm ha)
  case s_shrLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 ih1 hm ha hb
    exact subGH_shrLoanRight p0 (ih1 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoanRight p0 p1) hm ha) (hGF (.shrLoanRight p0 p1) hm ha)
  case s_tuple =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_tuple hmono hmonoF p0 p1 p2 (fun i hi => ih3 i hi (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.tuple p0 p1 p2 p3) hm ha) (hGF (.tuple p0 p1 p2 p3) hm ha)
  case s_adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 ih6 hm ha hb
    exact subGH_adt hD p0 p1 p2 p3 p4 p5 (fun j hj => ih6 j hj (adtMode_ne_shared hm) (by wf_tac) (by wf_tac)) (hG (.adt p0 p1 p2 p3 p4 p5 p6) hm ha) (hGF (.adt p0 p1 p2 p3 p4 p5 p6) hm ha) p6 ha hb (fun h hx => hG h (by decide) hx) (fun h hx => hGF h (by decide) hx)
  case s_cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 hm ha hb
    exact subGH_cons hmono hmonoF p0 p1 p2 p3 p4 (fun k hk => ih5 k hk (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.cons p0 p1 p2 p3 p4 p5) hm ha) (hGF (.cons p0 p1 p2 p3 p4 p5) hm ha)
  case s_consAdt =>
    intro _ _ _ _ _ T T_d n αs' τs τs' υs σ p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10 ih10 hm ha hb
    have hG' := hG (.consAdt p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10) hm ha
    have hGF' := hGF (.consAdt p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10) hm ha
    subst p0 p1 p8
    refine subGH_consAdt hmono hmonoF hD rfl rfl p2 p4 p5 p6 p7 hex0 rfl p9 (fun k hk => ih10 k hk (by mode_ns)
      ((Ty.WellFormed.cons_iff.1 ha).2.2 _ (List.getElem_mem hk)) ?_) hG' hGF'
    have hk3 : k < (T_d.fieldTypes n αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types, ← p9] using hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p2 hb k hk3
  case s_adtStruct =>
    intro _ _ _ _ _ T T_d αs τs τs' υs σ p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10 ih10 hm ha hb
    have hG' := hG (.adtStruct p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10) hm ha
    have hGF' := hGF (.adtStruct p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10) hm ha
    subst p0 p1 p8
    refine subGH_adtStruct hmono hmonoF hD rfl rfl p2 p4 hex0 p5 p6 p7 rfl p9 (fun k hk => ih10 k hk (by mode_ns) ?_
      ((Ty.WellFormed.cons_iff.1 hb).2.2 _ (List.getElem_mem hk))) hG' hGF'
    have hk3 : k < (T_d.fieldTypes 0 αs τs).length := by
      simpa [TypeDecl.fieldTypes, Constructor.types, ← p9] using hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p2 ha k hk3
  case s_fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 ih14 ih15 hm ha hb
    exact subGH_fnPtr hD (exists_fnPtr_of_replaceDead p2) (exists_fnPtr_of_replaceDead p3)
      (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) ha
      (hG (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) hm ha) (hGF (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) hm ha)
  case s_symbolicElim =>
    intro _ _ _ _ _ _ _ p0 p1 p2 hm ha hb
    exact subGH_symbolicElim p0 p1 (hG (.symbolicElim p0 p1 p2) hm ha) (hGF (.symbolicElim p0 p1 p2) hm ha)
  case s_symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_symbolicSubtype p0 p1 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.symbolicSubtype p0 p1 p2 p3) hm ha) (hGF (.symbolicSubtype p0 p1 p2 p3) hm ha)
  case s_ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih2 ih3 hm ha hb
    exact subGH_ifThenElse' p0 p1 (ih2 (by mode_ns) (by wf_tac) (by wf_tac)) (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.ifThenElse p0 p1 p2 p3) hm ha) (hGF (.ifThenElse p0 p1 p2 p3) hm ha)
  case s_variants =>
    intro _ _ _ _ _ T T_d τs τs' V V' σ p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ hsubυ hσ
      hlenυ' hcompυ' ih hm ha hb
    have hG' := hG (.variants p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ hsubυ hσ hlenυ' hcompυ') hm ha
    have hGF' := hGF (.variants p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ hsubυ hσ hlenυ' hcompυ') hm ha
    subst p0 p1 hσ
    have hwa : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    have hwb : ∀ m υs', Variants.lookup V' m = some υs' → ∀ k (hk : k < υs'.length), υs'[k].WellFormed D Δ := by
      cases hb with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    exact subGH_variants hmono hmonoF rfl rfl hlenτ hcompτ hsub hlenυ
      (fun m υs υs' ⟨hlu, hlu'⟩ k hk hk' => ih m υs υs' ⟨hlu, hlu'⟩ k hk hk' (by mode_ns)
        (hwa m υs hlu k hk) (hwb m υs' hlu' k hk')) hG' hGF'
  case s_consVariants =>
    intro _ _ _ _ _ T T_d k τs υs V p0 p1 hd hVlen hk hnone hm ha hb
    exact subGH_consVariants p0 p1 hk hnone (hG (.consVariants p0 p1 hd hVlen hk hnone) hm ha)
      (hGF (.consVariants p0 p1 hd hVlen hk hnone) hm ha)
  case s_variantsCons =>
    intro _ _ _ _ _ T T_d k τs τs' υs υs' V p0 p1 hd hVlen hlenτ hcompτ hk hnone hlenυ hsubυ ih hm ha hb
    have hG' := hG (.variantsCons p0 p1 hd hVlen hlenτ hcompτ hk hnone hlenυ hsubυ) hm ha
    have hGF' := hGF (.variantsCons p0 p1 hd hVlen hlenτ hcompτ hk hnone hlenυ hsubυ) hm ha
    subst p0 p1
    have hwa : ∀ i (hi : i < υs.length), υs[i].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw k υs hk | _ => cases ‹_›
    exact subGH_variantsCons hmono hmonoF rfl rfl hlenτ hcompτ hk hnone hlenυ
      (fun i hi => ih i hi (by mode_ns) (hwa i hi) ((Ty.WellFormed.cons_iff.1 hb).2.2 _ (List.getElem_mem (hlenυ ▸ hi)))) hG' hGF'
  case s_variantsAdt =>
    intro _ _ _ _ _ T T_d αs' τs τs' V σ p0 p1 hd hα hlenτ harity hcompτ hVlen hex0 hσ hlenυ hsubυ ih hm ha hb
    have hG' := hG (.variantsAdt p0 p1 hd hα hlenτ harity hcompτ hVlen hex0 hσ hlenυ hsubυ) hm ha
    have hGF' := hGF (.variantsAdt p0 p1 hd hα hlenτ harity hcompτ hVlen hex0 hσ hlenυ hsubυ) hm ha
    subst p0 p1 hσ
    have hwa : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length), υs[i].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    refine subGH_variantsAdt hmono hmonoF hD rfl rfl hd hlenτ harity hcompτ hVlen hex0 rfl hlenυ
      (fun m υs hlu i hi hi' => ih m υs hlu i hi hi' (by mode_ns) (hwa m υs hlu i hi) ?_) hG' hGF'
    have hk3 : i < (T_d.fieldTypes m αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hi'
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD hd hb i hk3
  case s_sharedBot =>
    intro _ _ _ _ _ _ p0 p1 p2 hm ha hb
    exact absurd p0 hm
  case s_sharedMutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 hm ha hb
    exact absurd p0 hm
  case s_sharedShrBorrowDeadRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 hm ha hb
    exact absurd p0 hm
  case s_sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2 hm ha hb
    exact absurd p0 hm
  case s_sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2 hm ha hb
    exact absurd p0 hm
  case s_sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 ih6 ih7 hm ha hb
    exact absurd p0 hm
  case s_sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 hm ha hb
    exact absurd p0 hm
  case v_covariant =>
    intro _ _ _ _ p0 ih0 hm ha hb
    exact ih0 hm (by wf_tac) (by wf_tac)
  case v_contravariant =>
    intro _ _ _ _ p0 ih0 hm ha hb
    exact ih0 hm (by wf_tac) (by wf_tac)
  case v_invariant =>
    intro _ _ _ _ p0 p1 ih0 ih1 hm ha hb
    exact ⟨ih0 hm (by wf_tac) (by wf_tac), ih1 hm (by wf_tac) (by wf_tac)⟩
  case f_subtype =>
    intro _ _ _ _ _ p0 p1 ih0 ih1 ha
    exact forgGH_subtype (ih0 (by mode_ns) ha (p0.wf_fwd hD ha)) (ih1 (p0.wf_fwd hD ha))
  case f_var =>
    intro _ _ _ _ _ p0 p1 ha
    exact forgGH_var p0 p1
  case f_box =>
    intro _ _ _ _ _ p0 p1 ih1 ha
    exact forgGH_box p0 (ih1 (by wf_tac))
  case f_lit =>
    intro _ _ _ _ _ p0 ha
    exact forgGH_lit p0
  case f_bot =>
    intro _ _ _ _ _ p0 ha
    exact forgGH_bot p0
  case f_fnPtr =>
    intro _ _ _ _ _ _ _ _ p0 ha
    exact forgGH_fnPtr p0
  case f_tuple =>
    intro _ _ _ _ _ p0 p1 ih1 ha
    exact forgGH_tuple p0 fun i hi => ih1 i hi (by wf_tac)
  case f_mutBorrow =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih1 ih2 ha
    exact forgGH_mutBorrow p0 (ih1 (by mode_ns) (by wf_tac) (by wf_tac)) (ih2 (by wf_tac))
  case f_shrBorrow =>
    intro _ _ _ _ _ _ p0 ha
    exact forgGH_shrBorrow p0
  case f_resBorrow =>
    intro _ _ _ _ _ _ _ _ p0 p1 ih1 ha
    exact forgGH_resBorrow p0 (ih1 (by
      subst p0; have h' := Ty.WellFormed.resBorrow_iff.1 ha
      exact Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1.symm, h'.2.2.1, h'.2.1, h'.2.2.2.2⟩))
  case f_mutLoan =>
    intro _ _ _ _ _ _ p0 p1 p2 ih1 ha
    exact forgGH_mutLoan p0 (ih1 (by wf_tac)) p2
  case f_shrLoan =>
    intro _ _ _ _ _ _ p0 p1 p2 ih1 ha
    exact forgGH_shrLoan p0 (ih1 (by wf_tac)) p2
  case f_resLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 ih1 ih2 ha
    have h' := Ty.WellFormed.resLoan_iff.1 (p0 ▸ ha)
    have hwb := Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.1⟩
    exact forgGH_resLoan p0 (ih1 hwb) (ih2 (Ty.WellFormed.mutLoan_iff.2 ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.2⟩))
      (hT p1 hwb)
  case f_adt =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 ha
    exact forgGH_adt hD OH p0 ha p1 p3 p4 p5 fun j hj hf => ih5 j hj hf (by wf_tac)
  case f_cons =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 ha
    exact forgGH_cons p0 fun k hk => ih5 k hk (by wf_tac)
  case f_struct =>
    intro _ _ _ _ _ T_d αs τs _ p0 p1 p2 p3 p4 hex0 p5 p6 ih6 ha
    refine forgGH_struct hD p0 p1 p3 p4 hex0 p5 fun k hk => ih6 k hk ?_
    subst p0 p5
    have hk3 : k < (T_d.fieldTypes 0 αs τs).length := by simpa [TypeDecl.fieldTypes, Constructor.types] using hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p1 ha k hk3
  case f_symbolic =>
    intro _ _ _ _ _ _ p0 ha
    exact forgGH_symbolic p0
  case f_ifThenElse =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih1 ih2 ha
    exact forgGH_ifThenElse p0 (ih1 (by wf_tac)) (ih2 (by wf_tac))
  case f_variants =>
    intro _ _ _ _ _ T_d τs V p0 _ _ _ _ _ ih ha
    subst p0
    have hwa : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    exact forgGH_variants rfl fun m υs hlu k hk => ih m υs hlu k hk (hwa m υs hlu k hk)


theorem forgGH_sound {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty} (h : Forgettable D Δ Γ Α inside τ)
    (hw : τ.WellFormed D Δ) : ForgGH W A D G n Δ Γ Α inside τ := by
  refine Forgettable.rec (motive_1 := fun Γ Α m a b _ => m ≠ .shared → a.WellFormed D Δ → b.WellFormed D Δ → SubGH W A D G GF n Δ Γ Α a b)
    (motive_2 := fun Γ m v a b _ => m ≠ .shared → a.WellFormed D Δ → b.WellFormed D Δ → SubVGH W A D G GF n Δ Γ v a b)
    (motive_3 := fun Γ Α inside a _ => a.WellFormed D Δ → ForgGH W A D G n Δ Γ Α inside a)
    ?s_refl ?s_trans ?s_literalValue ?s_mutBorrow ?s_shrBorrow ?s_resBorrow ?s_resBorrowActivate ?s_resBorrowRight ?s_mutLoan ?s_shrLoan ?s_shrLoanSubsumed ?s_resLoan ?s_resLoanActivate ?s_resLoanDeadRight ?s_box ?s_bot ?s_mutBorrowDeadRight ?s_shrBorrowDeadRight ?s_mutLoanDeadLeft ?s_mutLoanRightForget ?s_mutLoanRight ?s_shrLoanDeadLeft ?s_shrLoanRight ?s_tuple ?s_adt ?s_cons ?s_consAdt ?s_adtStruct ?s_fnPtr ?s_symbolicElim ?s_symbolicSubtype ?s_ifThenElse ?s_variants ?s_consVariants ?s_variantsCons ?s_variantsAdt ?s_sharedBot ?s_sharedMutBorrowDeadRight ?s_sharedShrBorrowDeadRight ?s_sharedMutLoanRight ?s_sharedShrLoanLeft ?s_sharedResLoan ?s_sharedResLoanActivate ?v_covariant ?v_contravariant ?v_invariant ?f_subtype ?f_var ?f_box ?f_lit ?f_bot ?f_fnPtr ?f_tuple ?f_mutBorrow ?f_shrBorrow ?f_resBorrow ?f_mutLoan ?f_shrLoan ?f_resLoan ?f_adt ?f_cons ?f_struct ?f_symbolic ?f_ifThenElse ?f_variants h hw
  case s_refl =>
    intro _ Α _ _ hm ha hb
    exact subGH_refl (hG .refl hm ha) (hGF (Α := Α) .refl hm ha)
  case s_trans =>
    intro _ _ _ _ _ _ p0 p1 ih0 ih1 hm ha hb
    exact subGH_trans (ih0 (by mode_ns) ha (p0.wf_fwd hD ha)) (ih1 (by mode_ns) (p0.wf_fwd hD ha) hb) (hG (.trans p0 p1) hm ha) (hGF (.trans p0 p1) hm ha)
  case s_literalValue =>
    intro _ _ _ _ _ _ p0 p1 hm ha hb
    exact subGH_literalValue p0 p1 (hG (.literalValue p0 p1) hm ha) (hGF (.literalValue p0 p1) hm ha)
  case s_mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih3 ih4 hm ha hb
    exact subGH_mutBorrow hmono hmonoF p0 p1 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutBorrow p0 p1 p2 p3 p4) hm ha) (hGF (.mutBorrow p0 p1 p2 p3 p4) hm ha)
  case s_shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_shrBorrow p0 p1 p2 (subtype_subR hD hfinΔ p3 (Ty.WellFormed.shrBorrow_iff.1 (p0 ▸ ha)).1) (hG (.shrBorrow p0 p1 p2 p3) hm ha) (hGF (.shrBorrow p0 p1 p2 p3) hm ha)
  case s_resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih4 ih5 hm ha hb
    exact subGH_resBorrow hmono hmonoF p0 p1 p2 p3 (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (ih5 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.resBorrow p0 p1 p2 p3 p4 p5) hm ha) (hGF (.resBorrow p0 p1 p2 p3 p4 p5) hm ha)
  case s_resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 hm ha hb
    exact subGH_resBorrowActivate p0 p1 p3 (hG (.resBorrowActivate p0 p1 p2 p3) hm ha) (hGF (.resBorrowActivate p0 p1 p2 p3) hm ha)
  case s_resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 hm ha hb
    exact subGH_resBorrowRight p0 p1 (hG (.resBorrowRight p0 p1) hm ha) (hGF (.resBorrowRight p0 p1) hm ha)
  case s_mutLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_mutLoan hmono p0 p1 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutLoan p0 p1 p2 p3) hm ha) (hGF (.mutLoan p0 p1 p2 p3) hm ha)
  case s_shrLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_shrLoan p0 p1 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoan p0 p1 p2 p3) hm ha) (hGF (.shrLoan p0 p1 p2 p3) hm ha)
  case s_shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih4 hm ha hb
    exact subGH_shrLoanSubsumed p0 p2 p3 (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoanSubsumed p0 p1 p2 p3 p4) hm ha) (hGF (.shrLoanSubsumed p0 p1 p2 p3 p4) hm ha)
  case s_resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 ih4 ih5 ih6 hm ha hb
    exact subGH_resLoan' hmono hmonoF p0 p1 p2 p3 (ih4 (by mode_ns) (by wf_tac) (by wf_tac)) (ih5 (by mode_ns) (by wf_tac) (by wf_tac)) (ih6 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.resLoan p0 p1 p2 p3 p4 p5 p6) hm ha) (hGF (.resLoan p0 p1 p2 p3 p4 p5 p6) hm ha)
  case s_resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 hm ha hb
    refine subGH_resLoanActivate p0 p1 p3 p4 (ih5 ?_) (hT p5 ?_) (hG (.resLoanActivate p0 p1 p2 p3 p4 p5) hm ha) (hGF (.resLoanActivate p0 p1 p2 p3 p4 p5) hm ha) <;>
    · subst p0; have h' := Ty.WellFormed.resLoan_iff.1 ha
      exact Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.1⟩
  case s_resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 hm ha hb
    exact subGH_resLoanDeadRight p0 p1 p3 p5 (hG (.resLoanDeadRight p0 p1 p2 p3 p4 p5) hm ha) (hGF (.resLoanDeadRight p0 p1 p2 p3 p4 p5) hm ha)
  case s_box =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2 hm ha hb
    subst p0 p1; exact subGH_box hmono hmonoF (ih2 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.box rfl rfl p2) hm ha) (hGF (.box rfl rfl p2) hm ha)
  case s_bot =>
    intro _ _ _ _ _ _ p0 p1 p2 p3 ih1 hm ha hb
    exact subGH_bot p0 (ih1 (by wf_tac)) p2 (hG (.bot p0 p1 p2 p3) hm ha) (hGF (.bot p0 p1 p2 p3) hm ha)
  case s_mutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih3 hm ha hb
    exact subGH_mutBorrowDeadRight p0 p2 (ih3 (by wf_tac)) p5 (hG (.mutBorrowDeadRight p0 p1 p2 p3 p4 p5) hm ha) (hGF (.mutBorrowDeadRight p0 p1 p2 p3 p4 p5) hm ha)
  case s_shrBorrowDeadRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih3 hm ha hb
    exact subGH_shrBorrowDeadRight p0 p2 (ih3 (by wf_tac)) p4 (hG (.shrBorrowDeadRight p0 p1 p2 p3 p4) hm ha) (hGF (.shrBorrowDeadRight p0 p1 p2 p3 p4) hm ha)
  case s_mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_mutLoanDeadLeft p0 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutLoanDeadLeft p0 p1 p2 p3) hm ha) (hGF (.mutLoanDeadLeft p0 p1 p2 p3) hm ha)
  case s_mutLoanRightForget =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih2 ih3 hm ha hb
    exact subGH_mutLoanRightForget p0 (ih2 (by mode_ns) (by wf_tac) (by wf_tac)) (ih3 (by wf_tac)) (hG (.mutLoanRightForget p0 p1 p2 p3) hm ha) (hGF (.mutLoanRightForget p0 p1 p2 p3) hm ha)
  case s_mutLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 ih1 hm ha hb
    exact subGH_mutLoanRight p0 (ih1 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.mutLoanRight p0 p1) hm ha) (hGF (.mutLoanRight p0 p1) hm ha)
  case s_shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_shrLoanDeadLeft p0 p2 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoanDeadLeft p0 p1 p2 p3) hm ha) (hGF (.shrLoanDeadLeft p0 p1 p2 p3) hm ha)
  case s_shrLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 ih1 hm ha hb
    exact subGH_shrLoanRight p0 (ih1 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.shrLoanRight p0 p1) hm ha) (hGF (.shrLoanRight p0 p1) hm ha)
  case s_tuple =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_tuple hmono hmonoF p0 p1 p2 (fun i hi => ih3 i hi (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.tuple p0 p1 p2 p3) hm ha) (hGF (.tuple p0 p1 p2 p3) hm ha)
  case s_adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 ih6 hm ha hb
    exact subGH_adt hD p0 p1 p2 p3 p4 p5 (fun j hj => ih6 j hj (adtMode_ne_shared hm) (by wf_tac) (by wf_tac)) (hG (.adt p0 p1 p2 p3 p4 p5 p6) hm ha) (hGF (.adt p0 p1 p2 p3 p4 p5 p6) hm ha) p6 ha hb (fun h hx => hG h (by decide) hx) (fun h hx => hGF h (by decide) hx)
  case s_cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 hm ha hb
    exact subGH_cons hmono hmonoF p0 p1 p2 p3 p4 (fun k hk => ih5 k hk (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.cons p0 p1 p2 p3 p4 p5) hm ha) (hGF (.cons p0 p1 p2 p3 p4 p5) hm ha)
  case s_consAdt =>
    intro _ _ _ _ _ T T_d n αs' τs τs' υs σ p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10 ih10 hm ha hb
    have hG' := hG (.consAdt p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10) hm ha
    have hGF' := hGF (.consAdt p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10) hm ha
    subst p0 p1 p8
    refine subGH_consAdt hmono hmonoF hD rfl rfl p2 p4 p5 p6 p7 hex0 rfl p9 (fun k hk => ih10 k hk (by mode_ns)
      ((Ty.WellFormed.cons_iff.1 ha).2.2 _ (List.getElem_mem hk)) ?_) hG' hGF'
    have hk3 : k < (T_d.fieldTypes n αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types, ← p9] using hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p2 hb k hk3
  case s_adtStruct =>
    intro _ _ _ _ _ T T_d αs τs τs' υs σ p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10 ih10 hm ha hb
    have hG' := hG (.adtStruct p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10) hm ha
    have hGF' := hGF (.adtStruct p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10) hm ha
    subst p0 p1 p8
    refine subGH_adtStruct hmono hmonoF hD rfl rfl p2 p4 hex0 p5 p6 p7 rfl p9 (fun k hk => ih10 k hk (by mode_ns) ?_
      ((Ty.WellFormed.cons_iff.1 hb).2.2 _ (List.getElem_mem hk))) hG' hGF'
    have hk3 : k < (T_d.fieldTypes 0 αs τs).length := by
      simpa [TypeDecl.fieldTypes, Constructor.types, ← p9] using hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p2 ha k hk3
  case s_fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 ih14 ih15 hm ha hb
    exact subGH_fnPtr hD (exists_fnPtr_of_replaceDead p2) (exists_fnPtr_of_replaceDead p3)
      (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) ha
      (hG (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) hm ha) (hGF (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) hm ha)
  case s_symbolicElim =>
    intro _ _ _ _ _ _ _ p0 p1 p2 hm ha hb
    exact subGH_symbolicElim p0 p1 (hG (.symbolicElim p0 p1 p2) hm ha) (hGF (.symbolicElim p0 p1 p2) hm ha)
  case s_symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3 hm ha hb
    exact subGH_symbolicSubtype p0 p1 (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.symbolicSubtype p0 p1 p2 p3) hm ha) (hGF (.symbolicSubtype p0 p1 p2 p3) hm ha)
  case s_ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih2 ih3 hm ha hb
    exact subGH_ifThenElse' p0 p1 (ih2 (by mode_ns) (by wf_tac) (by wf_tac)) (ih3 (by mode_ns) (by wf_tac) (by wf_tac)) (hG (.ifThenElse p0 p1 p2 p3) hm ha) (hGF (.ifThenElse p0 p1 p2 p3) hm ha)
  case s_variants =>
    intro _ _ _ _ _ T T_d τs τs' V V' σ p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ hsubυ hσ
      hlenυ' hcompυ' ih hm ha hb
    have hG' := hG (.variants p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ hsubυ hσ hlenυ' hcompυ') hm ha
    have hGF' := hGF (.variants p0 p1 hd hlenτ harity hcompτ hVlen hV'len hsub hlenυ hsubυ hσ hlenυ' hcompυ') hm ha
    subst p0 p1 hσ
    have hwa : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    have hwb : ∀ m υs', Variants.lookup V' m = some υs' → ∀ k (hk : k < υs'.length), υs'[k].WellFormed D Δ := by
      cases hb with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    exact subGH_variants hmono hmonoF rfl rfl hlenτ hcompτ hsub hlenυ
      (fun m υs υs' ⟨hlu, hlu'⟩ k hk hk' => ih m υs υs' ⟨hlu, hlu'⟩ k hk hk' (by mode_ns)
        (hwa m υs hlu k hk) (hwb m υs' hlu' k hk')) hG' hGF'
  case s_consVariants =>
    intro _ _ _ _ _ T T_d k τs υs V p0 p1 hd hVlen hk hnone hm ha hb
    exact subGH_consVariants p0 p1 hk hnone (hG (.consVariants p0 p1 hd hVlen hk hnone) hm ha)
      (hGF (.consVariants p0 p1 hd hVlen hk hnone) hm ha)
  case s_variantsCons =>
    intro _ _ _ _ _ T T_d k τs τs' υs υs' V p0 p1 hd hVlen hlenτ hcompτ hk hnone hlenυ hsubυ ih hm ha hb
    have hG' := hG (.variantsCons p0 p1 hd hVlen hlenτ hcompτ hk hnone hlenυ hsubυ) hm ha
    have hGF' := hGF (.variantsCons p0 p1 hd hVlen hlenτ hcompτ hk hnone hlenυ hsubυ) hm ha
    subst p0 p1
    have hwa : ∀ i (hi : i < υs.length), υs[i].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw k υs hk | _ => cases ‹_›
    exact subGH_variantsCons hmono hmonoF rfl rfl hlenτ hcompτ hk hnone hlenυ
      (fun i hi => ih i hi (by mode_ns) (hwa i hi) ((Ty.WellFormed.cons_iff.1 hb).2.2 _ (List.getElem_mem (hlenυ ▸ hi)))) hG' hGF'
  case s_variantsAdt =>
    intro _ _ _ _ _ T T_d αs' τs τs' V σ p0 p1 hd hα hlenτ harity hcompτ hVlen hex0 hσ hlenυ hsubυ ih hm ha hb
    have hG' := hG (.variantsAdt p0 p1 hd hα hlenτ harity hcompτ hVlen hex0 hσ hlenυ hsubυ) hm ha
    have hGF' := hGF (.variantsAdt p0 p1 hd hα hlenτ harity hcompτ hVlen hex0 hσ hlenυ hsubυ) hm ha
    subst p0 p1 hσ
    have hwa : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length), υs[i].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    refine subGH_variantsAdt hmono hmonoF hD rfl rfl hd hlenτ harity hcompτ hVlen hex0 rfl hlenυ
      (fun m υs hlu i hi hi' => ih m υs hlu i hi hi' (by mode_ns) (hwa m υs hlu i hi) ?_) hG' hGF'
    have hk3 : i < (T_d.fieldTypes m αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hi'
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD hd hb i hk3
  case s_sharedBot =>
    intro _ _ _ _ _ _ p0 p1 p2 hm ha hb
    exact absurd p0 hm
  case s_sharedMutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 hm ha hb
    exact absurd p0 hm
  case s_sharedShrBorrowDeadRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 hm ha hb
    exact absurd p0 hm
  case s_sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2 hm ha hb
    exact absurd p0 hm
  case s_sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2 hm ha hb
    exact absurd p0 hm
  case s_sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 ih6 ih7 hm ha hb
    exact absurd p0 hm
  case s_sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 hm ha hb
    exact absurd p0 hm
  case v_covariant =>
    intro _ _ _ _ p0 ih0 hm ha hb
    exact ih0 hm (by wf_tac) (by wf_tac)
  case v_contravariant =>
    intro _ _ _ _ p0 ih0 hm ha hb
    exact ih0 hm (by wf_tac) (by wf_tac)
  case v_invariant =>
    intro _ _ _ _ p0 p1 ih0 ih1 hm ha hb
    exact ⟨ih0 hm (by wf_tac) (by wf_tac), ih1 hm (by wf_tac) (by wf_tac)⟩
  case f_subtype =>
    intro _ _ _ _ _ p0 p1 ih0 ih1 ha
    exact forgGH_subtype (ih0 (by mode_ns) ha (p0.wf_fwd hD ha)) (ih1 (p0.wf_fwd hD ha))
  case f_var =>
    intro _ _ _ _ _ p0 p1 ha
    exact forgGH_var p0 p1
  case f_box =>
    intro _ _ _ _ _ p0 p1 ih1 ha
    exact forgGH_box p0 (ih1 (by wf_tac))
  case f_lit =>
    intro _ _ _ _ _ p0 ha
    exact forgGH_lit p0
  case f_bot =>
    intro _ _ _ _ _ p0 ha
    exact forgGH_bot p0
  case f_fnPtr =>
    intro _ _ _ _ _ _ _ _ p0 ha
    exact forgGH_fnPtr p0
  case f_tuple =>
    intro _ _ _ _ _ p0 p1 ih1 ha
    exact forgGH_tuple p0 fun i hi => ih1 i hi (by wf_tac)
  case f_mutBorrow =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih1 ih2 ha
    exact forgGH_mutBorrow p0 (ih1 (by mode_ns) (by wf_tac) (by wf_tac)) (ih2 (by wf_tac))
  case f_shrBorrow =>
    intro _ _ _ _ _ _ p0 ha
    exact forgGH_shrBorrow p0
  case f_resBorrow =>
    intro _ _ _ _ _ _ _ _ p0 p1 ih1 ha
    exact forgGH_resBorrow p0 (ih1 (by
      subst p0; have h' := Ty.WellFormed.resBorrow_iff.1 ha
      exact Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1.symm, h'.2.2.1, h'.2.1, h'.2.2.2.2⟩))
  case f_mutLoan =>
    intro _ _ _ _ _ _ p0 p1 p2 ih1 ha
    exact forgGH_mutLoan p0 (ih1 (by wf_tac)) p2
  case f_shrLoan =>
    intro _ _ _ _ _ _ p0 p1 p2 ih1 ha
    exact forgGH_shrLoan p0 (ih1 (by wf_tac)) p2
  case f_resLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 ih1 ih2 ha
    have h' := Ty.WellFormed.resLoan_iff.1 (p0 ▸ ha)
    have hwb := Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.1⟩
    exact forgGH_resLoan p0 (ih1 hwb) (ih2 (Ty.WellFormed.mutLoan_iff.2 ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.2⟩))
      (hT p1 hwb)
  case f_adt =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 ha
    exact forgGH_adt hD OH p0 ha p1 p3 p4 p5 fun j hj hf => ih5 j hj hf (by wf_tac)
  case f_cons =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5 ha
    exact forgGH_cons p0 fun k hk => ih5 k hk (by wf_tac)
  case f_struct =>
    intro _ _ _ _ _ T_d αs τs _ p0 p1 p2 p3 p4 hex0 p5 p6 ih6 ha
    refine forgGH_struct hD p0 p1 p3 p4 hex0 p5 fun k hk => ih6 k hk ?_
    subst p0 p5
    have hk3 : k < (T_d.fieldTypes 0 αs τs).length := by simpa [TypeDecl.fieldTypes, Constructor.types] using hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p1 ha k hk3
  case f_symbolic =>
    intro _ _ _ _ _ _ p0 ha
    exact forgGH_symbolic p0
  case f_ifThenElse =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih1 ih2 ha
    exact forgGH_ifThenElse p0 (ih1 (by wf_tac)) (ih2 (by wf_tac))
  case f_variants =>
    intro _ _ _ _ _ T_d τs V p0 _ _ _ _ _ ih ha
    subst p0
    have hwa : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    exact forgGH_variants rfl fun m υs hlu k hk => ih m υs hlu k hk (hwa m υs hlu k hk)


theorem subGH_sound {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α m τ τ') (hm : m ≠ .shared)
    (hw : τ.WellFormed D Δ) : SubGH W A D G GF n Δ Γ Α τ τ' :=
  subGH_sound_wf hD hmono hmonoF hG hGF hT OH hfinΔ h hm hw (h.wf_fwd hD hw)

end BorrowCheck.BL.Sound
