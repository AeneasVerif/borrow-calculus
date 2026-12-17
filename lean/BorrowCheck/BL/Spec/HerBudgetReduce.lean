module

public import BorrowCheck.BL.Spec.HerBudgetSound
public import BorrowCheck.BL.Spec.ForgBudgetReduce

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The reduction at `LeHf`: the owner's and the frozen candidates are in `LeHf` and `LeF LeHf` by the coinduction up
    to `LeHf` (`candH_le`); the candidate of derivation pairs (`DerivPairH`, `SubPairF`) satisfies its hypotheses by the
    budgeted judgements at every budget. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Cand
variable {W A : Type} [Worlds W A] {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {G GF : Rel W A BCLeaf Shape}
  (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) (hmonoF : ∀ w v x y, w ≤ v → GF w x y → GF v x y)
  (hFr : ∀ w x y, GF w x y → w ⊩ x ≤ʳ y)
  (hH : ∀ w x y, G w x y → HeadSO LeHf (CandH D G) w x y)
  (hFz : ∀ w x y, G w x y → ∀ n, FrH D G GF n w x y)
  (hGFs : ∀ w x y, GF w x y → ∀ n, FrH D G GF n w x y)
  (hP : Unfolds (UptoO LeHf (CandH D G)) → ∀ w x y, G w x y → PayCl (UptoO LeHf (CandH D G)) w x y)
include hD hmono hmonoF hFr hH hFz hGFs hP

/-- **The candidates are in the order** at `LeHf`. -/
theorem candH_le :
    (∀ w x y, UptoO LeHf (CandH D G) w x y → w ⊩ x ≤ₕ y) ∧
      (∀ w x y, UptoO (LeF LeHf) (CandF D G GF) w x y → LeF LeHf w x y) := by
  have frm : ∀ {w : W} {x y : Sh A}, (∀ n, FrH D G GF n w x y) →
      StepF (UptoO LeHf (CandH D G)) (UptoO (LeF LeHf) (CandF D G GF)) w x y :=
    fun h => StepFQ.mono (fun _ _ _ g => PayCl.of_paysN fun u hu k => g k k le_rfl u hu) (fun _ _ _ g => g.1)
      (fun _ _ _ g => g.1) _ _ _ (StepFQ.limit h)
  have lmono : ∀ w v x y, w ≤ v → CandLeafH G w x y → CandLeafH G v x y := by
    rintro w v x y hv (⟨g, p⟩ | g)
    · exact .inl ⟨hmono w v x y hv g, fun u hu => p u (hv.trans hu)⟩
    · exact .inr (leHf_mono g hv)
  have lR : ∀ w x y, CandLeafH G w x y → w ⊩ x ≤ʳ y := by
    rintro w x y (⟨g, -⟩ | g)
    · exact (hH w x y g).leR
    · exact leHf_leR g
  have lay : ∀ w x y, CandLeafH G w x y → x.layout = y.layout := fun w x y g => layout_eq_of_leR (lR w x y g)
  have cmono : ∀ w v x y, w ≤ v → CandH D G w x y → CandH D G v x y := by
    rintro w v x y hv (g | g)
    · exact .inl (hmono w v x y hv g)
    · exact .inr (g.future (fun x y g' => lmono _ _ x y hv g') hv)
  have cR : ∀ w x y, CandH D G w x y → w ⊩ x ≤ʳ y := by
    rintro w x y (g | g)
    · exact (hH w x y g).leR
    · exact Cg.leR hD lR lmono g
  have leaves : ∀ w x y, (GF w x y ∨ CandH D G w x y) → w ⊩ x ≤ʳ y := by
    rintro w x y (g | g)
    · exact hFr w x y g
    · exact cR w x y g
  have lmonoF : ∀ w v x y, w ≤ v → (GF w x y ∨ CandH D G w x y) → (GF v x y ∨ CandH D G v x y) := by
    rintro w v x y hv (g | g)
    · exact .inl (hmonoF w v x y hv g)
    · exact .inr (cmono w v x y hv g)
  have iX : ∀ w x y, Cg D (CandLeafH G) w x y → UptoO LeHf (CandH D G) w x y :=
    fun w x y g => .single (.inl ⟨w, le_rfl, .inr g⟩)
  have iY : ∀ w x y, Cg D (CandLeafH G) w x y → UptoO (LeF LeHf) (CandF D G GF) w x y :=
    fun w x y g => .single (.inl ⟨w, le_rfl, Fc.base (.inr (.inr g))⟩)
  have rX : ∀ (w : W) (x : Sh A), UptoO LeHf (CandH D G) w x x := fun _ _ => .single (.inr (leHf_refl _ _))
  have rY : ∀ (w : W) (x : Sh A), UptoO (LeF LeHf) (CandF D G GF) w x x :=
    fun _ _ => .single (.inr (leHf_leF (leHf_refl _ _)))
  have lF : ∀ w x y, CandLeafH G w x y →
      StepF (UptoO LeHf (CandH D G)) (UptoO (LeF LeHf) (CandF D G GF)) w x y := by
    rintro w x y (⟨g, -⟩ | g)
    · exact frm (hFz w x y g)
    · exact stepF_of_leF (fun _ _ _ g => PayCl.mono (fun _ _ _ g => .single (.inr g)) g) (fun _ _ _ g => .single (.inr g))
        (fun _ _ _ g => .single (.inr g)) (leHf_leF g)
  have lH : ∀ w x y, CandLeafH G w x y → HeadStep (UptoO LeHf (CandH D G)) w x y := by
    rintro w x y (⟨g, -⟩ | g)
    · exact (hH w x y g).toHeadStep
    · exact fun v hv => ⟨Head.match_mono (fun _ _ _ g => .single (.inr g)) ((leHf_iff.1 g).1 v hv).1,
        leR_iff.1 (leHf_leR g) v hv⟩
  have lP : Unfolds (UptoO LeHf (CandH D G)) → ∀ w x y, CandLeafH G w x y → PayCl (UptoO LeHf (CandH D G)) w x y := by
    rintro hU w x y (⟨g, -⟩ | g)
    · exact hP hU w x y g
    · exact (leHf_iff.1 g).2.mono fun _ _ _ g => .single (.inr g)
  have cP : Unfolds (UptoO LeHf (CandH D G)) → ∀ w x y, Cg D (CandLeafH G) w x y →
      PayCl (UptoO LeHf (CandH D G)) w x y := fun hU w x y g =>
    PayCl.of_paysN fun v hv n π k C P hm =>
      Cg.paysZN hD (fun w' v' x y hv' g' => iX v' x y (g'.future (fun x y g'' => lmono _ _ x y hv' g'') hv'))
        rX lay (N := n) (fun w' x y g' v' hv' k' _ => (lP hU w' x y g').paysN hv' k') hv hm le_rfl g
  have cF : Unfolds (UptoO LeHf (CandH D G)) → ∀ w x y, CandH D G w x y →
      StepF (UptoO LeHf (CandH D G)) (UptoO (LeF LeHf) (CandF D G GF)) w x y := by
    rintro hU w x y (g | g)
    · exact frm (hFz w x y g)
    · exact Cg.stepFX hD iX iY rX rY lmono lR lF (fun x y g v hv => (cP hU _ x y g).future hv) g
  refine leHf_coind_upto (fun w x y g => Fc.leR leaves g) (fun w x y g v hv => ?_) (fun hU w x y g v hv => ?_)
    (fun hU w x y g => ?_) (fun hU w x y g => ?_)
  · rcases g with g | g
    · exact ⟨Head.match_mono (fun _ _ _ g => g.1) ((hH w x y g) v hv).1, ((hH w x y g) v hv).2⟩
    · exact ⟨g.matchY hD iX rX lmono lay lH v hv, leR_iff.1 (Cg.leR hD lR lmono g) v hv⟩
  · rcases g with g | g
    · exact frm (hFz w x y g) v hv
    · exact Cg.stepFX hD iX iY rX rY lmono lR lF (fun x y g v hv => (cP hU _ x y g).future hv) g v hv
  · rcases g with g | g
    · exact hP hU w x y g
    · exact cP hU w x y g
  · exact Fc.stepF (fun _ _ _ g => g.1) (fun u x y g => .single (.inl ⟨u, le_rfl, g⟩)) leaves lmonoF
      (fun w x y g => g.elim (fun g => frm (hGFs w x y g)) (cF hU w x y)) rX rY g

end Cand


section Pairs
variable (W A : Type) [Worlds W A] (D : DeclCtx)

/-- The owner's derivation pairs: a regular subtyping derivation read at certified arguments, at a world where its
    enclosing shared loans are dead. -/
def SubPairH : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) (ι : Interp A) (w : W),
    SubtypeM D Δ Γ Α m τ τ' ∧ m ≠ .shared ∧ τ.WellFormed D Δ ∧ Δ.names.Finite ∧ ReadsOn ι.args ∧
    (∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ (∀ γ ∈ Α, dead v (ι.lft γ)) ∧ x = shareIn ι τ ∧ y = shareIn ι τ'

/-- The frozen derivation pairs: the same, at every later world. -/
def SubPairF : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) (ι : Interp A) (w : W),
    SubtypeM D Δ Γ Α m τ τ' ∧ m ≠ .shared ∧ τ.WellFormed D Δ ∧ Δ.names.Finite ∧ ReadsOn ι.args ∧
    (∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ x = shareIn ι τ ∧ y = shareIn ι τ'

def DropPairH : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ : Ty) (ι : Interp A) (w : W),
    Forgettable D Δ Γ Α false τ ∧ τ.WellFormed D Δ ∧ Δ.names.Finite ∧ ReadsOn ι.args ∧
    (∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ (∀ γ ∈ Α, dead v (ι.lft γ)) ∧ x = shareIn ι τ ∧ y = .empty x.layout

def TopPairH : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (α : Option LftVar) (τ_p τ_c : Ty) (ι : Interp A)
    (w : W), Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c) ∧ (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ ∧
    Δ.names.Finite ∧ ReadsOn ι.args ∧ (∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ x = shareIn ι τ_c ∧ y = .none x.layout

def DerivPairH : Rel W A BCLeaf Shape := fun v x y =>
  SubPairH W A D v x y ∨ DropPairH W A D v x y ∨ TopPairH W A D v x y

end Pairs

section Reduce
variable {W A : Type} [Worlds W A] [Kill W A] {D : DeclCtx}

theorem derivPairH_mono {w v : W} {x y : Sh A} (hv : w ≤ v) (h : DerivPairH W A D w x y) :
    DerivPairH W A D v x y := by
  rcases h with ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
    ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
    ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w₀, h1, q1, q2, q3, h2, h3, hw, rfl, rfl⟩
  · exact .inl ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw.trans hv,
      fun γ hγ => Worlds.dead_mono hv (hΑ γ hγ), rfl, rfl⟩
  · exact .inr (.inl ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw.trans hv,
      fun γ hγ => Worlds.dead_mono hv (hΑ γ hγ), rfl, rfl⟩)
  · exact .inr (.inr ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w₀, h1, q1, q2, q3, h2, h3, hw.trans hv, rfl, rfl⟩)

theorem subPairF_mono {w v : W} {x y : Sh A} (hv : w ≤ v) (h : SubPairF W A D w x y) : SubPairF W A D v x y := by
  obtain ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, rfl, rfl⟩ := h
  exact ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw.trans hv, rfl, rfl⟩

theorem inGH_derivPairH {n : Nat} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') (h0 : m ≠ .shared) (hw : τ.WellFormed D Δ) :
    InGH W A D (DerivPairH W A D) n Δ Γ Α τ τ' :=
  fun ι w ha hm v hv hΑ => .inl ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, ha.2.1, ha.2.2, fun a h' => (ha.1 a h').1, hm, hv,
    hΑ, rfl, rfl⟩

theorem inFH_subPairF {G : Rel W A BCLeaf Shape} {n : Nat} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α m τ τ') (h0 : m ≠ .shared) (hw : τ.WellFormed D Δ) :
    InFH W A D G (SubPairF W A D) n Δ Γ Α τ τ' :=
  fun ι w ha hm => ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, ha.2.1, ha.2.2, fun a h' => (ha.1 a h').1, hm, le_rfl, rfl, rfl⟩

theorem topGH_derivPairH {n : Nat} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {α : Option LftVar}
    {τ_p τ_c : Ty} (h : Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c))
    (hw : (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ) : TopGH W A D (DerivPairH W A D) n Δ Γ τ_c :=
  fun ι w ha hm v hv => .inr (.inr ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w, h, hw, ha.2.1, ha.2.2,
    fun a h' => (ha.1 a h').1, hm, hv, rfl, rfl⟩)

variable [AdtsDecls D] (hD : D.WellFormed)
include hD

/-- **Forgetting at every budget** at `LeHf`. -/
theorem forgGH_all (n : Nat) : ∀ (Δ : TyVarCtx), Δ.names.Finite → ∀ (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty),
    Forgettable D Δ Γ Α inside τ → τ.WellFormed D Δ → ForgGH W A D (DerivPairH W A D) n Δ Γ Α inside τ := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro Δ hfin Γ Α inside τ h hw
    exact forgGH_sound (G := DerivPairH W A D) (GF := SubPairF W A D) hD (fun _ _ _ _ hv g => derivPairH_mono hv g)
      (fun _ _ _ _ hv g => subPairF_mono hv g) (fun h h0 hw => inGH_derivPairH h h0 hw)
      (fun h h0 hw => inFH_subPairF h h0 hw) (fun h hw => topGH_derivPairH h hw)
      (fun k hk Δ' Γ' φ hφ hwφ ι w ha hm => IH k hk Δ' ha.2.1 Γ' ∅ false φ hφ hwφ ι w ha hm) hfin h hw

/-- **Subtyping at every budget** at `LeHf`. -/
theorem subGH_all (n : Nat) {Δ : TyVarCtx} (hfin : Δ.names.Finite) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ τ' : Ty} (h : SubtypeM D Δ Γ Α m τ τ') (h0 : m ≠ .shared) (hw : τ.WellFormed D Δ) :
    SubGH W A D (DerivPairH W A D) (SubPairF W A D) n Δ Γ Α τ τ' :=
  subGH_sound (G := DerivPairH W A D) (GF := SubPairF W A D) hD (fun _ _ _ _ hv g => derivPairH_mono hv g)
    (fun _ _ _ _ hv g => subPairF_mono hv g) (fun h h0 hw => inGH_derivPairH h h0 hw)
    (fun h h0 hw => inFH_subPairF h h0 hw) (fun h hw => topGH_derivPairH h hw)
    (fun k _ Δ' Γ' φ hφ hwφ ι w ha hm => forgGH_all hD k Δ' ha.2.1 Γ' ∅ false φ hφ hwφ ι w ha hm) hfin h h0 hw

/-- **A certificate is an argument at every budget** at `LeHf`. -/
theorem forgCertH_argNH {w : W} {x : Sh A} (h : ForgCertH D w x) :
    ∀ n, ArgNH D (fun v => UptoO LeHf (CandH D (DerivPairH W A D)) v) n w x := by
  induction h with
  | actual hd =>
    exact fun n => ⟨.actual hd, fun v hv => ⟨(Share.droppableH_iff.1 hd v hv).1, fun o ho => by
      obtain ⟨π, k, hm⟩ := Share.DueN.exists_duePN ho
      exact .single (.inr ((Share.droppableH_iff.1 hd v hv).2 π k o.1 o.2 (Share.DuePN.toDueP hm)))⟩⟩
  | future h hv ih => exact fun n => ⟨.future h hv, fun u hu => (ih n).2 u (hv.trans hu)⟩
  | @typed w Δ Γ τ ι hF hw hfin hR hm hA ih =>
    intro n
    have F := forgGH_all hD n Δ hfin Γ ∅ false τ hF hw ι w ⟨fun a ha => ih a ha n, hfin, hR⟩ hm
    exact ⟨.typed hF hw hfin hR hm hA, fun v hv => ⟨F.2 rfl v hv (by simp), F.1 v hv⟩⟩

theorem argsH_of_certH {n : Nat} {Δ : TyVarCtx} {ι : Interp A} {w : W}
    (h : ∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a)) (hfin : Δ.names.Finite) (hR : ReadsOn ι.args) :
    ArgsH W A D (DerivPairH W A D) n Δ ι w :=
  ⟨fun a ha => forgCertH_argNH hD (h a ha) n, hfin, hR⟩

/-- **The candidates of derivation pairs are in the order** at `LeHf`. -/
theorem candOfH_le :
    (∀ w x y, UptoO LeHf (CandH D (DerivPairH W A D)) w x y → w ⊩ x ≤ₕ y) ∧
      (∀ w x y, UptoO (LeF LeHf) (CandF D (DerivPairH W A D) (SubPairF W A D)) w x y → LeF LeHf w x y) := by
  refine candH_le hD (fun _ _ _ _ hv g => derivPairH_mono hv g) (fun _ _ _ _ hv g => subPairF_mono hv g) ?_ ?_ ?_ ?_ ?_
  · rintro w x y ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, rfl, rfl⟩
    exact leR_mono (subGH_all hD 0 q2 h1 h0 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).1 hw
  · rintro w x y (⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
      ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩)
    · exact ((subGH_all hD 0 q2 h1 h0 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).2.2.2 w hw hΑ).2
    · exact headS_empty_of fun u hu => (forgGH_all hD 0 Δ q2 Γ Α false τ h1 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).2
        rfl u (hw.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)
    · exact fun v _ => ⟨Head.match_none.2 (Share.layout_hd _ _),
        .inl ⟨by simp [Share.hdR, Head.hollow], Share.layout_hdR _ _⟩⟩
  · rintro w x y (⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
      ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩)
    · exact fun n => (subGH_all hD n q2 h1 h0 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).2.2.1.2.future hw
    · exact fun _ => stepF_hollow rfl fun _ _ => by simp [Share.hollow]
    · exact fun _ => stepF_hollow rfl fun _ _ => by simp [Share.hollow]
  · rintro w x y ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, rfl, rfl⟩
    exact fun n => (subGH_all hD n q2 h1 h0 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).2.2.1.2.future hw
  · rintro - w x y (⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, -, rfl, rfl⟩ |
      ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw, -, rfl, rfl⟩ |
      ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w₀, h1, q1, q2, q3, h2, h3, hw, rfl, rfl⟩)
    · exact PayCl.of_paysN fun v hv k =>
        (subGH_all hD k q2 h1 h0 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).2.1 k le_rfl v (hw.trans hv)
    · intro v hv π k C P hm
      obtain ⟨n, hn⟩ := Share.DueP.exists_duePN hm
      exact .inl ((forgGH_all hD n Δ q2 Γ Α false τ h1 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).1 v (hw.trans hv) _
        (Share.DuePN.toDueN hn))
    · intro v hv π k C P hm
      obtain ⟨n, hn⟩ := Share.DueP.exists_duePN hm
      have H := (forgGH_all hD n Δ q2 Γ Α inside _ h1 q1 ι w₀ (argsH_of_certH hD h2 q2 q3) h3).1 v (hw.trans hv)
      simp only [shareIn_mutBorrow, toFree?_do] at H
      exact .inl (H _ (.ptr (.content (Share.DuePN.toDueN hn))))

theorem derivPairH_le {w : W} {x y : Sh A} (h : DerivPairH W A D w x y) : w ⊩ x ≤ₕ y :=
  (candOfH_le hD).1 w x y (.single (.inl ⟨w, le_rfl, .inl h⟩))

theorem subPairF_leF {w : W} {x y : Sh A} (h : SubPairF W A D w x y) : LeF LeHf w x y :=
  (candOfH_le hD).2 w x y (.single (.inl ⟨w, le_rfl, Fc.base (.inl h)⟩))

end Reduce

end BorrowCheck.BL.Sound
