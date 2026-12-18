module

public import BorrowCheck.BL.Spec.HerFrozen
public import BorrowCheck.BL.Spec.HerCg
public import BorrowCheck.BL.Spec.ForgBudgetSound

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The budgeted judgements at the owner's order `LeHf`. The owner's candidate `CandH D G`: the pairs of `G` and their
    variance closure (leaves: `G` keeping silence and hollowness, or `LeHf`). The frozen candidate `CandF D G GF`: the
    frozen closure `Fc` of `GF` and of the owner's candidate. Subtyping (`SubGH`): the reader's order, the dues paid at
    their positions at every budget `k ≤ n`, the frozen pair in `GF` now with its frozen step, and where the enclosing
    shared loans are dead membership in `G` and owner's heads that compose. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section CgF
variable {A W : Type} [Worlds W A] {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {Q X Y bs : Rel W A BCLeaf Shape}
  (hX : ∀ w x y, Cg D bs w x y → X w x y) (hY : ∀ w x y, Cg D bs w x y → Y w x y)
  (hXr : ∀ w x, X w x x) (hYr : ∀ w x, Y w x x)
  (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y) (hbR : ∀ w x y, bs w x y → w ⊩ x ≤ʳ y)
  (hbF : ∀ w x y, bs w x y → StepFQ Q X Y w x y)
include hD hX hY hXr hYr hmono hbR hbF

/-- **The frozen step of `Cg`**, from the frozen steps of its leaves. -/
theorem Cg.stepFX {w : W} (hcQ : ∀ x y, Cg D bs w x y → ∀ v, w ≤ v → Q v x y) {x y : Sh A} (h : Cg D bs w x y) :
    StepFQ Q X Y w x y := by
  have F : ∀ {v : W} {x y : Sh A}, w ≤ v → Cg D bs w x y → Cg D bs v x y :=
    fun hv h => h.future (fun x y g => hmono _ _ x y hv g) hv
  have L : ∀ {x y : Sh A}, Cg D bs w x y → x.layout = y.layout :=
    fun h => h.layout_eq fun x y g => layout_eq_of_leR (hbR _ x y g)
  have hol : HolB bs := fun _ _ _ g _ hu hx => hollow_of_leR (leR_mono (hbR _ _ _ g) hu) hx
  induction h with
  | base h => exact hbF _ _ _ h
  | eq =>
    exact fun v hv => Head.matchRfQ_refl (Share.hdR_ne_show _ _) (fun x _ => hYr v x) (fun u x _ => hXr u x)
      (fun z => hcQ z z .eq v hv)
  | tuple hlen hc _ => exact fun v hv => .inr (forall₂_of_getElem hlen fun i h₁ h₂ => hY _ _ _ (F hv (hc i h₁ h₂)))
  | con hlen hc _ =>
    exact fun v hv => alts_matchRf (.cons ⟨rfl, forall₂_of_getElem hlen fun i h₁ h₂ => hY _ _ _ (F hv (hc i h₁ h₂))⟩ .nil)
  | ptr hc hpin _ => exact fun v hv => .inr ⟨rfl, .inl hpin, .inl (hY _ _ _ (F hv hc))⟩
  | @loan a a' σ σ' ha hc ih =>
    intro v hv
    by_cases hd' : dead v a' = true
    · have hd := ha v hv hd'
      rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_left hd, ite_eq_left hd']
      exact ih v hv
    · exact matchRf_hollow (by simpa using L hc) (by simp [Share.hollow, hd'])
  | «show» ha hc ih => intro v hv; rw [Share.hdR_show, Share.hdR_show]; exact ih v hv
  | @edit a a' C C' P P' L₀ ha hC hP =>
    intro v hv
    by_cases hd : dead v a = true
    · exact matchRf_hollow rfl (by simp [Share.hollow, ha v hv hd])
    · by_cases hd' : dead v a' = true
      · exact matchRf_hollow rfl (by simp [Share.hollow, hd'])
      · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        simp only [Access.headR, Share.hollow, ↓reduceIte]
        exact .inr ⟨rfl, hY _ _ _ (F hv hC), (L hP).symm, hYr _ _, fun u hu h => ha u (hv.trans hu) h,
          hX _ _ _ (F hv hP), fun u hu _ => hX _ _ _ (F (hv.trans hu) hC), hcQ _ _ .eq v hv⟩
  | @reserve a a' C C' P P' σ σ' ha hC hP hσ hsil _ _ _ ihσ =>
    intro v hv
    by_cases hd : dead v a = true
    · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_left hd, ite_eq_left (ha v hv hd)]
      exact ihσ v hv
    · by_cases hs : σ.hollow (dead v) = true
      · have hs' := hσ.hollow hol v hv hs
        by_cases hd' : dead v a' = true
        · exact matchRf_hollow (by simpa using L hσ) (by simp [Share.hollow, hd', hs'])
        rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        simp only [Access.headR, ite_eq_left hs, ite_eq_left hs']
        exact .inr ⟨L hσ, hY _ _ _ (F hv hC), (L hP).symm, hY _ _ _ (F hv hσ), fun u hu h => ha u (hv.trans hu) h,
          hX _ _ _ (F hv hP), fun u hu _ => hX _ _ _ (F (hv.trans hu) hC),
          hcQ _ _ hσ v hv⟩
      · have e : (Share.life (.edit C P) a σ).hdR (dead v) = .absurd σ.layout := by
          rw [Share.hdR_life (by simp), ite_eq_right hd]; simp [hs]
        rw [e]
        exact matchRf_absurd (by rw [Share.layout_hdR]; simpa using (L hσ).symm)
  | @read a a' T T' L₀ ha hT =>
    intro v hv
    by_cases hd : dead v a = true
    · exact matchRf_hollow rfl (by simp [Share.hollow, ha v hv hd])
    · by_cases hd' : dead v a' = true
      · exact matchRf_hollow rfl (by simp [Share.hollow, hd'])
      · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        exact .inr ⟨rfl, leR_mono (Cg.leR hD (fun _ _ _ g => hbR _ _ _ g) hmono hT) hv⟩
  | nil h₁ h₂ =>
    intro v hv
    simp only [Share.hdR, h₁, h₂, Head.ofNomAlts]
    exact matchRf_absurd rfl
  | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hdR, unfoldEx_adt hU]
    exact nomAlts_matchRf ((fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => hY _ _ _ (F hv g)⟩)
  | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hdR, unfoldEx_adt hU]
    exact nomAlts_matchRf ((fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => hY _ _ _ (F hv g)⟩)

end CgF

section Defs
variable {W A : Type} [Worlds W A] (D : DeclCtx) (G GF : Rel W A BCLeaf Shape)

/-- The leaves of the owner's variance closure: pairs of `G` keeping silence and hollowness, or the owner's order. -/
def CandLeafH : Rel W A BCLeaf Shape := fun w x y =>
  (G w x y ∧ ∀ u, w ≤ u → (x.silent (dead u) → y.silent (dead u)) ∧ (x.hollow (dead u) → y.hollow (dead u))) ∨
    w ⊩ x ≤ₕ y

/-- The owner's candidate. -/
def CandH : Rel W A BCLeaf Shape := fun w x y => G w x y ∨ Cg D (CandLeafH G) w x y

/-- The frozen candidate: the frozen closure of `GF` and of the owner's candidate, links in the owner's closure. -/
def CandF : Rel W A BCLeaf Shape := Fc (UpSO LeHf (CandH D G)) (fun w x y => GF w x y ∨ CandH D G w x y)

/-- The frozen closure, each pair with its reader's order. -/
def UpF : Rel W A BCLeaf Shape := fun v x y => UptoO (LeF LeHf) (CandF D G GF) v x y ∧ v ⊩ x ≤ʳ y

/-- The paying clause of the owner's candidate up to budget `n`. -/
def PayH (n : Nat) : Rel W A BCLeaf Shape := fun v x y =>
  ∀ k, k ≤ n → ∀ u, v ≤ u → PaysN (UptoO LeHf (CandH D G) u) (dead u) k x y

/-- The frozen step of the budget: the continuations of facing borrow cells pay up to budget `n`. -/
abbrev FrH (n : Nat) : Rel W A BCLeaf Shape := StepFQ (PayH D G n) (UpSO LeHf (CandH D G)) (UpF D G GF)

end Defs

section Cert
variable {W A : Type} [Worlds W A]

/-- The certificate of forgettability at `LeHf`. -/
inductive ForgCertH (D : DeclCtx) : W → Sh A → Prop
  | actual {w : W} {x : Sh A} : x.DroppableH w → ForgCertH D w x
  | future {w v : W} {x : Sh A} : ForgCertH D w x → w ≤ v → ForgCertH D v x
  | typed {w : W} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty} {ι : Interp A} : Forgettable D Δ Γ ∅ false τ →
      τ.WellFormed D Δ → Δ.names.Finite → ReadsOn ι.args → Models ι.lft Γ w →
      (∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a)) → ForgCertH D w (shareIn ι τ)

/-- An argument at budget `n` at `LeHf`. -/
def ArgNH (D : DeclCtx) (R : W → Sh A → Sh A → Prop) (n : Nat) (w : W) (x : Sh A) : Prop :=
  ForgCertH D w x ∧ ∀ v, w ≤ v → x.complete (dead v) ∧ PayN (R v) (dead v) n x

theorem ArgNH.down {D : DeclCtx} {R : W → Sh A → Sh A → Prop} {n m : Nat} {w : W} {x : Sh A} (h : ArgNH D R n w x)
    (hm : m ≤ n) : ArgNH D R m w x :=
  ⟨h.1, fun v hv => ⟨(h.2 v hv).1, PayN.down (h.2 v hv).2 hm⟩⟩

end Cert

section Judgements
variable (W A : Type) [Worlds W A] (D : DeclCtx) (G GF : Rel W A BCLeaf Shape)

def ArgsH (n : Nat) (Δ : TyVarCtx) (ι : Interp A) (w : W) : Prop :=
  (∀ a, TyVarForget Δ a → ArgNH D (fun v => UptoO LeHf (CandH D G) v) n w (ι.args.ty a)) ∧ Δ.names.Finite ∧
    ReadsOn ι.args

def SubGH (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧
      (∀ k, k ≤ n → ∀ v, w ≤ v → PaysN (UptoO LeHf (CandH D G) v) (dead v) k (shareIn ι τ) (shareIn ι τ')) ∧
      (GF w (shareIn ι τ) (shareIn ι τ') ∧ FrH D G GF n w (shareIn ι τ) (shareIn ι τ')) ∧
      ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) →
        G v (shareIn ι τ) (shareIn ι τ') ∧ HeadSO LeHf (CandH D G) v (shareIn ι τ) (shareIn ι τ')

def ForgGH (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w →
    (∀ v, w ≤ v → PayN (UptoO LeHf (CandH D G) v) (dead v) n (shareIn ι τ)) ∧
      (inside = false → ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → (shareIn ι τ).complete (dead v))

def InGH (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w →
    ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → G v (shareIn ι τ) (shareIn ι τ')

def InFH (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (_Α : LftSet) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w → GF w (shareIn ι τ) (shareIn ι τ')

def TopGH (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w →
    ∀ v, w ≤ v → G v (shareIn ι τ) (.none (shareIn ι τ).layout)

end Judgements

section Basic
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G GF : Rel W A BCLeaf Shape} {w v : W} {x y z : Sh A}

theorem uptoH_of_G (hv : w ≤ v) (g : G w x y) : UptoO LeHf (CandH D G) v x y := .single (.inl ⟨w, hv, .inl g⟩)

theorem uptoH_refl : UptoO LeHf (CandH D G) v x x := .single (.inr (leHf_refl _ _))

theorem uptoH_trans : UptoO LeHf (CandH D G) v x y → UptoO LeHf (CandH D G) v y z → UptoO LeHf (CandH D G) v x z :=
  Relation.TransGen.trans

theorem upF_of_GF (hR : v ⊩ x ≤ʳ y) (g : GF v x y) : UpF D G GF v x y :=
  ⟨.single (.inl ⟨v, le_rfl, .base (.inl g)⟩), hR⟩

theorem upF_of_candF (hR : v ⊩ x ≤ʳ y) (g : CandF D G GF v x y) : UpF D G GF v x y :=
  ⟨.single (.inl ⟨v, le_rfl, g⟩), hR⟩

theorem upF_of_leF (g : LeF LeHf v x y) : UpF D G GF v x y := ⟨.single (.inr g), leF_leR g⟩

theorem upF_refl : UpF D G GF v x x := upF_of_leF (leHf_leF (leHf_refl _ _))

theorem upF_trans (h₁ : UpF D G GF v x y) (h₂ : UpF D G GF v y z) : UpF D G GF v x z :=
  ⟨h₁.1.trans h₂.1, leR_trans h₁.2 h₂.2⟩

theorem payH_refl {n : Nat} : PayH D G n v x x := fun _ _ _ _ => PaysN.refl fun _ => uptoH_refl

theorem payH_trans {n : Nat} (h₁ : PayH D G n v x y) (h₂ : PayH D G n v y z) : PayH D G n v x z :=
  fun k hk u hu => PaysN.trans (fun _ _ _ a b => a.trans b) (h₁ k hk u hu) (h₂ k hk u hu)

theorem payH_of_payCl {n : Nat} (h : PayCl LeHf v x y) : PayH D G n v x y :=
  fun k _ _ hu => (h.paysN hu k).mono_rel fun _ _ g => .single (.inr g)

theorem frH_trans {n : Nat} (h₁ : FrH D G GF n w x y) (h₂ : FrH D G GF n w y z) : FrH D G GF n w x z :=
  stepF_trans (fun _ _ _ _ a b => a.trans b) (fun _ _ _ _ a b => upF_trans a b) (fun _ _ _ _ a b => payH_trans a b)
    (fun _ _ _ g => g.2) h₁ h₂

theorem frH_refl {n : Nat} : FrH D G GF n w x x :=
  stepF_refl (fun _ _ => upS_refl) (fun _ _ => upF_refl) (fun _ _ => payH_refl)

theorem frH_of_leHf {n : Nat} (h : w ⊩ x ≤ₕ y) : FrH D G GF n w x y :=
  stepF_of_leF (fun _ _ _ g => payH_of_payCl g) (fun _ _ _ g => upS_of_O g) (fun _ _ _ g => upF_of_leF g) (leHf_leF h)

theorem headSInH_of (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) (g : G v x y)
    (s : HeadSO LeHf (CandH D G) v x y) : HeadSInO LeHf (CandH D G) v x y :=
  ⟨fun _ hu => uptoH_of_G le_rfl (hmono _ _ _ _ hu g), s⟩

theorem candLeafH_of_headS (g : G v x y) (s : HeadSO LeHf (CandH D G) v x y) : CandLeafH G v x y :=
  .inl ⟨g, fun _ hu => ⟨(s.summ hu).2.1, fun hh => hollow_of_leR (leR_mono s.leR hu) hh⟩⟩

theorem headSO_leHf (h : w ⊩ x ≤ₕ y) : HeadSO LeHf (CandH D G) w x y :=
  headS_of_O (fun _ _ _ g v hv => ((leHf_iff.1 g).1 v hv).1) h

theorem variant_leHf_nom0 {K B : Type} [Leaf K B] [LeafLe W K] {t : B} {kc : K} {ats : List A}
    {σs : List (Share A K B)} {alts : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ alt ∈ Leaf.unfoldEx t kc ats σs, ∃ h0 : alt.exCount = 0, a.1 = alt.tag ∧ a.2 = alt.inst0 h0) :
    w ⊩ .variant t alts ≤ₕ .nom t kc ats σs := by
  refine leHf_iff.2 ⟨fun v _ => ?_, fun v _ π k C P hm => ?_⟩
  · cases alts with
    | nil =>
      exact ⟨by rw [Share.hd_variant_nil, Head.absurd_match, Share.layout_hd]; rfl,
        .inr (Head.matchSf_absurd_left.2 (by rw [Share.layout_hdR]; rfl))⟩
    | cons x xs =>
      obtain ⟨alt0, halt0, -⟩ := h x List.mem_cons_self
      have hne : Leaf.unfoldEx t kc ats σs ≠ [] := List.ne_nil_of_mem halt0
      simp only [Share.hd, Share.hdR]
      cases e : Leaf.unfoldEx t kc ats σs with
      | nil => exact absurd e hne
      | cons y ys =>
        simp only [Head.ofNomAlts]
        split_ifs with hz
        · refine ⟨(Head.match_variant' rfl).2 ⟨x :: xs, rfl, fun a ha => ?_⟩, .inr ⟨rfl, fun a ha => ?_⟩⟩
          · obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
            exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ halt, h0, rfl⟩,
              e1, e2 ▸ List.forall₂_same.2 fun _ _ => leHf_refl _ _⟩
          · obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
            exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ halt, h0, rfl⟩,
              e1, e2 ▸ List.forall₂_same.2 fun _ _ => leHf_leF (leHf_refl _ _)⟩
        · refine ⟨(Head.match_nom' rfl).2 (.inr (.inl ⟨x :: xs, rfl, fun a ha => ?_⟩)), .inr ⟨rfl, fun a ha => ?_⟩⟩
          · obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
            exact ⟨alt, e ▸ halt, e1, h0, e2 ▸ List.forall₂_same.2 fun _ _ => leHf_refl _ _⟩
          · obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
            exact ⟨alt, e ▸ halt, e1, h0, e2 ▸ List.forall₂_same.2 fun _ _ => leHf_leF (leHf_refl _ _)⟩
  · cases hm with
    | variant ha hj hd =>
      obtain ⟨alt, halt, h0, e1, e2⟩ := h _ ha
      simp only at e1 e2
      subst e1 e2
      exact .inr ⟨C, P, Share.DueP.nom0 halt h0 hj hd, leHf_refl _ _, leHf_refl _ _⟩

/-- Fold a zero-existential constructor into its ADT in `LeHf` (works even for mixed enums). -/
theorem con_leHf_shareIn_adt0 [AdtsDecls D] (hD : D.WellFormed) {ι : Interp A} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat}
    (hn : n < T_d.constructors.length) (hlenτ : τs.length = T_d.typeVars.length)
    (hex0 : T_d.ctorExists n = []) :
    w ⊩ .con (.adt T (τs.map ι.shapeOf)) n
        ((T_d.ctor n).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) ≤ₕ
      shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  rw [shareIn_adt', Share.con]
  refine variant_leHf_nom0 fun a ha => ?_
  rw [List.mem_singleton] at ha; subst ha
  obtain ⟨alt, h0, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_inst0 hD hd hn hlenτ hex0
  exact ⟨alt, halt, h0, htag.symm, hinst.symm⟩

/-- Fold a set of zero-existential variants into its ADT in `LeHf` (works even for mixed enums). -/
theorem instAltsOf_leHf_shareIn_adt0 [AdtsDecls D] (hD : D.WellFormed) {ι : Interp A} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty}
    {V : List (Option (List Ty))} (hlenτ : τs.length = T_d.typeVars.length)
    (hex0 : ∀ n υs, Variants.lookup V n = some υs → T_d.ctorExists n = []) :
    w ⊩ .variant (.adt T (τs.map ι.shapeOf)) (instAltsOf ι T_d αs τs V) ≤ₕ
      shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  rw [shareIn_adt']
  refine variant_leHf_nom0 fun a ha => ?_
  obtain ⟨haI, hsome⟩ := List.mem_filter.1 ha
  obtain ⟨υs, hlu⟩ := Option.isSome_iff_exists.1 hsome
  unfold instAlts at haI
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 haI
  have hn' : n < T_d.constructors.length := by simpa using hn
  have hc : T_d.constructors[n] = T_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  simp only [List.getElem_mapIdx] at hlu ⊢
  obtain ⟨alt, h0, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_inst0 hD hd hn' hlenτ (hex0 n υs hlu)
  exact ⟨alt, halt, h0, htag.symm, by rw [hc]; exact hinst.symm⟩

end Basic

end BorrowCheck.BL.Sound
