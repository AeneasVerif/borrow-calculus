module

public import BorrowCheck.BL.Spec.PayGuard

@[expose] public section

/-! The owner's order in three modes (`frozen-mode-on-paper.md` §1): own `LeHf`, frozen `LeF LeHf`, read `LeR`. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

def Head.MatchSfQ (Q X Y : Rel W A K B) (v : W) : Head A K B → Head A K B → Prop
  | .absurd L, h => h.layout = L
  | h, .absurd L => h.isAbsurd ∧ h.layout = L
  | .val k, .val k' => LeafLe.le v k k'
  | .tuple σs, .tuple τs => List.Forall₂ (Y v) σs τs
  | .variant b alts, .variant b' alts' => b = b' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (Y v) a.2 a'.2
  | .ptr b σ, .ptr b' τ => b = b' ∧ (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) ∧
      (Y v σ τ ∨ (Leaf.isRef (K := K) b' = true ∧ τ.hollow (dead v) ∧ σ.layout = τ.layout))
  | .edit C P a σ L, .edit C' P' a' σ' L' =>
      L = L' ∧ Y v C C' ∧ P.layout = P'.layout ∧ Y v σ σ' ∧ (∀ u, v ≤ u → dead u a → dead u a') ∧
      X v P' P ∧ (∀ u, v ≤ u → dead u a → X u C C') ∧ Q v σ σ'
  | .read T L, .read T' L' => L = L' ∧ LeR v T T'
  | .fn n as b, .fn n' as' b' => b = b' ∧ FnNode.Le v n as n' as'
  | .ex as b alts, .ex as' b' alts' =>
      b = b' ∧ AtomsEq v as as' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (Y v) a.2 a'.2
  | .ex as b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ as.length = alt.exCount ∧ 0 < alt.exCount ∧
        ∃ γs : Fin alt.exCount → A, AtomsEq v as (List.ofFn γs) ∧ List.Forall₂ (Y v) a.2 (alt.inst γs)
  | .variant b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ ∃ h0 : alt.exCount = 0,
        List.Forall₂ (Y v) a.2 (alt.inst0 h0)
  | .nom b nalts, .nom b' nalts' =>
      b = b' ∧ ∀ alt ∈ nalts, ∃ alt' ∈ nalts', alt.tag = alt'.tag ∧
        ∃ hm : alt.exCount = alt'.exCount, ∀ γs : Fin alt.exCount → A,
          List.Forall₂ (Y v) (alt.inst γs) (alt'.inst (hm ▸ γs))
  | _, _ => False

abbrev Head.MatchSf (X Y : Rel W A K B) (v : W) (h h' : Head A K B) : Prop := h.MatchSfQ (PayCl X) X Y v h'

def Head.MatchRfQ (Q X Y : Rel W A K B) (v : W) (h h' : Head A K B) : Prop :=
  (h'.hollow (dead v) ∧ h.layout = h'.layout) ∨ h.MatchSfQ Q X Y v h'

abbrev Head.MatchRf (X Y : Rel W A K B) (v : W) (h h' : Head A K B) : Prop := h.MatchRfQ (PayCl X) X Y v h'

namespace Head
variable {X Y X₁ X₂ Y₁ Y₂ Z Q Q₁ Q₂ : Rel W A K B} {v : W}

theorem matchSfQ_mono (hQ : Q₁ ≤ Q₂) (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) {h h' : Head A K B}
    (m : h.MatchSfQ Q₁ X₁ Y₁ v h') : h.MatchSfQ Q₂ X₂ Y₂ v h' := by
  cases h <;> cases h' <;> simp only [MatchSfQ] at m ⊢
  case tuple.tuple => exact m.imp (hY v)
  case variant.variant => exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp (hY v)⟩⟩
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (hY v _ _)⟩
  case edit.edit =>
    exact ⟨m.1, hY _ _ _ m.2.1, m.2.2.1, hY _ _ _ m.2.2.2.1, m.2.2.2.2.1, hX _ _ _ m.2.2.2.2.2.1,
      fun u hu hd => hX _ _ _ (m.2.2.2.2.2.2.1 u hu hd), hQ _ _ _ m.2.2.2.2.2.2.2⟩
  case ex.ex => exact ⟨m.1, m.2.1, fun a ha => (m.2.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp (hY v)⟩⟩
  case ex.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun _ g => ⟨g.1, g.2.imp (hY v)⟩⟩⟩
  case variant.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f => f.imp (hY v)⟩⟩
  case nom.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f γs => (f γs).imp (hY v)⟩⟩
  all_goals exact m

theorem matchSf_mono (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) {h h' : Head A K B} (m : h.MatchSf X₁ Y₁ v h') :
    h.MatchSf X₂ Y₂ v h' :=
  matchSfQ_mono (fun _ _ _ g => PayCl.mono hX g) hX hY m

theorem matchRfQ_mono (hQ : Q₁ ≤ Q₂) (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) {h h' : Head A K B}
    (m : h.MatchRfQ Q₁ X₁ Y₁ v h') : h.MatchRfQ Q₂ X₂ Y₂ v h' :=
  m.imp_right (matchSfQ_mono hQ hX hY)

theorem matchRf_mono (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) {h h' : Head A K B} (m : h.MatchRf X₁ Y₁ v h') :
    h.MatchRf X₂ Y₂ v h' :=
  m.imp_right (matchSf_mono hX hY)

theorem matchSf_matchS (hY : ∀ x y, Y v x y → Z v x y) (hR : ∀ x y, LeR v x y → Z v x y) {h h' : Head A K B}
    (m : h.MatchSfQ Q X Y v h') : h.MatchS Z v h' := by
  cases h <;> cases h' <;> simp only [MatchSfQ, MatchS] at m ⊢
  case tuple.tuple => exact m.imp hY
  case variant.variant => exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp hY⟩⟩
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (hY _ _)⟩
  case edit.edit => exact ⟨m.1, hY _ _ m.2.1, m.2.2.1, hY _ _ m.2.2.2.1, m.2.2.2.2.1⟩
  case read.read => exact ⟨m.1, hR _ _ m.2⟩
  case ex.ex => exact ⟨m.1, m.2.1, fun a ha => (m.2.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp hY⟩⟩
  case ex.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun _ g => ⟨g.1, g.2.imp hY⟩⟩⟩
  case variant.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f => f.imp hY⟩⟩
  case nom.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f γs => (f γs).imp hY⟩⟩
  all_goals exact m

theorem matchRf_matchR (hY : ∀ x y, Y v x y → Z v x y) (hR : ∀ x y, LeR v x y → Z v x y) {h h' : Head A K B}
    (m : h.MatchRfQ Q X Y v h') : h.MatchR Z v h' :=
  m.imp_right (matchSf_matchS hY hR)

@[simp] theorem matchSf_absurd_left {L : Layout B} {h : Head A K B} :
    (Head.absurd L).MatchSfQ Q X Y v h ↔ h.layout = L := by
  cases h <;> simp [MatchSfQ]

theorem not_absurd_of_matchSf {h h' : Head A K B} (m : h.MatchSfQ Q X Y v h') (ha : h.isAbsurd = false) :
    h'.isAbsurd = false := by
  cases h' <;> simp only [isAbsurd]
  cases h <;> simp_all [MatchSfQ, isAbsurd]

theorem matchRfQ_refl {h : Head A K B} (hs : ∀ T L, h ≠ .show T L) (HY : ∀ σ, σ.size < h.size → Y v σ σ)
    (HX : ∀ u σ, v ≤ u → X u σ σ) (HQ : ∀ σ, Q v σ σ) : h.MatchRfQ Q X Y v h := by
  cases h with
  | tuple σs => exact .inr (forall₂_refl_mem fun σ hσ => HY σ (size_lt_of_mem hσ))
  | variant b alts =>
    exact .inr ⟨rfl, fun a ha => ⟨a, ha, rfl, forall₂_refl_mem fun σ hσ =>
      HY σ (size_lt_of_mem_variant (show (a.1, a.2) ∈ alts from ha) hσ)⟩⟩
  | ex as b alts =>
    exact .inr ⟨rfl, AtomsEq.refl v as, fun a ha => ⟨a, ha, rfl, forall₂_refl_mem fun σ hσ =>
      HY σ (size_lt_of_mem_ex (as := as) (show (a.1, a.2) ∈ alts from ha) hσ)⟩⟩
  | nom b nalts =>
    exact .inr ⟨rfl, fun alt halt => ⟨alt, halt, rfl, rfl, fun γs => forall₂_refl_mem fun σ hσ =>
      HY σ (size_lt_of_mem_nom halt hσ)⟩⟩
  | ptr _ σ => exact .inr ⟨rfl, .inr rfl, .inl (HY σ (by simp [size]))⟩
  | edit C P a σ L =>
    exact .inr ⟨rfl, HY C (by simp [size]; omega), rfl, HY σ (by simp [size]; omega), fun _ _ h => h,
      HX v P le_rfl, fun u hu _ => HX u C hu, HQ σ⟩
  | read T L => exact .inr ⟨rfl, leR_refl v T⟩
  | val k => exact .inr (LeafLe.refl v k)
  | fn n as b => exact .inr ⟨rfl, FnNode.le_refl v n as⟩
  | «show» T L => exact _root_.absurd rfl (hs T L)
  | empty L => exact .inl ⟨by simp [hollow], rfl⟩
  | none L => exact .inl ⟨by simp [hollow], rfl⟩
  | absurd L => exact .inr (matchSf_absurd_left.2 rfl)

theorem matchRf_refl {h : Head A K B} (hs : ∀ T L, h ≠ .show T L) (HY : ∀ σ, σ.size < h.size → Y v σ σ)
    (HX : ∀ u σ, v ≤ u → X u σ σ) : h.MatchRf X Y v h :=
  matchRfQ_refl hs HY HX fun _ u hu π k C P hm => .inr ⟨C, P, hm, HX u C hu, HX u P hu⟩

theorem matchRfQ_trans {a b c : Head A K B}
    (TrY : ∀ x y z : Share A K B, Y v x y → Y v y z → Y v x z)
    (TrX : ∀ u, v ≤ u → ∀ x y z : Share A K B, X u x y → X u y z → X u x z)
    (TrQ : ∀ x y z : Share A K B, Q v x y → Q v y z → Q v x z)
    (Ly : ∀ x y : Share A K B, Y v x y → x.layout = y.layout)
    (Ny : ∀ x y : Share A K B, Y v x y → x.hollow (dead v) → y.hollow (dead v))
    (m1 : a.MatchRfQ Q X Y v b) (m2 : b.MatchRfQ Q X Y v c) : a.MatchRfQ Q X Y v c := by
  have toR : ∀ {h h' : Head A K B}, h.MatchRfQ Q X Y v h' → h.MatchR (fun u x y => Y u x y ∨ LeR u x y) v h' :=
    matchRf_matchR (fun _ _ => .inl) (fun _ _ => .inr)
  have Lz : ∀ x y : Share A K B, Y v x y ∨ LeR v x y → x.layout = y.layout :=
    fun x y g => g.elim (Ly x y) layout_eq_of_leR
  have Nz : ∀ x y : Share A K B, Y v x y ∨ LeR v x y → x.hollow (dead v) → y.hollow (dead v) :=
    fun x y g => g.elim (Ny x y) hollow_of_leR
  have lay2 := layout_eq_of_matchR' (fun x y _ _ g => Lz x y g) (toR m2)
  by_cases hc : c.hollow (dead v) = true
  · exact .inl ⟨hc, (layout_eq_of_matchR' (fun x y _ _ g => Lz x y g) (toR m1)).trans lay2⟩
  rcases m2 with ⟨e, -⟩ | m2
  · exact _root_.absurd e hc
  have hb : b.hollow (dead v) = false := by
    cases hb : b.hollow (dead v)
    · rfl
    · exact _root_.absurd (hollow_of_matchR' (fun x y _ _ g => Nz x y g) (toR (.inr m2)) hb) hc
  rcases m1 with ⟨e, -⟩ | m1
  · rw [e] at hb; cases hb
  refine .inr ?_
  by_cases ha : a.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 ha
    exact matchSf_absurd_left.2 ((matchSf_absurd_left.1 m1).symm.trans lay2).symm
  replace ha := Bool.eq_false_iff.2 ha
  have hb' := not_absurd_of_matchSf m1 ha
  cases c with
  | absurd L => exact _root_.absurd (not_absurd_of_matchSf m2 hb') (by simp [isAbsurd])
  | val _ =>
    cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchSfQ] at m1 ⊢ <;> simp [isAbsurd] at ha
    exact LeafLe.trans m1 m2
  | fn _ _ _ =>
    cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchSfQ] at m1 ⊢ <;> simp [isAbsurd] at ha
    exact ⟨m1.1.trans m2.1, FnNode.le_trans m1.2 m2.2⟩
  | tuple _ =>
    cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchSfQ] at m1 ⊢ <;> simp [isAbsurd] at ha
    exact forall₂_trans_mem m1 m2 fun x _ y _ z _ g h => TrY x y z g h
  | variant _ ρalts =>
    cases b with
    | variant _ τalts =>
      simp only [MatchSfQ] at m2
      cases a with
      | variant _ σalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, h2⟩ := m2
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨x'', hx'', e2, f2⟩ := h2 x' hx'
        exact ⟨x'', hx'', e1.trans e2, forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => TrY p q r g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchSfQ] at m1
    | absurd _ => simp [isAbsurd] at hb'
    | _ => simp only [MatchSfQ] at m2
  | ex ρas _ ρalts =>
    cases b with
    | ex τas _ τalts =>
      simp only [MatchSfQ] at m2
      cases a with
      | ex σas _ σalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, has2, h2⟩ := m2
        obtain ⟨rfl, has1, h1⟩ := m1
        refine ⟨rfl, has1.trans has2, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨x'', hx'', e2, f2⟩ := h2 x' hx'
        exact ⟨x'', hx'', e1.trans e2, forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => TrY p q r g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchSfQ] at m1
    | absurd _ => simp [isAbsurd] at hb'
    | _ => simp only [MatchSfQ] at m2
  | nom _ ρnalts =>
    cases b with
    | ex τas _ τalts =>
      simp only [MatchSfQ] at m2
      cases a with
      | ex σas _ σalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, h2⟩ := m2
        obtain ⟨rfl, has1, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨alt, halt, e2, hlen, hpos, γs, has2, f2⟩ := h2 x' hx'
        exact ⟨alt, halt, e1.trans e2, has1.length_eq.trans hlen, hpos, γs, has1.trans has2,
          forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => TrY p q r g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchSfQ] at m1
    | variant _ τalts =>
      simp only [MatchSfQ] at m2
      cases a with
      | variant _ σalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, h2⟩ := m2
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨alt, halt, e2, h0, f2⟩ := h2 x' hx'
        exact ⟨alt, halt, e1.trans e2, h0, forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => TrY p q r g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchSfQ] at m1
    | nom _ τnalts =>
      simp only [MatchSfQ] at m2
      obtain ⟨rfl, h2⟩ := m2
      cases a with
      | ex σas _ σalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨alt, halt, e1, hlen, hpos, γs, has, f1⟩ := h1 x hx
        obtain ⟨alt', halt', e2, hm, f2⟩ := h2 alt halt
        exact ⟨alt', halt', e1.trans e2, hlen.trans hm, hm ▸ hpos, hm ▸ γs,
          (List.ofFn_cast hm γs).symm ▸ has, forall₂_trans_mem f1 (f2 γs) fun p _ q _ r _ g h => TrY p q r g h⟩
      | variant _ σalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨alt, halt, e1, h0, f1⟩ := h1 x hx
        obtain ⟨alt', halt', e2, hm, f2⟩ := h2 alt halt
        have h0' : alt'.exCount = 0 := hm.symm.trans h0
        have hf2 := f2 (fun i => (h0 ▸ i).elim0)
        rw [NomAlt.inst_zero h0'] at hf2
        exact ⟨alt', halt', e1.trans e2, h0', forall₂_trans_mem f1 hf2 fun p _ q _ r _ g h => TrY p q r g h⟩
      | nom _ σnalts =>
        simp only [MatchSfQ] at m1 ⊢
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun alt halt => ?_⟩
        obtain ⟨alt', halt', e1, hm1, f1⟩ := h1 alt halt
        obtain ⟨alt'', halt'', e2, hm2, f2⟩ := h2 alt' halt'
        refine ⟨alt'', halt'', e1.trans e2, hm1.trans hm2, fun γs => ?_⟩
        rw [fin_cast_trans hm1 hm2 γs]
        exact forall₂_trans_mem (f1 γs) (f2 (hm1 ▸ γs)) fun p _ q _ r _ g h => TrY p q r g h
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchSfQ] at m1
    | absurd _ => simp [isAbsurd] at hb'
    | _ => simp only [MatchSfQ] at m2
  | ptr _ ρ =>
    cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchSfQ] at m1 ⊢ <;> simp [isAbsurd] at ha
    obtain ⟨rfl, p2, o2⟩ := m2
    obtain ⟨rfl, p1, o1⟩ := m1
    refine ⟨rfl, pin_trans p1 p2, ?_⟩
    rcases o1 with g | ⟨hr, hn, hl⟩ <;> rcases o2 with h | ⟨hr', hn', hl'⟩
    · exact .inl (TrY _ _ _ g h)
    · exact .inr ⟨hr', hn', (Ly _ _ g).trans hl'⟩
    · exact .inr ⟨hr, Ny _ _ h hn, hl.trans (Ly _ _ h)⟩
    · exact .inr ⟨hr', hn', hl.trans hl'⟩
  | edit _ _ _ _ _ =>
    cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchSfQ] at m1 ⊢ <;> simp [isAbsurd] at ha
    obtain ⟨rfl, c2, p2, s2, d2, q2, k2, y2⟩ := m2
    obtain ⟨rfl, c1, p1, s1, d1, q1, k1, y1⟩ := m1
    exact ⟨rfl, TrY _ _ _ c1 c2, p1.trans p2, TrY _ _ _ s1 s2, fun u hu hd => d2 u hu (d1 u hu hd),
      TrX v le_rfl _ _ _ q2 q1, fun u hu hd => TrX u hu _ _ _ (k1 u hu hd) (k2 u hu (d1 u hu hd)),
      TrQ _ _ _ y1 y2⟩
  | read _ _ =>
    cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchSfQ] at m1 ⊢ <;> simp [isAbsurd] at ha
    obtain ⟨rfl, t2⟩ := m2
    obtain ⟨rfl, t1⟩ := m1
    exact ⟨rfl, leR_trans t1 t2⟩
  | empty _ | none _ => simp [hollow] at hc
  | «show» _ _ => cases b <;> simp only [MatchSfQ] at m2 <;> simp [isAbsurd] at hb'

theorem matchRf_trans {a b c : Head A K B}
    (TrY : ∀ x y z : Share A K B, Y v x y → Y v y z → Y v x z)
    (TrX : ∀ u, v ≤ u → ∀ x y z : Share A K B, X u x y → X u y z → X u x z)
    (Ly : ∀ x y : Share A K B, Y v x y → x.layout = y.layout)
    (Ny : ∀ x y : Share A K B, Y v x y → x.hollow (dead v) → y.hollow (dead v))
    (m1 : a.MatchRf X Y v b) (m2 : b.MatchRf X Y v c) : a.MatchRf X Y v c :=
  matchRfQ_trans TrY TrX (fun _ _ _ y1 y2 => PayCl.trans TrX y1 y2) Ly Ny m1 m2

theorem matchRfQ_limit {Qn : Nat → Rel W A K B} {h h' : Head A K B} (m : ∀ n, h.MatchRfQ (Qn n) X Y v h') :
    h.MatchRfQ (fun u x y => ∀ n, Qn n u x y) X Y v h' := by
  by_cases e : h'.hollow (dead v) = true ∧ h.layout = h'.layout
  · exact .inl e
  have m' : ∀ n, h.MatchSfQ (Qn n) X Y v h' := fun n => (m n).resolve_left e
  refine .inr ?_
  have m0 := m' 0
  cases h <;> cases h' <;> simp only [MatchSfQ] at m0 ⊢ <;> try exact m0
  exact ⟨m0.1, m0.2.1, m0.2.2.1, m0.2.2.2.1, m0.2.2.2.2.1, m0.2.2.2.2.2.1, m0.2.2.2.2.2.2.1,
    fun n => by have := m' n; simp only [MatchSfQ] at this; exact this.2.2.2.2.2.2.2⟩

end Head

/-! ### The frozen relation and the owner's order -/

def StepFQ (Q X Y : Rel W A K B) : Rel W A K B := fun w σ τ =>
  ∀ v, w ≤ v → (σ.hdR (dead v)).MatchRfQ Q X Y v (τ.hdR (dead v))

abbrev StepF (X Y : Rel W A K B) : Rel W A K B := StepFQ (PayCl X) X Y

theorem StepFQ.mono {Q₁ Q₂ X₁ X₂ Y₁ Y₂ : Rel W A K B} (hQ : Q₁ ≤ Q₂) (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    StepFQ Q₁ X₁ Y₁ ≤ StepFQ Q₂ X₂ Y₂ :=
  fun _ _ _ h v hv => Head.matchRfQ_mono hQ hX hY (h v hv)

theorem StepFQ.future {Q X Y : Rel W A K B} {w v : W} {σ τ : Share A K B} (h : StepFQ Q X Y w σ τ) (hv : w ≤ v) :
    StepFQ Q X Y v σ τ :=
  fun u hu => h u (hv.trans hu)

theorem StepFQ.limit {Qn : Nat → Rel W A K B} {X Y : Rel W A K B} {w : W} {σ τ : Share A K B}
    (h : ∀ n, StepFQ (Qn n) X Y w σ τ) : StepFQ (fun u x y => ∀ n, Qn n u x y) X Y w σ τ :=
  fun v hv => Head.matchRfQ_limit fun n => h n v hv

theorem StepF.mono {X₁ X₂ Y₁ Y₂ : Rel W A K B} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) : StepF X₁ Y₁ ≤ StepF X₂ Y₂ :=
  fun _ _ _ h v hv => Head.matchRf_mono hX hY (h v hv)

theorem StepF.future {X Y : Rel W A K B} {w v : W} {σ τ : Share A K B} (h : StepF X Y w σ τ) (hv : w ≤ v) :
    StepF X Y v σ τ :=
  fun u hu => h u (hv.trans hu)

/-- The frozen relation. -/
def LeF (X : Rel W A K B) : Rel W A K B := OrderHom.gfp ⟨StepF X, fun _ _ h => StepF.mono le_rfl h⟩

theorem leF_iff {X : Rel W A K B} {w : W} {σ τ : Share A K B} : LeF X w σ τ ↔ StepF X (LeF X) w σ τ :=
  Iff.of_eq (congrFun (congrFun (congrFun
    (OrderHom.map_gfp (⟨StepF X, fun _ _ h => StepF.mono le_rfl h⟩ : Rel W A K B →o Rel W A K B)).symm w) σ) τ)

theorem leF_coind {X : Rel W A K B} (Y : Rel W A K B) (h : ∀ w σ τ, Y w σ τ → StepF X Y w σ τ) {w : W}
    {σ τ : Share A K B} (hy : Y w σ τ) : LeF X w σ τ :=
  OrderHom.le_gfp (⟨StepF X, fun _ _ h => StepF.mono le_rfl h⟩ : Rel W A K B →o Rel W A K B)
    (fun w σ τ => h w σ τ) w σ τ hy

theorem leF_monoRel {X₁ X₂ : Rel W A K B} (hX : X₁ ≤ X₂) : LeF X₁ ≤ LeF X₂ :=
  fun _ _ _ h => leF_coind (LeF X₁) (fun _ _ _ g => StepF.mono hX le_rfl _ _ _ (leF_iff.1 g)) h

def StepHY (X Y : Rel W A K B) : Rel W A K B := fun w σ τ =>
  (∀ v, w ≤ v → (σ.hd (dead v)).Match X v (τ.hd (dead v)) ∧ (σ.hdR (dead v)).MatchRf X Y v (τ.hdR (dead v))) ∧
    PayCl X w σ τ

theorem StepHY.mono {X₁ X₂ Y₁ Y₂ : Rel W A K B} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) : StepHY X₁ Y₁ ≤ StepHY X₂ Y₂ :=
  fun _ _ _ h => ⟨fun v hv => ⟨Head.match_mono (fun v x y g => hX v x y g) (h.1 v hv).1,
    Head.matchRf_mono hX hY (h.1 v hv).2⟩, h.2.mono hX⟩

theorem StepHY.future {X Y : Rel W A K B} {w v : W} {σ τ : Share A K B} (h : StepHY X Y w σ τ) (hv : w ≤ v) :
    StepHY X Y v σ τ :=
  ⟨fun u hu => h.1 u (hv.trans hu), h.2.future hv⟩

def StepHf (X : Rel W A K B) : Rel W A K B := StepHY X (LeF X)

theorem StepHf.mono : Monotone (StepHf (W := W) (A := A) (K := K) (B := B)) :=
  fun _ _ h => StepHY.mono h (leF_monoRel h)

/-- The owner's order. -/
def LeHf : Rel W A K B := OrderHom.gfp ⟨StepHf, StepHf.mono⟩

@[inherit_doc] notation:50 w:51 " ⊩ " σ:51 " ≤ₕ " τ:51 => LeHf w σ τ

theorem leHf_iff {w : W} {σ τ : Share A K B} : LeHf w σ τ ↔ StepHf LeHf w σ τ :=
  Iff.of_eq (congrFun (congrFun (congrFun
    (OrderHom.map_gfp (⟨StepHf, StepHf.mono⟩ : Rel W A K B →o Rel W A K B)).symm w) σ) τ)

theorem leHf_coind (X : Rel W A K B) (h : ∀ w σ τ, X w σ τ → StepHf X w σ τ) {w : W} {σ τ : Share A K B}
    (hx : X w σ τ) : LeHf w σ τ :=
  OrderHom.le_gfp (⟨StepHf, StepHf.mono⟩ : Rel W A K B →o Rel W A K B) (fun w σ τ => h w σ τ) w σ τ hx

theorem leHf_coind₂ {X Y : Rel W A K B} (hX : ∀ w σ τ, X w σ τ → StepHY X Y w σ τ)
    (hY : ∀ w σ τ, Y w σ τ → StepF X Y w σ τ) : (X ≤ LeHf) ∧ (Y ≤ LeF LeHf) := by
  have hYF : Y ≤ LeF X := fun _ _ _ g => leF_coind Y hY g
  have hXH : X ≤ LeHf := fun _ _ _ g => leHf_coind X (fun w σ τ g => StepHY.mono le_rfl hYF w σ τ (hX w σ τ g)) g
  exact ⟨hXH, fun w σ τ g => leF_monoRel hXH w σ τ (hYF w σ τ g)⟩

/-! ### Inclusions -/

section Incl
variable {X : Rel W A K B} {w v : W} {σ τ ρ : Share A K B}

theorem leF_leR (h : LeF X w σ τ) : w ⊩ σ ≤ʳ τ :=
  LeR.coind (fun w x y => LeF X w x y ∨ w ⊩ x ≤ʳ y) (fun _ _ _ g v hv => g.elim
    (fun g => Head.matchRf_matchR (fun _ _ => .inl) (fun _ _ => .inr) (leF_iff.1 g v hv))
    (fun g => Head.matchR_mono (fun _ _ _ => .inr) (leR_iff.1 g v hv))) (.inl h)

theorem leHf_leF (h : w ⊩ σ ≤ₕ τ) : LeF LeHf w σ τ :=
  leF_coind (LeF LeHf) (fun _ _ _ g => leF_iff.1 g) (leF_iff.2 fun v hv => ((leHf_iff.1 h).1 v hv).2)

theorem leHf_le (h : w ⊩ σ ≤ₕ τ) : w ⊩ σ ≤ τ :=
  Le.coind LeHf (fun _ _ _ g v hv => ⟨((leHf_iff.1 g).1 v hv).1,
    Head.matchRf_matchR (fun _ _ g => leF_leR g) (fun _ _ g => g) ((leHf_iff.1 g).1 v hv).2,
    PayCl.chain (fun _ _ _ g => g) (leHf_iff.1 g).2 v hv⟩) h

theorem leHf_leR (h : w ⊩ σ ≤ₕ τ) : w ⊩ σ ≤ʳ τ := leF_leR (leHf_leF h)

theorem layout_eq_of_leHf (h : w ⊩ σ ≤ₕ τ) : σ.layout = τ.layout := layout_eq_of_le (leHf_le h)

theorem silent_of_leHf (h : v ⊩ σ ≤ₕ τ) (hs : σ.silent (dead v)) : τ.silent (dead v) :=
  silent_of_le (leHf_le h) hs

theorem complete_of_leHf (h : v ⊩ σ ≤ₕ τ) (hc : τ.complete (dead v)) : σ.complete (dead v) :=
  complete_of_le (leHf_le h) hc

theorem hollow_of_leHf (h : v ⊩ σ ≤ₕ τ) (hs : σ.hollow (dead v)) : τ.hollow (dead v) :=
  hollow_of_le (leHf_le h) hs

end Incl

/-! ### Laws -/

section Laws
variable {X : Rel W A K B} {w v : W} {σ τ ρ : Share A K B}

theorem leHf_refl (w : W) (σ : Share A K B) : w ⊩ σ ≤ₕ σ :=
  (leHf_coind₂ (X := fun _ x y => x = y) (Y := fun _ x y => x = y)
    (fun _ x _ e => by
      subst e
      exact ⟨fun v _ => ⟨Head.match_refl fun _ _ => rfl,
        Head.matchRf_refl (x.hdR_ne_show _) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
        fun _ _ _ _ C P hm => .inr ⟨C, P, hm, rfl, rfl⟩⟩)
    (fun _ x _ e => by
      subst e
      exact fun v _ => Head.matchRf_refl (x.hdR_ne_show _) (fun _ _ => rfl) (fun _ _ _ => rfl))).1 w σ σ rfl

theorem leHf_mono (h : w ⊩ σ ≤ₕ τ) (hv : w ≤ v) : v ⊩ σ ≤ₕ τ :=
  leHf_iff.2 ((leHf_iff.1 h).future hv)

theorem leF_mono (h : LeF X w σ τ) (hv : w ≤ v) : LeF X v σ τ :=
  leF_iff.2 ((leF_iff.1 h).future hv)

theorem leFz_trans (hX : ∀ u x y z, X u x y → X u y z → X u x z) (h₁ : LeF X w σ τ) (h₂ : LeF X w τ ρ) :
    LeF X w σ ρ := by
  have Ly : ∀ {u : W} {x y : Share A K B}, Relation.TransGen (LeF X u) x y → x.layout = y.layout := by
    intro u x y c
    induction c with
    | single g => exact layout_eq_of_leR (leF_leR g)
    | tail _ g ih => exact ih.trans (layout_eq_of_leR (leF_leR g))
  have Ny : ∀ {u : W} {x y : Share A K B}, Relation.TransGen (LeF X u) x y → x.hollow (dead u) →
      y.hollow (dead u) := by
    intro u x y c hx
    induction c with
    | single g => exact hollow_of_leR (leF_leR g) hx
    | tail _ g ih => exact hollow_of_leR (leF_leR g) ih
  refine leF_coind (fun u => Relation.TransGen (LeF X u)) (fun u x z c v hv => ?_)
    (Relation.TransGen.tail (Relation.TransGen.single h₁) h₂)
  have one : ∀ {x y : Share A K B}, LeF X u x y →
      (x.hdR (dead v)).MatchRf X (fun u => Relation.TransGen (LeF X u)) v (y.hdR (dead v)) := fun g =>
    Head.matchRf_mono le_rfl (fun _ _ _ g => Relation.TransGen.single g) (leF_iff.1 g v hv)
  induction c with
  | single g => exact one g
  | tail _ g ih =>
    exact Head.matchRf_trans (fun _ _ _ => Relation.TransGen.trans) (fun u _ => hX u) (fun _ _ => Ly)
      (fun _ _ => Ny) ih (one g)

theorem leHf_trans (h₁ : w ⊩ σ ≤ₕ τ) (h₂ : w ⊩ τ ≤ₕ ρ) : w ⊩ σ ≤ₕ ρ := by
  let T : Rel W A K B := fun u => Relation.TransGen (LeHf u)
  have TrT : ∀ u x y z, T u x y → T u y z → T u x z := fun _ _ _ _ => Relation.TransGen.trans
  have hT : LeHf ≤ T := fun _ _ _ g => Relation.TransGen.single g
  have chain : ∀ {u : W} {x y : Share A K B}, T u x y → u ⊩ x ≤ y := by
    intro u x y c
    induction c with
    | single g => exact leHf_le g
    | tail _ g ih => exact le_trans ih (leHf_le g)
  refine leHf_coind T (fun w σ ρ hc => ?_) (Relation.TransGen.tail (.single h₁) h₂)
  induction hc with
  | single h => exact StepHY.mono hT (leF_monoRel hT) _ _ _ (leHf_iff.1 h)
  | @tail τ ρ _ hτρ ih =>
    have g := StepHY.mono hT (leF_monoRel hT) _ _ _ (leHf_iff.1 hτρ)
    refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv π k C P hm => ?_⟩
    · exact Head.match_trans_of (fun _ _ _ => Relation.TransGen.trans) (fun _ _ c => layout_eq_of_le (chain c))
        (fun _ _ c => silent_of_le (chain c)) (fun _ _ c => complete_of_le (chain c)) (ih.1 v hv).1 (g.1 v hv).1
    · exact Head.matchRf_trans (fun _ _ _ => leFz_trans TrT) (fun u _ => TrT u)
        (fun _ _ c => layout_eq_of_leR (leF_leR c)) (fun _ _ c => hollow_of_leR (leF_leR c))
        (ih.1 v hv).2 (g.1 v hv).2
    rcases ih.2 v hv π k C P hm with hCP | ⟨C', P', hm', hCC, hPP⟩
    · exact .inl hCP
    rcases (leHf_iff.1 hτρ).2 v hv π k C' P' hm' with h' | ⟨C'', P'', hm'', h1, h2⟩
    · exact .inl ((hCC.tail h').trans hPP)
    · exact .inr ⟨C'', P'', hm'', hCC.tail h1, hPP.head h2⟩

end Laws

end BorrowCheck.BL
