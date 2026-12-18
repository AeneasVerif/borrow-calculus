module

public import BorrowCheck.BL.Spec.Order

@[expose] public section

namespace BorrowCheck.BL

universe u v w x

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

theorem fin_cast_trans {α : Type*} {m n k : Nat} (h1 : m = n) (h2 : n = k) (f : Fin m → α) :
    (h1.trans h2) ▸ f = h2 ▸ (h1 ▸ f) := by
  cases h1; cases h2; rfl

theorem map_eq_of_forall₂ {α β γ : Type*} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ (fun a b => f a = g b) l₁ l₂ →
      l₁.map f = l₂.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h t => by simp [h, map_eq_of_forall₂ t]

theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {x}, x ∈ l → ∃ y ∈ l', R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons r t, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨y, hy, r'⟩ := forall₂_exists_of_mem t h; exact ⟨y, List.mem_cons_of_mem _ hy, r'⟩

omit [Leaf K B] [LeafLe W K] in
theorem pin_trans {σ τ ρ : Share A K B} (p1 : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf)
    (p2 : ρ.pinOf = Option.none ∨ τ.pinOf = ρ.pinOf) : ρ.pinOf = Option.none ∨ σ.pinOf = ρ.pinOf := by
  rcases p2 with p2 | p2
  · exact .inl p2
  · rcases p1 with p1 | p1
    · exact .inl (p2 ▸ p1)
    · exact .inr (p1.trans p2)

theorem Share.hdR_ne_show (d : A → Bool) : ∀ (σ : Share A K B) (T : Share A K B) (L : Layout B),
    σ.hdR d ≠ .show T L
  | .life π a σ, T, L => by
    by_cases hs : π = .show
    · subst hs; rw [hdR_show]; exact Share.hdR_ne_show d σ T L
    · rw [hdR_life hs]
      by_cases h : d a
      · simp only [h, ↓reduceIte]; exact Share.hdR_ne_show d σ T L
      · cases π <;> simp_all <;> split_ifs <;> simp
  | .pin _ σ, T, L => by rw [hdR_pin]; exact Share.hdR_ne_show d σ T L
  | .fn _ _ _, _, _ => by simp [hdR]
  | .val _, _, _ | .empty _, _, _ | .tuple _, _, _ | .variant _ [], _, _ | .variant _ (_ :: _), _, _
  | .ptr _ _, _, _ | .none _, _, _ => by simp [hdR]
  | .nom b kc as σs, _, _ => by
    simp only [hdR]
    cases Leaf.unfoldEx b kc as σs <;> simp only [Head.ofNomAlts] <;> (try split_ifs) <;> simp
  | .ex as σ, _, _ => by
    simp only [hdR]
    cases σ.hdR d <;> simp [Head.ofEx]

theorem Layout.sizeOf_lt_tuple {L : Layout B} {Ls : List (Layout B)} (h : L ∈ Ls) :
    sizeOf L < sizeOf (Layout.tuple Ls) := by
  have := List.sizeOf_lt_of_mem h; simp only [Layout.tuple.sizeOf_spec]; omega

theorem Layout.sizeOf_lt_ptr {b : B} {L : Layout B} : sizeOf L < sizeOf (Layout.ptr b L) := by
  simp only [Layout.ptr.sizeOf_spec]; omega

namespace Head
variable {le : Rel W A K B} {v : W}

/-! ### The read-only order on heads -/

@[simp] theorem matchS_absurd_left {L : Layout B} {h : Head A K B} :
    (Head.absurd L).MatchS le v h ↔ h.layout = L := by
  cases h <;> simp [MatchS]

@[simp] theorem matchS_absurd_right {L : Layout B} {h : Head A K B} :
    h.MatchS le v (.absurd L) ↔ h = .absurd L := by
  cases h <;> simp [MatchS, isAbsurd, layout] <;> exact eq_comm

theorem not_absurd_of_matchS {h h' : Head A K B} (m : h.MatchS le v h') (ha : h.isAbsurd = false) :
    h'.isAbsurd = false := by
  cases h' <;> simp_all [isAbsurd]

theorem matchR_refl {h : Head A K B} (hs : ∀ T L, h ≠ .show T L)
    (H : ∀ σ, σ.size < h.size → le v σ σ) : h.MatchR le v h := by
  cases h with
  | tuple σs => exact .inr (forall₂_refl_mem fun σ hσ => H σ (size_lt_of_mem hσ))
  | variant b alts =>
    exact .inr ⟨rfl, fun a ha => ⟨a, ha, rfl, forall₂_refl_mem fun σ hσ =>
      H σ (size_lt_of_mem_variant (show (a.1, a.2) ∈ alts from ha) hσ)⟩⟩
  | ex as b alts =>
    exact .inr ⟨rfl, AtomsEq.refl v as, fun a ha => ⟨a, ha, rfl, forall₂_refl_mem fun σ hσ =>
      H σ (size_lt_of_mem_ex (as := as) (show (a.1, a.2) ∈ alts from ha) hσ)⟩⟩
  | nom b nalts =>
    exact .inr ⟨rfl, fun alt halt => ⟨alt, halt, rfl, rfl, fun γs => forall₂_refl_mem fun σ hσ =>
      H σ (size_lt_of_mem_nom halt hσ)⟩⟩
  | ptr _ σ => exact .inr ⟨rfl, .inr rfl, .inl (H σ (by simp [size]))⟩
  | edit C P a σ L =>
    exact .inr ⟨rfl, H C (by simp [size]; omega), rfl, H σ (by simp [size]; omega), fun _ _ h => h⟩
  | read T L => exact .inr ⟨rfl, H T (by simp [size])⟩
  | val k => exact .inr (LeafLe.refl v k)
  | fn n as b => exact .inr ⟨rfl, FnNode.le_refl v n as⟩
  | «show» T L => exact _root_.absurd rfl (hs T L)
  | empty L => exact .inl ⟨by simp [hollow], rfl⟩
  | none L => exact .inl ⟨by simp [hollow], rfl⟩
  | absurd L => exact .inr (matchS_absurd_left.2 rfl)

theorem layout_eq_of_matchR' {h h' : Head A K B}
    (H : ∀ σ τ, σ.size < h.size → τ.size < h'.size → le v σ τ → σ.layout = τ.layout)
    (m : h.MatchR le v h') : h.layout = h'.layout := by
  rcases m with ⟨-, e⟩ | m
  · exact e
  by_cases ha : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 ha; exact (matchS_absurd_left.1 m).symm
  replace ha := Bool.eq_false_iff.2 ha
  cases h' with
  | absurd L => exact _root_.absurd (not_absurd_of_matchS m ha) (by simp [isAbsurd])
  | val _ => cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; exact LeafLe.lay_eq m
  | fn _ _ _ => cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | tuple τs =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha
    simp only [layout, Layout.tuple.injEq]
    exact map_eq_of_forall₂ (forall₂_imp_mem m fun σ hσ τ hτ =>
      H σ τ (size_lt_of_mem hσ) (size_lt_of_mem hτ))
  | variant _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | ex _ _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | nom _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha <;> (obtain ⟨rfl, -⟩ := m; rfl)
  | ptr _ τ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha
    obtain ⟨rfl, -, hl | ⟨-, hl⟩⟩ := m
    · simp [layout, H _ _ (by simp [size]) (by simp [size]) hl]
    · simp [layout, hl]
  | edit _ _ _ _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | read _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | empty _ | none _ | «show» _ _ => cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha

theorem hollow_of_matchR' {h h' : Head A K B}
    (H : ∀ σ τ, σ.size < h.size → τ.size < h'.size → le v σ τ → σ.hollow (dead v) → τ.hollow (dead v))
    (m : h.MatchR le v h') (hh : h.hollow (dead v)) : h'.hollow (dead v) := by
  rcases m with ⟨e, -⟩ | m
  · exact e
  cases h <;> cases h' <;> simp only [MatchS, hollow, Bool.false_eq_true, isAbsurd, false_and] at m hh ⊢
  obtain ⟨rfl, hp, hl | ⟨-, hn, -⟩⟩ := m <;> simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh ⊢
  · exact ⟨⟨hh.1.1, hp.elim id fun e => e ▸ hh.1.2⟩, H _ _ (by simp [size]) (by simp [size]) hl hh.2⟩
  · exact ⟨⟨hh.1.1, hp.elim id fun e => e ▸ hh.1.2⟩, hn⟩

theorem layout_eq_of_matchR_lay {h h' : Head A K B}
    (H : ∀ σ τ, sizeOf σ.layout < sizeOf h.layout → le v σ τ → σ.layout = τ.layout)
    (m : h.MatchR le v h') : h.layout = h'.layout := by
  rcases m with ⟨-, e⟩ | m
  · exact e
  by_cases ha : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 ha; exact (matchS_absurd_left.1 m).symm
  replace ha := Bool.eq_false_iff.2 ha
  cases h' with
  | absurd L => exact _root_.absurd (not_absurd_of_matchS m ha) (by simp [isAbsurd])
  | val _ => cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; exact LeafLe.lay_eq m
  | fn _ _ _ => cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | tuple τs =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha
    simp only [layout, Layout.tuple.injEq]
    exact map_eq_of_forall₂ (forall₂_imp_mem m fun σ hσ τ _ => H σ τ
      (by simp only [layout]; exact Layout.sizeOf_lt_tuple (List.mem_map_of_mem hσ)))
  | variant _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | ex _ _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | nom _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha <;> (obtain ⟨rfl, -⟩ := m; rfl)
  | ptr _ τ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha
    obtain ⟨rfl, -, hl | ⟨-, hl⟩⟩ := m
    · simp [layout, H _ _ (by simp only [layout]; exact Layout.sizeOf_lt_ptr) hl]
    · simp [layout, hl]
  | edit _ _ _ _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | read _ _ =>
    cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha; obtain ⟨rfl, -⟩ := m; rfl
  | empty _ | none _ | «show» _ _ => cases h <;> simp only [MatchS] at m <;> simp [isAbsurd] at ha

theorem hollow_of_matchR_lay {h h' : Head A K B}
    (H : ∀ σ τ, sizeOf σ.layout < sizeOf h.layout → le v σ τ → σ.hollow (dead v) → τ.hollow (dead v))
    (m : h.MatchR le v h') (hh : h.hollow (dead v)) : h'.hollow (dead v) := by
  rcases m with ⟨e, -⟩ | m
  · exact e
  cases h <;> cases h' <;> simp only [MatchS, hollow, Bool.false_eq_true, isAbsurd, false_and] at m hh ⊢
  obtain ⟨rfl, hp, hl | ⟨-, hn, -⟩⟩ := m <;> simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh ⊢
  · exact ⟨⟨hh.1.1, hp.elim id fun e => e ▸ hh.1.2⟩,
      H _ _ (by simp only [layout]; exact Layout.sizeOf_lt_ptr) hl hh.2⟩
  · exact ⟨⟨hh.1.1, hp.elim id fun e => e ▸ hh.1.2⟩, hn⟩

theorem matchR_trans {a b c : Head A K B}
    (Tr : ∀ x y z : Share A K B, x.size + y.size + z.size < a.size + b.size + c.size →
      le v x y → le v y z → le v x z)
    (Ly : ∀ x y : Share A K B, le v x y → x.layout = y.layout)
    (Ny : ∀ x y : Share A K B, le v x y → x.hollow (dead v) → y.hollow (dead v))
    (m1 : a.MatchR le v b) (m2 : b.MatchR le v c) : a.MatchR le v c := by
  have lay1 := layout_eq_of_matchR' (fun x y _ _ h => Ly x y h) m1
  have lay2 := layout_eq_of_matchR' (fun x y _ _ h => Ly x y h) m2
  by_cases hc : c.hollow (dead v) = true
  · exact .inl ⟨hc, lay1.trans lay2⟩
  rcases m2 with ⟨e, -⟩ | m2
  · exact _root_.absurd e hc
  have hb : b.hollow (dead v) = false := by
    cases hb : b.hollow (dead v)
    · rfl
    · exact _root_.absurd (hollow_of_matchR' (fun x y _ _ h => Ny x y h) (.inr m2) hb) hc
  rcases m1 with ⟨e, -⟩ | m1
  · rw [e] at hb; cases hb
  refine .inr ?_
  by_cases ha : a.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 ha
    exact matchS_absurd_left.2 ((matchS_absurd_left.1 m1).symm.trans lay2).symm
  replace ha := Bool.eq_false_iff.2 ha
  have hb' := not_absurd_of_matchS m1 ha
  cases c with
  | absurd L => exact _root_.absurd (not_absurd_of_matchS m2 hb') (by simp [isAbsurd])
  | val _ =>
    cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchS] at m1 ⊢ <;> simp [isAbsurd] at ha
    exact LeafLe.trans m1 m2
  | fn _ _ _ =>
    cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchS] at m1 ⊢ <;> simp [isAbsurd] at ha
    exact ⟨m1.1.trans m2.1, FnNode.le_trans m1.2 m2.2⟩
  | tuple _ =>
    cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchS] at m1 ⊢ <;> simp [isAbsurd] at ha
    exact forall₂_trans_mem m1 m2 fun x hx y hy z hz g h => Tr x y z (by
      have := size_lt_of_mem hx; have := size_lt_of_mem hy; have := size_lt_of_mem hz; omega) g h
  | variant _ ρalts =>
    cases b with
    | variant _ τalts =>
      simp only [MatchS] at m2
      cases a with
      | variant _ σalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, h2⟩ := m2
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨x'', hx'', e2, f2⟩ := h2 x' hx'
        exact ⟨x'', hx'', e1.trans e2, forall₂_trans_mem f1 f2 fun p hp q hq r hr g h =>
          Tr p q r (by
            have := size_lt_of_mem_variant (b := ‹B›) (show (x.1, x.2) ∈ σalts from hx) hp
            have := size_lt_of_mem_variant (b := ‹B›) (show (x'.1, x'.2) ∈ τalts from hx') hq
            have := size_lt_of_mem_variant (b := ‹B›) (show (x''.1, x''.2) ∈ ρalts from hx'') hr
            omega) g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchS] at m1
    | absurd _ => simp [isAbsurd] at hb'
    | _ => simp only [MatchS] at m2
  | ex ρas _ ρalts =>
    cases b with
    | ex τas _ τalts =>
      simp only [MatchS] at m2
      cases a with
      | ex σas _ σalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, has2, h2⟩ := m2
        obtain ⟨rfl, has1, h1⟩ := m1
        refine ⟨rfl, has1.trans has2, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨x'', hx'', e2, f2⟩ := h2 x' hx'
        exact ⟨x'', hx'', e1.trans e2, forall₂_trans_mem f1 f2 fun p hp q hq r hr g h =>
          Tr p q r (by
            have := size_lt_of_mem_ex (as := σas) (b := ‹B›) (show (x.1, x.2) ∈ σalts from hx) hp
            have := size_lt_of_mem_ex (as := τas) (b := ‹B›) (show (x'.1, x'.2) ∈ τalts from hx') hq
            have := size_lt_of_mem_ex (as := ρas) (b := ‹B›) (show (x''.1, x''.2) ∈ ρalts from hx'') hr
            omega) g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchS] at m1
    | absurd _ => simp [isAbsurd] at hb'
    | _ => simp only [MatchS] at m2
  | nom _ ρnalts =>
    cases b with
    | ex τas _ τalts =>
      simp only [MatchS] at m2
      cases a with
      | ex σas _ σalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, h2⟩ := m2
        obtain ⟨rfl, has1, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨alt, halt, e2, hlen, hpos, γs, has2, f2⟩ := h2 x' hx'
        refine ⟨alt, halt, e1.trans e2, has1.length_eq.trans hlen, hpos, γs, has1.trans has2,
          forall₂_trans_mem f1 f2 fun p hp q hq r hr g h => Tr p q r (by
            have := size_lt_of_mem_ex (as := σas) (b := ‹B›) (show (x.1, x.2) ∈ σalts from hx) hp
            have := size_lt_of_mem_ex (as := τas) (b := ‹B›) (show (x'.1, x'.2) ∈ τalts from hx') hq
            have := size_lt_of_mem_nom (b := ‹B›) halt hr
            omega) g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchS] at m1
    | variant _ τalts =>
      simp only [MatchS] at m2
      cases a with
      | variant _ σalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, h2⟩ := m2
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨x', hx', e1, f1⟩ := h1 x hx
        obtain ⟨alt, halt, e2, h0, f2⟩ := h2 x' hx'
        refine ⟨alt, halt, e1.trans e2, h0, forall₂_trans_mem f1 f2 fun p hp q hq r hr g h =>
          Tr p q r (by
            have := size_lt_of_mem_variant (b := ‹B›) (show (x.1, x.2) ∈ σalts from hx) hp
            have := size_lt_of_mem_variant (b := ‹B›) (show (x'.1, x'.2) ∈ τalts from hx') hq
            have := size_lt_of_mem_nom (b := ‹B›) halt hr
            omega) g h⟩
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchS] at m1
    | nom _ τnalts =>
      simp only [MatchS] at m2
      obtain ⟨rfl, h2⟩ := m2
      cases a with
      | ex σas _ σalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨alt, halt, e1, hlen, hpos, γs, has, f1⟩ := h1 x hx
        obtain ⟨alt', halt', e2, hm, f2⟩ := h2 alt halt
        refine ⟨alt', halt', e1.trans e2, hlen.trans hm, hm ▸ hpos, hm ▸ γs,
          (List.ofFn_cast hm γs).symm ▸ has, forall₂_trans_mem f1 (f2 γs) fun p hp q hq r hr g h =>
            Tr p q r (by
              have := size_lt_of_mem_ex (as := σas) (b := ‹B›) (show (x.1, x.2) ∈ σalts from hx) hp
              have := size_lt_of_mem_nom (b := ‹B›) halt hq
              have := size_lt_of_mem_nom (b := ‹B›) halt' hr
              omega) g h⟩
      | variant _ σalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨alt, halt, e1, h0, f1⟩ := h1 x hx
        obtain ⟨alt', halt', e2, hm, f2⟩ := h2 alt halt
        have h0' : alt'.exCount = 0 := hm.symm.trans h0
        have hf2 := f2 (fun i => (h0 ▸ i).elim0)
        rw [NomAlt.inst_zero h0'] at hf2
        refine ⟨alt', halt', e1.trans e2, h0', forall₂_trans_mem f1 hf2 fun p hp q hq r hr g h =>
          Tr p q r (by
            have := size_lt_of_mem_variant (b := ‹B›) (show (x.1, x.2) ∈ σalts from hx) hp
            have := size_lt_of_mem_nom (b := ‹B›) halt hq
            have := size_lt_of_mem_nom (b := ‹B›) halt' hr
            omega) g h⟩
      | nom _ σnalts =>
        simp only [MatchS] at m1 ⊢
        obtain ⟨rfl, h1⟩ := m1
        refine ⟨rfl, fun alt halt => ?_⟩
        obtain ⟨alt', halt', e1, hm1, f1⟩ := h1 alt halt
        obtain ⟨alt'', halt'', e2, hm2, f2⟩ := h2 alt' halt'
        refine ⟨alt'', halt'', e1.trans e2, hm1.trans hm2, fun γs => ?_⟩
        rw [fin_cast_trans hm1 hm2 γs]
        exact forall₂_trans_mem (f1 γs) (f2 (hm1 ▸ γs)) fun p hp q hq r hr g h =>
          Tr p q r (by
            have := size_lt_of_mem_nom (b := ‹B›) halt hp
            have := size_lt_of_mem_nom (b := ‹B›) halt' hq
            have := size_lt_of_mem_nom (b := ‹B›) halt'' hr
            omega) g h
      | absurd _ => simp [isAbsurd] at ha
      | _ => simp only [MatchS] at m1
    | absurd _ => simp [isAbsurd] at hb'
    | _ => simp only [MatchS] at m2
  | ptr _ ρ =>
    cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchS] at m1 ⊢ <;> simp [isAbsurd] at ha
    obtain ⟨rfl, p2, o2⟩ := m2
    obtain ⟨rfl, p1, o1⟩ := m1
    refine ⟨rfl, pin_trans p1 p2, ?_⟩
    rcases o1 with g | ⟨hr, hn, hl⟩ <;> rcases o2 with h | ⟨hr', hn', hl'⟩
    · exact .inl (Tr _ _ _ (by simp [size]; omega) g h)
    · exact .inr ⟨hr', hn', (Ly _ _ g).trans hl'⟩
    · exact .inr ⟨hr, Ny _ _ h hn, hl.trans (Ly _ _ h)⟩
    · exact .inr ⟨hr', hn', hl.trans hl'⟩
  | edit _ _ _ _ _ =>
    cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchS] at m1 ⊢ <;> simp [isAbsurd] at ha
    obtain ⟨rfl, c2, p2, s2, d2⟩ := m2
    obtain ⟨rfl, c1, p1, s1, d1⟩ := m1
    exact ⟨rfl, Tr _ _ _ (by simp [size]; omega) c1 c2, p1.trans p2, Tr _ _ _ (by simp [size]; omega) s1 s2,
      fun u hu hd => d2 u hu (d1 u hu hd)⟩
  | read _ _ =>
    cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'
    cases a <;> simp only [MatchS] at m1 ⊢ <;> simp [isAbsurd] at ha
    obtain ⟨rfl, t2⟩ := m2
    obtain ⟨rfl, t1⟩ := m1
    exact ⟨rfl, Tr _ _ _ (by simp [size]; omega) t1 t2⟩
  | empty _ | none _ => simp [hollow] at hc
  | «show» _ _ => cases b <;> simp only [MatchS] at m2 <;> simp [isAbsurd] at hb'

end Head

/-! ### The read-only order -/

section ReadOnly
variable {w v : W} {σ τ ρ : Share A K B}

theorem leR_mono (h : w ⊩ σ ≤ʳ τ) (hv : w ≤ v) : v ⊩ σ ≤ʳ τ :=
  leR_iff.2 fun _ hu => leR_iff.1 h _ (hv.trans hu)

theorem layout_eq_of_leR (hl : w ⊩ σ ≤ʳ τ) : σ.layout = τ.layout := by
  induction h : sizeOf σ.layout using Nat.strong_induction_on generalizing w σ τ with
  | _ n ih =>
  have m := leR_iff.1 hl w le_rfl
  rw [← σ.layout_hdR (dead w), ← τ.layout_hdR (dead w)]
  exact Head.layout_eq_of_matchR_lay (fun x y hx hxy => ih _ (by rw [Share.layout_hdR] at hx; omega) hxy rfl) m

theorem hollow_of_leR (hl : w ⊩ σ ≤ʳ τ) (hs : σ.hollow (dead w)) : τ.hollow (dead w) := by
  induction h : sizeOf σ.layout using Nat.strong_induction_on generalizing σ τ with
  | _ n ih =>
  have m := leR_iff.1 hl w le_rfl
  rw [← Share.hollow_hdR] at hs ⊢
  exact Head.hollow_of_matchR_lay
    (fun x y hx hxy hx' => ih _ (by rw [Share.layout_hdR] at hx; omega) hxy hx' rfl) m hs

theorem leR_refl (w : W) (σ : Share A K B) : w ⊩ σ ≤ʳ σ :=
  LeR.coind (fun _ x y => x = y) (fun _ x _ e _ _ => by
    subst e; exact Head.matchR_refl (x.hdR_ne_show _) fun _ _ => rfl) rfl

theorem leR_trans (h₁ : w ⊩ σ ≤ʳ τ) (h₂ : w ⊩ τ ≤ʳ ρ) : w ⊩ σ ≤ʳ ρ := by
  have Ly : ∀ {u : W} {x y : Share A K B}, Relation.TransGen (LeR u) x y → x.layout = y.layout := by
    intro u x y c
    induction c with
    | single g => exact layout_eq_of_leR g
    | tail _ g ih => exact ih.trans (layout_eq_of_leR g)
  have Ny : ∀ {u : W} {x y : Share A K B}, Relation.TransGen (LeR u) x y → x.hollow (dead u) →
      y.hollow (dead u) := by
    intro u x y c hx
    induction c with
    | single g => exact hollow_of_leR g hx
    | tail _ g ih => exact hollow_of_leR g ih
  refine LeR.coind (fun u => Relation.TransGen (LeR u)) (fun u x z c v hv => ?_)
    (Relation.TransGen.tail (Relation.TransGen.single h₁) h₂)
  have one : ∀ {x y : Share A K B}, u ⊩ x ≤ʳ y →
      (x.hdR (dead v)).MatchR (fun u => Relation.TransGen (LeR u)) v (y.hdR (dead v)) := fun g =>
    Head.matchR_mono (fun _ _ _ g => Relation.TransGen.single g) (leR_iff.1 g v hv)
  induction c with
  | single g => exact one g
  | tail _ g ih =>
    exact Head.matchR_trans (fun _ _ _ _ => Relation.TransGen.trans) (fun _ _ => Ly) (fun _ _ => Ny) ih (one g)

/-- The read-only order at the heads of a world, between heads of shares. -/
theorem Head.matchR_trans_le {a b c : Head A K B} (m1 : a.MatchR LeR v b) (m2 : b.MatchR LeR v c) :
    a.MatchR LeR v c :=
  Head.matchR_trans (fun _ _ _ _ g k => leR_trans g k) (fun _ _ => layout_eq_of_leR)
    (fun _ _ g => hollow_of_leR g) m1 m2

end ReadOnly

namespace Head
variable {le : Rel W A K B} {v : W}

theorem match_refl {h : Head A K B} (H : ∀ σ, σ.size < h.size → le v σ σ) : h.Match le v h := by
  cases h with
  | tuple σs => exact (match_tuple' rfl).2 ⟨_, rfl, forall₂_refl_mem fun σ hσ => H σ (size_lt_of_mem hσ)⟩
  | variant b alts =>
    exact (match_variant' rfl).2 ⟨_, rfl, fun a ha => ⟨a, ha, rfl, forall₂_refl_mem fun σ hσ =>
      H σ (size_lt_of_mem_variant (show (a.1, a.2) ∈ alts from ha) hσ)⟩⟩
  | ex as b alts =>
    exact (match_ex' rfl).2 ⟨as, alts, rfl, AtomsEq.refl v as, fun a ha => ⟨a, ha, rfl, forall₂_refl_mem fun σ hσ =>
      H σ (size_lt_of_mem_ex (as := as) (show (a.1, a.2) ∈ alts from ha) hσ)⟩⟩
  | nom b nalts =>
    exact (match_nom' rfl).2 (.inr (.inr ⟨nalts, rfl, fun alt halt => ⟨alt, halt, rfl, rfl, fun γs =>
      forall₂_refl_mem fun σ hσ => H σ (size_lt_of_mem_nom halt hσ)⟩⟩))
  | ptr _ σ => exact (match_ptr' rfl).2 (.inl ⟨_, rfl, .inr rfl, .inl (H σ (by simp [size]))⟩)
  | edit C P a σ L =>
    exact (match_edit' rfl).2 ⟨_, _, _, _, rfl, H C (by simp [size]; omega), H P (by simp [size]; omega),
      H σ (by simp [size]; omega), fun _ _ h => h⟩
  | val k => exact (match_val' rfl).2 ⟨k, rfl, LeafLe.refl v k⟩
  | fn n as b => exact (match_fn' rfl).2 ⟨n, as, rfl, FnNode.le_refl v n as⟩
  | «show» T L =>
    exact (match_show' rfl).2 ⟨rfl, fun h => by simpa [silent] using h⟩
  | read T L => exact (match_read' rfl).2 ⟨T, rfl, leR_refl v T⟩
  | absurd L => exact absurd_match.2 rfl
  | _ => simp [Match, layout]

theorem layout_eq_of_match' {h h' : Head A K B}
    (H : ∀ σ τ, σ.size < h.size → τ.size < h'.size → le v σ τ → σ.layout = τ.layout)
    (m : h.Match le v h') : h.layout = h'.layout := by
  by_cases ha : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 ha; exact (absurd_match.1 m).symm
  replace ha := Bool.eq_false_iff.2 ha
  cases h' with
  | absurd L => rw [match_absurd.1 m]
  | empty L => exact (match_empty.1 m).2
  | none L => exact match_none.1 m
  | «show» T L => exact ((match_show' ha).1 m).1
  | read T L => obtain ⟨_, rfl, -⟩ := (match_read' ha).1 m; rfl
  | fn _ _ _ => obtain ⟨_, _, rfl, -⟩ := (match_fn' ha).1 m; rfl
  | val _ =>
    obtain ⟨_, rfl, hk⟩ := (match_val' ha).1 m
    exact LeafLe.lay_eq hk
  | tuple τs =>
    obtain ⟨σs, rfl, hf⟩ := (match_tuple' ha).1 m
    simp only [layout, Layout.tuple.injEq]
    exact map_eq_of_forall₂ (forall₂_imp_mem hf fun σ hσ τ hτ =>
      H σ τ (size_lt_of_mem hσ) (size_lt_of_mem hτ))
  | variant b alts' => obtain ⟨alts, rfl, -⟩ := (match_variant' ha).1 m; rfl
  | ex as' b alts' => obtain ⟨_, _, rfl, -⟩ := (match_ex' ha).1 m; rfl
  | nom b nalts' =>
    rcases (match_nom' ha).1 m with ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> rfl
  | ptr _ τ =>
    rcases (match_ptr' ha).1 m with ⟨σ, rfl, -, hl | ⟨-, -, hl⟩⟩ | ⟨-, -, -, -, e⟩
    · simp only [layout, Layout.ptr.injEq, true_and]
      exact H σ τ (by simp [size]) (by simp [size]) hl
    · simp [layout, hl]
    · exact e
  | edit C' P' a' σ' L' => obtain ⟨_, _, _, _, rfl, -⟩ := (match_edit' ha).1 m; rfl

theorem not_absurd_of_match {h h' : Head A K B} (m : h.Match le v h') (ha : h.isAbsurd = false) :
    h'.isAbsurd = false := by
  cases h' <;> simp_all [isAbsurd]

theorem silent_of_match {h h' : Head A K B} (m : h.Match le v h') (hn : h.silent (dead v)) :
    h'.silent (dead v) := by
  cases h <;> simp only [silent, Bool.false_eq_true] at hn
  all_goals cases h' <;> simp_all [Match, silent, isAbsurd]

theorem layout_eq_of_match_lay {h h' : Head A K B}
    (H : ∀ σ τ, sizeOf σ.layout < sizeOf h.layout → le v σ τ → σ.layout = τ.layout)
    (m : h.Match le v h') : h.layout = h'.layout := by
  by_cases ha : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 ha; exact (absurd_match.1 m).symm
  replace ha := Bool.eq_false_iff.2 ha
  cases h' with
  | absurd L => rw [match_absurd.1 m]
  | empty L => exact (match_empty.1 m).2
  | none L => exact match_none.1 m
  | «show» T L => exact ((match_show' ha).1 m).1
  | read T L => obtain ⟨_, rfl, -⟩ := (match_read' ha).1 m; rfl
  | fn _ _ _ => obtain ⟨_, _, rfl, -⟩ := (match_fn' ha).1 m; rfl
  | val _ =>
    obtain ⟨_, rfl, hk⟩ := (match_val' ha).1 m
    exact LeafLe.lay_eq hk
  | tuple τs =>
    obtain ⟨σs, rfl, hf⟩ := (match_tuple' ha).1 m
    simp only [layout, Layout.tuple.injEq]
    exact map_eq_of_forall₂ (forall₂_imp_mem hf fun σ hσ τ _ => H σ τ
      (by simp only [layout]; exact Layout.sizeOf_lt_tuple (List.mem_map_of_mem hσ)))
  | variant b alts' => obtain ⟨alts, rfl, -⟩ := (match_variant' ha).1 m; rfl
  | ex as' b alts' => obtain ⟨_, _, rfl, -⟩ := (match_ex' ha).1 m; rfl
  | nom b nalts' =>
    rcases (match_nom' ha).1 m with ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> rfl
  | ptr _ τ =>
    rcases (match_ptr' ha).1 m with ⟨σ, rfl, -, hl | ⟨-, -, hl⟩⟩ | ⟨-, -, -, -, e⟩
    · simp only [layout, Layout.ptr.injEq, true_and]
      exact H σ τ (by simp only [layout]; exact Layout.sizeOf_lt_ptr) hl
    · simp [layout, hl]
    · exact e
  | edit C' P' a' σ' L' => obtain ⟨_, _, _, _, rfl, -⟩ := (match_edit' ha).1 m; rfl

theorem complete_of_match_of {a b : Head A K B}
    (Cp : ∀ x y : Share A K B, le v x y → y.complete (dead v) → x.complete (dead v))
    (m : a.Match le v b) (hb : b.complete (dead v)) : a.complete (dead v) := by
  by_cases hab : a.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 hab; exact complete_absurd
  replace hab := Bool.eq_false_iff.2 hab
  cases b with
  | absurd L => rw [match_absurd.1 m]; exact complete_absurd
  | empty L => exact (match_empty.1 m).1
  | val _ => obtain ⟨_, rfl, -⟩ := (match_val' hab).1 m; exact complete_val
  | fn _ _ _ => obtain ⟨_, _, rfl, -⟩ := (match_fn' hab).1 m; exact fun g => g
  | tuple τs =>
    obtain ⟨σs, rfl, hf⟩ := (match_tuple' hab).1 m
    simp only [complete_tuple] at hb ⊢
    exact forall₂_imp_left hf (fun _ _ _ _ hxy hy => Cp _ _ hxy hy) hb
  | variant b alts' =>
    obtain ⟨alts, rfl, hf⟩ := (match_variant' hab).1 m
    simp only [complete_variant] at hb ⊢
    intro a ha x hx
    obtain ⟨a', ha', -, hfa⟩ := hf a ha
    obtain ⟨y, hy, hxy⟩ := forall₂_exists_of_mem hfa hx
    exact Cp _ _ hxy (hb a' ha' y hy)
  | ex as' b alts' =>
    obtain ⟨as, alts, rfl, -, hf⟩ := (match_ex' hab).1 m
    simp only [complete_ex] at hb ⊢
    intro a ha x hx
    obtain ⟨a', ha', -, hfa⟩ := hf a ha
    obtain ⟨y, hy, hxy⟩ := forall₂_exists_of_mem hfa hx
    exact Cp _ _ hxy (hb a' ha' y hy)
  | nom b nalts' =>
    simp only [complete_nom] at hb
    rcases (match_nom' hab).1 m with ⟨as, alts, rfl, hf⟩ | ⟨alts, rfl, hf⟩ | ⟨nalts, rfl, hf⟩
    · simp only [complete_ex]
      intro a ha x hx
      obtain ⟨alt, halt, -, -, -, γs, -, hfa⟩ := hf a ha
      obtain ⟨y, hy, hxy⟩ := forall₂_exists_of_mem hfa hx
      exact Cp _ _ hxy (hb alt halt γs y hy)
    · simp only [complete_variant]
      intro a ha x hx
      obtain ⟨alt, halt, -, h0, hfa⟩ := hf a ha
      obtain ⟨y, hy, hxy⟩ := forall₂_exists_of_mem hfa hx
      exact Cp _ _ hxy (hb alt halt _ y hy)
    · simp only [complete_nom]
      intro alt halt γs x hx
      obtain ⟨alt', halt', -, hm, hfa⟩ := hf alt halt
      obtain ⟨y, hy, hxy⟩ := forall₂_exists_of_mem (hfa γs) hx
      exact Cp _ _ hxy (hb alt' halt' (hm ▸ γs) y hy)
  | ptr _ τ' =>
    rcases (match_ptr' hab).1 m with ⟨σ', rfl, -⟩ | ⟨-, -, ha, -⟩
    · exact complete_ptr
    · exact ha
  | none | edit | «show» | read => simp at hb

theorem match_trans_of {a b c : Head A K B}
    (Tr : ∀ x y z : Share A K B, le v x y → le v y z → le v x z)
    (Ly : ∀ x y : Share A K B, le v x y → x.layout = y.layout)
    (Nn : ∀ x y : Share A K B, le v x y → x.silent (dead v) → y.silent (dead v))
    (Cp : ∀ x y : Share A K B, le v x y → y.complete (dead v) → x.complete (dead v))
    (m1 : a.Match le v b) (m2 : b.Match le v c) : a.Match le v c := by
  have L1 := layout_eq_of_match' (fun x y _ _ => Ly x y) m1
  by_cases haa : a.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 haa
    exact absurd_match.2 ((layout_eq_of_match' (fun x y _ _ => Ly x y) m2).symm.trans (absurd_match.1 m1))
  replace haa := Bool.eq_false_iff.2 haa
  have hba := not_absurd_of_match m1 haa
  cases c with
  | absurd L => exact _root_.absurd (not_absurd_of_match m2 hba) (by simp [isAbsurd])
  | «show» T' L =>
    obtain ⟨hl, hn⟩ := (match_show' hba).1 m2
    exact (match_show' haa).2 ⟨L1.trans hl, fun h => hn (silent_of_match m1 h)⟩
  | read T' L =>
    obtain ⟨T₀, rfl, h2⟩ := (match_read' hba).1 m2
    obtain ⟨T₁, rfl, h1⟩ := (match_read' haa).1 m1
    exact (match_read' haa).2 ⟨T₁, rfl, leR_trans h1 h2⟩
  | val _ =>
    obtain ⟨_, rfl, h2⟩ := (match_val' hba).1 m2
    obtain ⟨_, rfl, h1⟩ := (match_val' haa).1 m1
    exact (match_val' haa).2 ⟨_, rfl, LeafLe.trans h1 h2⟩
  | fn _ _ _ =>
    obtain ⟨_, _, rfl, h2⟩ := (match_fn' hba).1 m2
    obtain ⟨_, _, rfl, h1⟩ := (match_fn' haa).1 m1
    exact (match_fn' haa).2 ⟨_, _, rfl, FnNode.le_trans h1 h2⟩
  | empty L =>
    obtain ⟨hc, hl⟩ := match_empty.1 m2
    exact match_empty.2 ⟨complete_of_match_of Cp m1 hc, L1.trans hl⟩
  | none L => exact match_none.2 (L1.trans (match_none.1 m2))
  | tuple ρs =>
    obtain ⟨τs, rfl, h2⟩ := (match_tuple' hba).1 m2
    obtain ⟨σs, rfl, h1⟩ := (match_tuple' haa).1 m1
    exact (match_tuple' haa).2 ⟨_, rfl, forall₂_trans_mem h1 h2 fun x _ y _ z _ g h => Tr x y z g h⟩
  | variant t ρalts =>
    obtain ⟨τalts, rfl, h2⟩ := (match_variant' hba).1 m2
    obtain ⟨σalts, rfl, h1⟩ := (match_variant' haa).1 m1
    refine (match_variant' haa).2 ⟨_, rfl, fun x hx => ?_⟩
    obtain ⟨x', hx', e1, f1⟩ := h1 x hx
    obtain ⟨x'', hx'', e2, f2⟩ := h2 x' hx'
    exact ⟨x'', hx'', e1.trans e2, forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => Tr p q r g h⟩
  | ex ρas t ρalts =>
    obtain ⟨τas, τalts, rfl, has2, h2⟩ := (match_ex' hba).1 m2
    obtain ⟨σas, σalts, rfl, has1, h1⟩ := (match_ex' haa).1 m1
    refine (match_ex' haa).2 ⟨σas, σalts, rfl, has1.trans has2, fun x hx => ?_⟩
    obtain ⟨x', hx', e1, f1⟩ := h1 x hx
    obtain ⟨x'', hx'', e2, f2⟩ := h2 x' hx'
    exact ⟨x'', hx'', e1.trans e2, forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => Tr p q r g h⟩
  | nom t ρnalts =>
    rcases (match_nom' hba).1 m2 with ⟨τas, τalts, rfl, h2⟩ | ⟨τalts, rfl, h2⟩ | ⟨τnalts, rfl, h2⟩
    · obtain ⟨σas, σalts, rfl, has1, h1⟩ := (match_ex' haa).1 m1
      refine (match_nom' haa).2 (.inl ⟨σas, σalts, rfl, fun x hx => ?_⟩)
      obtain ⟨x', hx', e1, f1⟩ := h1 x hx
      obtain ⟨alt, halt, e2, hlen, hpos, γs, has2, f2⟩ := h2 x' hx'
      exact ⟨alt, halt, e1.trans e2, has1.length_eq.trans hlen, hpos, γs, has1.trans has2,
        forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => Tr p q r g h⟩
    · obtain ⟨σalts, rfl, h1⟩ := (match_variant' haa).1 m1
      refine (match_nom' haa).2 (.inr (.inl ⟨σalts, rfl, fun x hx => ?_⟩))
      obtain ⟨x', hx', e1, f1⟩ := h1 x hx
      obtain ⟨alt, halt, e2, h0, f2⟩ := h2 x' hx'
      exact ⟨alt, halt, e1.trans e2, h0, forall₂_trans_mem f1 f2 fun p _ q _ r _ g h => Tr p q r g h⟩
    · rcases (match_nom' haa).1 m1 with ⟨σas, σalts, rfl, h1⟩ | ⟨σalts, rfl, h1⟩ | ⟨σnalts, rfl, h1⟩
      · refine (match_nom' haa).2 (.inl ⟨σas, σalts, rfl, fun x hx => ?_⟩)
        obtain ⟨alt, halt, e1, hlen, hpos, γs, has, f1⟩ := h1 x hx
        obtain ⟨alt', halt', e2, hm, f2⟩ := h2 alt halt
        exact ⟨alt', halt', e1.trans e2, hlen.trans hm, hm ▸ hpos, hm ▸ γs,
          (List.ofFn_cast hm γs).symm ▸ has, forall₂_trans_mem f1 (f2 γs) fun p _ q _ r _ g h => Tr p q r g h⟩
      · refine (match_nom' haa).2 (.inr (.inl ⟨σalts, rfl, fun x hx => ?_⟩))
        obtain ⟨alt, halt, e1, h0, f1⟩ := h1 x hx
        obtain ⟨alt', halt', e2, hm, f2⟩ := h2 alt halt
        have h0' : alt'.exCount = 0 := hm.symm.trans h0
        have hf2 := f2 (fun i => (h0 ▸ i).elim0)
        rw [NomAlt.inst_zero h0'] at hf2
        exact ⟨alt', halt', e1.trans e2, h0', forall₂_trans_mem f1 hf2 fun p _ q _ r _ g h => Tr p q r g h⟩
      · refine (match_nom' haa).2 (.inr (.inr ⟨σnalts, rfl, fun alt halt => ?_⟩))
        obtain ⟨alt', halt', e1, hm1, f1⟩ := h1 alt halt
        obtain ⟨alt'', halt'', e2, hm2, f2⟩ := h2 alt' halt'
        refine ⟨alt'', halt'', e1.trans e2, hm1.trans hm2, fun γs => ?_⟩
        rw [fin_cast_trans hm1 hm2 γs]
        exact forall₂_trans_mem (f1 γs) (f2 (hm1 ▸ γs)) fun p _ q _ r _ g h => Tr p q r g h
  | edit C P x σ L =>
    obtain ⟨C', P', x', σ', rfl, h1, h2, h3, h4⟩ := (match_edit' hba).1 m2
    obtain ⟨C'', P'', x'', σ'', rfl, g1, g2, g3, g4⟩ := (match_edit' haa).1 m1
    exact (match_edit' haa).2 ⟨_, _, _, _, rfl, Tr _ _ _ g1 h1, Tr _ _ _ h2 g2, Tr _ _ _ g3 h3,
      fun u hu hd => h4 u hu (g4 u hu hd)⟩
  | ptr _ ρ' =>
    rw [match_ptr' hba] at m2; rw [match_ptr' haa]
    rcases m2 with ⟨τ', rfl, p2, o2⟩ | ⟨hr, hp, hb, hn, hl⟩
    · rcases (match_ptr' haa).1 m1 with ⟨σ', rfl, p1, o1⟩ | ⟨hr1, hp1, ha, hn1, hl1⟩
      · refine .inl ⟨σ', rfl, pin_trans p1 p2, ?_⟩
        rcases o1 with g | ⟨hr, hn, hl⟩ <;> rcases o2 with h | ⟨hr', hn', hl'⟩
        · exact .inl (Tr _ _ _ g h)
        · exact .inr ⟨hr', hn', (Ly _ _ g).trans hl'⟩
        · exact .inr ⟨hr, Nn _ _ h hn, hl.trans (Ly _ _ h)⟩
        · exact .inr ⟨hr', hn', hl.trans hl'⟩
      · have hp' : ρ'.pinOf = Option.none := p2.elim id fun e => e ▸ hp1
        rcases o2 with h | ⟨-, hn', hl'⟩
        · exact .inr ⟨hr1, hp', ha, Nn _ _ h hn1, hl1.trans (by rw [Ly _ _ h])⟩
        · exact .inr ⟨hr1, hp', ha, hn', hl1.trans (by rw [hl'])⟩
    · exact .inr ⟨hr, hp, complete_of_match_of Cp m1 hb, hn, L1.trans hl⟩

end Head

/-- An incomplete head; the components are tested by `P`. -/
def Head.Inc (d : A → Bool) (P : Share A K B → Prop) : Head A K B → Prop
  | .tuple σs => ∃ σ ∈ σs, P σ
  | .variant _ alts => ∃ a ∈ alts, ∃ σ ∈ a.2, P σ
  | .ex _ _ alts => ∃ a ∈ alts, ∃ σ ∈ a.2, P σ
  | .nom _ nalts => ∃ alt ∈ nalts, ∃ γs : Fin alt.exCount → A, ∃ σ ∈ alt.inst γs, P σ
  | h => ¬ h.complete d

/-- Incompleteness found within `n` fields. -/
def Share.IncN (d : A → Bool) : ℕ → Share A K B → Prop
  | 0, σ => (σ.hd d).Inc d fun _ => False
  | n + 1, σ => (σ.hd d).Inc d (IncN d n)

omit [Worlds W A] [LeafLe W K] in
theorem Head.complete_of_inc {d : A → Bool} {P : Share A K B → Prop}
    (HP : ∀ x, P x → ¬ x.complete d) {h : Head A K B} (hi : h.Inc d P) : ¬ h.complete d := by
  cases h with
  | tuple σs =>
    obtain ⟨σ, hσ, p⟩ := hi
    exact fun hc => HP σ p (complete_tuple.1 hc σ hσ)
  | variant b alts =>
    obtain ⟨a, ha, σ, hσ, p⟩ := hi
    exact fun hc => HP σ p (complete_variant.1 hc a ha σ hσ)
  | ex as b alts =>
    obtain ⟨a, ha, σ, hσ, p⟩ := hi
    exact fun hc => HP σ p (complete_ex.1 hc a ha σ hσ)
  | nom b nalts =>
    obtain ⟨alt, halt, γs, σ, hσ, p⟩ := hi
    exact fun hc => HP σ p (complete_nom.1 hc alt halt γs σ hσ)
  | _ => exact hi

namespace Share
variable {d : A → Bool}

theorem complete_of_incN : ∀ {n : ℕ} {σ : Share A K B}, σ.IncN d n → ¬ σ.complete d
  | 0, σ, hi => by rw [← complete_hd]; exact Head.complete_of_inc (fun _ h => h.elim) hi
  | _ + 1, σ, hi => by rw [← complete_hd]; exact Head.complete_of_inc (fun _ h => complete_of_incN h) hi

theorem incN_congr {σ τ : Share A K B} (e : σ.hd d = τ.hd d) : ∀ {n : ℕ}, σ.IncN d n ↔ τ.IncN d n
  | 0 => by simp only [IncN, e]
  | _ + 1 => by simp only [IncN, e]

theorem incN_of_gap {σ : Share A K B} (g : σ.Gap d) : ∃ n, σ.IncN d n := by
  induction g with
  | none => exact ⟨0, by simp [IncN, Share.hd, Head.Inc]⟩
  | live h ha =>
    refine ⟨0, ?_⟩
    rename_i π _ _
    simp only [IncN, hd_alive ha]
    cases π with
    | edit C P => exact absurd rfl (h C P)
    | _ => simp [Head.Inc]
  | liveEdit ha hs => exact ⟨0, by simp [IncN, hd_alive ha, hs, Head.Inc]⟩
  | dead ha _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m, (incN_congr (hd_dead ha)).2 hm⟩
  | pin _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m, (incN_congr hd_pin).2 hm⟩
  | tuple hσ _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, _, hσ, hm⟩
  | variant ha hσ _ ih =>
    obtain ⟨m, hm⟩ := ih
    rename_i alts _ _ _
    cases alts with
    | nil => simp at ha
    | cons => exact ⟨m + 1, _, ha, _, hσ, hm⟩
  | ex eh _ ih =>
    obtain ⟨m, hm⟩ := ih
    cases m with
    | zero =>
      simp only [IncN, eh, Head.Inc] at hm
      obtain ⟨_, _, _, _, f⟩ := hm; exact f.elim
    | succ k =>
      refine ⟨k + 1, ?_⟩
      simp only [IncN, Share.hd, eh, Head.ofEx, Head.Inc]
      simpa [IncN, eh, Head.Inc] using hm
  | @nom b kc as σs alt γs τ ha hσ _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, ?_⟩
    simp only [IncN, hd]
    cases e : Leaf.unfoldEx b kc as σs with
    | nil => rw [e] at ha; cases ha
    | cons x xs =>
      simp only [Head.ofNomAlts]
      split_ifs with hz
      · have h0 : alt.exCount = 0 := NomAlt.allZero_iff.1 hz alt (e ▸ ha)
        rw [NomAlt.inst_zero h0] at hσ
        exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ ha, h0, rfl⟩, τ, hσ, hm⟩
      · exact ⟨alt, e ▸ ha, γs, τ, hσ, hm⟩

theorem incN_of_complete (σ : Share A K B) (hc : ¬ σ.complete d) : ∃ n, σ.IncN d n :=
  incN_of_gap (Classical.not_not.1 hc)

end Share

theorem Head.inc_of_match {le : Rel W A K B} {v : W} {P Q : Share A K B → Prop} {a b : Head A K B}
    (HP : ∀ x, P x → ¬ x.complete (dead v)) (H : ∀ x y, le v x y → P x → Q y)
    (m : a.Match le v b) (ha : a.Inc (dead v) P) : b.Inc (dead v) Q := by
  have hac := complete_of_inc HP ha
  by_cases hab : a.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 hab; simp at hac
  replace hab := Bool.eq_false_iff.2 hab
  cases b with
  | absurd L => exact _root_.absurd (not_absurd_of_match m hab) (by simp [isAbsurd])
  | empty L => simp [(match_empty.1 m).1] at hac
  | val _ => obtain ⟨_, rfl, -⟩ := (match_val' hab).1 m; simp at hac
  | fn _ _ _ => obtain ⟨_, _, rfl, -⟩ := (match_fn' hab).1 m; exact (hac fun g => g).elim
  | ptr _ τ' =>
    rcases (match_ptr' hab).1 m with ⟨σ', rfl, -⟩ | ⟨-, -, hc, -⟩
    · simp at hac
    · simp [hc] at hac
  | tuple τs =>
    obtain ⟨σs, rfl, hf⟩ := (match_tuple' hab).1 m
    obtain ⟨σ, hσ, p⟩ := ha
    obtain ⟨τ, hτ, r⟩ := forall₂_exists_of_mem hf hσ
    exact ⟨τ, hτ, H σ τ r p⟩
  | variant t alts' =>
    obtain ⟨alts, rfl, hf⟩ := (match_variant' hab).1 m
    obtain ⟨x, hx, σ, hσ, p⟩ := ha
    obtain ⟨x', hx', -, f⟩ := hf x hx
    obtain ⟨τ, hτ, r⟩ := forall₂_exists_of_mem f hσ
    exact ⟨x', hx', τ, hτ, H σ τ r p⟩
  | ex as' t alts' =>
    obtain ⟨as, alts, rfl, -, hf⟩ := (match_ex' hab).1 m
    obtain ⟨x, hx, σ, hσ, p⟩ := ha
    obtain ⟨x', hx', -, f⟩ := hf x hx
    obtain ⟨τ, hτ, r⟩ := forall₂_exists_of_mem f hσ
    exact ⟨x', hx', τ, hτ, H σ τ r p⟩
  | nom t nalts' =>
    rcases (match_nom' hab).1 m with ⟨as, alts, rfl, hf⟩ | ⟨alts, rfl, hf⟩ | ⟨nalts, rfl, hf⟩
    · obtain ⟨x, hx, σ, hσ, p⟩ := ha
      obtain ⟨alt, halt, -, -, -, γs, -, f⟩ := hf x hx
      obtain ⟨τ, hτ, r⟩ := forall₂_exists_of_mem f hσ
      exact ⟨alt, halt, γs, τ, hτ, H σ τ r p⟩
    · obtain ⟨x, hx, σ, hσ, p⟩ := ha
      obtain ⟨alt, halt, -, h0, f⟩ := hf x hx
      obtain ⟨τ, hτ, r⟩ := forall₂_exists_of_mem f hσ
      exact ⟨alt, halt, _, τ, hτ, H σ τ r p⟩
    · obtain ⟨alt, halt, γs, σ, hσ, p⟩ := ha
      obtain ⟨alt', halt', -, hm, f⟩ := hf alt halt
      obtain ⟨τ, hτ, r⟩ := forall₂_exists_of_mem (f γs) hσ
      exact ⟨alt', halt', hm ▸ γs, τ, hτ, H σ τ r p⟩
  | none | edit | «show» | read => simp [Head.Inc]

section Laws
variable {w v : W} {σ τ ρ : Share A K B}

theorem le_match (h : w ⊩ σ ≤ τ) (hv : w ≤ v) : (σ.hd (dead v)).Match Le v (τ.hd (dead v)) :=
  (le_iff.1 h v hv).1

theorem le_duesG (h : w ⊩ σ ≤ τ) (hv : w ≤ v) {x : Guard × (Share A K B × Share A K B)}
    (hx : x ∈ σ.duesG (dead v)) : Chain (Le v) (τ.duesUnder (dead v) x.1) x.2.1 x.2.2 :=
  (le_iff.1 h v hv).2.2 x hx

theorem le_dues (h : w ⊩ σ ≤ τ) (hv : w ≤ v) {o : Share A K B × Share A K B} (ho : o ∈ σ.dues (dead v)) :
    Chain (Le v) (τ.dues (dead v)) o.1 o.2 :=
  let ⟨_, hg⟩ := Share.mem_dues_iff.1 ho; (le_duesG h hv hg).mono fun _ => Share.dues_of_duesUnder

theorem le_matchR (h : w ⊩ σ ≤ τ) (hv : w ≤ v) : (σ.hdR (dead v)).MatchR LeR v (τ.hdR (dead v)) :=
  (le_iff.1 h v hv).2.1

theorem le_mono (h : w ⊩ σ ≤ τ) (hv : w ≤ v) : v ⊩ σ ≤ τ :=
  le_iff.2 fun _ hu => le_iff.1 h _ (hv.trans hu)

/-- Reflexive on all shares, an insolvent dead borrow included: each due covers itself. -/
theorem le_refl (w : W) (σ : Share A K B) : w ⊩ σ ≤ σ :=
  Le.coind (fun _ x y => x = y) (fun _ x _ e _ _ => by
    subst e; exact ⟨Head.match_refl fun _ _ => rfl,
      Head.matchR_refl (x.hdR_ne_show _) fun _ _ => leR_refl _ _, fun _ ho => Chain.of_mem (fun _ => rfl) (Share.duesUnder_self ho)⟩) rfl

/-- Pairs of `S` unfold, in every later world, into chains of head matches against `S`, the reader's heads
    matching too. -/
def Unfolds (S : Rel W A K B) : Prop :=
  ∀ ⦃w v : W⦄ ⦃x y : Share A K B⦄, w ≤ v → S w x y →
    Relation.TransGen (fun x y => (x.hd (dead v)).Match S v (y.hd (dead v)) ∧
      (x.hdR (dead v)).MatchR LeR v (y.hdR (dead v))) x y

namespace Unfolds
variable {S : Rel W A K B} (hS : Unfolds S) {x y : Share A K B} {n : ℕ}
include hS

theorem layout_eq (h : S w x y) : x.layout = y.layout := by
  suffices H : ∀ n (w : W) (x y : Share A K B), sizeOf x.layout = n → S w x y → x.layout = y.layout from
    H _ w x y rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w x y hn h
  have one : ∀ {x y : Share A K B}, sizeOf x.layout = n → (x.hd (dead w)).Match S w (y.hd (dead w)) →
      x.layout = y.layout := by
    intro x y hn m
    rw [← x.layout_hd (dead w), ← y.layout_hd (dead w)]
    exact Head.layout_eq_of_match_lay
      (fun σ τ hσ g => ih _ (by rw [Share.layout_hd] at hσ; omega) w σ τ rfl g) m
  have c := hS le_rfl h; clear h
  induction c with
  | single m => exact one hn m.1
  | tail _ m ih' => exact ih'.trans (one (by rw [← ih']; exact hn) m.1)

theorem silent (hv : w ≤ v) (h : S w x y) (hn : x.silent (dead v)) : y.silent (dead v) := by
  have c := hS hv h; clear h
  rw [← Share.hd_silent] at hn ⊢
  induction c with
  | single m => exact Head.silent_of_match m.1 hn
  | tail _ m ih => exact Head.silent_of_match m.1 ih

theorem incN (hv : w ≤ v) (h : S w x y) (hi : x.IncN (dead v) n) : y.IncN (dead v) n := by
  induction n generalizing w x y with
  | zero =>
    have c := hS hv h; clear h
    induction c with
    | single m =>
      exact Head.inc_of_match (P := fun _ => False) (Q := fun _ => False) (fun _ h => h.elim)
        (fun _ _ _ h => h.elim) m.1 hi
    | tail _ m ih =>
      exact Head.inc_of_match (P := fun _ => False) (Q := fun _ => False) (fun _ h => h.elim)
        (fun _ _ _ h => h.elim) m.1 ih
  | succ n ihn =>
    have c := hS hv h; clear h
    induction c with
    | single m =>
      exact Head.inc_of_match (P := Share.IncN (dead v) n) (Q := Share.IncN (dead v) n)
        (fun _ h => Share.complete_of_incN h) (fun _ _ g p => ihn le_rfl g p) m.1 hi
    | tail _ m ih =>
      exact Head.inc_of_match (P := Share.IncN (dead v) n) (Q := Share.IncN (dead v) n)
        (fun _ h => Share.complete_of_incN h) (fun _ _ g p => ihn le_rfl g p) m.1 ih

theorem complete (hv : w ≤ v) (h : S w x y) (hc : y.complete (dead v)) : x.complete (dead v) := by
  by_contra hx
  obtain ⟨n, hn⟩ := x.incN_of_complete hx
  exact Share.complete_of_incN (hS.incN hv h hn) hc

theorem leR (h : S w x y) : w ⊩ x ≤ʳ y := by
  refine LeR.coind (fun u x y => (∃ u₀, u₀ ≤ u ∧ S u₀ x y) ∨ u ⊩ x ≤ʳ y) (fun u x y c v hv => ?_) (.inl ⟨w, le_rfl, h⟩)
  refine Head.matchR_mono (fun _ _ _ g => Or.inr g) ?_
  rcases c with ⟨u₀, hu, g⟩ | g
  · have c := hS (hu.trans hv) g; clear g
    induction c with
    | single m => exact m.2
    | tail _ m ih => exact Head.matchR_trans_le ih m.2
  · exact leR_iff.1 g v hv

end Unfolds

theorem le_unfolds : Unfolds (W := W) (A := A) (K := K) (B := B) Le :=
  fun _ _ _ _ hv h => Relation.TransGen.single ⟨le_match h hv, le_matchR h hv⟩

theorem layout_eq_of_le (hl : w ⊩ σ ≤ τ) : σ.layout = τ.layout := le_unfolds.layout_eq hl

theorem complete_of_le (hl : v ⊩ σ ≤ τ) (hc : τ.complete (dead v)) : σ.complete (dead v) :=
  le_unfolds.complete le_rfl hl hc

omit [Worlds W A] [LeafLe W K] in
theorem Share.silent_eq_false_of_complete {d : A → Bool} {σ : Share A K B} (h : σ.complete d) :
    σ.silent d = false := by
  cases hs : σ.silent d
  · rfl
  · rw [← Share.hd_silent] at hs
    rw [← Share.complete_hd] at h
    cases e : σ.hd d <;> rw [e] at hs h <;> simp_all [Head.silent]

theorem silent_of_le (hl : v ⊩ σ ≤ τ) (h : σ.silent (dead v)) : τ.silent (dead v) :=
  le_unfolds.silent le_rfl hl h

theorem leR_of_le (hl : w ⊩ σ ≤ τ) : w ⊩ σ ≤ʳ τ := le_unfolds.leR hl

theorem hollow_of_le (hl : v ⊩ σ ≤ τ) (h : σ.hollow (dead v)) : τ.hollow (dead v) :=
  hollow_of_leR (leR_of_le hl) h

/-- `R` closed under the order and composition, upward in the world. -/
def Upto (R : Rel W A K B) : Rel W A K B :=
  fun w => Relation.TransGen fun x y => (∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ w ⊩ x ≤ y

section Upto
variable {R : Rel W A K B} (h : ∀ w σ τ, R w σ τ → Step (Upto R) w σ τ)
include h

theorem Upto.unfolds : Unfolds (Upto R) := by
  have lnk : ∀ {w v : W} {x y : Share A K B}, w ≤ v → ((∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ w ⊩ x ≤ y) →
      (x.hd (dead v)).Match (Upto R) v (y.hd (dead v)) ∧ (x.hdR (dead v)).MatchR LeR v (y.hdR (dead v)) := by
    rintro w v x y hv (⟨w₀, hw, g⟩ | g)
    · exact ⟨(h w₀ x y g v (hw.trans hv)).1, (h w₀ x y g v (hw.trans hv)).2.1⟩
    · exact ⟨Head.match_mono (le' := Upto R) (fun _ _ _ g => Relation.TransGen.single (Or.inr g))
        (le_match g hv), le_matchR g hv⟩
  intro w v x y hv c
  unfold Upto at c
  induction c with
  | single g => exact Relation.TransGen.single (lnk hv g)
  | tail _ g ih => exact Relation.TransGen.tail ih (lnk hv g)

theorem Upto.step {w : W} {σ τ : Share A K B} (c : Upto R w σ τ) : Step (Upto R) w σ τ := by
  have hS := Upto.unfolds h
  have lnk : ∀ {x y : Share A K B}, ((∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ w ⊩ x ≤ y) → Step (Upto R) w x y := by
    rintro x y (⟨w₀, hw, g⟩ | g) v hv
    · exact h w₀ x y g v (hw.trans hv)
    · exact ⟨Head.match_mono (le' := Upto R) (fun _ _ _ g => Relation.TransGen.single (Or.inr g))
        (le_match g hv), le_matchR g hv,
        fun _ ho => (le_duesG g hv ho).mono_rel fun _ _ g => Relation.TransGen.single (Or.inr g)⟩
  have comp : ∀ {x y z : Share A K B}, Step (Upto R) w x y → Step (Upto R) w y z →
      Step (Upto R) w x z := by
    intro x y z s1 s2 v hv
    obtain ⟨m1, r1, d1⟩ := s1 v hv
    obtain ⟨m2, r2, d2⟩ := s2 v hv
    exact ⟨Head.match_trans_of (fun _ _ _ => Relation.TransGen.trans) (fun _ _ g => hS.layout_eq g)
      (fun _ _ g => hS.silent le_rfl g) (fun _ _ g => hS.complete le_rfl g) m1 m2,
      Head.matchR_trans_le r1 r2,
      fun o ho => Chain.closure (fun a b => Relation.TransGen.trans a b)
        (fun _ h' => by obtain ⟨g', hg, h⟩ := h'; exact (d2 _ h).mono fun _ => Share.duesUnder_mono hg) (d1 o ho)⟩
  unfold Upto at c
  induction c with
  | single g => exact lnk g
  | tail _ g ih => exact comp ih (lnk g)

theorem Upto.le {w : W} {σ τ : Share A K B} (c : Upto R w σ τ) : w ⊩ σ ≤ τ :=
  Le.coind (Upto R) (fun _ _ _ c => Upto.step h c) c

end Upto

theorem Le.coind_upto (R : Rel W A K B) (h : ∀ w σ τ, R w σ τ → Step (Upto R) w σ τ) {w : W}
    {σ τ : Share A K B} (hr : R w σ τ) : w ⊩ σ ≤ τ :=
  Upto.le h (Relation.TransGen.single (Or.inl ⟨w, le_rfl, hr⟩))

theorem le_trans (h₁ : w ⊩ σ ≤ τ) (h₂ : w ⊩ τ ≤ ρ) : w ⊩ σ ≤ ρ :=
  Upto.le (R := fun _ _ _ => False) (fun _ _ _ f => f.elim)
    (Relation.TransGen.tail (Relation.TransGen.single (Or.inr h₁)) (Or.inr h₂))

end Laws

section Rules
variable {w v : W} {σ σ' τ T F C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' b b' : A}
  {t : B} {L : Layout B}

omit [Leaf K B] in
theorem chain_nil {R : Share A K B → Share A K B → Prop} {x y : Share A K B} : Chain R ∅ x y ↔ R x y :=
  ⟨fun h => by cases h with | base r => exact r | step _ hm _ => simp at hm, .base⟩

@[simp] theorem Share.hd_ptr {d : A → Bool} : (Share.ptr t σ).hd d = .ptr t σ := rfl
@[simp] theorem Share.hd_tuple {d : A → Bool} : (Share.tuple σs).hd d = .tuple σs := rfl
@[simp] theorem Share.hd_variant_nil {d : A → Bool} : (Share.variant t [] : Share A K B).hd d = .absurd (.base t) :=
  rfl
@[simp] theorem Share.hd_variant_cons {d : A → Bool} {x : Nat × List (Share A K B)}
    {alts : List (Nat × List (Share A K B))} : (Share.variant t (x :: alts)).hd d = .variant t (x :: alts) := rfl
theorem Share.hd_variant {d : A → Bool} {alts : List (Nat × List (Share A K B))} (h : alts ≠ []) :
    (Share.variant t alts).hd d = .variant t alts := by
  cases alts with
  | nil => exact absurd rfl h
  | cons => rfl
@[simp] theorem Share.hd_val {d : A → Bool} {k : K} : (Share.val k : Share A K B).hd d = .val k := rfl
@[simp] theorem Share.hd_empty {d : A → Bool} : (Share.empty L : Share A K B).hd d = .empty L := rfl

/-- A loan whose atom is dead is transparent on the right. -/
theorem le_loan_dead (ha : dead w a) : w ⊩ σ ≤ .life .none a T ↔ w ⊩ σ ≤ T := by
  simp only [le_iff, Share.duesG_life, Access.duesG_none, Set.empty_union, Share.duesUnder_loan]
  refine forall_congr' fun v => imp_congr_right fun hv => ?_
  rw [Share.hd_dead (dead_mono hv ha), Share.hdR_life (fun h => by cases h)]
  simp only [dead_mono hv ha, ↓reduceIte]

/-- A loan whose atom is dead is transparent on the left. -/
theorem loan_le_dead (ha : dead w a) : w ⊩ .life .none a T ≤ σ ↔ w ⊩ T ≤ σ := by
  simp only [le_iff, Share.duesG_life, Access.duesG_none, Set.empty_union, Share.duesUnder_loan]
  refine forall_congr' fun v => imp_congr_right fun hv => ?_
  rw [Share.hd_dead (dead_mono hv ha), Share.hdR_life (fun h => by cases h)]
  simp only [dead_mono hv ha, ↓reduceIte]

/-- The loan law, without `kill`. -/
theorem le_loan_iff : w ⊩ σ ≤ .life .none a T ↔ σ.layout = T.layout ∧
    (∀ v, w ≤ v → dead v a → v ⊩ σ ≤ T) ∧
    ∀ v, w ≤ v → dead v a = false →
      ∀ x ∈ σ.duesG (dead v), Chain (Le v) (T.duesUnder (dead v) x.1) x.2.1 x.2.2 := by
  refine ⟨fun h => ⟨(layout_eq_of_le h :), fun v hv ha => (le_loan_dead ha).1 (le_mono h hv),
    fun v hv _ o ho => by simpa using le_duesG h hv ho⟩, fun ⟨hl, h₁, h₂⟩ =>
    le_iff.2 fun v hv => ?_⟩
  cases ha : dead v a
  · refine ⟨?_, ?_, fun o ho => by simpa using h₂ v hv ha o ho⟩
    · simpa [ha, Share.layout_hd] using hl
    · rw [Share.hdR_life (fun h => by cases h)]
      exact .inl ⟨by simp [ha, Head.hollow], by simp only [ha, Bool.false_eq_true, ↓reduceIte, Share.layout_hdR]; exact hl⟩
  · have := le_iff.1 (h₁ v hv ha) v le_rfl
    rw [Share.hd_dead ha, Share.hdR_life (fun h => by cases h)]
    simp only [ha, ↓reduceIte]
    simpa using this

/-- Can be reset to one empty cell of its layout. -/
def Share.Droppable (w : W) (σ : Share A K B) : Prop := w ⊩ σ ≤ .empty σ.layout

/-- Solvent in every future. -/
def Share.Funded (w : W) (σ : Share A K B) : Prop := ∀ v, w ≤ v → σ.Settles v

namespace Share

theorem droppable_iff : σ.Droppable w ↔ ∀ v, w ≤ v → σ.Settles v ∧ σ.complete (dead v) := by
  have hr : ∀ v : W, (σ.hdR (dead v)).MatchR LeR v (Head.empty σ.layout) :=
    fun _ => .inl ⟨rfl, layout_hdR _ _⟩
  rw [Droppable, le_iff]
  simp only [duesUnder_empty, chain_nil, hd_empty, Head.match_empty, complete_hd,
    layout_hd, and_true, hdR, hr, true_and]
  exact forall_congr' fun v => imp_congr_right fun _ =>
    and_comm.trans (and_congr_left' (forall_duesG_iff (p := fun o => v ⊩ o.1 ≤ o.2)))

@[simp] theorem droppable_val {k : K} : (val k : Share A K B).Droppable w :=
  droppable_iff.2 fun _ _ => ⟨by simp, complete_val⟩

@[simp] theorem droppable_fn {n : FnNode K} {as : List A} {b₀ : B} : (fn n as b₀ : Share A K B).Droppable w :=
  droppable_iff.2 fun _ _ => ⟨fun _ ho => (mem_dues_fn.1 ho).elim, complete_fn⟩

@[simp] theorem droppable_variant {alts : List (Nat × List (Share A K B))} :
    (variant t alts).Droppable w ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.Droppable w := by
  simp only [droppable_iff, settles_variant, complete_variant]
  exact ⟨fun h a ha σ hσ v hv => ⟨(h v hv).1 a ha σ hσ, (h v hv).2 a ha σ hσ⟩,
    fun h v hv => ⟨fun a ha σ hσ => (h a ha σ hσ v hv).1, fun a ha σ hσ => (h a ha σ hσ v hv).2⟩⟩

end Share

end Rules

end BorrowCheck.BL
