module

public import BorrowCheck.BL.Spec.HerLaws
public import BorrowCheck.BL.Spec.PayEdit
public import BorrowCheck.BL.Spec.PaySpine

@[expose] public section

/-! The builders of the owner's order `LeHf` (`hereditary-order-on-paper.md` §2.4, `frozen-mode-on-paper.md` §2.5). -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

omit [LeafLe W K] in
theorem Share.hdR_dead {d : A → Bool} {π : Access A K B} {a : A} {σ : Share A K B} (h : d a) :
    (Share.life π a σ).hdR d = σ.hdR d := by
  by_cases hs : π = .show
  · subst hs; exact Share.hdR_show
  · rw [Share.hdR_life hs]; simp [h]

omit [LeafLe W K] in
theorem Share.hdR_variant {d : A → Bool} {t : B} {alts : List (Nat × List (Share A K B))} (h : alts ≠ []) :
    (Share.variant t alts).hdR d = .variant t alts := by
  cases alts with
  | nil => exact absurd rfl h
  | cons => rfl

omit [LeafLe W K] in
theorem PayCl.con_variant {X : Rel W A K B} {w : W} {t : B} {n : Nat} {σs τs : List (Share A K B)}
    {alts : List (Nat × List (Share A K B))} (ha : (n, τs) ∈ alts) (h : List.Forall₂ (PayCl X w) σs τs) :
    PayCl X w (.con t n σs) (.variant t alts) := by
  intro v hv π k C P hm
  cases hm with
  | variant ha' hj hm =>
    simp only [List.mem_singleton, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨τ, hτ, gl⟩ := forall₂_getElem? h hj
    rcases gl v hv _ k C P hm with h | ⟨C', P', hm', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨C', P', .variant ha hτ hm', h1, h2⟩

section Build
variable {w : W} {σ σ' τ τ' T C C' P P' F : Share A K B} {σs τs : List (Share A K B)} {a a' b b' : A} {t : B}
  {L : Layout B}

theorem leHf_transfer (hh : ∀ v, w ≤ v → σ'.hd (dead v) = σ.hd (dead v) ∧ τ'.hd (dead v) = τ.hd (dead v))
    (hr : ∀ v, w ≤ v → σ'.hdR (dead v) = σ.hdR (dead v) ∧ τ'.hdR (dead v) = τ.hdR (dead v))
    (hσ : ∀ d x, x ∈ σ'.duesP d → x ∈ σ.duesP d) (hτ : ∀ d x, x ∈ τ.duesP d → x ∈ τ'.duesP d)
    (h : w ⊩ σ ≤ₕ τ) : w ⊩ σ' ≤ₕ τ' := by
  have s := leHf_iff.1 h
  refine leHf_iff.2 ⟨fun v hv => ?_, PayCl.of_duesP hσ hτ s.2⟩
  rw [(hh v hv).1, (hh v hv).2, (hr v hv).1, (hr v hv).2]
  exact s.1 v hv

theorem leHf_tuple (h : List.Forall₂ (LeHf w) σs τs) : w ⊩ .tuple σs ≤ₕ .tuple τs :=
  leHf_iff.2 ⟨fun _ hv => ⟨(Head.match_tuple' rfl).2 ⟨_, rfl, h.imp fun _ _ g => leHf_mono g hv⟩,
    .inr (h.imp fun _ _ g => leHf_leF (leHf_mono g hv))⟩, PayCl.tuple (h.imp fun _ _ g => (leHf_iff.1 g).2)⟩

theorem leHf_tuple_tuple (h : w ⊩ .tuple σs ≤ₕ .tuple τs) : List.Forall₂ (LeHf w) σs τs :=
  ((leHf_iff.1 h).1 w le_rfl).1

theorem leHf_ptr (h : w ⊩ σ ≤ₕ τ)
    (hp : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf := by first | exact .inl rfl | exact .inr rfl | simp) :
    w ⊩ .ptr t σ ≤ₕ .ptr t τ :=
  leHf_iff.2 ⟨fun _ hv => ⟨(Head.match_ptr' rfl).2 (.inl ⟨_, rfl, hp, .inl (leHf_mono h hv)⟩),
    .inr ⟨rfl, hp, .inl (leHf_leF (leHf_mono h hv))⟩⟩, PayCl.ptr (leHf_iff.1 h).2⟩

theorem con_leHf_variant {n : Nat} {alts : List (Nat × List (Share A K B))} (ha : (n, τs) ∈ alts)
    (h : List.Forall₂ (LeHf w) σs τs) : w ⊩ .con t n σs ≤ₕ .variant t alts := by
  have hne : alts ≠ [] := List.ne_nil_of_mem ha
  refine leHf_iff.2 ⟨fun v hv => ⟨?_, ?_⟩, PayCl.con_variant ha (h.imp fun _ _ g => (leHf_iff.1 g).2)⟩
  · rw [Share.hd_variant hne]
    exact (Head.match_variant' rfl).2 ⟨_, rfl, fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨_, ha, rfl, h.imp fun _ _ g => leHf_mono g hv⟩⟩
  · rw [Share.hdR_variant hne]
    exact .inr ⟨rfl, fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨_, ha, rfl, h.imp fun _ _ g => leHf_leF (leHf_mono g hv)⟩⟩

theorem leHf_con {n : Nat} (h : List.Forall₂ (LeHf w) σs τs) : w ⊩ .con t n σs ≤ₕ .con t n τs :=
  con_leHf_variant (List.mem_singleton_self _) h

theorem leHf_life_dead {π : Access A K B} (hπ : ∀ C P, π ≠ .edit C P) (ha : dead w a) :
    w ⊩ σ ≤ₕ .life π a T ↔ w ⊩ σ ≤ₕ T :=
  ⟨leHf_transfer (fun _ hv => ⟨rfl, (Share.hd_dead (dead_mono hv ha)).symm⟩)
      (fun _ hv => ⟨rfl, (Share.hdR_dead (dead_mono hv ha)).symm⟩) (fun _ _ => id)
      (fun _ _ => (Share.mem_duesP_life hπ).1),
    leHf_transfer (fun _ hv => ⟨rfl, Share.hd_dead (dead_mono hv ha)⟩)
      (fun _ hv => ⟨rfl, Share.hdR_dead (dead_mono hv ha)⟩) (fun _ _ => id)
      (fun _ _ => (Share.mem_duesP_life hπ).2)⟩

theorem life_leHf_dead {π : Access A K B} (hπ : ∀ C P, π ≠ .edit C P) (ha : dead w a) :
    w ⊩ .life π a T ≤ₕ σ ↔ w ⊩ T ≤ₕ σ :=
  ⟨leHf_transfer (fun _ hv => ⟨(Share.hd_dead (dead_mono hv ha)).symm, rfl⟩)
      (fun _ hv => ⟨(Share.hdR_dead (dead_mono hv ha)).symm, rfl⟩) (fun _ _ => (Share.mem_duesP_life hπ).2)
      (fun _ _ => id),
    leHf_transfer (fun _ hv => ⟨Share.hd_dead (dead_mono hv ha), rfl⟩)
      (fun _ hv => ⟨Share.hdR_dead (dead_mono hv ha), rfl⟩) (fun _ _ => (Share.mem_duesP_life hπ).1)
      (fun _ _ => id)⟩

theorem leHf_loan_dead (ha : dead w a) : w ⊩ σ ≤ₕ .life .none a T ↔ w ⊩ σ ≤ₕ T :=
  leHf_life_dead (fun _ _ => by simp) ha

theorem loan_leHf_dead (ha : dead w a) : w ⊩ .life .none a T ≤ₕ σ ↔ w ⊩ T ≤ₕ σ :=
  life_leHf_dead (fun _ _ => by simp) ha

theorem leHf_show_dead (ha : dead w a) : w ⊩ σ ≤ₕ .life .show a T ↔ w ⊩ σ ≤ₕ T :=
  leHf_life_dead (fun _ _ => by simp) ha

theorem show_leHf_dead (ha : dead w a) : w ⊩ .life .show a T ≤ₕ σ ↔ w ⊩ T ≤ₕ σ :=
  life_leHf_dead (fun _ _ => by simp) ha

theorem leF_show_left {X : Rel W A K B} : LeF X w (.life .show a σ) τ ↔ LeF X w σ τ := by
  rw [leF_iff, leF_iff]; simp only [StepF, StepFQ, Share.hdR_show]

theorem leHf_show_of_parts (hF : LeF LeHf w σ T) (hD : PayCl LeHf w σ T)
    (hd : ∀ v, w ≤ v → dead v a → v ⊩ σ ≤ₕ T) : w ⊩ σ ≤ₕ .life .show a T :=
  leHf_show_iff.2 ⟨hF, hD, hd⟩

theorem leHf_show_parts (hF : LeF LeHf w σ T) (hD : PayCl LeHf w σ T)
    (hd : ∀ v, w ≤ v → dead v b → v ⊩ σ ≤ₕ T) (hab : ∀ v, w ≤ v → dead v b → dead v a) :
    w ⊩ .life .show a σ ≤ₕ .life .show b T :=
  leHf_show_iff.2 ⟨leF_show_left.2 hF, hD.show_left, fun v hv hb => (show_leHf_dead (hab v hv hb)).2 (hd v hv hb)⟩

theorem leHf_show_of_le (h : w ⊩ σ ≤ₕ T) : w ⊩ σ ≤ₕ .life .show a T :=
  leHf_show_of_parts (leHf_leF h) (leHf_iff.1 h).2 fun _ hv _ => leHf_mono h hv

theorem leHf_show_same (h : w ⊩ σ ≤ₕ T) : w ⊩ .life .show a σ ≤ₕ .life .show a T :=
  leHf_show_parts (leHf_leF h) (leHf_iff.1 h).2 (fun _ hv _ => leHf_mono h hv) fun _ _ => id

theorem leHf_show_reshare (h : w ⊩ σ ≤ₕ .life .show a T) : w ⊩ .life .show a σ ≤ₕ .life .show a T :=
  let ⟨hF, hD, hd⟩ := leHf_show_iff.1 h
  leHf_show_parts hF hD hd fun _ _ => id

theorem pin_leHf {x : Nat} : w ⊩ .pin x σ ≤ₕ σ :=
  leHf_transfer (fun _ _ => ⟨Share.hd_pin, rfl⟩) (fun _ _ => ⟨Share.hdR_pin, rfl⟩)
    (fun _ _ => Share.mem_duesP_pin.1) (fun _ _ => id) (leHf_refl w σ)

theorem leHf_pin {x : Nat} : w ⊩ σ ≤ₕ .pin x σ :=
  leHf_transfer (fun _ _ => ⟨rfl, Share.hd_pin⟩) (fun _ _ => ⟨rfl, Share.hdR_pin⟩)
    (fun _ _ => id) (fun _ _ => Share.mem_duesP_pin.2) (leHf_refl w σ)

theorem nom_leHf_unfold {kc : K} {ats : List A} (hz : NomAlt.allZero (Leaf.unfoldEx t kc ats σs) = true) :
    w ⊩ .nom t kc ats σs ≤ₕ .variant t (Leaf.unfold t kc ats σs) :=
  leHf_transfer (fun _ _ => ⟨Share.hd_nom hz, rfl⟩) (fun _ _ => ⟨Share.hdR_nom hz, rfl⟩)
    (fun _ _ hm => by
      cases hm with
      | nom0 ha h0 hj hm =>
        exact .variant (NomAlt.mem_toPlain_iff.2 ⟨_, ha, h0, rfl⟩) hj hm
      | nomEx ha hpos _ _ =>
        exact absurd (NomAlt.allZero_iff.1 hz _ ha) (Nat.ne_of_gt hpos))
    (fun _ _ => id) (leHf_refl _ _)

theorem unfold_leHf_nom {kc : K} {ats : List A} (hz : NomAlt.allZero (Leaf.unfoldEx t kc ats σs) = true) :
    w ⊩ .variant t (Leaf.unfold t kc ats σs) ≤ₕ .nom t kc ats σs :=
  leHf_transfer (fun _ _ => ⟨rfl, Share.hd_nom hz⟩) (fun _ _ => ⟨rfl, Share.hdR_nom hz⟩)
    (fun _ _ => id)
    (fun _ _ hm => by
      cases hm with
      | variant ha hj hm =>
        obtain ⟨alt, halt, h0, e⟩ := NomAlt.mem_toPlain_iff.1 ha
        cases e
        exact .nom0 halt h0 hj hm)
    (leHf_refl _ _)

/-- Fold a concrete constructor with existential witness atoms `γs` (`γs.length > 0`) into a nominal type. -/
theorem ex_con_leHf_nom {kc : K} {ats : List A} {γs : List A} {n : Nat} {υs : List (Share A K B)}
    {alt : NomAlt A K B} (halt : alt ∈ Leaf.unfoldEx t kc ats σs) (htag : alt.tag = n)
    (hlen : γs.length = alt.exCount) (hpos : 0 < alt.exCount)
    (hfields : List.Forall₂ (LeHf w) υs (alt.instList γs hlen)) :
    w ⊩ .ex γs (.con t n υs) ≤ₕ .nom t kc ats σs := by
  have hne : Leaf.unfoldEx t kc ats σs ≠ [] := List.ne_nil_of_mem halt
  have hnz : NomAlt.allZero (Leaf.unfoldEx t kc ats σs) = false := by
    cases hz : NomAlt.allZero (Leaf.unfoldEx t kc ats σs)
    · rfl
    · exact absurd (NomAlt.allZero_iff.1 hz alt halt) (Nat.ne_of_gt hpos)
  have hhdNom : ∀ d : A → Bool, (Share.nom t kc ats σs).hd d = .nom t (Leaf.unfoldEx t kc ats σs) := fun d => by
    simp only [Share.hd]
    cases e : Leaf.unfoldEx t kc ats σs with
    | nil => exact absurd e hne
    | cons x xs => rw [← e]; simp [Head.ofNomAlts, hnz]
  have hhdRNom : ∀ d : A → Bool, (Share.nom t kc ats σs).hdR d = .nom t (Leaf.unfoldEx t kc ats σs) := fun d => by
    simp only [Share.hdR]
    cases e : Leaf.unfoldEx t kc ats σs with
    | nil => exact absurd e hne
    | cons x xs => rw [← e]; simp [Head.ofNomAlts, hnz]
  let f : Fin alt.exCount → A := fun i => γs[i.1]'(hlen.symm ▸ i.2)
  have hofFn : List.ofFn f = γs := List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp [f]
  refine leHf_iff.2 ⟨fun v hv => ?_, fun v hv π k C P hm => ?_⟩
  · rw [hhdNom, hhdRNom]
    simp only [Share.hd, Share.hdR, Head.ofEx]
    refine ⟨(Head.match_nom' rfl).2 (.inl ⟨γs, [(n, υs)], rfl, fun a ha => ?_⟩),
      .inr ⟨rfl, fun a ha => ?_⟩⟩
    · rw [List.mem_singleton] at ha; subst ha
      exact ⟨alt, halt, htag.symm, hlen, hpos, f, hofFn ▸ AtomsEq.refl v γs,
        hfields.imp fun _ _ g => leHf_mono g hv⟩
    · rw [List.mem_singleton] at ha; subst ha
      exact ⟨alt, halt, htag.symm, hlen, hpos, f, hofFn ▸ AtomsEq.refl v γs,
        hfields.imp fun _ _ g => leHf_leF (leHf_mono g hv)⟩
  · cases hm with
    | ex hm1 =>
      cases hm1 with
      | variant ha hj hm2 =>
        rw [List.mem_singleton] at ha; cases ha
        obtain ⟨τ, hτ, hle⟩ := forall₂_getElem? hfields hj
        rcases (leHf_iff.1 hle).2 v hv _ k C P hm2 with hpaid | ⟨C', P', hm', h1, h2⟩
        · exact .inl hpaid
        · refine .inr ⟨C', P', ?_, h1, h2⟩
          have hdue := Share.DueP.nomEx (b := t) (kc := kc) (as := ats) (ts := σs) (γs := f) halt hpos hτ hm'
          rwa [hofFn, htag] at hdue

/-- Fold a concrete constructor with zero existential lifetimes into a nominal type (even a mixed enum
    that has other existential constructors). -/
theorem con_leHf_nom0 {kc : K} {ats : List A} {n : Nat} {υs : List (Share A K B)}
    {alt : NomAlt A K B} (halt : alt ∈ Leaf.unfoldEx t kc ats σs) (htag : alt.tag = n)
    (h0 : alt.exCount = 0) (hfields : List.Forall₂ (LeHf w) υs (alt.inst0 h0)) :
    w ⊩ .con t n υs ≤ₕ .nom t kc ats σs := by
  have hne : Leaf.unfoldEx t kc ats σs ≠ [] := List.ne_nil_of_mem halt
  refine leHf_iff.2 ⟨fun v hv => ?_, fun v hv π k C P hm => ?_⟩
  · simp only [Share.hd, Share.hdR]
    cases e : Leaf.unfoldEx t kc ats σs with
    | nil => exact absurd e hne
    | cons x xs =>
      simp only [Head.ofNomAlts]
      split_ifs with hz
      · refine ⟨(Head.match_variant' rfl).2 ⟨[(n, υs)], rfl, fun a ha => ?_⟩, .inr ⟨rfl, fun a ha => ?_⟩⟩
        · rw [List.mem_singleton] at ha; subst ha
          exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ halt, h0, rfl⟩,
            htag.symm, hfields.imp fun _ _ g => leHf_mono g hv⟩
        · rw [List.mem_singleton] at ha; subst ha
          exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ halt, h0, rfl⟩,
            htag.symm, hfields.imp fun _ _ g => leHf_leF (leHf_mono g hv)⟩
      · refine ⟨(Head.match_nom' rfl).2 (.inr (.inl ⟨[(n, υs)], rfl, fun a ha => ?_⟩)), .inr ⟨rfl, fun a ha => ?_⟩⟩
        · rw [List.mem_singleton] at ha; subst ha
          exact ⟨alt, e ▸ halt, htag.symm, h0, hfields.imp fun _ _ g => leHf_mono g hv⟩
        · rw [List.mem_singleton] at ha; subst ha
          exact ⟨alt, e ▸ halt, htag.symm, h0, hfields.imp fun _ _ g => leHf_leF (leHf_mono g hv)⟩
  · cases hm with
    | variant ha hj hm2 =>
      rw [List.mem_singleton] at ha; cases ha
      obtain ⟨τ, hτ, hle⟩ := forall₂_getElem? hfields hj
      rcases (leHf_iff.1 hle).2 v hv _ k C P hm2 with hpaid | ⟨C', P', hm', h1, h2⟩
      · exact .inl hpaid
      · refine .inr ⟨C', P', ?_, h1, h2⟩
        have hdue := Share.DueP.nom0 (b := t) (kc := kc) (as := ats) (ts := σs) halt h0 hτ hm'
        rwa [htag] at hdue

/-- The loan law of `LeHf`, without `kill`. -/
theorem leHf_loan_of (hl : σ.layout = T.layout) (hd : ∀ v, w ≤ v → dead v a → v ⊩ σ ≤ₕ T)
    (hp : PayCl LeHf w σ T) : w ⊩ σ ≤ₕ .life .none a T := by
  refine leHf_iff.2 ⟨fun v hv => ?_, hp.loan_right⟩
  cases ha : dead v a
  · refine ⟨?_, .inl ⟨?_, ?_⟩⟩
    · rw [Share.hd_alive ha]; exact Head.match_none.2 (by rw [Share.layout_hd]; exact hl)
    · rw [Share.hdR_life (by simp)]; simp [ha, Head.hollow]
    · rw [Share.layout_hdR, Share.layout_hdR]; exact hl
  · rw [Share.hd_dead ha, Share.hdR_dead ha]
    exact (leHf_iff.1 (hd v hv ha)).1 v le_rfl

theorem leHf_loan_iff : w ⊩ σ ≤ₕ .life .none a T ↔
    σ.layout = T.layout ∧ (∀ v, w ≤ v → dead v a → v ⊩ σ ≤ₕ T) ∧ PayCl LeHf w σ T :=
  ⟨fun h => ⟨by have := layout_eq_of_leHf h; exact this, fun _ hv ha => (leHf_loan_dead ha).1 (leHf_mono h hv),
    PayCl.loan_iff_right.1 (leHf_iff.1 h).2⟩, fun ⟨hl, hd, hp⟩ => leHf_loan_of hl hd hp⟩

theorem leHf_loan_loan (h : w ⊩ σ ≤ₕ τ) (hab : ∀ v, w ≤ v → dead v b → dead v a) :
    w ⊩ .life .none a σ ≤ₕ .life .none b τ :=
  leHf_loan_of (by have := layout_eq_of_leHf h; exact this) (fun v hv hb => (loan_leHf_dead (hab v hv hb)).2 (leHf_mono h hv))
    (leHf_iff.1 h).2.loan_left

theorem leHf_loan_of_leHf (h : w ⊩ σ ≤ₕ T) : w ⊩ σ ≤ₕ .life .none a T :=
  leHf_loan_of (layout_eq_of_leHf h) (fun _ hv _ => leHf_mono h hv) (leHf_iff.1 h).2

theorem leHf_edit_of (hC : w ⊩ C ≤ₕ C') (hP : w ⊩ P' ≤ₕ P) (hσ : w ⊩ σ ≤ₕ σ')
    (ha : ∀ v, w ≤ v → dead v a → dead v a') (hn : σ'.isNone = true → σ.isNone = true) :
    w ⊩ .life (.edit C P) a σ ≤ₕ .life (.edit C' P') a' σ' := by
  have hl := layout_eq_of_leHf hσ
  refine leHf_iff.2 ⟨fun v hv => ⟨?_, ?_⟩, PayCl.edit leHf_refl (fun _ _ _ g => leHf_le g) (leHf_iff.1 hC).2
    (fun _ hv _ => leHf_mono hC hv) (fun _ hv _ => leHf_mono hP hv) (leHf_iff.1 hσ).2 ha hn⟩
  · cases hda : dead v a
    · rw [Share.hd_alive hda]
      by_cases hs : σ.silent (dead v) = true
      · have hs' : σ'.silent (dead v) = true := silent_of_leHf (leHf_mono hσ hv) hs
        cases hda' : dead v a'
        · rw [Share.hd_alive hda']
          simp only [Access.head, hs, hs', ↓reduceIte]
          exact (Head.match_edit' rfl).2 ⟨_, _, _, _, by rw [hl], leHf_mono hC hv,
            leHf_mono hP hv, leHf_mono hσ hv, fun u hu => ha u (_root_.le_trans hv hu)⟩
        · rw [Share.hd_dead hda']
          have hh := σ'.layout_hd (dead v)
          have hn := Share.hd_silent (dead v) σ'
          simp only [Access.head, hs, ↓reduceIte]
          cases e : σ'.hd (dead v) <;> rw [e] at hh hn <;> simp only [Head.silent] at hn <;>
            simp only [hs', Bool.false_eq_true] at hn
          · exact Head.match_none.2 (by simp only [Head.layout, hl] at hh ⊢; exact hh.symm)
          · rw [Head.match_show' rfl]
            exact ⟨by simp only [Head.layout, hl] at hh ⊢; exact hh.symm, fun _ => hn⟩
      · simp only [Access.head, hs, Bool.false_eq_true, ↓reduceIte]
        exact Head.absurd_match.2 (by rw [Share.layout_hd, hl]; rfl)
    · rw [Share.hd_dead hda, Share.hd_dead (ha v hv hda)]
      exact ((leHf_iff.1 hσ).1 v hv).1
  · rw [Share.hdR_life (by simp), Share.hdR_life (by simp)]
    cases hda : dead v a
    · simp only [hda, Bool.false_eq_true, ↓reduceIte, Access.headR]
      by_cases hh : σ.hollow (dead v) = true
      · have hh' : σ'.hollow (dead v) = true := hollow_of_leHf (leHf_mono hσ hv) hh
        simp only [hh, ↓reduceIte]
        cases hda' : dead v a'
        · simp only [Bool.false_eq_true, ↓reduceIte, Access.headR, hh']
          exact .inr ⟨hl, leHf_leF (leHf_mono hC hv), (layout_eq_of_leHf hP).symm, leHf_leF (leHf_mono hσ hv),
            fun u hu => ha u (_root_.le_trans hv hu), leHf_mono hP hv,
            fun u hu _ => leHf_mono hC (_root_.le_trans hv hu), (leHf_iff.1 (leHf_mono hσ hv)).2⟩
        · simp only [↓reduceIte]
          exact .inl ⟨by rw [Share.hollow_hdR]; exact hh', by rw [Share.layout_hdR, ← hl]; rfl⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        refine .inr (Head.matchSf_absurd_left.2 ?_)
        cases dead v a' <;> simp only [Bool.false_eq_true, ↓reduceIte, Access.headR] <;> (try split_ifs) <;>
          (try rw [Share.layout_hdR]) <;> simp [Head.layout, hl]
    · simp only [hda, ha v hv hda, ↓reduceIte]; exact ((leHf_iff.1 hσ).1 v hv).2

theorem leHf_edit (hC : w ⊩ C ≤ₕ C') (hP : w ⊩ P' ≤ₕ P) (hab : ∀ v, w ≤ v → dead v a → dead v b) :
    w ⊩ .life (.edit C P) a (.none L) ≤ₕ .life (.edit C' P') b (.none L) :=
  leHf_edit_of hC hP (leHf_refl _ _) hab fun h => h

theorem leHf_edit_same (hC : w ⊩ C ≤ₕ C') (hP : w ⊩ P' ≤ₕ P) :
    w ⊩ .life (.edit C P) a (.none L) ≤ₕ .life (.edit C' P') a (.none L) :=
  leHf_edit hC hP fun _ _ => id

theorem leHf_edit_loan (hC : w ⊩ C ≤ₕ C') (hP : w ⊩ P' ≤ₕ P) (hF : w ⊩ F ≤ₕ T)
    (ha : ∀ v, w ≤ v → dead v a → dead v a') (hb : ∀ v, w ≤ v → dead v b' → dead v b) :
    w ⊩ .life (.edit C P) a (.life .none b F) ≤ₕ .life (.edit C' P') a' (.life .none b' T) :=
  leHf_edit_of hC hP (leHf_loan_loan hF hb) ha fun h => h

theorem leHf_edit_dead (ha : dead w a) (h : w ⊩ τ ≤ₕ σ) : w ⊩ τ ≤ₕ .life (.edit C P) a σ :=
  leHf_iff.2 ⟨fun v hv => by
    rw [Share.hd_dead (dead_mono hv ha), Share.hdR_dead (dead_mono hv ha)]; exact (leHf_iff.1 h).1 v hv,
    (leHf_iff.1 h).2.cont_right⟩

theorem leHf_ptr_of_dead {π : Access A K B} (hk : Leaf.isRef (K := K) t = true) (h : σ.DroppableH w)
    (ha : dead w a) (hl : σ.layout = .ptr t L) : w ⊩ σ ≤ₕ .ptr t (.life π a (.none L)) := by
  have hd := Share.droppableH_iff.1 h
  refine leHf_iff.2 ⟨fun v hv => ?_, PayCl.of_fundedH h.fundedH⟩
  have hs : (Share.life π a (.none L) : Share A K B).silent (dead v) := by
    cases π <;> simp [Share.silent, dead_mono hv ha]
  refine ⟨?_, .inl ⟨?_, ?_⟩⟩
  · rw [Share.hd_ptr, Head.match_ptr]
    exact .inr (.inl ⟨hk, rfl, by rw [Share.complete_hd]; exact (hd v hv).1, hs,
      by rw [Share.layout_hd, hl]; rfl⟩)
  · simp only [Share.hdR, Head.hollow, Share.pinOf, Option.isNone_none, hk, Bool.true_and]
    exact Share.hollow_of_silent hs
  · rw [Share.layout_hdR, hl]; rfl

end Build

/-! ### The lift with the frozen hypothesis (H-LIFT) -/

/-- The corresponding components of two heads of the same shape. -/
def Head.Corr : Head A K B → Head A K B → Share A K B → Share A K B → Prop
  | .tuple σs, .tuple τs, x, y => ∃ i : Nat, σs[i]? = some x ∧ τs[i]? = some y
  | .variant _ alts, .variant _ alts', x, y =>
      ∃ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ ∃ j : Nat, a.2[j]? = some x ∧ a'.2[j]? = some y
  | .ex _ _ alts, .ex _ _ alts', x, y =>
      ∃ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ ∃ j : Nat, a.2[j]? = some x ∧ a'.2[j]? = some y
  | .ex _ _ alts, .nom _ nalts, x, y =>
      ∃ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ ∃ γs : Fin alt.exCount → A,
        ∃ j : Nat, a.2[j]? = some x ∧ (alt.inst γs)[j]? = some y
  | .variant _ alts, .nom _ nalts, x, y =>
      ∃ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ ∃ h0 : alt.exCount = 0,
        ∃ j : Nat, a.2[j]? = some x ∧ (alt.inst0 h0)[j]? = some y
  | .nom _ nalts, .nom _ nalts', x, y =>
      ∃ alt ∈ nalts, ∃ alt' ∈ nalts', alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
        ∃ γs : Fin alt.exCount → A, ∃ j : Nat, (alt.inst γs)[j]? = some x ∧ (alt'.inst (hm ▸ γs))[j]? = some y
  | .ptr _ σ, .ptr _ τ, x, y => x = σ ∧ y = τ
  | .edit C P _ σ _, .edit C' P' _ σ' _, x, y => (x = C ∧ y = C') ∨ (x = P' ∧ y = P) ∨ (x = σ ∧ y = σ')
  | _, _, _, _ => False

theorem forall₂_imp_getElem? {α β : Type*} {R S : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → (∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → R x y → S x y) → List.Forall₂ S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons r t, H => .cons (H 0 _ _ rfl rfl r)
      (forall₂_imp_getElem? t fun i x y h1 h2 => H (i + 1) x y (by simpa using h1) (by simpa using h2))

theorem Head.match_imp_corr {le X : Rel W A K B} {v : W} {h h' : Head A K B}
    (H : ∀ x y, h.Corr h' x y → le v x y → X v x y) : h.Match le v h' → h.Match X v h' := by
  by_cases hab : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 hab; simp only [absurd_match]; exact id
  have ha : h.isAbsurd = false := Bool.eq_false_iff.2 hab
  cases h' with
  | absurd L => simp only [match_absurd]; exact id
  | empty L => simp only [match_empty]; exact id
  | none L => simp only [match_none]; exact id
  | «show» T L => simp only [match_show' ha]; exact id
  | read T L => simp only [match_read' ha]; exact id
  | val k => simp only [match_val' ha]; exact id
  | fn n as b => simp only [match_fn' ha]; exact id
  | tuple τs =>
    simp only [match_tuple' ha]
    rintro ⟨σs, rfl, hf⟩
    exact ⟨σs, rfl, forall₂_imp_getElem? hf fun i x y h1 h2 r => H x y ⟨i, h1, h2⟩ r⟩
  | variant b alts' =>
    simp only [match_variant' ha]
    rintro ⟨alts, rfl, hf⟩
    refine ⟨alts, rfl, fun a ha => ?_⟩
    obtain ⟨a', ha', e, f⟩ := hf a ha
    exact ⟨a', ha', e, forall₂_imp_getElem? f fun j x y h1 h2 r => H x y ⟨a, ha, a', ha', e, j, h1, h2⟩ r⟩
  | ptr b τ =>
    simp only [match_ptr' ha]
    rintro (⟨σ, rfl, p', l | l⟩ | r)
    · exact .inl ⟨σ, rfl, p', .inl (H _ _ ⟨rfl, rfl⟩ l)⟩
    · exact .inl ⟨σ, rfl, p', .inr l⟩
    · exact .inr r
  | edit C' P' a' σ' L' =>
    simp only [match_edit' ha]
    rintro ⟨C, P, a, σ, rfl, h1, h2, h3, h4⟩
    exact ⟨C, P, a, σ, rfl, H _ _ (Or.inl ⟨rfl, rfl⟩) h1, H _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2,
      H _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3, h4⟩
  | ex as' b alts' =>
    simp only [match_ex' ha]
    rintro ⟨as, alts, rfl, has, hf⟩
    refine ⟨as, alts, rfl, has, fun a ha' => ?_⟩
    obtain ⟨a', ha'', e, f⟩ := hf a ha'
    exact ⟨a', ha'', e, forall₂_imp_getElem? f fun j x y h1 h2 r => H x y ⟨a, ha', a', ha'', e, j, h1, h2⟩ r⟩
  | nom b nalts' =>
    simp only [match_nom' ha]
    rintro (⟨as, alts, rfl, hf⟩ | ⟨alts, rfl, hf⟩ | ⟨nalts, rfl, hf⟩)
    · refine .inl ⟨as, alts, rfl, fun a ha' => ?_⟩
      obtain ⟨alt, halt, e, hlen, hpos, γs, has, f⟩ := hf a ha'
      exact ⟨alt, halt, e, hlen, hpos, γs, has,
        forall₂_imp_getElem? f fun j x y h1 h2 r => H x y ⟨a, ha', alt, halt, e, γs, j, h1, h2⟩ r⟩
    · refine .inr (.inl ⟨alts, rfl, fun a ha' => ?_⟩)
      obtain ⟨alt, halt, e, h0, f⟩ := hf a ha'
      exact ⟨alt, halt, e, h0,
        forall₂_imp_getElem? f fun j x y h1 h2 r => H x y ⟨a, ha', alt, halt, e, h0, j, h1, h2⟩ r⟩
    · refine .inr (.inr ⟨nalts, rfl, fun alt halt => ?_⟩)
      obtain ⟨alt', halt', e, hm, f⟩ := hf alt halt
      exact ⟨alt', halt', e, hm, fun γs =>
        forall₂_imp_getElem? (f γs) fun j x y h1 h2 r => H x y ⟨alt, halt, alt', halt', e, hm, γs, j, h1, h2⟩ r⟩

end BorrowCheck.BL
