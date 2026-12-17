module

public import BorrowCheck.BL.Logic.IslandsEnds
public import BorrowCheck.BL.Spec.SettleOn
public import BorrowCheck.BL.Spec.SuppFin
public import BorrowCheck.BL.Spec.PlainCode
public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Spec.Props
public import BorrowCheck.BL.Spec.Cut
public import BorrowCheck.BL.Spec.HerFlip

@[expose] public section

/-! The codes of the islands for the real shares: `le` the owner's order, `ler` the reader's, settlement
    of the ledger. Ends are read off the top of a content: a borrow is a key (any mode, slot id free), a
    loan a claim, a lender's `show` a show key; the walk crosses fields, alternatives, pointers, pins and
    the continuations of borrowers and readers, not codes, promises or shown contents. -/

namespace BorrowCheck.BL.IslandsReal

open Islands (IWorld)
open Islands2 (Codes Laws Ready ReadyNew)

noncomputable instance instWorldsWorldAtom : Worlds World CAtom where
  dead w s := by classical exact decide (s.atom ∈ w.dead)
  dead_mono h ha := by simpa using h.2 (by simpa using ha)

theorem dead_iff {w : World} {s : CAtom} : Worlds.dead w s = true ↔ IWorld.dead w s.atom := by
  classical
  show decide (s.atom ∈ w.dead) = true ↔ s.atom ∈ w.dead
  simp

variable {K B : Type} [Leaf K B] [LeafLe World K]

abbrev Code (K B : Type) := Share CAtom K B

/-- The ends at the top of a content. -/
inductive Top : Code K B → Islands2.End (Code K B) → Prop
  | tuple {σs σ e} : σ ∈ σs → Top σ e → Top (.tuple σs) e
  | variant {b alts a σ e} : a ∈ alts → σ ∈ a.2 → Top σ e → Top (.variant b alts) e
  | ptr {b σ e} : Top σ e → Top (.ptr b σ) e
  | pin {x σ e} : Top σ e → Top (.pin x σ) e
  | nom {b kc ats σs a σ e} : a ∈ Leaf.unfold b kc ats σs → σ ∈ a.2 → Top σ e → Top (.nom b kc ats σs) e
  | contEdit {C P a σ e} : Top σ e → Top (.life (.edit C P) a σ) e
  | contRead {T a σ e} : Top σ e → Top (.life (.read T) a σ) e
  | key {C P a σ} (m : Islands2.Mode) (hm : m = .own → σ.isNone = false) :
      Top (.life (.edit C P) a σ) (.key a m C P)
  | claim {a T} : Top (.life .none a T) (.claim a T)
  | «show» {a σ R} : Share.Cut σ R → Top (.life .show a R) (.show a σ)

/-- Two ends at the same kind of place: the same borrow, loan or shown content on the same atom. -/
def Same : Islands2.End (Code K B) → Islands2.End (Code K B) → Prop
  | .key s _ C P, .key s' _ C' P' => s = s' ∧ C = C' ∧ P = P'
  | .claim s T, .claim s' T' => s = s' ∧ T = T'
  | .show s _, .show s' _ => s = s'
  | _, _ => False

/-- `ShowIns σ τ`: `τ` is `σ` with show-lender nodes inserted at owned places (through tuples, constructors, boxes and
    addresses, never between a box and its address), each over a plain, deeply pinned content. -/
inductive ShowIns : Share CAtom K B → Share CAtom K B → Prop
  | refl (σ : Share CAtom K B) : ShowIns σ σ
  | lend {σ τ : Share CAtom K B} (a : CAtom) : ShowIns σ τ → τ.PlainCode → τ.DeepPinned → ShowIns σ (.life .show a τ)
  | tuple {σs τs : List (Share CAtom K B)} (hl : σs.length = τs.length) :
      (∀ i (h₁ : i < σs.length) (h₂ : i < τs.length), ShowIns σs[i] τs[i]) → ShowIns (.tuple σs) (.tuple τs)
  | con {b : B} {n : Nat} {σs τs : List (Share CAtom K B)} (hl : σs.length = τs.length) :
      (∀ i (h₁ : i < σs.length) (h₂ : i < τs.length), ShowIns σs[i] τs[i]) →
      ShowIns (.variant b [(n, σs)]) (.variant b [(n, τs)])
  | ptr {b : B} {x : Nat} {σ τ : Share CAtom K B} : ShowIns σ τ → ShowIns (.ptr b (.pin x σ)) (.ptr b (.pin x τ))
  | pin {x : Nat} {σ τ : Share CAtom K B} : ShowIns σ τ → ShowIns (.pin x σ) (.pin x τ)

/-- Reader-equivalent codes: the equivalence closure of `ShowIns`. -/
def ShowEq (c c' : Share CAtom K B) : Prop := Relation.EqvGen ShowIns c c'

theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length)
    (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) : List.Forall₂ R l₁ l₂ :=
  List.forall₂_iff_get.2 ⟨hl, fun i h₁ h₂ => h i h₁ h₂⟩

theorem ShowIns.matchR {v : World} {d : CAtom → Bool} :
    ∀ {σ τ : Share CAtom K B}, ShowIns σ τ →
      (σ.hdR d).MatchR (fun _ a b => ShowIns a b ∨ ShowIns b a) v (τ.hdR d) ∧
      (τ.hdR d).MatchR (fun _ a b => ShowIns a b ∨ ShowIns b a) v (σ.hdR d)
  | _, _, .refl σ => ⟨Head.matchR_refl (Share.hdR_ne_show _ _) fun x _ => .inl (.refl x),
      Head.matchR_refl (Share.hdR_ne_show _ _) fun x _ => .inl (.refl x)⟩
  | _, _, .lend a h _ _ => by rw [Share.hdR_show]; exact ShowIns.matchR h
  | _, _, .tuple hl h => by
    simp only [Share.hdR]
    exact ⟨.inr (forall₂_of_getElem hl fun i h₁ h₂ => .inl (h i h₁ h₂)),
      .inr (forall₂_of_getElem hl.symm fun i h₁ h₂ => .inr (h i h₂ h₁))⟩
  | _, _, .con (b := b) (n := n) hl h => by
    simp only [Share.hdR]
    refine ⟨.inr ⟨rfl, fun a ha => ?_⟩, .inr ⟨rfl, fun a ha => ?_⟩⟩
    · rw [List.mem_singleton] at ha; subst ha
      exact ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl fun i h₁ h₂ => .inl (h i h₁ h₂)⟩
    · rw [List.mem_singleton] at ha; subst ha
      exact ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl.symm fun i h₁ h₂ => .inr (h i h₂ h₁)⟩
  | _, _, .ptr h => by
    simp only [Share.hdR]
    exact ⟨.inr ⟨rfl, .inr rfl, .inl (.inl (.pin h))⟩, .inr ⟨rfl, .inr rfl, .inl (.inr (.pin h))⟩⟩
  | _, _, .pin h => by rw [Share.hdR_pin, Share.hdR_pin]; exact ShowIns.matchR h

theorem ShowIns.leR {w : World} {σ τ : Share CAtom K B} (h : ShowIns σ τ) : w ⊩ σ ≤ʳ τ ∧ w ⊩ τ ≤ʳ σ := by
  have key : ∀ (w : World) (a b : Share CAtom K B), (ShowIns a b ∨ ShowIns b a) →
      StepR (fun _ a b => ShowIns a b ∨ ShowIns b a) w a b := fun w a b hab v _ => by
    rcases hab with hab | hab
    · exact (ShowIns.matchR hab).1
    · exact (ShowIns.matchR hab).2
  exact ⟨LeR.coind _ key (.inl h), LeR.coind _ key (.inr h)⟩

theorem ShowEq.leR {w : World} {c c' : Share CAtom K B} (h : ShowEq c c') : w ⊩ c ≤ʳ c' ∧ w ⊩ c' ≤ʳ c := by
  induction h with
  | rel _ _ h => exact h.leR
  | refl x => exact ⟨leR_refl w x, leR_refl w x⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨leR_trans ih₁.1 ih₂.1, leR_trans ih₂.2 ih₁.2⟩

open Classical in
/-- `fits c f`: the ends of `f` are at the top of `c`, and every place at the top is presented in `f`. -/
noncomputable instance : Codes World (Code K B) where
  le w c c' := w ⊩ c ≤ₕ c'
  ler w c c' := w ⊩ c ≤ʳ c'
  settles v c := c.SettlesH v
  settlesOn v N c := c.SettlesOnKH v fun s => decide (N s.atom)
  fits c f := (∀ e ∈ f, Top c e) ∧ ∀ e, Top c e → ∃ e' ∈ f, Same e' e
  supp c a := ∃ s : CAtom, s.atom = a ∧ c.dues (fun x => decide (x = s)) ≠ ∅
  req c c' := ShowEq c c'

open Classical in
theorem top_readyOn {v : World} {N : Atom → Prop} {c : Code K B}
    {e : Islands2.End (Code K B)} (ht : Top c e) (hs : c.SettlesOnKH v fun s => decide (N s.atom)) :
    ReadyNew (C := Code K B) v N e := by
  induction ht with
  | tuple hm _ ih => exact ih fun o ho => hs o (.tuple hm ho)
  | variant ha hm _ ih => exact ih fun o ho => hs o (.variant ha hm ho)
  | ptr _ ih => exact ih fun o ho => hs o (.ptr ho)
  | pin _ ih => exact ih fun o ho => hs o (.pin ho)
  | nom ha hm _ ih => exact ih fun o ho => hs o (.nom ha hm ho)
  | contEdit _ ih => exact ih fun o ho => hs o (.cont (by simp) ho)
  | contRead _ ih => exact ih fun o ho => hs o (.cont (by simp) ho)
  | key m hm =>
    cases m
    · exact ⟨fun o ho => hs o (.content ho), fun ha => hs _ (.here (by simpa using ha))⟩
    · trivial
    · exact ⟨fun o ho => hs o (.content ho), fun ha => ⟨hs _ (.here (by simpa using ha)),
        (leHf_none_iff.1 (hs _ (.hereTop (by simpa using ha) (hm rfl)))).2⟩⟩
  | claim => trivial
  | «show» hc => exact fun o ho => hs o (.cont (by simp) (hc.duesK ho))

theorem top_ne_busy {c : Code K B} {e : Islands2.End (Code K B)} (h : Top c e) : ∀ s, e ≠ .busy s := by
  induction h <;> simp_all

instance : Laws World (Code K B) where
  le_refl w c := leHf_refl w c
  le_trans h₁ h₂ := leHf_trans h₁ h₂
  le_mono hv h := leHf_mono h hv
  ler_trans h₁ h₂ := leR_trans h₁ h₂
  ler_mono hv h := leR_mono h hv
  ler_of_le h := leHf_leR h
  settle_antitone h hv hs := settle_antitoneH h hv hs
  settlesOn_of_settles {v N c} hN hs := by
    classical
    exact settlesOnKH_of_settlesH (fun a h => dead_iff.2 (hN a.atom (by simpa using h))) hs
  settlesOn_mono {v N N' c} hN h := by
    classical
    exact Share.SettlesOnKH.mono (fun a ha => by simpa using hN a.atom (by simpa using ha)) h
  fits_readyOnX := Islands2.fits_readyOnX_of_unf_eq (fun _ _ _ _ => Iff.rfl) fun _ hf hs e he => top_readyOn (hf.1 e he) hs
  fits_nobusy s hf h := top_ne_busy (hf.1 _ h) s rfl
  settlesOn_supp {v N c} h := by
    classical
    exact settlesOnKH_supp fun s hs => by_contra fun hn => h s.atom (by simpa using hs) ⟨s, rfl, hn⟩
  supp_finite c := by
    obtain ⟨S, hS⟩ := Share.supp_finite c
    exact ⟨S.image Slot.atom, fun a ⟨s, hs, h⟩ => Finset.mem_image.2 ⟨s, hS s h, hs⟩⟩
  req_refl c := Relation.EqvGen.refl c
  req_symm h := Relation.EqvGen.symm _ _ h
  req_trans h k := Relation.EqvGen.trans _ _ _ h k
  req_ler' h := .inr (ShowEq.leR h).1

end BorrowCheck.BL.IslandsReal
