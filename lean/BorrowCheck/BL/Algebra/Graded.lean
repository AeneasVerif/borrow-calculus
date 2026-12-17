module

public import Iris.BI
public import Iris.ProofMode
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Lemmas

@[expose] public section

namespace BorrowCheck.BL

open Iris Iris.BI OFE

/-- Propositions graded by the exact finite set of names they owe. -/
def Graded (ι : Type _) (PROP : Type _) := Finset ι → PROP

namespace Graded

variable {ι : Type _} [DecidableEq ι] {PROP : Type _} [BI PROP]

instance : OFE (Graded ι PROP) := inferInstanceAs (OFE (Finset ι → PROP))
instance : IsCOFE (Graded ι PROP) := inferInstanceAs (IsCOFE (Finset ι → PROP))

section Defs

variable (P Q : Graded ι PROP) (Ψ : Graded ι PROP → Prop) (φ : Prop)

protected def Entails : Prop := ∀ f, P f ⊢ Q f
protected def emp : Graded ι PROP := fun f => iprop(⌜f = ∅⌝ ∧ emp)
protected def pure : Graded ι PROP := fun _ => iprop(⌜φ⌝)
protected def and : Graded ι PROP := fun f => iprop(P f ∧ Q f)
protected def or : Graded ι PROP := fun f => iprop(P f ∨ Q f)
protected def imp : Graded ι PROP := fun f => iprop(P f → Q f)
protected def sForall : Graded ι PROP := fun f => BIBase.sForall fun p => ∃ q, Ψ q ∧ q f = p
protected def sExists : Graded ι PROP := fun f => BIBase.sExists fun p => ∃ q, Ψ q ∧ q f = p
protected def sep : Graded ι PROP := fun f =>
  iprop(∃ f₁ f₂, ⌜f = f₁ ∪ f₂ ∧ Disjoint f₁ f₂⌝ ∧ (P f₁ ∗ Q f₂))
protected def wand : Graded ι PROP := fun f =>
  BIBase.forall fun g => iprop(⌜Disjoint f g⌝ → (P g -∗ Q (f ∪ g)))
protected def persistently : Graded ι PROP := fun _ => iprop(<pers> P ∅)
protected def later : Graded ι PROP := fun f => iprop(▷ P f)

end Defs

instance : BIBase (Graded ι PROP) where
  Entails := Graded.Entails
  emp := Graded.emp
  pure := Graded.pure
  and := Graded.and
  or := Graded.or
  imp := Graded.imp
  sForall := Graded.sForall
  sExists := Graded.sExists
  sep := Graded.sep
  wand := Graded.wand
  persistently := Graded.persistently
  later := Graded.later

variable {P Q R : Graded ι PROP} {f f₁ f₂ : Finset ι}

theorem entails_iff : (P ⊢ Q) ↔ ∀ f, P f ⊢ Q f := .rfl
theorem bientails_iff : (P ⊣⊢ Q) ↔ ∀ f, P f ⊣⊢ Q f :=
  ⟨fun h f => ⟨h.1 f, h.2 f⟩, fun h => ⟨fun f => (h f).1, fun f => (h f).2⟩⟩

@[simp] theorem emp_at : (emp : Graded ι PROP) f = iprop(⌜f = ∅⌝ ∧ emp) := rfl
@[simp] theorem pure_at {φ : Prop} : iprop(⌜φ⌝ : Graded ι PROP) f = iprop(⌜φ⌝) := rfl
@[simp] theorem and_at : iprop(P ∧ Q) f = iprop(P f ∧ Q f) := rfl
@[simp] theorem or_at : iprop(P ∨ Q) f = iprop(P f ∨ Q f) := rfl
@[simp] theorem imp_at : iprop(P → Q) f = iprop(P f → Q f) := rfl
theorem sep_at :
    iprop(P ∗ Q) f = iprop(∃ f₁ f₂, ⌜f = f₁ ∪ f₂ ∧ Disjoint f₁ f₂⌝ ∧ (P f₁ ∗ Q f₂)) := rfl
@[simp] theorem persistently_at : iprop(<pers> P) f = iprop(<pers> P ∅) := rfl
@[simp] theorem later_at : iprop(▷ P) f = iprop(▷ P f) := rfl

theorem forall_at {α : Sort _} {Φ : α → Graded ι PROP} :
    iprop(∀ a, Φ a) f ⊣⊢ ∀ a, Φ a f :=
  ⟨forall_intro fun a => sForall_elim ⟨_, ⟨a, rfl⟩, rfl⟩,
   sForall_intro <| by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact forall_elim a⟩

theorem exists_at {α : Sort _} {Φ : α → Graded ι PROP} :
    iprop(∃ a, Φ a) f ⊣⊢ ∃ a, Φ a f :=
  ⟨sExists_elim <| by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact exists_intro (Ψ := fun a => Φ a f) a,
   exists_elim fun a => sExists_intro ⟨_, ⟨a, rfl⟩, rfl⟩⟩

theorem sep_intro_at (hf : f = f₁ ∪ f₂) (hd : Disjoint f₁ f₂) : P f₁ ∗ Q f₂ ⊢ iprop(P ∗ Q) f := by
  rw [sep_at]
  refine .trans ?_ (exists_intro f₁)
  exact (and_intro (pure_intro (And.intro hf hd)) .rfl).trans
    (exists_intro (Ψ := fun g => iprop(⌜f = f₁ ∪ g ∧ Disjoint f₁ g⌝ ∧ (P f₁ ∗ Q g))) f₂)

theorem sep_union (hd : Disjoint f₁ f₂) : P f₁ ∗ Q f₂ ⊢ iprop(P ∗ Q) (f₁ ∪ f₂) :=
  sep_intro_at rfl hd

theorem sep_elim_at {R : PROP}
    (h : ∀ f₁ f₂, f = f₁ ∪ f₂ → Disjoint f₁ f₂ → P f₁ ∗ Q f₂ ⊢ R) : iprop(P ∗ Q) f ⊢ R :=
  exists_elim fun f₁ => exists_elim fun f₂ => pure_elim_left fun ⟨hf, hd⟩ => h f₁ f₂ hf hd

theorem pure_and_sep_elim {φ : Prop} {A B C : PROP} (h : φ → A ∗ B ⊢ C) :
    (⌜φ⌝ ∧ A) ∗ B ⊢ C :=
  wand_elim <| pure_elim_left fun hφ => wand_intro (h hφ)

theorem pure_and_sep_elim₂ {φ ψ : Prop} {A B C : PROP} (h : φ → ψ → A ∗ B ⊢ C) :
    (⌜φ⌝ ∧ A) ∗ (⌜ψ⌝ ∧ B) ⊢ C :=
  pure_and_sep_elim fun hφ => sep_symm.trans <| pure_and_sep_elim fun hψ => sep_symm.trans (h hφ hψ)

theorem sep_frame_elim {A C : PROP}
    (h : ∀ f₁ f₂, f = f₁ ∪ f₂ → Disjoint f₁ f₂ → (P f₁ ∗ Q f₂) ∗ A ⊢ C) :
    iprop(P ∗ Q) f ∗ A ⊢ C :=
  wand_elim <| sep_elim_at fun f₁ f₂ hf hd => wand_intro (h f₁ f₂ hf hd)

theorem split_empty : f = ∅ ∪ f ∧ Disjoint (∅ : Finset ι) f :=
  ⟨(Finset.empty_union f).symm, Finset.disjoint_empty_left f⟩

instance : BI (Graded ι PROP) where
  entails_refl _ := .rfl
  entails_trans h h' f := (h f).trans (h' f)
  equiv_iff {P Q} :=
    ⟨fun h => h ▸ ⟨fun _ => .rfl, fun _ => .rfl⟩,
     fun h => funext fun f => equiv_iff.mpr ⟨h.1 f, h.2 f⟩⟩
  and_ne := ⟨fun _ _ _ h _ _ h' f => and_ne.ne (h f) (h' f)⟩
  or_ne := ⟨fun _ _ _ h _ _ h' f => or_ne.ne (h f) (h' f)⟩
  imp_ne := ⟨fun _ _ _ h _ _ h' f => imp_ne.ne (h f) (h' f)⟩
  sForall_ne h f := Iris.BI.sForall_ne
    ⟨fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.1 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr f⟩,
     fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.2 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr f⟩⟩
  sExists_ne h f := Iris.BI.sExists_ne
    ⟨fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.1 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr f⟩,
     fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.2 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr f⟩⟩
  sep_ne := ⟨fun _ _ _ h _ _ h' _ => exists_ne fun _ => exists_ne fun _ =>
    and_ne.ne .rfl (sep_ne.ne (h _) (h' _))⟩
  wand_ne := ⟨fun _ _ _ h _ _ h' _ => forall_ne fun _ =>
    imp_ne.ne .rfl (wand_ne.ne (h _) (h' _))⟩
  persistently_ne := ⟨fun _ _ _ h _ => persistently_ne.ne (h _)⟩
  later_ne := ⟨fun _ _ _ h f => later_ne.ne (h f)⟩
  pure_intro h _ := pure_intro h
  pure_elim' h f := pure_elim' fun hφ => h hφ f
  and_elim_l _ := and_elim_l
  and_elim_r _ := and_elim_r
  and_intro h h' f := and_intro (h f) (h' f)
  or_intro_l _ := or_intro_l
  or_intro_r _ := or_intro_r
  or_elim h h' f := or_elim (h f) (h' f)
  imp_intro h f := imp_intro (h f)
  imp_elim h f := imp_elim (h f)
  sForall_intro h f := sForall_intro fun _ ⟨q, hq, hp⟩ => hp ▸ h q hq f
  sForall_elim h _ := sForall_elim ⟨_, h, rfl⟩
  sExists_intro h _ := sExists_intro ⟨_, h, rfl⟩
  sExists_elim h f := sExists_elim fun _ ⟨q, hq, hp⟩ => hp ▸ h q hq f
  sep_mono h h' _ := exists_mono fun _ => exists_mono fun _ => and_mono_right (sep_mono (h _) (h' _))
  emp_sep {P} :=
    ⟨fun _ => sep_elim_at fun _ _ hf _ => pure_and_sep_elim fun h₁ => by
        subst h₁; rw [Finset.empty_union] at hf; subst hf; exact emp_sep.mp,
     fun _ => emp_sep.mpr.trans <|
        (sep_mono_left (and_intro (pure_intro (rfl : (∅ : Finset ι) = ∅)) .rfl)).trans
          (sep_intro_at (P := emp) (Q := P) split_empty.1 split_empty.2)⟩
  sep_symm _ := sep_elim_at fun _ _ hf hd =>
    sep_symm.trans (sep_intro_at (hf.trans (Finset.union_comm _ _)) hd.symm)
  sep_assoc_l _ := sep_elim_at fun _ _ hf hd => sep_frame_elim fun _ _ hg hab => by
    subst hf hg
    rw [Finset.disjoint_union_left] at hd
    exact sep_assoc.mp.trans <| (sep_mono_right (sep_union hd.2)).trans <|
      sep_intro_at (Finset.union_assoc _ _ _) (Finset.disjoint_union_right.mpr ⟨hab, hd.1⟩)
  wand_intro h _ := forall_intro fun _ => imp_intro <| pure_elim_right fun hd =>
    wand_intro ((sep_union hd).trans (h _))
  wand_elim h _ := sep_elim_at fun f₁ f₂ hf hd => by
    subst hf
    exact (sep_mono_left ((h f₁).trans ((forall_elim f₂).trans (pure_imp_elim hd)))).trans
      wand_elim_left
  persistently_mono h _ := persistently_mono (h ∅)
  persistently_idem_2 _ := persistently_idem_2
  persistently_emp_2 _ :=
    and_elim_r.trans (persistently_emp_2.trans (persistently_mono (and_intro (pure_intro rfl) .rfl)))
  persistently_and_2 _ := persistently_and_2
  persistently_absorb_l _ := sep_elim_at fun _ _ _ _ => persistently_absorb_l
  persistently_and_l _ := persistently_and_l.trans (sep_intro_at split_empty.1 split_empty.2)
  later_mono h f := later_mono (h f)
  later_intro _ := later_intro
  later_sForall_2 {Φ} f := (forall_at (f := f)).mp.trans <| .trans
    (forall_intro fun _ => imp_intro <| pure_elim_right fun ⟨q, hq, hp⟩ =>
      hp ▸ (forall_elim q).trans (pure_imp_elim hq)) later_sForall_2
  later_sExists_false {Φ} f := later_sExists_false.trans <| or_mono_right <|
    exists_elim fun _ => pure_elim_left fun ⟨q, hq, hp⟩ => hp ▸
      (and_intro (pure_intro hq) .rfl).trans
        ((exists_intro (Ψ := fun p => iprop(⌜Φ p⌝ ∧ ▷ p) f) q).trans exists_at.mpr)
  later_sep {P Q} := ⟨fun f => later_exists.mpr.trans <| exists_elim fun f₁ =>
      later_exists.mpr.trans <| exists_elim fun f₂ => by
        by_cases h : f = f₁ ∪ f₂ ∧ Disjoint f₁ f₂
        · exact (later_mono and_elim_r).trans (later_sep.mp.trans (sep_intro_at (P := iprop(▷ P)) (Q := iprop(▷ Q)) h.1 h.2))
        · exact (later_mono (pure_elim_left fun h' => absurd h' h)).trans
            (later_sep.mp.trans (sep_intro_at (P := iprop(▷ P)) (Q := iprop(▷ Q))
              split_empty.1 split_empty.2)),
    fun _ => sep_elim_at fun _ _ hf hd =>
    later_sep.mpr.trans (later_mono (sep_intro_at hf hd))⟩
  later_persistently := ⟨fun _ => later_persistently.mp, fun _ => later_persistently.mpr⟩
  later_false_em _ := later_false_em

section Embed

/-- A base proposition that owes nothing. -/
def embed (P : PROP) : Graded ι PROP := fun f => iprop(⌜f = ∅⌝ ∧ P)

variable {P Q : PROP} {α : Sort _} {Φ : α → PROP}

omit [DecidableEq ι] in
@[simp] theorem embed_at : embed (ι := ι) P f = iprop(⌜f = ∅⌝ ∧ P) := rfl

theorem embed_mono (h : P ⊢ Q) : embed (ι := ι) P ⊢ embed Q :=
  entails_iff.mpr fun _ => and_mono_right h

theorem embed_sep : embed (ι := ι) iprop(P ∗ Q) ⊣⊢ embed P ∗ embed Q := bientails_iff.mpr fun _ =>
  ⟨pure_elim_left fun hf => (sep_mono (and_intro (pure_intro rfl) .rfl)
      (and_intro (pure_intro rfl) .rfl)).trans
      (sep_intro_at (P := embed P) (Q := embed Q) (f₁ := ∅) (f₂ := ∅) (by rw [hf, Finset.empty_union]) (Finset.disjoint_empty_left _)),
   sep_elim_at fun _ _ hf _ => pure_and_sep_elim₂ fun h₁ h₂ =>
      and_intro (pure_intro (by rw [hf, h₁, h₂, Finset.empty_union])) .rfl⟩

theorem embed_and : embed (ι := ι) iprop(P ∧ Q) ⊣⊢ embed P ∧ embed Q := bientails_iff.mpr fun _ =>
  ⟨and_intro (and_mono_right and_elim_l) (and_mono_right and_elim_r),
   and_intro (and_elim_l.trans and_elim_l) (and_mono and_elim_r and_elim_r)⟩

theorem embed_or : embed (ι := ι) iprop(P ∨ Q) ⊣⊢ embed P ∨ embed Q :=
  bientails_iff.mpr fun _ => and_or_left

theorem embed_exists : embed (ι := ι) iprop(∃ a, Φ a) ⊣⊢ ∃ a, embed (Φ a) :=
  bientails_iff.mpr fun _ => and_exists_left.trans (exists_at (Φ := fun a => embed (Φ a))).symm

theorem embed_pure {φ : Prop} : embed (ι := ι) (PROP := PROP) iprop(⌜φ⌝) ⊢ ⌜φ⌝ :=
  entails_iff.mpr fun _ => and_elim_r

theorem embed_emp : embed (ι := ι) (emp : PROP) = emp := rfl

instance [Persistent P] : Persistent (embed (ι := ι) P) :=
  ⟨entails_iff.mpr fun _ => and_elim_r.trans <|
    persistent.trans (persistently_mono (and_intro (pure_intro rfl) .rfl))⟩

instance [Affine P] : Affine (embed (ι := ι) P) := ⟨entails_iff.mpr fun _ => and_mono_right affine⟩

end Embed

section Tok

/-- The obligation `s`, owed exactly once. -/
def tok (s : ι) (P : PROP) : Graded ι PROP := fun f => iprop(⌜f = {s}⌝ ∧ P)

variable {s : ι} {P Q : PROP}

omit [DecidableEq ι] in
@[simp] theorem tok_at : tok s P f = iprop(⌜f = {s}⌝ ∧ P) := rfl

end Tok

section Only

/-- `X` with all of its names satisfying `φ`. -/
def only (φ : ι → Prop) (X : Graded ι PROP) : Graded ι PROP := fun f => iprop(⌜∀ i ∈ f, φ i⌝ ∧ X f)

variable {φ ψ : ι → Prop} {X Y : Graded ι PROP}

omit [DecidableEq ι] in
@[simp] theorem only_at : only φ X f = iprop(⌜∀ i ∈ f, φ i⌝ ∧ X f) := rfl

theorem only_elim : only φ X ⊢ X := entails_iff.mpr fun _ => and_elim_r

theorem only_mono (h : X ⊢ Y) : only φ X ⊢ only φ Y :=
  entails_iff.mpr fun f => and_mono_right (entails_iff.mp h f)

theorem only_imp (h : ∀ i, φ i → ψ i) : only φ X ⊢ only ψ X :=
  entails_iff.mpr fun _ => and_mono_left (pure_mono fun h' i hi => h i (h' i hi))

theorem only_intro (h : ∀ f, X f ⊢ ⌜∀ i ∈ f, φ i⌝) : X ⊢ only φ X :=
  entails_iff.mpr fun f => and_intro (h f) .rfl

theorem only_and : only φ (only ψ X) ⊣⊢ only (fun i => φ i ∧ ψ i) X := bientails_iff.mpr fun _ =>
  ⟨pure_elim_left fun h₁ => pure_elim_left fun h₂ => and_intro (pure_intro fun i hi => ⟨h₁ i hi, h₂ i hi⟩) .rfl,
   pure_elim_left fun h => and_intro (pure_intro fun i hi => (h i hi).1)
     (and_intro (pure_intro fun i hi => (h i hi).2) .rfl)⟩

theorem only_sep : only φ iprop(X ∗ Y) ⊣⊢ only φ X ∗ only φ Y := bientails_iff.mpr fun _ =>
  ⟨pure_elim_left fun hA => sep_elim_at fun _ _ hf hd =>
      (sep_mono (and_intro (pure_intro fun s hs => hA s (hf ▸ Finset.mem_union_left _ hs)) .rfl)
        (and_intro (pure_intro fun s hs => hA s (hf ▸ Finset.mem_union_right _ hs)) .rfl)).trans
      (sep_intro_at (P := only φ X) (Q := only φ Y) hf hd),
   sep_elim_at fun _ _ hf hd => pure_and_sep_elim₂ fun h₁ h₂ =>
      and_intro (pure_intro fun s hs => by
          rcases Finset.mem_union.mp (hf ▸ hs) with h | h
          exacts [h₁ s h, h₂ s h])
        (sep_intro_at hf hd)⟩

theorem embed_only {P : PROP} : embed P ⊢ only φ (embed P) :=
  entails_iff.mpr fun _ => and_intro (and_elim_l.trans (pure_mono (by rintro rfl; simp))) .rfl

theorem only_exists {α : Sort _} {Φ : α → Graded ι PROP} :
    only φ iprop(∃ x, Φ x) ⊣⊢ ∃ x, only φ (Φ x) := bientails_iff.mpr fun _ =>
  ⟨(and_mono_right exists_at.mp).trans <| and_exists_left.mp.trans (exists_at (Φ := fun x => only φ (Φ x))).mpr,
   (exists_at (Φ := fun x => only φ (Φ x))).mp.trans <| and_exists_left.mpr.trans (and_mono_right exists_at.mpr)⟩

theorem only_or : only φ iprop(X ∨ Y) ⊣⊢ only φ X ∨ only φ Y := bientails_iff.mpr fun _ => and_or_left

variable {Q : Graded ι PROP}

end Only

end Graded

end BorrowCheck.BL
