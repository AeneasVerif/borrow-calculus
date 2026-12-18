module

public import BorrowCheck.BL.Logic.World

@[expose] public section

/-! Time-indexed propositions: `Timed ι PROP := World → Graded ι PROP`, NOT monotone in the world.
    The BI is pointwise in the world. `now` reads the present point, `hence` (hence ) quantifies over the
    future, `tick t` reindexes along a world transformer, `only` restricts the grade. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

open Iris Iris.BI OFE

/-- Propositions indexed pointwise by `X`. -/
def Pw (X : Type _) (PROP : Type _) := X → PROP

namespace Pw

variable {X : Type _} {PROP : Type _} [BI PROP]

instance : OFE (Pw X PROP) := inferInstanceAs (OFE (X → PROP))
instance : IsCOFE (Pw X PROP) := inferInstanceAs (IsCOFE (X → PROP))

instance : BIBase (Pw X PROP) where
  Entails P Q := ∀ x, P x ⊢ Q x
  emp := fun _ => emp
  pure φ := fun _ => iprop(⌜φ⌝)
  and P Q := fun x => iprop(P x ∧ Q x)
  or P Q := fun x => iprop(P x ∨ Q x)
  imp P Q := fun x => iprop(P x → Q x)
  sForall Ψ := fun x => BIBase.sForall fun p => ∃ q, Ψ q ∧ q x = p
  sExists Ψ := fun x => BIBase.sExists fun p => ∃ q, Ψ q ∧ q x = p
  sep P Q := fun x => iprop(P x ∗ Q x)
  wand P Q := fun x => iprop(P x -∗ Q x)
  persistently P := fun x => iprop(<pers> P x)
  later P := fun x => iprop(▷ P x)

variable {P Q : Pw X PROP} {x : X}

theorem entails_iff : (P ⊢ Q) ↔ ∀ x, P x ⊢ Q x := .rfl

theorem bientails_iff : (P ⊣⊢ Q) ↔ ∀ x, P x ⊣⊢ Q x :=
  ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

theorem forall_at {α : Sort _} {Φ : α → Pw X PROP} : iprop(∀ a, Φ a) x ⊣⊢ ∀ a, Φ a x :=
  ⟨forall_intro fun a => sForall_elim ⟨_, ⟨a, rfl⟩, rfl⟩,
   sForall_intro <| by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact forall_elim a⟩

theorem exists_at {α : Sort _} {Φ : α → Pw X PROP} : iprop(∃ a, Φ a) x ⊣⊢ ∃ a, Φ a x :=
  ⟨sExists_elim <| by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact exists_intro (Ψ := fun a => Φ a x) a,
   exists_elim fun a => sExists_intro ⟨_, ⟨a, rfl⟩, rfl⟩⟩

instance : BI (Pw X PROP) where
  entails_refl _ := .rfl
  entails_trans h h' x := (h x).trans (h' x)
  equiv_iff :=
    ⟨fun h => h ▸ ⟨fun _ => .rfl, fun _ => .rfl⟩,
     fun h => funext fun x => equiv_iff.mpr ⟨h.1 x, h.2 x⟩⟩
  and_ne := ⟨fun _ _ _ h _ _ h' x => and_ne.ne (h x) (h' x)⟩
  or_ne := ⟨fun _ _ _ h _ _ h' x => or_ne.ne (h x) (h' x)⟩
  imp_ne := ⟨fun _ _ _ h _ _ h' x => imp_ne.ne (h x) (h' x)⟩
  sForall_ne h x := Iris.BI.sForall_ne
    ⟨fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.1 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr x⟩,
     fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.2 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr x⟩⟩
  sExists_ne h x := Iris.BI.sExists_ne
    ⟨fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.1 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr x⟩,
     fun _ ⟨q, hq, hp⟩ => let ⟨q', hq', hr⟩ := h.2 q hq; ⟨_, ⟨q', hq', rfl⟩, hp ▸ hr x⟩⟩
  sep_ne := ⟨fun _ _ _ h _ _ h' x => sep_ne.ne (h x) (h' x)⟩
  wand_ne := ⟨fun _ _ _ h _ _ h' x => wand_ne.ne (h x) (h' x)⟩
  persistently_ne := ⟨fun _ _ _ h x => persistently_ne.ne (h x)⟩
  later_ne := ⟨fun _ _ _ h x => later_ne.ne (h x)⟩
  pure_intro h _ := pure_intro h
  pure_elim' h x := pure_elim' fun hφ => h hφ x
  and_elim_l _ := and_elim_l
  and_elim_r _ := and_elim_r
  and_intro h h' x := and_intro (h x) (h' x)
  or_intro_l _ := or_intro_l
  or_intro_r _ := or_intro_r
  or_elim h h' x := or_elim (h x) (h' x)
  imp_intro h x := imp_intro (h x)
  imp_elim h x := imp_elim (h x)
  sForall_intro h x := sForall_intro fun _ ⟨q, hq, hp⟩ => hp ▸ h q hq x
  sForall_elim h _ := sForall_elim ⟨_, h, rfl⟩
  sExists_intro h _ := sExists_intro ⟨_, h, rfl⟩
  sExists_elim h x := sExists_elim fun _ ⟨q, hq, hp⟩ => hp ▸ h q hq x
  sep_mono h h' x := sep_mono (h x) (h' x)
  emp_sep := ⟨fun _ => emp_sep.mp, fun _ => emp_sep.mpr⟩
  sep_symm _ := sep_symm
  sep_assoc_l _ := BI.sep_assoc_l
  wand_intro h x := wand_intro (h x)
  wand_elim h x := wand_elim (h x)
  persistently_mono h x := persistently_mono (h x)
  persistently_idem_2 _ := persistently_idem_2
  persistently_emp_2 _ := persistently_emp_2
  persistently_and_2 _ := persistently_and_2
  persistently_absorb_l _ := persistently_absorb_l
  persistently_and_l _ := persistently_and_l
  later_mono h x := later_mono (h x)
  later_intro _ := later_intro
  later_sForall_2 {Φ} x := (forall_at (x := x)).mp.trans <| .trans
    (forall_intro fun _ => imp_intro <| pure_elim_right fun ⟨q, hq, hp⟩ =>
      hp ▸ (forall_elim q).trans (pure_imp_elim hq)) later_sForall_2
  later_sExists_false {Φ} x := later_sExists_false.trans <| or_mono_right <|
    exists_elim fun _ => pure_elim_left fun ⟨q, hq, hp⟩ => hp ▸
      (and_intro (pure_intro hq) .rfl).trans
        ((exists_intro (Ψ := fun p => iprop(⌜Φ p⌝ ∧ ▷ p) x) q).trans exists_at.mpr)
  later_sep := ⟨fun _ => later_sep.mp, fun _ => later_sep.mpr⟩
  later_persistently := ⟨fun _ => later_persistently.mp, fun _ => later_persistently.mpr⟩
  later_false_em _ := later_false_em

end Pw

/-- Propositions at a point of time, graded by the exact ends they hold. -/
abbrev Timed (ι : Type _) (PROP : Type _) := Pw World (Graded ι PROP)

namespace Timed

variable {ι : Type _} [DecidableEq ι] {PROP : Type _} [BI PROP]

set_option hygiene false in
local notation "T" => Timed ι PROP

variable {P Q R : T} {w v : World} {f : Finset ι}

theorem entails_iff₂ : (P ⊢ Q) ↔ ∀ w f, P w f ⊢ Q w f := .rfl

/-! ## NOW facts -/

/-- A fact of the present point, holding no end. -/
def now (ν : World → Prop) : T := fun w f => iprop(⌜f = ∅ ∧ ν w⌝ ∧ emp)

/-- The same fact at any grade: the conjunct of `now ν ∗ P`. -/
def nowP (ν : World → Prop) : T := fun w _ => iprop(⌜ν w⌝)

variable {ν μ : World → Prop}

instance now_persistent : Persistent (now (ι := ι) (PROP := PROP) ν) :=
  ⟨fun _ _ => pure_elim_left fun ⟨_, h⟩ =>
    persistently_emp_2.trans (persistently_mono (and_intro (pure_intro ⟨rfl, h⟩) .rfl))⟩

instance now_affine : Affine (now (ι := ι) (PROP := PROP) ν) :=
  ⟨fun _ _ => pure_elim_left fun ⟨h, _⟩ => and_intro (pure_intro h) .rfl⟩

theorem now_dup : now ν ⊢@{T} now ν ∗ now ν := persistent_sep_dup_mp

theorem now_mono (h : ∀ w, ν w → μ w) : now ν ⊢@{T} now μ :=
  fun _ _ => and_mono_left (pure_mono fun ⟨h₁, h₂⟩ => ⟨h₁, h _ h₂⟩)

theorem now_elim {φ : Prop} (h : ∀ w, ν w → φ) : now ν ⊢@{T} ⌜φ⌝ :=
  fun w _ => and_elim_l.trans (pure_mono fun ⟨_, h'⟩ => h w h')

theorem now_intro (h : ∀ w, ν w) : emp ⊢@{T} now ν :=
  fun w _ => pure_elim_left fun hf => and_intro (pure_intro ⟨hf, h w⟩) .rfl

theorem now_emp : now (fun _ => True) ⊣⊢@{T} emp :=
  ⟨fun _ _ => pure_elim_left fun ⟨hf, _⟩ => and_intro (pure_intro hf) .rfl, now_intro fun _ => trivial⟩

theorem now_and : now (fun w => ν w ∧ μ w) ⊣⊢@{T} now ν ∧ now μ :=
  ⟨fun _ _ => pure_elim_left fun ⟨hf, h₁, h₂⟩ =>
      and_intro (and_intro (pure_intro ⟨hf, h₁⟩) .rfl) (and_intro (pure_intro ⟨hf, h₂⟩) .rfl),
   fun _ _ => (and_mono_left and_elim_l).trans <| pure_elim_left fun ⟨hf, h₁⟩ =>
      pure_elim_left fun ⟨_, h₂⟩ => and_intro (pure_intro ⟨hf, h₁, h₂⟩) .rfl⟩

theorem now_or : now (fun w => ν w ∨ μ w) ⊣⊢@{T} now ν ∨ now μ :=
  ⟨fun _ _ => pure_elim_left fun ⟨hf, h⟩ => h.elim
      (fun h => (and_intro (pure_intro ⟨hf, h⟩) .rfl).trans or_intro_l)
      (fun h => (and_intro (pure_intro ⟨hf, h⟩) .rfl).trans or_intro_r),
   or_elim (now_mono fun _ => .inl) (now_mono fun _ => .inr)⟩

theorem forall_at₂ {α : Sort _} {Φ : α → T} : iprop(∀ a, Φ a) w f ⊣⊢ ∀ a, Φ a w f :=
  ⟨(Graded.entails_iff.mp Pw.forall_at.mp f).trans Graded.forall_at.mp,
   Graded.forall_at.mpr.trans (Graded.entails_iff.mp Pw.forall_at.mpr f)⟩

theorem exists_at₂ {α : Sort _} {Φ : α → T} : iprop(∃ a, Φ a) w f ⊣⊢ ∃ a, Φ a w f :=
  ⟨(Graded.entails_iff.mp Pw.exists_at.mp f).trans Graded.exists_at.mp,
   Graded.exists_at.mpr.trans (Graded.entails_iff.mp Pw.exists_at.mpr f)⟩

theorem now_exists {α : Sort _} {ν : α → World → Prop} :
    now (fun w => ∃ a, ν a w) ⊣⊢@{T} ∃ a, now (ν a) :=
  ⟨fun w f => pure_elim_left fun ⟨hf, a, h⟩ => (and_intro (pure_intro ⟨hf, h⟩) .rfl).trans <|
      (exists_intro (Ψ := fun a => now (ι := ι) (PROP := PROP) (ν a) w f) a).trans exists_at₂.mpr,
   exists_elim fun a => now_mono fun _ h => ⟨a, h⟩⟩

theorem now_forall {α : Sort _} [Nonempty α] {ν : α → World → Prop} :
    now (fun w => ∀ a, ν a w) ⊣⊢@{T} ∀ a, now (ν a) :=
  ⟨forall_intro fun a => now_mono fun _ h => h a,
   fun _ _ => forall_at₂.mp.trans <| and_intro
     (((forall_mono fun _ => and_elim_l).trans pure_forall.mpr).trans
       (pure_mono fun h => ⟨(h (Classical.arbitrary α)).1, fun a => (h a).2⟩))
     ((forall_elim (Classical.arbitrary α)).trans and_elim_r)⟩

theorem now_sep : now ν ∗ P ⊣⊢ nowP ν ∧ P :=
  ⟨fun _ _ => Graded.sep_elim_at fun _ _ hf _ => Graded.pure_and_sep_elim fun ⟨h₁, h⟩ => by
      subst h₁; rw [Finset.empty_union] at hf; subst hf
      exact emp_sep.mp.trans (and_intro (pure_intro h) .rfl),
   fun w _ => pure_elim_left fun h => emp_sep.mpr.trans <|
      (sep_mono_left (and_intro (pure_intro (show (∅ : Finset ι) = ∅ ∧ ν w from ⟨rfl, h⟩)) .rfl)).trans
        (Graded.sep_intro_at (P := now ν w) (Q := P w) Graded.split_empty.1 Graded.split_empty.2)⟩

/-! ## HENCEFORTH -/

/-- From now on. -/
def hence (P : T) : T := fun w f => iprop(∀ v, ⌜w ≤ v⌝ → P v f)

/-- `P` is a coalgebra of `hence `. -/
def Stable (P : T) : Prop := P ⊢ hence P

theorem at₂ (h : P ⊢ Q) (w : World) (f : Finset ι) : P w f ⊢ Q w f := entails_iff₂.mp h w f

theorem hence_at_le (h : w ≤ v) : hence P w f ⊢ P v f := by
  show iprop(∀ u, ⌜w ≤ u⌝ → P u f) ⊢ P v f
  exact (forall_elim v).trans (pure_imp_elim h)

theorem hence_intro_at {A : PROP} (h : ∀ v, w ≤ v → A ⊢ P v f) : A ⊢ hence P w f := by
  show A ⊢ iprop(∀ u, ⌜w ≤ u⌝ → P u f)
  exact forall_intro fun v => imp_intro <| pure_elim_right fun hv => h v hv

theorem hence_le (h : w ≤ v) : hence P w f ⊢ hence P v f :=
  hence_intro_at fun _ hu => hence_at_le (le_trans h hu)

theorem hence_mono (h : P ⊢ Q) : hence P ⊢ hence Q := fun _ _ =>
  hence_intro_at fun v hv => (hence_at_le hv).trans (at₂ h v _)

theorem hence_elim : hence P ⊢ P := fun _ _ => hence_at_le le_rfl

theorem hence_idem : hence P ⊢ hence (hence P) := fun _ _ => hence_intro_at fun _ hv => hence_le hv

theorem hence_and : hence iprop(P ∧ Q) ⊣⊢ hence P ∧ hence Q :=
  ⟨and_intro (hence_mono and_elim_l) (hence_mono and_elim_r),
   fun _ _ => hence_intro_at fun _ hv => and_mono (hence_at_le hv) (hence_at_le hv)⟩

theorem hence_sep : hence P ∗ hence Q ⊢ hence iprop(P ∗ Q) := fun _ _ => Graded.sep_elim_at fun _ _ hf hd =>
  hence_intro_at fun _ hv => (sep_mono (hence_at_le hv) (hence_at_le hv)).trans (Graded.sep_intro_at hf hd)

theorem hence_emp : emp ⊢@{T} hence emp := fun _ _ => hence_intro_at fun _ _ => .rfl

theorem hence_pure {φ : Prop} : ⌜φ⌝ ⊣⊢@{T} hence iprop(⌜φ⌝) :=
  ⟨fun _ _ => hence_intro_at fun _ _ => .rfl, hence_elim⟩

theorem hence_or : hence P ∨ hence Q ⊢ hence iprop(P ∨ Q) := or_elim (hence_mono or_intro_l) (hence_mono or_intro_r)

theorem hence_exists {α : Sort _} {Φ : α → T} : (∃ a, hence (Φ a)) ⊢ hence iprop(∃ a, Φ a) :=
  exists_elim fun a => hence_mono (exists_intro a)

theorem stable_hence : Stable (hence P) := hence_idem

theorem stable_sep (hP : Stable P) (hQ : Stable Q) : Stable iprop(P ∗ Q) := (sep_mono hP hQ).trans hence_sep

theorem stable_and (hP : Stable P) (hQ : Stable Q) : Stable iprop(P ∧ Q) :=
  (and_mono hP hQ).trans hence_and.mpr

theorem stable_or (hP : Stable P) (hQ : Stable Q) : Stable iprop(P ∨ Q) := (or_mono hP hQ).trans hence_or

theorem stable_exists {α : Sort _} {Φ : α → T} (h : ∀ a, Stable (Φ a)) : Stable iprop(∃ a, Φ a) :=
  (exists_mono fun a => h a).trans hence_exists

theorem stable_emp : Stable (emp : T) := hence_emp

theorem stable_pure {φ : Prop} : Stable (iprop(⌜φ⌝) : T) := hence_pure.mp

/-- A monotone NOW fact is stable. -/
theorem now_stable (h : ∀ w v, w ≤ v → ν w → ν v) : Stable (now ν : T) := fun _ _ =>
  pure_elim_left fun ⟨hf, hν⟩ => hence_intro_at fun _ hv => and_intro (pure_intro ⟨hf, h _ _ hv hν⟩) .rfl

/-! ## TICK -/

/-- Reindexing along a world transformer. -/
def tick (t : World → World) (P : T) : T := fun w => P (t w)

/-- An inflationary transformer: it only moves forward in time. -/
def Infl (t : World → World) : Prop := ∀ w, w ≤ t w

theorem constrain_infl (a b : Atom) : Infl (·.constrain a b) := fun _ => ⟨fun _ _ => .inl, fun _ => .inl⟩

variable {t u : World → World}

theorem tick_mono (h : P ⊢ Q) : tick t P ⊢ tick t Q := fun w => h (t w)

theorem tick_sep : tick t iprop(P ∗ Q) ⊣⊢ tick t P ∗ tick t Q := ⟨fun _ => .rfl, fun _ => .rfl⟩

/-- Henceforth survives a forward tick. -/
theorem hence_tick (ht : Infl t) : hence P ⊢ tick t (hence P) := fun w _ => hence_le (ht w)

theorem stable_tick (ht : Infl t) (hP : Stable P) : P ⊢ tick t P :=
  hP.trans <| (hence_tick ht).trans (tick_mono hence_elim)

/-! ## Atoms -/

/-- `a` is dead. -/
def dead (a : Atom) : T := now (a ∈ ·.dead)

/-- `a` is alive: a NOW fact, not stable. -/
def alive (a : Atom) : T := now (a ∉ ·.dead)

/-- `a` is alive and not currently sealed (not below any killable hidden existential atom). -/
def openable (a : Atom) : T := now fun w => a ∉ w.dead ∧ a ∉ w.hid

/-- `a` dies no later than `b`. -/
def incl (a b : Atom) : T := now (·.le a b)

/-- `†a`: `a` is dead. -/
scoped prefix:max "†" => dead

/-- A fact from now on. -/
def fact (φ : World → Prop) : T := hence (now φ)

variable {a b c : Atom}

instance : Persistent (dead a : T) := now_persistent
instance : Affine (dead a : T) := now_affine
instance : Persistent (alive a : T) := now_persistent
instance : Affine (alive a : T) := now_affine
instance openable_persistent : Persistent (openable (ι := ι) (PROP := PROP) a) := now_persistent
instance openable_affine : Affine (openable (ι := ι) (PROP := PROP) a) := now_affine
instance : Persistent (incl a b : T) := now_persistent
instance : Affine (incl a b : T) := now_affine

theorem openable_alive : openable a ⊢@{T} alive a := now_mono fun _ h => h.1

theorem openable_incl : openable a ∗ incl a b ⊢@{T} openable b :=
  now_sep.mp.trans fun w _ => pure_elim_left fun ⟨ha, hah⟩ =>
    pure_elim_left fun ⟨hf, hab⟩ =>
      and_intro (pure_intro ⟨hf, fun hb => ha (w.dead_down hab hb), fun hbh => hah (w.hid_down hab hbh)⟩) .rfl

theorem fact_at {φ : World → Prop} : (fact φ : T) w f ⊣⊢ iprop(⌜f = ∅ ∧ ∀ v, w ≤ v → φ v⌝ ∧ emp) := by
  show iprop(∀ v, ⌜w ≤ v⌝ → ⌜f = ∅ ∧ φ v⌝ ∧ emp) ⊣⊢ _
  exact ⟨and_intro
    ((((forall_mono fun _ => imp_mono_right and_elim_l).trans
      (forall_mono fun _ => pure_imp.mpr)).trans pure_forall.mpr).trans
        (pure_mono fun h => ⟨(h w le_rfl).1, fun v hv => (h v hv).2⟩))
    ((hence_at_le (P := (now φ : T)) (f := f) le_rfl).trans and_elim_r),
   pure_elim_left fun ⟨hf, h⟩ => forall_intro fun v => imp_intro <|
     pure_elim_right fun hv => and_intro (pure_intro ⟨hf, h v hv⟩) .rfl⟩

instance fact_persistent {φ : World → Prop} : Persistent (fact φ : T) :=
  ⟨fun w f => (fact_at (w := w) (f := f)).mp.trans <| pure_elim_left fun ⟨_, h⟩ =>
    persistently_emp_2.trans (persistently_mono
      ((and_intro (pure_intro ⟨rfl, h⟩) .rfl).trans (fact_at (w := w) (f := ∅)).mpr))⟩

instance fact_affine {φ : World → Prop} : Affine (fact φ : T) :=
  ⟨fun w f => (fact_at (w := w) (f := f)).mp.trans <|
    pure_elim_left fun ⟨hf, _⟩ => and_intro (pure_intro hf) .rfl⟩

theorem stable_dead : Stable (dead a : T) := now_stable fun _ _ h ha => h.2 ha

theorem stable_incl : Stable (incl a b : T) := now_stable fun _ _ h hab => h.1 _ _ hab

theorem stable_fact {φ : World → Prop} : Stable (fact φ : T) := stable_hence

theorem dead_alive : dead a ∗ alive a ⊢@{T} False :=
  now_sep.mp.trans fun _ _ => pure_elim_left fun hd =>
    and_elim_l.trans (pure_elim' fun ⟨_, ha⟩ => absurd hd ha)

theorem incl_dead : incl a b ∗ dead b ⊢@{T} dead a :=
  now_sep.mp.trans fun w _ => pure_elim_left fun hab =>
    pure_elim_left fun ⟨hf, hb⟩ => and_intro (pure_intro ⟨hf, w.dead_down hab hb⟩) .rfl

theorem fact_elim {φ : World → Prop} : fact φ ⊢@{T} now φ := hence_elim

theorem fact_mono {φ ψ : World → Prop} (h : ∀ w, φ w → ψ w) : fact φ ⊢@{T} fact ψ := hence_mono (now_mono h)

theorem fact_of_stable (h : ∀ w v, w ≤ v → ν w → ν v) : now ν ⊢@{T} fact ν := now_stable h

/-! ## Closed while alive -/

variable {X Y : T}

/-! ## Time-independent propositions -/

/-- A graded proposition, the same at every point. -/
def lift (X : Graded ι PROP) : T := fun _ => X

/-- A base proposition holding no end, the same at every point. -/
def liftI (A : PROP) : T := lift (Graded.embed A)

variable {X' Y' : Graded ι PROP} {A B : PROP}

theorem lift_mono (h : X' ⊢ Y') : lift X' ⊢@{T} lift Y' := fun _ => h

theorem lift_pure {φ : Prop} : lift iprop(⌜φ⌝) ⊣⊢@{T} ⌜φ⌝ := ⟨fun _ => .rfl, fun _ => .rfl⟩

theorem lift_exists {α : Sort _} {Φ : α → Graded ι PROP} : lift iprop(∃ a, Φ a) ⊣⊢@{T} ∃ a, lift (Φ a) :=
  ⟨fun w => (Pw.exists_at (Φ := fun a => (lift (Φ a) : T)) (x := w)).mpr,
   fun w => (Pw.exists_at (Φ := fun a => (lift (Φ a) : T)) (x := w)).mp⟩

theorem stable_lift : Stable (lift X' : T) := fun _ _ => hence_intro_at fun _ _ => .rfl

instance lift_persistent [Persistent X'] : Persistent (lift X' : T) := ⟨fun _ => persistent (P := X')⟩

instance lift_affine [Affine X'] : Affine (lift X' : T) := ⟨fun _ => affine (P := X')⟩

theorem liftI_sep : liftI iprop(A ∗ B) ⊣⊢@{T} liftI A ∗ liftI B :=
  ⟨lift_mono Graded.embed_sep.mp, lift_mono Graded.embed_sep.mpr⟩

theorem liftI_exists {α : Sort _} {Φ : α → PROP} : liftI iprop(∃ a, Φ a) ⊣⊢@{T} ∃ a, liftI (Φ a) :=
  ⟨(lift_mono Graded.embed_exists.mp).trans lift_exists.mp,
   lift_exists.mpr.trans (lift_mono Graded.embed_exists.mpr)⟩

theorem liftI_mono (h : A ⊢ B) : liftI A ⊢@{T} liftI B := lift_mono (Graded.embed_mono h)

theorem liftI_emp : liftI (emp : PROP) = (emp : T) := rfl

theorem stable_liftI : Stable (liftI A : T) := stable_lift

instance liftI_persistent [Persistent A] : Persistent (liftI A : T) := lift_persistent

instance liftI_affine [Affine A] : Affine (liftI A : T) := lift_affine

/-- `P` held at exactly the ends `f`, read without them: holds no end. -/
def stripAt (f : Finset ι) (P : T) : T := fun w => Graded.embed (P w f)

theorem stripAt_at {g : Finset ι} : stripAt f P w g = iprop(⌜g = ∅⌝ ∧ P w f) := rfl

private theorem pure_and_swap {φ ψ : Prop} {A : PROP} : iprop(⌜φ⌝ ∧ ⌜ψ⌝ ∧ A) ⊣⊢ iprop(⌜ψ⌝ ∧ ⌜φ⌝ ∧ A) :=
  ⟨pure_elim_left fun h => pure_elim_left fun h' => and_intro (pure_intro h') (and_intro (pure_intro h) .rfl),
   pure_elim_left fun h => pure_elim_left fun h' => and_intro (pure_intro h') (and_intro (pure_intro h) .rfl)⟩

theorem stripAt_mono (h : P ⊢ Q) : stripAt f P ⊢ stripAt f Q := fun w => Graded.embed_mono (at₂ h w f)

theorem stripAt_sep : stripAt f iprop(P ∗ Q) ⊣⊢
    ∃ f₁ f₂, ⌜f = f₁ ∪ f₂ ∧ Disjoint f₁ f₂⌝ ∧ (stripAt f₁ P ∗ stripAt f₂ Q) :=
  ⟨fun w g => pure_elim_left fun hg => exists_elim fun f₁ => exists_elim fun f₂ => pure_elim_left fun hf =>
      (and_intro (pure_intro hf) ((sep_mono (and_intro (pure_intro rfl) .rfl) (and_intro (pure_intro rfl) .rfl)).trans
        (Graded.sep_intro_at (P := stripAt f₁ P w) (Q := stripAt f₂ Q w) (f₁ := ∅) (f₂ := ∅)
          (by simp [hg]) (Finset.disjoint_empty_left _)))).trans <|
      (exists_intro (Ψ := fun b => iprop(⌜f = f₁ ∪ b ∧ Disjoint f₁ b⌝ ∧
        (stripAt f₁ P ∗ stripAt b Q)) w g) f₂).trans <| exists_at₂.mpr.trans <|
      (exists_intro (Ψ := fun a => iprop(∃ b, ⌜f = a ∪ b ∧ Disjoint a b⌝ ∧
        (stripAt a P ∗ stripAt b Q)) w g) f₁).trans exists_at₂.mpr,
   fun _ _ => exists_at₂.mp.trans <| exists_elim fun _ => exists_at₂.mp.trans <| exists_elim fun _ =>
      pure_elim_left fun ⟨hf, hd⟩ => Graded.sep_elim_at fun _ _ hg _ => Graded.pure_and_sep_elim₂ fun h₁ h₂ =>
        and_intro (pure_intro (by rw [hg, h₁, h₂, Finset.empty_union])) (Graded.sep_intro_at hf hd)⟩

theorem stripAt_exists {α : Sort _} {Φ : α → T} : stripAt f iprop(∃ a, Φ a) ⊣⊢ ∃ a, stripAt f (Φ a) :=
  ⟨fun w => (Graded.embed_mono exists_at₂.mp).trans <| Graded.embed_exists.mp.trans
      (Pw.exists_at (Φ := fun a => stripAt f (Φ a)) (x := w)).mpr,
   fun w => (Pw.exists_at (Φ := fun a => stripAt f (Φ a)) (x := w)).mp.trans <|
      Graded.embed_exists.mpr.trans (Graded.embed_mono exists_at₂.mpr)⟩

theorem stripAt_or : stripAt f iprop(P ∨ Q) ⊣⊢ stripAt f P ∨ stripAt f Q :=
  Pw.bientails_iff.mpr fun _ => Graded.embed_or

theorem stripAt_pure_and {φ : Prop} : stripAt f iprop(⌜φ⌝ ∧ P) ⊣⊢ ⌜φ⌝ ∧ stripAt f P :=
  ⟨fun _ _ => pure_and_swap.mp, fun _ _ => pure_and_swap.mpr⟩

theorem stripAt_liftI : stripAt f (liftI A) ⊣⊢@{T} ⌜f = ∅⌝ ∧ liftI A :=
  ⟨fun _ _ => pure_and_swap.mp, fun _ _ => pure_and_swap.mpr⟩

theorem stripAt_tok {e : ι} {R : PROP} : stripAt f (lift (Graded.tok e R)) ⊣⊢@{T} ⌜f = {e}⌝ ∧ liftI R :=
  ⟨fun _ _ => pure_and_swap.mp, fun _ _ => pure_and_swap.mpr⟩

theorem stripAt_now : stripAt f (now ν) ⊣⊢@{T} ⌜f = ∅⌝ ∧ now ν :=
  ⟨fun _ _ => pure_elim_left fun hg => pure_elim_left fun ⟨hf, h⟩ =>
      and_intro (pure_intro hf) (and_intro (pure_intro ⟨hg, h⟩) .rfl),
   fun _ _ => pure_elim_left fun hf => pure_elim_left fun ⟨hg, h⟩ =>
      and_intro (pure_intro hg) (and_intro (pure_intro ⟨hf, h⟩) .rfl)⟩

theorem stripAt_fact {φ : World → Prop} : stripAt f (fact φ) ⊣⊢@{T} ⌜f = ∅⌝ ∧ fact φ :=
  ⟨fun _ _ => pure_elim_left fun hg => fact_at.mp.trans <| pure_elim_left fun ⟨hf, h⟩ =>
      and_intro (pure_intro hf) ((and_intro (pure_intro ⟨hg, h⟩) .rfl).trans fact_at.mpr),
   fun _ _ => pure_elim_left fun hf => fact_at.mp.trans <| pure_elim_left fun ⟨hg, h⟩ =>
      and_intro (pure_intro hg) ((and_intro (pure_intro ⟨hf, h⟩) .rfl).trans fact_at.mpr)⟩

/-! ## Grade restriction -/

/-- `P` with every end it holds satisfying `φ` at the present point. -/
def only (φ : World → ι → Prop) (P : T) : T := fun w => Graded.only (φ w) (P w)

variable {φ ψ : World → ι → Prop}

theorem only_elim : only φ P ⊢ P := fun _ => Graded.only_elim

theorem only_mono (h : P ⊢ Q) : only φ P ⊢ only φ Q := fun w => Graded.only_mono (h w)

theorem only_imp (h : ∀ w i, φ w i → ψ w i) : only φ P ⊢ only ψ P := fun w => Graded.only_imp (h w)

theorem only_idem : only φ (only φ P) ⊣⊢ only φ P :=
  ⟨fun _ => Graded.only_and.mp.trans (Graded.only_imp fun _ h => h.1),
   fun _ => (Graded.only_imp fun _ h => ⟨h, h⟩).trans Graded.only_and.mpr⟩

theorem only_sep : only φ iprop(P ∗ Q) ⊣⊢ only φ P ∗ only φ Q :=
  ⟨fun _ => Graded.only_sep.mp, fun _ => Graded.only_sep.mpr⟩

theorem only_emp : only φ (emp : T) ⊣⊢ emp :=
  ⟨only_elim, fun _ f => pure_elim_left fun hf => and_intro (pure_intro (by subst hf; simp))
    (and_intro (pure_intro hf) .rfl)⟩

theorem only_or : only φ iprop(P ∨ Q) ⊣⊢ only φ P ∨ only φ Q :=
  ⟨fun _ => Graded.only_or.mp, fun _ => Graded.only_or.mpr⟩

theorem only_exists {α : Sort _} {Φ : α → T} : only φ iprop(∃ a, Φ a) ⊣⊢ ∃ a, only φ (Φ a) :=
  ⟨fun w => (Graded.only_mono (Pw.exists_at (Φ := Φ) (x := w)).mp).trans <| Graded.only_exists.mp.trans
      (Pw.exists_at (Φ := fun a => only φ (Φ a)) (x := w)).mpr,
   fun w => (Pw.exists_at (Φ := fun a => only φ (Φ a)) (x := w)).mp.trans <| Graded.only_exists.mpr.trans
      (Graded.only_mono (Pw.exists_at (Φ := Φ) (x := w)).mpr)⟩

/-- Readiness is read off the grade: it passes to any proposition at the same grade. -/
theorem only_and_elim : iprop(only φ P ∧ Q) ⊢ only φ Q := fun _ _ =>
  and_intro (and_elim_l.trans and_elim_l) and_elim_r

theorem only_affine [Affine P] : P ⊢ only φ P := fun w => Graded.only_intro fun f =>
  (at₂ (affine (P := P)) w f).trans (and_elim_l.trans (pure_mono (by rintro rfl; simp)))

theorem only_now : now ν ⊢@{T} only φ (now ν) := only_affine

theorem only_liftI : liftI A ⊢@{T} only φ (liftI A) := fun _ => Graded.embed_only

/-- Every atom is dead or alive now. -/
theorem dead_or_alive : emp ⊢@{T} †a ∨ alive a :=
  (now_intro (ν := fun w => a ∈ w.dead ∨ a ∉ w.dead) fun _ => em _).trans now_or.1

end Timed

end BorrowCheck.BL
