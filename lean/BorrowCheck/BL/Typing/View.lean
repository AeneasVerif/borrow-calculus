module

public import BorrowCheck.BL.Typing.Sim

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A lifetime context as a view of the world, inside a frame with existential hidden atoms.
    The frame protects every atom below an entry level `m` that is not in the unprotected set `U₀`
    (`Prot m U₀ x := x < m ∧ x ∉ U₀`), keeping the entry order and deaths of `w₀`. The interface
    names `I` are frozen and name protected frame atoms; the other live names are unprotected atoms
    below `hi`. On the atoms it speaks of (`Seen`), the world's order is reachability in ONE graph:
    the entry order between protected frame atoms and the context's order between live names.

    Existential tracking:
    - `E₀ ⊆ U₀`: caller's hidden existential atoms at call entry.
    - `E`: currently hidden live existential atoms (disjoint from `Seen`, no `a ∈ E` lies below any
      `Seen` atom, antisymmetric under `w.le`).
    - `ownedEx`: currently alive unprotected atoms whose `ExAtom` is held by the clock — exact image
      `(Γ.live \ I).image (fun α => ρ (some α))`.
    - `retired`: unprotected atoms below `hi` (disjoint from `E` and `ownedEx`, originating from `E₀`
      or allocated at `≥ m`) that were retired into `D_dead` (collapsed twins, bracket atoms `d_brk` /
      `a_top`, and unpacked-then-retired atoms of `E₀`).
    - `debts a`: `.inert` slots `s_b` that packed `a ∈ E` via `Reorg.forgetMutBorrow`; every live
      non-junk atom below `a` is either `w`-equivalent to `a` or below some `s ∈ debts a`, and every
      `s ∈ debts a` satisfies `s.atom < hi ∧ w.le s.atom a ∧ ¬ w.le a s.atom`. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC

variable {ρ ρ' : Option Lifetime → Atom} {Γ Γ' : LftCtx} {I : Finset Lifetime} {w₀ w : World}
  {m hi : Nat} {E₀ U₀ E ownedEx retired : Finset Atom} {debts : Atom → Finset Slot}
  {Α : Finset Lifetime} {α β : Lifetime}

/-- An atom the view speaks of: a protected frame atom, or the atom of a live name. -/
def Seen (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (U₀ : Finset Atom) (x : Atom) : Prop :=
  Prot m U₀ x ∨ ∃ α ∈ Γ.live, x = ρ (some α)

/-- An edge of the glued graph. -/
def Edge (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (U₀ : Finset Atom) (w₀ : World)
    (x y : Atom) : Prop :=
  (Prot m U₀ x ∧ Prot m U₀ y ∧ w₀.le x y) ∨
    ∃ α ∈ Γ.live, ∃ β ∈ Γ.live, x = ρ (some α) ∧ y = ρ (some β) ∧ LftLe Γ (some α) (some β)

/-- `PureJunk`: an atom with no live `Seen` or hidden `E` atom below it. -/
def PureJunk (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (U₀ E : Finset Atom) (w : World)
    (z : Atom) : Prop :=
  ∀ x, (Seen ρ Γ m U₀ x ∨ x ∈ E) → x ∉ w.dead → w.le x z → False

structure View (ρ : Option Lifetime → Atom) (Γ : LftCtx) (I : Finset Lifetime) (w₀ : World)
    (m : Nat) (E₀ U₀ E ownedEx retired : Finset Atom) (debts : Atom → Finset Slot) (hi : Nat)
    (w : World) : Prop where
  level : m ≤ hi
  entrySub : E₀ ⊆ U₀
  unprotLt : ∀ x ∈ U₀, x < m
  deadMono : w₀.dead ⊆ w.dead
  iface : ∀ α ∈ I, α ∈ Γ.frozen ∧ Prot m U₀ (ρ (some α))
  loc : ∀ α ∈ Γ.live, α ∉ I → ¬ Prot m U₀ (ρ (some α)) ∧ ρ (some α) < hi
  inj : ∀ {α β}, α ∈ Γ.live → β ∈ Γ.live → α ∉ I → ρ (some α) = ρ (some β) → α = β
  dead : ∀ α, ρ α ∈ w.dead ↔ LftDead Γ α
  old : ∀ x, Prot m U₀ x → (x ∈ w.dead ↔ x ∈ w₀.dead)
  le : ∀ {x y}, Seen ρ Γ m U₀ x → Seen ρ Γ m U₀ y → x ∉ w.dead →
    (w.le x y ↔ Relation.ReflTransGen (Edge ρ Γ m U₀ w₀) x y)
  above : ∀ z, hi ≤ z → w.Fresh z
  hiddenOk : ∀ a ∈ E, a < hi ∧ a ∉ w.dead ∧ ¬ Prot m U₀ a ∧ (a ∈ E₀ ∨ m ≤ a)
  hiddenTop : ∀ a ∈ E, ∀ y, Seen ρ Γ m U₀ y → ¬ w.le a y
  hiddenAntisym : ∀ a₁ ∈ E, ∀ a₂ ∈ E, w.le a₁ a₂ → w.le a₂ a₁ → a₁ = a₂
  hiddenDebts : ∀ a ∈ E, ∀ x, x < hi → x ∉ w.dead → w.le x a →
    w.le a x ∨ PureJunk ρ Γ m U₀ E w x ∨ ∃ s ∈ debts a, w.le x s.atom
  debtsOk : ∀ a ∈ E, ∀ s ∈ debts a, s.atom < hi ∧ w.le s.atom a ∧ ¬ w.le a s.atom
  ownedOk : ∀ a ∈ ownedEx, a < hi ∧ a ∉ w.dead ∧ ¬ Prot m U₀ a ∧ a ∉ E ∧ (a ∈ E₀ ∨ m ≤ a)
  ownedLive : ∀ α ∈ Γ.live, α ∉ I → ρ (some α) ∈ ownedEx
  ownedSub : ∀ a ∈ ownedEx, ∃ α ∈ Γ.live, α ∉ I ∧ a = ρ (some α)
  retiredOk : ∀ a ∈ retired, a < hi ∧ ¬ Prot m U₀ a ∧ a ∉ E ∧ a ∉ ownedEx ∧ (a ∈ E₀ ∨ m ≤ a)
  unpacked : ∀ x ∈ E₀, x ∉ w.dead → x ∉ E → x ∈ ownedEx ∨ x ∈ retired

open Relation

section Graph
variable {x y z : Atom}

theorem rtg_mono {r s : Atom → Atom → Prop} (h : ∀ a b, r a b → s a b) (p : ReflTransGen r x y) :
    ReflTransGen s x y :=
  p.lift id h

theorem Edge.seen (e : Edge ρ Γ m U₀ w₀ x y) : Seen ρ Γ m U₀ x ∧ Seen ρ Γ m U₀ y := by
  rcases e with ⟨hx, hy, _⟩ | ⟨α, hα, β, hβ, rfl, rfl, _⟩
  exacts [⟨.inl hx, .inl hy⟩, ⟨.inr ⟨α, hα, rfl⟩, .inr ⟨β, hβ, rfl⟩⟩]

theorem Seen.of_rtg (hx : Seen ρ Γ m U₀ x) (p : ReflTransGen (Edge ρ Γ m U₀ w₀) x y) :
    Seen ρ Γ m U₀ y := by
  induction p with
  | refl => exact hx
  | tail _ e _ => exact e.seen.2

theorem rtg_or_via {R R' : Atom → Atom → Prop} {a b : Atom} (hR : ∀ x y, R x y → R' x y) (hab : R' a b)
    (h' : ∀ x y, R' x y → R x y ∨ (ReflTransGen R x a ∧ ReflTransGen R b y)) :
    ReflTransGen R' x y ↔ ReflTransGen R x y ∨ (ReflTransGen R x a ∧ ReflTransGen R b y) := by
  refine ⟨fun p => ?_, ?_⟩
  · induction p with
    | refl => exact .inl .refl
    | tail _ e ih =>
      rcases h' _ _ e with e | ⟨q₁, q₂⟩
      · rcases ih with ih | ⟨r₁, r₂⟩
        exacts [.inl (ih.tail e), .inr ⟨r₁, r₂.tail e⟩]
      · rcases ih with ih | ⟨r₁, -⟩
        exacts [.inr ⟨ih.trans q₁, q₂⟩, .inr ⟨r₁, q₂⟩]
  · rintro (p | ⟨p, q⟩)
    exacts [rtg_mono hR p, ((rtg_mono hR p).tail hab).trans (rtg_mono hR q)]

theorem rtg_to_isolated {R : Atom → Atom → Prop} {a : Atom} (hRa : ∀ x y, R x y → x ≠ a ∧ y ≠ a)
    (p : ReflTransGen R x a) : x = a := by
  induction p with
  | refl => rfl
  | tail _ e _ => exact ((hRa _ _ e).2 rfl).elim

theorem rtg_from_isolated {R : Atom → Atom → Prop} {a : Atom} (hRa : ∀ x y, R x y → x ≠ a ∧ y ≠ a)
    (p : ReflTransGen R a y) : y = a := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ((hRa _ _ e).1 ih).elim

theorem rtg_loop {R R' : Atom → Atom → Prop} {a : Atom} (hR' : ∀ x y, R' x y ↔ R x y ∨ (x = a ∧ y = a))
    (hRa : ∀ x y, R x y → x ≠ a ∧ y ≠ a) :
    ReflTransGen R' x y ↔ ReflTransGen R x y ∨ (x = a ∧ y = a) := by
  refine ⟨fun p => ?_, ?_⟩
  · induction p with
    | refl => exact .inl .refl
    | tail _ e ih =>
      rcases (hR' _ _).mp e with e | ⟨rfl, rfl⟩
      · rcases ih with ih | ⟨-, hz⟩
        exacts [.inl (ih.tail e), ((hRa _ _ e).1 hz).elim]
      · rcases ih with ih | ⟨hx, -⟩
        exacts [.inr ⟨rtg_to_isolated hRa ih, rfl⟩, .inr ⟨hx, rfl⟩]
  · rintro (p | ⟨rfl, rfl⟩)
    exacts [rtg_mono (fun x y e => (hR' x y).mpr (.inl e)) p, .refl]

theorem rtg_to_isolated_pred {R : Atom → Atom → Prop} {P : Atom → Prop}
    (hR : ∀ x y, R x y → ¬ P x ∧ ¬ P y) {a : Atom} (ha : P a) (p : ReflTransGen R x a) : x = a := by
  induction p with
  | refl => rfl
  | tail _ e _ => exact ((hR _ _ e).2 ha).elim

theorem rtg_from_isolated_pred {R : Atom → Atom → Prop} {P : Atom → Prop}
    (hR : ∀ x y, R x y → ¬ P x ∧ ¬ P y) {a : Atom} (ha : P a) (p : ReflTransGen R a y) : y = a := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ((hR _ _ e).1 (ih ▸ ha)).elim

theorem rtg_loop_pred {R R' : Atom → Atom → Prop} {P : Atom → Prop}
    (hR' : ∀ x y, R' x y ↔ R x y ∨ (P x ∧ x = y))
    (hR : ∀ x y, R x y → ¬ P x ∧ ¬ P y) :
    ReflTransGen R' x y ↔ ReflTransGen R x y ∨ (P x ∧ x = y) := by
  refine ⟨fun p => ?_, ?_⟩
  · induction p with
    | refl => exact .inl .refl
    | tail _ e ih =>
      rcases (hR' _ _).mp e with e | ⟨hp, rfl⟩
      · rcases ih with ih | ⟨hp, rfl⟩
        exacts [.inl (ih.tail e), ((hR _ _ e).1 hp).elim]
      · rcases ih with ih | ⟨hp', rfl⟩
        · have hx := rtg_to_isolated_pred hR hp ih
          exact .inr ⟨hx ▸ hp, hx⟩
        · exact .inr ⟨hp', rfl⟩
  · rintro (p | ⟨-, rfl⟩)
    exacts [rtg_mono (fun x y e => (hR' x y).mpr (.inl e)) p, .refl]

end Graph

/-- The naming after eliminating `α`: `α` gets the dead atom `ρ none`, every other lifetime is unchanged. -/
def elimNaming {A : Type} (α : Lifetime) (ρ : Option Lifetime → A) : Option Lifetime → A :=
  Function.update ρ (some α) (ρ none)

theorem elimNaming_none {A : Type} {α : Lifetime} {ρ : Option Lifetime → A} :
    elimNaming α ρ none = ρ none :=
  Function.update_of_ne (by simp) _ _

theorem elimNaming_self {A : Type} {α : Lifetime} {ρ : Option Lifetime → A} :
    elimNaming α ρ (some α) = ρ none :=
  Function.update_self _ _ _

theorem elimNaming_of_ne {A : Type} {α γ : Lifetime} {ρ : Option Lifetime → A} (h : γ ≠ α) :
    elimNaming α ρ (some γ) = ρ (some γ) :=
  Function.update_of_ne (by simpa using h) _ _

theorem comp_elimNaming {A B : Type} (f : A → B) (α : Lifetime) (ρ : Option Lifetime → A) :
    f ∘ elimNaming α ρ = elimNaming α (f ∘ ρ) := by
  funext a; rcases a with _ | γ
  · exact congrArg f elimNaming_none
  · by_cases h : γ = α
    · subst h; simp [elimNaming]
    · simp [elimNaming, h]

namespace View
variable {x y z : Atom}

theorem name_lt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live) :
    ρ (some γ) < hi := by
  by_cases hI : γ ∈ I
  · exact lt_of_lt_of_le (h.iface γ hI).2.1 h.level
  · exact (h.loc γ hγ hI).2

theorem seen_lt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hx : Seen ρ Γ m U₀ x) : x < hi := by
  rcases hx with hx | ⟨γ, hγ, rfl⟩
  exacts [lt_of_lt_of_le hx.1 h.level, h.name_lt hγ]

theorem dead_lt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hx : x ∈ w.dead) : x < hi := by
  by_contra k
  exact (h.above x (not_lt.mp k)).1 hx

theorem naming_lt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (a : Option Lifetime) : ρ a < hi := by
  by_cases hd : LftDead Γ a
  · exact h.dead_lt ((h.dead a).mpr hd)
  obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
  exact h.name_lt hγ

theorem alive_name (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live) :
    ρ (some γ) ∉ w.dead :=
  fun k => ((h.dead _).mp k).not_live hγ

theorem hiddenLt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom} (ha : a ∈ E) : a < hi :=
  (h.hiddenOk a ha).1

theorem hiddenAlive (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom} (ha : a ∈ E) :
    a ∉ w.dead :=
  (h.hiddenOk a ha).2.1

theorem hiddenNotProt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom} (ha : a ∈ E) :
    ¬ Prot m U₀ a :=
  (h.hiddenOk a ha).2.2.1

theorem hiddenDisj (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live) :
    ρ (some γ) ∉ E :=
  fun ha => h.hiddenTop _ ha _ (.inr ⟨γ, hγ, rfl⟩) (w.le_refl _)

theorem ownedEx_eq (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) :
    ownedEx = (Γ.live \ I).image (fun α => ρ (some α)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · intro ha
    obtain ⟨α, hα, hαI, rfl⟩ := h.ownedSub a ha
    exact ⟨α, ⟨hα, hαI⟩, rfl⟩
  · rintro ⟨α, ⟨hα, hαI⟩, rfl⟩
    exact h.ownedLive α hα hαI

theorem ownedEx_seen (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom}
    (ha : a ∈ ownedEx) : Seen ρ Γ m U₀ a := by
  obtain ⟨α, hα, -, rfl⟩ := h.ownedSub a ha
  exact .inr ⟨α, hα, rfl⟩

theorem ownedEx_empty_of_live_subset (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    (hsub : Γ.live ⊆ I) : ownedEx = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
    obtain ⟨α, hα, hαI, -⟩ := h.ownedSub a ha
    exact hαI (hsub hα)

theorem ownedEx_disj_retired (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) :
    Disjoint ownedEx retired :=
  Finset.disjoint_right.mpr fun a ha => (h.retiredOk a ha).2.2.2.1

theorem hidden_disj_retired (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) :
    Disjoint E retired :=
  Finset.disjoint_right.mpr fun a ha => (h.retiredOk a ha).2.2.1

theorem retiredLt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom}
    (ha : a ∈ retired) : a < hi :=
  (h.retiredOk a ha).1

/-- Replacing `w.hid` preserves `View` (since `World.setHid` leaves `le` and `dead` definitionally unchanged). -/
theorem setHid (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (S : Set Atom) :
    View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi (w.setHid S) :=
  ⟨h.level, h.entrySub, h.unprotLt, h.deadMono, h.iface, h.loc, h.inj, h.dead, h.old, h.le,
    h.above, h.hiddenOk, h.hiddenTop, h.hiddenAntisym, h.hiddenDebts, h.debtsOk,
    h.ownedOk, h.ownedLive, h.ownedSub, h.retiredOk, h.unpacked⟩

/-- Replacing `w₀.hid` preserves `View`. -/
theorem setHid_base (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (S : Set Atom) :
    View ρ Γ I (w₀.setHid S) m E₀ U₀ E ownedEx retired debts hi w :=
  ⟨h.level, h.entrySub, h.unprotLt, h.deadMono, h.iface, h.loc, h.inj, h.dead, h.old, h.le,
    h.above, h.hiddenOk, h.hiddenTop, h.hiddenAntisym, h.hiddenDebts, h.debtsOk,
    h.ownedOk, h.ownedLive, h.ownedSub, h.retiredOk, h.unpacked⟩

/-- Retire an unprotected atom `a < hi` (disjoint from `E` and `ownedEx`, originating from `E₀` or `≥ m`)
    into `retired`, leaving `ownedEx` unchanged. -/
theorem retire (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom}
    (hlt : a < hi) (hnp : ¬ Prot m U₀ a) (hnE : a ∉ E) (hnO : a ∉ ownedEx)
    (horig : a ∈ E₀ ∨ m ≤ a) :
    View ρ Γ I w₀ m E₀ U₀ E ownedEx (insert a retired) debts hi w :=
  { h with
    retiredOk := fun b hb => by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact ⟨hlt, hnp, hnE, hnO, horig⟩
      · exact h.retiredOk b hb'
    unpacked := fun x hx hxd hxE =>
      (h.unpacked x hx hxd hxE).imp_right Finset.mem_insert_of_mem }

theorem le_of_rtg (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hx : Seen ρ Γ m U₀ x)
    (hxd : x ∉ w.dead) (p : ReflTransGen (Edge ρ Γ m U₀ w₀) x y) : w.le x y :=
  (h.le hx (hx.of_rtg p) hxd).mpr p

theorem le_name (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γ δ : Lifetime} (hγ : γ ∈ Γ.live)
    (hl : LftLe Γ (some γ) (some δ)) : w.le (ρ (some γ)) (ρ (some δ)) := by
  obtain ⟨δ', e, hδ⟩ := hl.live_right γ rfl hγ
  obtain rfl : δ = δ' := Option.some_inj.mp e
  exact h.le_of_rtg (.inr ⟨γ, hγ, rfl⟩) (h.alive_name hγ) (.single (.inr ⟨γ, hγ, δ, hδ, rfl, rfl, hl⟩))

theorem frameOf (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) : FrameOf w₀ m U₀ w := by
  refine ⟨h.old, fun x y hx hy hxd hle => ?_⟩
  have hxd' : x ∉ w.dead := fun k => hxd ((h.old x hx).1 k)
  exact (h.le (.inl hx) (.inl hy) hxd').2 (.single (.inl ⟨hx, hy, hle⟩))

/-- A path into the atom of a local name comes from a name below it, or passes an interface name below it. -/
theorem path_local (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live)
    (p : ReflTransGen (Edge ρ Γ m U₀ w₀) x (ρ (some γ))) :
    (∃ δ ∈ Γ.live, x = ρ (some δ) ∧ LftLe Γ (some δ) (some γ)) ∨ ∃ φ ∈ I, LftLe Γ (some φ) (some γ) := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact .inl ⟨γ, hγ, rfl, .reflOld rfl⟩
  | head e _ ih =>
    rcases ih with ⟨δ, hδ, rfl, k⟩ | hφ
    · by_cases hδI : δ ∈ I
      · exact .inr ⟨δ, hδI, k⟩
      rcases e with ⟨-, hy, -⟩ | ⟨ε, hε, ζ, hζ, rfl, e, k'⟩
      · exact absurd hy (h.loc δ hδ hδI).1
      · cases h.inj hδ hζ hδI e
        exact .inl ⟨ε, hε, rfl, .trans k' k⟩
    · exact .inr hφ

theorem iface_not_killed (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hno : NoOutliveFrozen Γ Α)
    {φ : Lifetime} (hφ : φ ∈ I) : ¬ ∃ k ∈ Α, LftLe Γ (some φ) (some k) := by
  have := hno φ (h.iface φ hφ).1
  simp only [LftLive, LftCtx.kill, Finset.mem_filter] at this
  exact this.2

/-- What is alive below a killed name is the atom of a killed local name. -/
theorem below_killed (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hno : NoOutliveFrozen Γ Α)
    {γ : Lifetime} (hγ : γ ∈ Γ.live) (hk : ∃ k ∈ Α, LftLe Γ (some γ) (some k))
    (hx : Seen ρ Γ m U₀ x) (hxd : x ∉ w.dead) (hle : w.le x (ρ (some γ))) :
    ∃ δ ∈ Γ.live, δ ∉ I ∧ x = ρ (some δ) ∧ ∃ k ∈ Α, LftLe Γ (some δ) (some k) := by
  obtain ⟨κ, hκ, k'⟩ := hk
  rcases h.path_local hγ ((h.le hx (.inr ⟨γ, hγ, rfl⟩) hxd).mp hle) with ⟨δ, hδ, rfl, k⟩ | ⟨φ, hφ, k⟩
  · exact ⟨δ, hδ, fun hI => h.iface_not_killed hno hI ⟨κ, hκ, k.trans k'⟩, rfl, κ, hκ, k.trans k'⟩
  · exact (h.iface_not_killed hno hφ ⟨κ, hκ, k.trans k'⟩).elim

theorem transfer {ownedEx' retired' : Finset Atom}
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    (hiface : ∀ α ∈ I, α ∈ Γ'.frozen ∧ Prot m U₀ (ρ' (some α)))
    (hloc : ∀ α ∈ Γ'.live, α ∉ I → ¬ Prot m U₀ (ρ' (some α)) ∧ ρ' (some α) < hi)
    (hinj : ∀ {α β}, α ∈ Γ'.live → β ∈ Γ'.live → α ∉ I → ρ' (some α) = ρ' (some β) → α = β)
    (hdead : ∀ α, ρ' α ∈ w.dead ↔ LftDead Γ' α)
    (hS : ∀ {x}, Seen ρ' Γ' m U₀ x → Seen ρ Γ m U₀ x)
    (hE : ∀ {x y}, Edge ρ' Γ' m U₀ w₀ x y → Edge ρ Γ m U₀ w₀ x y)
    (hback : ∀ {x y}, Seen ρ' Γ' m U₀ x → Seen ρ' Γ' m U₀ y → x ∉ w.dead →
      ReflTransGen (Edge ρ Γ m U₀ w₀) x y → ReflTransGen (Edge ρ' Γ' m U₀ w₀) x y)
    (hownOk : ∀ a ∈ ownedEx', a < hi ∧ a ∉ w.dead ∧ ¬ Prot m U₀ a ∧ a ∉ E ∧ (a ∈ E₀ ∨ m ≤ a))
    (hown : ∀ α ∈ Γ'.live, α ∉ I → ρ' (some α) ∈ ownedEx')
    (hownSub : ∀ a ∈ ownedEx', ∃ α ∈ Γ'.live, α ∉ I ∧ a = ρ' (some α))
    (hretOk : ∀ a ∈ retired', a < hi ∧ ¬ Prot m U₀ a ∧ a ∉ E ∧ a ∉ ownedEx' ∧ (a ∈ E₀ ∨ m ≤ a))
    (hunp : ∀ x ∈ E₀, x ∉ w.dead → x ∉ E → x ∈ ownedEx' ∨ x ∈ retired') :
    View ρ' Γ' I w₀ m E₀ U₀ E ownedEx' retired' debts hi w :=
  ⟨h.level, h.entrySub, h.unprotLt, h.deadMono, hiface, hloc, hinj, hdead, h.old,
    fun hx hy hxd => ⟨fun k => hback hx hy hxd ((h.le (hS hx) (hS hy) hxd).mp k),
      fun p => (h.le (hS hx) (hS hy) hxd).mpr (rtg_mono (fun _ _ => hE) p)⟩,
    h.above, h.hiddenOk, fun a ha y hy => h.hiddenTop a ha y (hS hy), h.hiddenAntisym,
    fun a ha x hx hxd hle => (h.hiddenDebts a ha x hx hxd hle).imp_right fun k =>
      k.imp_left fun hpj z hz hzd kle => hpj z (hz.imp_left hS) hzd kle,
    h.debtsOk, hownOk, hown, hownSub, hretOk, hunp⟩

theorem congr (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hl : Γ.live = Γ'.live)
    (hf : ∀ α ∈ I, α ∈ Γ'.frozen)
    (hle : ∀ {α β}, α ∈ Γ.live → β ∈ Γ.live → (LftLe Γ (some α) (some β) ↔ LftLe Γ' (some α) (some β))) :
    View ρ Γ' I w₀ m E₀ U₀ E ownedEx retired debts hi w := by
  have hE : ∀ {x y}, Edge ρ Γ m U₀ w₀ x y → Edge ρ Γ' m U₀ w₀ x y := by
    rintro x y (fr | ⟨α, hα, β, hβ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨α, hl ▸ hα, β, hl ▸ hβ, rfl, rfl, (hle hα hβ).mp k⟩]
  refine h.transfer (fun α hα => ⟨hf α hα, (h.iface α hα).2⟩)
    (fun α hα => h.loc α (hl ▸ hα)) (fun hα hβ => h.inj (hl ▸ hα) (hl ▸ hβ))
    (fun a => (h.dead a).trans (lftDead_congr hl)) ?_ ?_ (fun _ _ _ p => rtg_mono (fun _ _ => hE) p)
    h.ownedOk (fun α hα hαI => h.ownedLive α (hl ▸ hα) hαI)
    (fun a ha => let ⟨α, hα, hαI, e⟩ := h.ownedSub a ha; ⟨α, hl ▸ hα, hαI, e⟩)
    h.retiredOk h.unpacked
  · rintro x (hx | ⟨α, hα, rfl⟩)
    exacts [.inl hx, .inr ⟨α, hl ▸ hα, rfl⟩]
  · rintro x y (fr | ⟨α, hα, β, hβ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨α, hl ▸ hα, β, hl ▸ hβ, rfl, rfl, (hle (hl ▸ hα) (hl ▸ hβ)).mpr k⟩]

theorem models {ρ : Option Lifetime → CAtom}
    (h : View (catom ∘ ρ) Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) : FromBC.Models ρ Γ w := by
  refine ⟨fun {a b} hl v hv hb => ?_, fun hd => World.dead_iff.mpr ((h.dead _).mpr hd)⟩
  rw [World.dead_iff] at hb ⊢
  by_cases hd : LftDead Γ a
  · exact hv.2 ((h.dead _).mpr hd)
  obtain ⟨a, rfl, ha⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
  obtain ⟨b, rfl, hb'⟩ := hl.live_right a rfl ha
  exact v.dead_down (hv.1 _ _ (h.le_name ha hl)) hb

theorem equiv (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (h₁ : LftCtx.Le Γ Γ')
    (h₂ : LftCtx.Le Γ' Γ) : View ρ Γ' I w₀ m E₀ U₀ E ownedEx retired debts hi w :=
  h.congr (Finset.ext fun a => ⟨h₁.1 a, h₂.1 a⟩) (fun α hα => h₁.2.1 α (h.iface α hα).1)
    fun _ _ => ⟨h₁.2.2 _ _, h₂.2.2 _ _⟩

theorem of_le {Γ₁ : LftCtx} (h : View ρ Γ₁ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hle : Γ.Le Γ')
    (hl : Γ₁.live = Γ.live) (hf : ∀ α ∈ Γ₁.frozen, α ∈ Γ'.frozen)
    (hc : ∀ c, c ∈ Γ₁.constraints ↔ c ∈ Γ.constraints ∨ c ∈ Γ'.constraints) :
    View ρ Γ' I w₀ m E₀ U₀ E ownedEx retired debts hi w := by
  have hl' : Γ₁.live = Γ'.live := hl.trans (le_live_eq hle).symm
  refine h.congr hl' (fun α hα => hf α (h.iface α hα).1) fun {α β} hα _ =>
    ⟨fun k => lftLe_of_constraints hl' (fun c hc' => ?_) k,
      fun k => lftLe_of_live (fun c k => (hc c).mpr (.inr k)) k (show α ∈ Γ'.live from hl' ▸ hα)⟩
  rcases (hc c).mp hc' with k | k
  exacts [hle.2.2 _ _ (.assum k), .assum k]

/-- Ending `Α`: the atoms of the killed names die with everything below them; no protected frame atom
    or hidden existential atom dies, and dead atoms are dropped from `ownedEx`. -/
theorem kill (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hno : NoOutliveFrozen Γ Α) :
    View ρ (Γ.kill Α) I w₀ m E₀ U₀ E
      (open Classical in ownedEx.filter fun x => x ∉ (w.kill {x | x ∈ killed ρ Γ Α}).dead)
      retired debts hi (w.kill {x | x ∈ killed ρ Γ Α}) := by
  classical
  set w' : World := w.kill {x | x ∈ killed ρ Γ Α} with hw'
  have hw : w ≤ w' := World.le_kill _ _
  have hd : ∀ x, x ∈ w'.dead ↔ x ∈ w.dead ∨ ∃ a ∈ killed ρ Γ Α, w.le x a := fun x =>
    ⟨fun ⟨a, ha, k⟩ => ha.elim (fun ha => .inl (w.dead_down k ha)) fun ha => .inr ⟨a, ha, k⟩,
      fun k => k.elim (fun k => ⟨x, .inl k, w.le_refl x⟩) fun ⟨a, ha, k⟩ => ⟨a, .inr ha, k⟩⟩
  have hlive : ∀ {γ}, γ ∈ (Γ.kill Α).live ↔ γ ∈ Γ.live ∧ ¬ ∃ α ∈ Α, LftLe Γ (some γ) (some α) :=
    fun {γ} => by simp [LftCtx.kill]
  have hmem : ∀ {γ}, γ ∈ Γ.live →
      ((∃ a ∈ killed ρ Γ Α, w.le (ρ (some γ)) a) ↔ ∃ α ∈ Α, LftLe Γ (some γ) (some α)) :=
    fun {γ} hγ => ⟨fun ⟨a, ha, k⟩ => by
      obtain ⟨δ, hδ, hk, rfl⟩ := mem_killed.mp ha
      obtain ⟨ε, hε, hεI, e, hk'⟩ := h.below_killed hno hδ hk (.inr ⟨γ, hγ, rfl⟩) (h.alive_name hγ) k
      obtain rfl := h.inj hε hγ hεI e.symm
      exact hk',
      fun k => ⟨ρ (some γ), mem_killed.mpr ⟨γ, hγ, k, rfl⟩, w.le_refl _⟩⟩
  have hdeadK : ∀ a, ρ a ∈ w'.dead ↔ LftDead (Γ.kill Α) a := fun a => by
    rw [hd, h.dead]
    rcases a with _ | γ
    · exact ⟨fun _ => .emptyDead rfl, fun _ => .inl (.emptyDead rfl)⟩
    · rw [LftDead.some_iff, LftDead.some_iff]
      simp only [LftLive, hlive, not_and, not_not]
      by_cases hγ : γ ∈ Γ.live
      · rw [hmem hγ]; simp [hγ]
      · simp [hγ]
  have hname : ∀ {γ}, γ ∈ Γ.live → ρ (some γ) ∉ w'.dead → γ ∈ (Γ.kill Α).live := fun {γ} _ k => by
    by_contra hn
    exact k ((hdeadK (some γ)).mpr (.dead rfl hn))
  have hS : ∀ {x}, Seen ρ (Γ.kill Α) m U₀ x → Seen ρ Γ m U₀ x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    exacts [.inl hx, .inr ⟨γ, (hlive.mp hγ).1, rfl⟩]
  have hOldK : ∀ x, Prot m U₀ x → (x ∈ w'.dead ↔ x ∈ w.dead) := fun x hx => by
    rw [hd]
    refine ⟨fun k => k.elim id fun ⟨a, ha, k₁⟩ => ?_, .inl⟩
    by_contra hxd
    obtain ⟨δ, hδ, hk, rfl⟩ := mem_killed.mp ha
    obtain ⟨ε, hε, hεI, rfl, -⟩ := h.below_killed hno hδ hk (.inl hx) hxd k₁
    exact absurd hx (h.loc ε hε hεI).1
  have hEalive : ∀ a ∈ E, a ∉ w'.dead := fun a ha hda => by
    rcases (hd a).mp hda with hda₀ | ⟨k, hk, hle⟩
    · exact h.hiddenAlive ha hda₀
    · obtain ⟨δ, hδ, -, rfl⟩ := mem_killed.mp hk
      exact h.hiddenTop a ha _ (.inr ⟨δ, hδ, rfl⟩) hle
  refine ⟨h.level, h.entrySub, h.unprotLt, h.deadMono.trans hw.2,
    fun γ hγ => ⟨by
      simp only [LftCtx.kill, Finset.mem_filter]; exact ⟨(h.iface γ hγ).1, h.iface_not_killed hno hγ⟩,
      (h.iface γ hγ).2⟩,
    fun γ hγ => h.loc γ (hlive.mp hγ).1,
    fun hγ hδ => h.inj (hlive.mp hγ).1 (hlive.mp hδ).1, hdeadK,
    fun x hx => (hOldK x hx).trans (h.old x hx), fun {x y} hx hy hxd => ?_,
    fun z hz => ?_,
    fun a ha => ⟨(h.hiddenOk a ha).1, hEalive a ha, (h.hiddenOk a ha).2.2⟩,
    fun a ha y hy => h.hiddenTop a ha y (hS hy), h.hiddenAntisym,
    fun a ha x hx hxd hle => (h.hiddenDebts a ha x hx (fun k => hxd (hw.2 k)) hle).imp_right fun k =>
      k.imp_left fun hpj z hz hzd kle => hpj z (hz.imp_left hS) (fun k' => hzd (hw.2 k')) kle,
    h.debtsOk,
    fun a ha => by
      obtain ⟨ha, hda⟩ := Finset.mem_filter.mp ha
      exact ⟨(h.ownedOk a ha).1, hda, (h.ownedOk a ha).2.2⟩,
    fun γ hγ hγI => Finset.mem_filter.mpr ⟨h.ownedLive γ (hlive.mp hγ).1 hγI,
      fun k => ((hdeadK (some γ)).mp k).not_live hγ⟩,
    fun a ha => by
      obtain ⟨ha, hda⟩ := Finset.mem_filter.mp ha
      obtain ⟨γ, hγ, hγI, rfl⟩ := h.ownedSub a ha
      exact ⟨γ, hname hγ hda, hγI, rfl⟩,
    fun a ha =>
      let hr := h.retiredOk a ha
      ⟨hr.1, hr.2.1, hr.2.2.1, fun k => hr.2.2.2.1 (Finset.mem_filter.mp k).1, hr.2.2.2.2⟩,
    fun x hx hxd hxE => (h.unpacked x hx (fun k => hxd (hw.2 k)) hxE).imp_left fun hxO =>
      Finset.mem_filter.mpr ⟨hxO, hxd⟩⟩
  · have hxd₀ : x ∉ w.dead := fun k => hxd (hw.2 k)
    change w.le x y ↔ _
    rw [h.le (hS hx) (hS hy) hxd₀]
    have hfw : ∀ {y}, ReflTransGen (Edge ρ Γ m U₀ w₀) x y → y ∉ w'.dead := fun p hy' =>
      hxd (w'.dead_down (hw.1 _ _ (h.le_of_rtg (hS hx) hxd₀ p)) hy')
    constructor
    · intro p
      clear hy
      induction p with
      | refl => exact .refl
      | tail p e ih =>
        have p' := p.tail e
        refine ih.tail ?_
        rcases e with fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩
        · exact .inl fr
        · exact .inr ⟨γ, hname hγ (hfw p), δ, hname hδ (hfw p'), rfl, rfl, LftLe.killSet_mono Α k⟩
    · exact rtg_mono fun _ _ e => by
        rcases e with fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩
        exacts [.inl fr, .inr ⟨γ, (hlive.mp hγ).1, δ, (hlive.mp hδ).1, rfl, rfl,
          LftLe.killSet_live_inv k hγ⟩]
  · have hf := h.above z hz
    refine ⟨fun k => ?_, fun b k => hf.2 b k⟩
    rcases (hd z).mp k with k | ⟨a, ha, k⟩
    · exact hf.1 k
    · obtain ⟨δ, hδ, -, rfl⟩ := mem_killed.mp ha
      exact absurd (hf.2 _ (.inl k) ▸ h.name_lt hδ) (not_lt.mpr hz)

theorem newly_not_prot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hno : NoOutliveFrozen Γ Α)
    {x : Atom} (hxd : x ∈ (w.kill {y | y ∈ killed ρ Γ Α}).dead) (hxw : x ∉ w.dead) :
    ¬ Prot m U₀ x := by
  intro hp
  have hk := h.kill hno
  exact hxw ((h.old x hp).mpr ((hk.old x hp).mp hxd))

/-- Every atom of `E₀` that newly dies when killing `Α` is currently in `ownedEx` or `retired`
    (so `ClGo` holds either `ExAtom x` in `ownedEx` or `DeadEx x` in `D_dead`). -/
theorem newly_inter_entry_subset_ownedEx (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    (hno : NoOutliveFrozen Γ Α) {x : Atom} (hxE₀ : x ∈ E₀)
    (hxd : x ∈ (w.kill {y | y ∈ killed ρ Γ Α}).dead) (hxw : x ∉ w.dead) :
    x ∈ ownedEx ∨ x ∈ retired := by
  have hk := h.kill hno
  have hxE : x ∉ E := fun hE => hk.hiddenAlive hE hxd
  exact h.unpacked x hxE₀ hxw hxE

theorem addConstraint (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hα : α ∈ Γ.live)
    (hβ : β ∈ Γ.live) :
    View ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) I w₀ m E₀ U₀ E ownedEx retired debts hi
      (w.constrain (ρ (some α)) (ρ (some β))) := by
  have hβd := h.alive_name hβ
  have hwd : (w.constrain (ρ (some α)) (ρ (some β))).dead = w.dead := w.constrain_dead hβd
  have hEE : ∀ x y, Edge ρ Γ m U₀ w₀ x y → Edge ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) m U₀ w₀ x y := by
    rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨γ, hγ, δ, hδ, rfl, rfl, lftLe_of_live (Finset.subset_insert _ _) k hγ⟩]
  have hab : Edge ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) m U₀ w₀ (ρ (some α)) (ρ (some β)) :=
    .inr ⟨α, hα, β, hβ, rfl, rfl, .assum (Finset.mem_insert_self _ _)⟩
  have h' : ∀ x y, Edge ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) m U₀ w₀ x y → Edge ρ Γ m U₀ w₀ x y ∨
      (ReflTransGen (Edge ρ Γ m U₀ w₀) x (ρ (some α)) ∧ ReflTransGen (Edge ρ Γ m U₀ w₀) (ρ (some β)) y) := by
    rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    · exact .inl (.inl fr)
    rcases (lftLe_addConstraint_iff (Γ := Γ) hγ).mp k with k | ⟨k₁, k₂⟩
    · exact .inl (.inr ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    · exact .inr ⟨.single (.inr ⟨γ, hγ, α, hα, rfl, rfl, k₁⟩), .single (.inr ⟨β, hβ, δ, hδ, rfl, rfl, k₂⟩)⟩
  refine ⟨h.level, h.entrySub, h.unprotLt, hwd ▸ h.deadMono, h.iface, h.loc, h.inj, fun a => ?_,
    fun x hx => ?_, fun {x y} hx hy hxd => ?_, fun z hz => ?_,
    fun a ha => by rw [hwd]; exact h.hiddenOk a ha,
    fun a ha y hy hle => ?_, fun a₁ ha₁ a₂ ha₂ h₁₂ h₂₁ => ?_,
    fun a ha x hx hxd hle => ?_,
    fun a ha s hs => ⟨(h.debtsOk a ha s hs).1, .inl (h.debtsOk a ha s hs).2.1, fun k =>
      k.elim (h.debtsOk a ha s hs).2.2 fun ⟨k₁, _⟩ => h.hiddenTop a ha _ (.inr ⟨α, hα, rfl⟩) k₁⟩,
    fun a ha => by rw [hwd]; exact h.ownedOk a ha, h.ownedLive, h.ownedSub, h.retiredOk,
    fun x hx hxd hxE => h.unpacked x hx (by rwa [← hwd]) hxE⟩
  · rw [hwd]
    exact (h.dead a).trans (lftDead_congr (Γ := Γ) (Γ' := Γ.addConstraint ⟨α, β⟩ hα hβ) rfl)
  · rw [hwd]; exact h.old x hx
  · rw [hwd] at hxd
    change (w.le x y ∨ (w.le x (ρ (some α)) ∧ w.le (ρ (some β)) y)) ↔ _
    rw [rtg_or_via hEE hab h', h.le hx hy hxd, h.le hx (.inr ⟨α, hα, rfl⟩) hxd,
      h.le (.inr ⟨β, hβ, rfl⟩) hy hβd]
  · have hf := h.above z hz
    refine ⟨by rw [hwd]; exact hf.1, fun b k => ?_⟩
    rcases k with (k | ⟨k, -⟩) | (k | ⟨-, k⟩)
    · exact hf.2 b (.inl k)
    · exact absurd (hf.2 _ (.inl k) ▸ h.name_lt hα) (not_lt.mpr hz)
    · exact hf.2 b (.inr k)
    · exact absurd (hf.2 _ (.inr k) ▸ h.name_lt hβ) (not_lt.mpr hz)
  · rcases hle with k | ⟨k, -⟩
    · exact h.hiddenTop a ha y hy k
    · exact h.hiddenTop a ha _ (.inr ⟨α, hα, rfl⟩) k
  · have k₁ : w.le a₁ a₂ := h₁₂.elim id fun k => (h.hiddenTop a₁ ha₁ _ (.inr ⟨α, hα, rfl⟩) k.1).elim
    have k₂ : w.le a₂ a₁ := h₂₁.elim id fun k => (h.hiddenTop a₂ ha₂ _ (.inr ⟨α, hα, rfl⟩) k.1).elim
    exact h.hiddenAntisym a₁ ha₁ a₂ ha₂ k₁ k₂
  · rw [hwd] at hxd
    rcases hle with k | ⟨k₁, k₂⟩
    · rcases h.hiddenDebts a ha x hx hxd k with kax | hpj | ⟨s, hs, hxs⟩
      · exact .inl (.inl kax)
      · refine .inr (.inl fun z hz hzd kle => ?_)
        rw [hwd] at hzd
        rcases kle with kle | ⟨-, kle⟩
        · exact hpj z hz hzd kle
        · exact hpj _ (.inl (.inr ⟨β, hβ, rfl⟩)) hβd kle
      · exact .inr (.inr ⟨s, hs, .inl hxs⟩)
    · rcases h.hiddenDebts a ha _ (h.name_lt hβ) hβd k₂ with kaβ | hpj | ⟨s, hs, hβs⟩
      · exact (h.hiddenTop a ha _ (.inr ⟨β, hβ, rfl⟩) kaβ).elim
      · exact (hpj _ (.inl (.inr ⟨β, hβ, rfl⟩)) hβd (w.le_refl _)).elim
      · exact .inr (.inr ⟨s, hs, .inr ⟨k₁, hβs⟩⟩)

/-- A new lifetime is an atom not made yet, added to `ownedEx`. -/
theorem fresh {a : Atom} (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hα : α ∉ Γ.live)
    (ha : hi ≤ a) :
    View (Function.update ρ (some α) a) (Γ.addLive α) I w₀ m E₀ U₀ E (insert a ownedEx) retired debts
      (a + 1) w := by
  have haf : w.Fresh a := h.above a ha
  have hlive : ∀ {γ}, γ ∈ (Γ.addLive α).live ↔ γ = α ∨ γ ∈ Γ.live := fun {γ} => Finset.mem_insert
  have hne : ∀ {γ}, γ ∈ Γ.live → γ ≠ α := fun hγ e => hα (e ▸ hγ)
  have hρ' : ∀ {γ}, γ ≠ α → Function.update ρ (some α) a (some γ) = ρ (some γ) :=
    fun hγ => Function.update_of_ne (by simpa using hγ) _ _
  have hρα : Function.update ρ (some α) a (some α) = a := Function.update_self _ _ _
  have hlt : ∀ {γ}, γ ∈ Γ.live → ρ (some γ) < a := fun hγ => lt_of_lt_of_le (h.name_lt hγ) ha
  have hIl : ∀ {γ}, γ ∈ I → γ ∈ Γ.live := fun hγ => Γ.frozenLive (h.iface _ hγ).1
  have hout : ∀ c ∈ (Γ.addLive α).constraints, c.shorter ≠ α := fun c hc => hne (Γ.liveValid c hc).1
  have hαl : LftLive (Γ.addLive α) α := hlive.mpr (.inl rfl)
  have hha : hi ≤ a + 1 := ha.trans (Nat.le_succ a)
  have hEa : ∀ x y, Edge ρ Γ m U₀ w₀ x y → x ≠ a ∧ y ≠ a := fun x y e =>
    ⟨fun k => absurd (k ▸ h.seen_lt e.seen.1) (not_lt.mpr ha),
      fun k => absurd (k ▸ h.seen_lt e.seen.2) (not_lt.mpr ha)⟩
  have hE' : ∀ x y, Edge (Function.update ρ (some α) a) (Γ.addLive α) m U₀ w₀ x y ↔
      Edge ρ Γ m U₀ w₀ x y ∨ (x = a ∧ y = a) := by
    intro x y
    constructor
    · rintro (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
      · exact .inl (.inl fr)
      rcases hlive.mp hγ with rfl | hγ'
      · have e := Option.some_inj.mp (LftLe.eq_of_no_outgoing hαl hout k rfl)
        exact .inr ⟨hρα, by rw [e]; exact hρα⟩
      · rcases hlive.mp hδ with rfl | hδ'
        · exact ((lftLe_addLive hα k hγ (by simpa using hne hγ')).2 rfl).elim
        · rw [hρ' (hne hγ'), hρ' (hne hδ')]
          exact .inl (.inr ⟨γ, hγ', δ, hδ', rfl, rfl, (lftLe_addLive hα k hγ (by simpa using hne hγ')).1⟩)
    · rintro ((fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩) | ⟨rfl, rfl⟩)
      · exact .inl fr
      · exact .inr ⟨γ, hlive.mpr (.inr hγ), δ, hlive.mpr (.inr hδ), (hρ' (hne hγ)).symm,
          (hρ' (hne hδ)).symm, lftLe_of_live (Γ := Γ) (Γ' := Γ.addLive α) (Finset.Subset.refl _) k hγ⟩
      · exact .inr ⟨α, hlive.mpr (.inl rfl), α, hlive.mpr (.inl rfl), hρα.symm, hρα.symm, .reflOld rfl⟩
  have hS : ∀ {x}, Seen (Function.update ρ (some α) a) (Γ.addLive α) m U₀ x → x ≠ a → Seen ρ Γ m U₀ x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩) hxa
    · exact .inl hx
    · rcases hlive.mp hγ with rfl | hγ'
      · exact (hxa hρα).elim
      · exact .inr ⟨γ, hγ', hρ' (hne hγ')⟩
  refine ⟨h.level.trans hha, h.entrySub, h.unprotLt, h.deadMono,
    fun γ hγ => ⟨(h.iface γ hγ).1, by rw [hρ' (hne (hIl hγ))]; exact (h.iface γ hγ).2⟩,
    fun γ hγ hγI => ?_, fun {γ δ} hγ hδ hγI e => ?_, fun γ => ?_, h.old, fun {x y} hx hy hxd => ?_,
    fun z hz => h.above z (hha.trans hz),
    fun b hb => ⟨lt_of_lt_of_le (h.hiddenOk b hb).1 hha, (h.hiddenOk b hb).2⟩,
    fun b hb y hy hle => ?_, h.hiddenAntisym,
    fun b hb x hx hxd hle => ?_,
    fun b hb s hs => ⟨lt_of_lt_of_le (h.debtsOk b hb s hs).1 hha, (h.debtsOk b hb s hs).2⟩,
    fun b hb => ?_, fun γ hγ hγI => ?_, fun b hb => ?_, fun b hb => ?_,
    fun x hx hxd hxE => (h.unpacked x hx hxd hxE).imp_left Finset.mem_insert_of_mem⟩
  · rcases hlive.mp hγ with rfl | hγ'
    · rw [hρα]; exact ⟨fun hp => absurd (lt_of_lt_of_le hp.1 (h.level.trans ha)) (lt_irrefl _), Nat.lt_succ_self a⟩
    · rw [hρ' (hne hγ')]
      exact ⟨(h.loc γ hγ' hγI).1, lt_of_lt_of_le (h.loc γ hγ' hγI).2 hha⟩
  · rcases hlive.mp hγ with rfl | hγ' <;> rcases hlive.mp hδ with rfl | hδ'
    · rfl
    · rw [hρα, hρ' (hne hδ')] at e; exact absurd e.symm (ne_of_lt (hlt hδ'))
    · rw [hρα, hρ' (hne hγ')] at e; exact absurd e (ne_of_lt (hlt hγ'))
    · rw [hρ' (hne hγ'), hρ' (hne hδ')] at e; exact h.inj hγ' hδ' hγI e
  · rcases γ with _ | γ
    · rw [Function.update_of_ne (by simp), h.dead]
      exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    · by_cases e : γ = α
      · subst e
        rw [hρα]
        exact ⟨fun k => (haf.1 k).elim, fun k => (k.not_live hαl).elim⟩
      · rw [hρ' e, h.dead, LftDead.some_iff, LftDead.some_iff]
        simp [LftLive, hlive, e]
  · rw [rtg_loop hE' hEa]
    by_cases hxa : x = a
    · subst hxa
      refine ⟨fun k => .inr ⟨rfl, haf.2 y (.inl k)⟩, ?_⟩
      rintro (p | ⟨-, rfl⟩)
      · rw [rtg_from_isolated hEa p]; exact w.le_refl _
      · exact w.le_refl _
    · by_cases hya : y = a
      · subst hya
        exact iff_of_false (fun k => hxa (haf.2 x (.inr k)))
          fun k => k.elim (fun p => hxa (rtg_to_isolated hEa p)) fun ⟨e, _⟩ => hxa e
      · rw [h.le (hS hx hxa) (hS hy hya) hxd]
        exact ⟨.inl, fun k => k.elim id fun ⟨e, _⟩ => (hxa e).elim⟩
  · by_cases hya : y = a
    · subst hya
      exact absurd (haf.2 b (.inr hle) ▸ h.hiddenLt hb) (not_lt.mpr ha)
    · exact h.hiddenTop b hb y (hS hy hya) hle
  · have hxhi : x < hi := by
      by_contra hge
      have e := (h.above x (not_lt.mp hge)).2 b (.inl hle)
      exact hge (e ▸ h.hiddenLt hb)
    refine (h.hiddenDebts b hb x hxhi hxd hle).imp_right fun k => k.imp_left fun hpj z hz hzd kle => ?_
    rcases hz with hz | hz
    · by_cases hza : z = a
      · subst hza
        exact absurd (haf.2 x (.inl kle) ▸ hxhi) (not_lt.mpr ha)
      · exact hpj z (.inl (hS hz hza)) hzd kle
    · exact hpj z (.inr hz) hzd kle
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ⟨Nat.lt_succ_self _, haf.1, fun hp => absurd (lt_of_lt_of_le hp.1 (h.level.trans ha)) (lt_irrefl _),
        fun hbE => absurd (h.hiddenLt hbE) (not_lt.mpr ha), .inr (h.level.trans ha)⟩
    · exact ⟨lt_of_lt_of_le (h.ownedOk b hb').1 hha, (h.ownedOk b hb').2⟩
  · rcases hlive.mp hγ with rfl | hγ'
    · rw [hρα]; exact Finset.mem_insert_self _ _
    · rw [hρ' (hne hγ')]; exact Finset.mem_insert_of_mem (h.ownedLive γ hγ' hγI)
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ⟨α, hlive.mpr (.inl rfl), fun hαI => hα (hIl hαI), hρα.symm⟩
    · obtain ⟨γ, hγ, hγI, rfl⟩ := h.ownedSub b hb'
      exact ⟨γ, hlive.mpr (.inr hγ), hγI, (hρ' (hne hγ)).symm⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.retiredOk b hb
    refine ⟨lt_of_lt_of_le h1 hha, h2, h3, fun k => ?_, h5⟩
    rcases Finset.mem_insert.mp k with rfl | k'
    · exact absurd h1 (not_lt.mpr ha)
    · exact h4 k'

theorem substNaming {σ : Lifetime → Lifetime} (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    (hσ : Function.Injective σ) (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    View (BL.substNaming σ ρ) (Γ.substLifetimes σ) I w₀ m E₀ U₀ E ownedEx retired debts hi w := by
  have hρs : ∀ γ, BL.substNaming σ ρ (some (σ γ)) = ρ (some γ) := fun γ => substNaming_map hσ (some γ)
  have hfI : ∀ γ ∈ I, σ γ = γ := fun γ hγ => hf γ (h.iface γ hγ).1
  have hI : ∀ {γ}, σ γ ∉ I → γ ∉ I := fun k hγ => k (by rw [hfI _ hγ]; exact hγ)
  have hI' : ∀ {γ}, γ ∉ I → σ γ ∉ I := fun k hγ => k (by
    have e := hfI _ hγ
    exact (hσ e) ▸ hγ)
  have hlive : ∀ {γ}, γ ∈ (Γ.substLifetimes σ).live ↔ ∃ δ ∈ Γ.live, σ δ = γ := Finset.mem_image
  have h0 : ρ none ∈ w.dead := (h.dead none).mpr (.emptyDead rfl)
  have hE : ∀ {x y}, Edge ρ Γ m U₀ w₀ x y → Edge (BL.substNaming σ ρ) (Γ.substLifetimes σ) m U₀ w₀ x y := by
    rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨σ γ, Finset.mem_image_of_mem σ hγ, σ δ, Finset.mem_image_of_mem σ hδ,
      (hρs γ).symm, (hρs δ).symm, lftLe_subst hσ k⟩]
  refine h.transfer (fun γ hγ => ⟨Finset.mem_image.mpr ⟨γ, (h.iface γ hγ).1, hfI γ hγ⟩, ?_⟩)
    (fun γ hγ hγI => ?_) (fun {γ δ} hγ hδ hγI e => ?_) (fun a => ?_) ?_ ?_
    (fun _ _ _ p => rtg_mono (fun _ _ => hE) p)
    h.ownedOk
    (fun γ hγ hγI => by
      obtain ⟨δ, hδ, rfl⟩ := hlive.mp hγ
      rw [hρs]; exact h.ownedLive δ hδ (hI hγI))
    (fun a ha => by
      obtain ⟨δ, hδ, hδI, rfl⟩ := h.ownedSub a ha
      exact ⟨σ δ, Finset.mem_image_of_mem σ hδ, hI' hδI, (hρs δ).symm⟩)
    h.retiredOk h.unpacked
  · have e := hρs γ
    rw [hfI γ hγ] at e
    rw [e]; exact (h.iface γ hγ).2
  · obtain ⟨δ, hδ, rfl⟩ := hlive.mp hγ
    rw [hρs]; exact h.loc δ hδ (hI hγI)
  · obtain ⟨γ, hγ', rfl⟩ := hlive.mp hγ
    obtain ⟨δ, hδ', rfl⟩ := hlive.mp hδ
    rw [hρs, hρs] at e
    rw [h.inj hγ' hδ' (hI hγI) e]
  · by_cases ha : LftDead (Γ.substLifetimes σ) a
    · refine iff_of_true ?_ ha
      rcases a with _ | β
      · exact h0
      by_cases hr : ∃ α, σ α = β
      · obtain ⟨α, rfl⟩ := hr
        rw [hρs, h.dead]; exact (lftDead_subst_iff hσ (a := some α)).mp ha
      · simp only [BL.substNaming, hr, dite_false]; exact h0
    · obtain ⟨b, rfl, hb⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead ha)
      obtain ⟨α, hα, rfl⟩ := hlive.mp hb
      rw [hρs, h.dead]
      exact iff_of_false (fun k => k.not_live hα) ha
  · rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact .inl hx
    · obtain ⟨δ, hδ, rfl⟩ := hlive.mp hγ
      exact .inr ⟨δ, hδ, hρs δ⟩
  · rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    · exact .inl fr
    obtain ⟨γ, hγ', rfl⟩ := hlive.mp hγ
    obtain ⟨δ, hδ', rfl⟩ := hlive.mp hδ
    obtain ⟨α', β', -, -, e₁, e₂, k⟩ := lftLe_subst_inv hσ k hγ
    cases hσ (Option.some_inj.mp e₁)
    cases hσ (Option.some_inj.mp e₂)
    exact .inr ⟨_, hγ', _, hδ', hρs _, hρs _, k⟩

/-- Collapsing `α ↦ β` (`α ∉ Γ.frozen`): when `α ∈ Γ.live ∧ α ≠ β`, immediately retires `ρ (some α)`
    from `ownedEx` into `retired` (keeping `ownedEx` exact). -/
theorem collapse {σ : Lifetime → Lifetime} (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    (hmap : σ α = β) (heq : LftEq Γ (some α) (some β)) (hfr : α ∉ Γ.frozen)
    (hfix : ∀ α' ≠ α, σ α' = α') :
    View (collapseNaming α β ρ) (Γ.substLifetimes σ) I w₀ m E₀ U₀ E
      (open Classical in if α ∈ Γ.live ∧ α ≠ β then ownedEx.erase (ρ (some α)) else ownedEx)
      (open Classical in if α ∈ Γ.live ∧ α ≠ β then insert (ρ (some α)) retired else retired)
      debts hi w := by
  classical
  have hσ := collapse_equiv hmap heq hfix
  have hlive : ∀ {γ}, γ ∈ (Γ.substLifetimes σ).live ↔ γ ∈ Γ.live ∧ (γ = α → α = β) :=
    fun {γ} => mem_live_collapse (γ := γ) hmap heq hfix
  have hρ : ∀ {γ}, (γ = α → α = β) → collapseNaming α β ρ (some γ) = ρ (some γ) := collapseNaming_of
  have hIα : ∀ γ ∈ I, γ ≠ α := fun γ hγ e => hfr (e ▸ (h.iface γ hγ).1)
  have hαI : α ∉ I := fun k => hIα α k rfl
  let f : Atom → Atom := fun z => if α ∈ Γ.live ∧ z = ρ (some α) then ρ (some β) else z
  have hfm : ∀ {x}, Prot m U₀ x → f x = x := fun {x} hx => ite_eq_right_iff.mpr fun ⟨hαl, e⟩ =>
    absurd (e ▸ hx) (h.loc α hαl hαI).1
  have hfn : ∀ {γ}, γ ∈ Γ.live → f (ρ (some γ)) = collapseNaming α β ρ (some (σ γ)) := fun {γ} hγ => by
    by_cases e : γ = α
    · subst e
      rw [hmap, hρ fun e => e.symm]
      exact ite_eq_left_iff.mpr fun hc => (hc ⟨hγ, rfl⟩).elim
    · rw [hfix γ e, hρ fun e' => (e e').elim]
      exact ite_eq_right_iff.mpr fun ⟨hαl, e'⟩ => (e (h.inj hαl hγ hαI e'.symm).symm).elim
  have hfx : ∀ {x}, Seen (collapseNaming α β ρ) (Γ.substLifetimes σ) m U₀ x → f x = x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact hfm hx
    · obtain ⟨hγl, k⟩ := hlive.mp hγ
      rw [hρ k]
      by_cases e : γ = α
      · subst e
        obtain rfl := k rfl
        show (if _ then _ else _) = _
        split_ifs <;> rfl
      · rw [hfn hγl, hfix γ e, hρ k]
  have hE : ∀ {x y}, Edge ρ Γ m U₀ w₀ x y →
      Edge (collapseNaming α β ρ) (Γ.substLifetimes σ) m U₀ w₀ (f x) (f y) := by
    rintro x y (⟨hx, hy, k⟩ | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    · rw [hfm hx, hfm hy]; exact .inl ⟨hx, hy, k⟩
    · exact .inr ⟨σ γ, Finset.mem_image_of_mem σ hγ, σ δ, Finset.mem_image_of_mem σ hδ,
        hfn hγ, hfn hδ, lftLe_collapse hσ k⟩
  refine h.transfer (fun γ hγ => ⟨Finset.mem_image.mpr ⟨γ, (h.iface γ hγ).1, hfix γ (hIα γ hγ)⟩,
      by rw [hρ fun e => (hIα γ hγ e).elim]; exact (h.iface γ hγ).2⟩)
    (fun γ hγ hγI => by rw [hρ (hlive.mp hγ).2]; exact h.loc γ (hlive.mp hγ).1 hγI)
    (fun hγ hδ hγI e => by
      rw [hρ (hlive.mp hγ).2, hρ (hlive.mp hδ).2] at e
      exact h.inj (hlive.mp hγ).1 (hlive.mp hδ).1 hγI e)
    (fun a => ?_) ?_ ?_ (fun {x y} hx hy _ p => by
      have : ReflTransGen (Edge (collapseNaming α β ρ) (Γ.substLifetimes σ) m U₀ w₀) (f x) (f y) :=
        p.lift f fun _ _ => hE
      rwa [hfx hx, hfx hy] at this)
    ?_ ?_ ?_ ?_ ?_
  · rcases a with _ | γ
    · rw [collapseNaming_none, h.dead]
      exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    by_cases k : γ = α → α = β
    · rw [hρ k, h.dead, LftDead.some_iff, LftDead.some_iff]
      exact not_congr ⟨fun hγ => hlive.mpr ⟨hγ, k⟩, fun hγ => (hlive.mp hγ).1⟩
    · have hn : collapseNaming α β ρ (some γ) = ρ none := ite_eq_left_iff.mpr fun hP => (hP (by
        refine ⟨?_, fun e => k fun _ => e⟩
        by_contra hne
        exact k fun e => (hne (congrArg some e)).elim)).elim
      rw [hn]
      exact iff_of_true ((h.dead none).mpr (.emptyDead rfl)) (.dead rfl fun hγ => k (hlive.mp hγ).2)
  · rintro x (hx | ⟨γ, hγ, rfl⟩)
    exacts [.inl hx, .inr ⟨γ, (hlive.mp hγ).1, hρ (hlive.mp hγ).2⟩]
  · rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨γ, (hlive.mp hγ).1, δ, (hlive.mp hδ).1, hρ (hlive.mp hγ).2,
      hρ (hlive.mp hδ).2, (lftLe_collapse_inv hσ k hγ).1⟩]
  · intro a ha
    split_ifs at ha with hact
    · exact h.ownedOk a (Finset.mem_of_mem_erase ha)
    · exact h.ownedOk a ha
  · intro γ hγ hγI
    obtain ⟨hγl, k⟩ := hlive.mp hγ
    rw [hρ k]
    split_ifs with hact
    · refine Finset.mem_erase.mpr ⟨fun e => hact.2 (k (h.inj hγl hact.1 hγI e)), h.ownedLive γ hγl hγI⟩
    · exact h.ownedLive γ hγl hγI
  · intro a ha
    split_ifs at ha with hact
    · obtain ⟨hne, haO⟩ := Finset.mem_erase.mp ha
      obtain ⟨γ, hγl, hγI, rfl⟩ := h.ownedSub a haO
      have hγα : γ ≠ α := fun e => hne (congrArg (fun x => ρ (some x)) e)
      exact ⟨γ, hlive.mpr ⟨hγl, fun e => (hγα e).elim⟩, hγI, (hρ fun e => (hγα e).elim).symm⟩
    · obtain ⟨γ, hγl, hγI, rfl⟩ := h.ownedSub a ha
      have hk : γ = α → α = β := fun e => by
        subst e; by_contra hne; exact hact ⟨hγl, hne⟩
      exact ⟨γ, hlive.mpr ⟨hγl, hk⟩, hγI, (hρ hk).symm⟩
  · intro a ha
    split_ifs at ha ⊢ with hact
    · rcases Finset.mem_insert.mp ha with rfl | haR
      · have ho := h.ownedOk _ (h.ownedLive α hact.1 hαI)
        exact ⟨ho.1, ho.2.2.1, ho.2.2.2.1, Finset.notMem_erase _ _, ho.2.2.2.2⟩
      · have hr := h.retiredOk a haR
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun k => hr.2.2.2.1 (Finset.mem_of_mem_erase k), hr.2.2.2.2⟩
    · exact h.retiredOk a ha
  · intro x hx hxd hxE
    split_ifs with hact
    · rcases h.unpacked x hx hxd hxE with hxO | hxR
      · by_cases e : x = ρ (some α)
        · exact .inr (e ▸ Finset.mem_insert_self _ _)
        · exact .inl (Finset.mem_erase.mpr ⟨e, hxO⟩)
      · exact .inr (Finset.mem_insert_of_mem hxR)
    · exact h.unpacked x hx hxd hxE

/-- Eliminating `α` (`α ∉ Γ.frozen`) when all transitive constraints between remaining lifetimes are
    preserved in `Γ.remove α`: when `α ∈ Γ.live`, immediately retires `ρ (some α)` from `ownedEx` into
    `retired` (keeping `ownedEx` exact). -/
theorem eliminateLifetime (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    (hfr : α ∉ Γ.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ (some β) (some γ) → LftLe (Γ.remove α) (some β) (some γ)) :
    View (elimNaming α ρ) (Γ.remove α) I w₀ m E₀ U₀ E
      (open Classical in if α ∈ Γ.live then ownedEx.erase (ρ (some α)) else ownedEx)
      (open Classical in if α ∈ Γ.live then insert (ρ (some α)) retired else retired)
      debts hi w := by
  classical
  have hlive : ∀ {γ}, γ ∈ (Γ.remove α).live ↔ γ ≠ α ∧ γ ∈ Γ.live := fun {γ} => Finset.mem_erase
  have hIα : ∀ γ ∈ I, γ ≠ α := fun γ hγ e => hfr (e ▸ (h.iface γ hγ).1)
  have hαI : α ∉ I := fun k => hIα α k rfl
  have hρ' : ∀ {γ}, γ ∈ (Γ.remove α).live → elimNaming α ρ (some γ) = ρ (some γ) := fun hγ =>
    elimNaming_of_ne (hlive.mp hγ).1
  refine h.transfer
    (fun γ hγ => ⟨Finset.mem_erase.mpr ⟨hIα γ hγ, (h.iface γ hγ).1⟩,
      by rw [elimNaming_of_ne (hIα γ hγ)]; exact (h.iface γ hγ).2⟩)
    (fun γ hγ hγI => by rw [hρ' hγ]; exact h.loc γ (hlive.mp hγ).2 hγI)
    (fun hγ hδ hγI e => by
      rw [hρ' hγ, hρ' hδ] at e
      exact h.inj (hlive.mp hγ).2 (hlive.mp hδ).2 hγI e)
    (fun a => ?_) ?_ ?_ (fun {x y} hx hy _ p => ?_) ?_ ?_ ?_ ?_ ?_
  · rcases a with _ | γ
    · rw [elimNaming_none, h.dead]
      exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    · by_cases e : γ = α
      · subst e
        rw [elimNaming_self]
        exact iff_of_true ((h.dead none).mpr (.emptyDead rfl))
          (.dead rfl (Finset.notMem_erase _ _))
      · rw [elimNaming_of_ne e, h.dead, LftDead.some_iff, LftDead.some_iff]
        simp [LftLive, hlive, e]
  · rintro x (hp | ⟨γ, hγ, rfl⟩)
    exacts [.inl hp, .inr ⟨γ, (hlive.mp hγ).2, hρ' hγ⟩]
  · rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨γ, (hlive.mp hγ).2, δ, (hlive.mp hδ).2, hρ' hγ, hρ' hδ,
      lftLe_of_live (Finset.filter_subset _ _) k hγ⟩]
  · by_cases hαl : α ∈ Γ.live
    · set a := ρ (some α)
      have hαnp : ¬ Prot m U₀ a := (h.loc α hαl hαI).1
      have hSnotA : ∀ {z}, Seen (elimNaming α ρ) (Γ.remove α) m U₀ z → z ≠ a := by
        rintro z (hp | ⟨γ, hγ, rfl⟩) e
        · exact hαnp (e ▸ hp)
        · rw [hρ' hγ] at e
          exact (hlive.mp hγ).1 (h.inj hαl (hlive.mp hγ).2 hαI e.symm).symm
      have go : ∀ {y}, ReflTransGen (Edge ρ Γ m U₀ w₀) x y →
          (y ≠ a → ReflTransGen (Edge (elimNaming α ρ) (Γ.remove α) m U₀ w₀) x y) ∧
          (y = a → ∃ β ∈ (Γ.remove α).live,
            ReflTransGen (Edge (elimNaming α ρ) (Γ.remove α) m U₀ w₀) x (ρ (some β)) ∧
            LftLe Γ (some β) (some α)) := by
        intro y q
        induction q with
        | refl =>
          exact ⟨fun _ => .refl, fun e => (hSnotA hx e).elim⟩
        | @tail z y _ e ih =>
          rcases e with ⟨hzP, hyP, hle⟩ | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩
          · have hzne : z ≠ a := fun eq => hαnp (eq ▸ hzP)
            have hyne : y ≠ a := fun eq => hαnp (eq ▸ hyP)
            exact ⟨fun _ => (ih.1 hzne).tail (.inl ⟨hzP, hyP, hle⟩), fun eq => (hyne eq).elim⟩
          · by_cases hγα : γ = α <;> by_cases hδα : δ = α
            · subst γ; subst δ
              exact ⟨fun hne => (hne rfl).elim, fun _ => ih.2 rfl⟩
            · subst γ
              have hδne : ρ (some δ) ≠ a := fun eq => hδα (h.inj hαl hδ hαI eq.symm).symm
              obtain ⟨β, hβ, pxβ, kβα⟩ := ih.2 rfl
              have hδ' : δ ∈ (Γ.remove α).live := hlive.mpr ⟨hδα, hδ⟩
              have kβδ : LftLe (Γ.remove α) (some β) (some δ) :=
                hcons β δ (hlive.mp hβ).1 hδα (kβα.trans k)
              exact ⟨fun _ => pxβ.tail (.inr ⟨β, hβ, δ, hδ', (hρ' hβ).symm, (hρ' hδ').symm, kβδ⟩),
                fun eq => (hδne eq).elim⟩
            · subst δ
              have hγne : ρ (some γ) ≠ a := fun eq => hγα (h.inj hαl hγ hαI eq.symm).symm
              have hγ' : γ ∈ (Γ.remove α).live := hlive.mpr ⟨hγα, hγ⟩
              exact ⟨fun hne => (hne rfl).elim, fun _ => ⟨γ, hγ', ih.1 hγne, k⟩⟩
            · have hγne : ρ (some γ) ≠ a := fun eq => hγα (h.inj hαl hγ hαI eq.symm).symm
              have hδne : ρ (some δ) ≠ a := fun eq => hδα (h.inj hαl hδ hαI eq.symm).symm
              have hγ' : γ ∈ (Γ.remove α).live := hlive.mpr ⟨hγα, hγ⟩
              have hδ' : δ ∈ (Γ.remove α).live := hlive.mpr ⟨hδα, hδ⟩
              exact ⟨fun _ => (ih.1 hγne).tail (.inr ⟨γ, hγ', δ, hδ', (hρ' hγ').symm, (hρ' hδ').symm,
                  hcons γ δ hγα hδα k⟩),
                fun eq => (hδne eq).elim⟩
      exact (go p).1 (hSnotA hy)
    · refine rtg_mono (fun _ _ e => ?_) p
      rcases e with fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩
      · exact .inl fr
      · have hγα : γ ≠ α := fun eq => hαl (eq ▸ hγ)
        have hδα : δ ≠ α := fun eq => hαl (eq ▸ hδ)
        have hγ' : γ ∈ (Γ.remove α).live := hlive.mpr ⟨hγα, hγ⟩
        have hδ' : δ ∈ (Γ.remove α).live := hlive.mpr ⟨hδα, hδ⟩
        exact .inr ⟨γ, hγ', δ, hδ', (hρ' hγ').symm, (hρ' hδ').symm, hcons γ δ hγα hδα k⟩
  · intro a ha
    split_ifs at ha with hαl
    · exact h.ownedOk a (Finset.mem_of_mem_erase ha)
    · exact h.ownedOk a ha
  · intro γ hγ hγI
    obtain ⟨hγα, hγl⟩ := hlive.mp hγ
    rw [hρ' hγ]
    split_ifs with hαl
    · exact Finset.mem_erase.mpr ⟨fun e => hγα (h.inj hγl hαl hγI e), h.ownedLive γ hγl hγI⟩
    · exact h.ownedLive γ hγl hγI
  · intro a ha
    split_ifs at ha with hαl
    · obtain ⟨hne, haO⟩ := Finset.mem_erase.mp ha
      obtain ⟨γ, hγl, hγI, rfl⟩ := h.ownedSub a haO
      have hγα : γ ≠ α := fun e => hne (congrArg (fun x => ρ (some x)) e)
      have hγ' : γ ∈ (Γ.remove α).live := hlive.mpr ⟨hγα, hγl⟩
      exact ⟨γ, hγ', hγI, (hρ' hγ').symm⟩
    · obtain ⟨γ, hγl, hγI, rfl⟩ := h.ownedSub a ha
      have hγα : γ ≠ α := fun e => hαl (e ▸ hγl)
      have hγ' : γ ∈ (Γ.remove α).live := hlive.mpr ⟨hγα, hγl⟩
      exact ⟨γ, hγ', hγI, (hρ' hγ').symm⟩
  · intro a ha
    split_ifs at ha ⊢ with hαl
    · rcases Finset.mem_insert.mp ha with rfl | haR
      · have ho := h.ownedOk _ (h.ownedLive α hαl hαI)
        exact ⟨ho.1, ho.2.2.1, ho.2.2.2.1, Finset.notMem_erase _ _, ho.2.2.2.2⟩
      · have hr := h.retiredOk a haR
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun k => hr.2.2.2.1 (Finset.mem_of_mem_erase k), hr.2.2.2.2⟩
    · exact h.retiredOk a ha
  · intro x hx hxd hxE
    split_ifs with hαl
    · rcases h.unpacked x hx hxd hxE with hxO | hxR
      · by_cases e : x = ρ (some α)
        · exact .inr (e ▸ Finset.mem_insert_self _ _)
        · exact .inl (Finset.mem_erase.mpr ⟨e, hxO⟩)
      · exact .inr (Finset.mem_insert_of_mem hxR)
    · exact h.unpacked x hx hxd hxE

/-- A view stays one at a higher level. -/
theorem raise {hi' : Nat} (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) (hle : hi ≤ hi') :
    View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi' w :=
  ⟨h.level.trans hle, h.entrySub, h.unprotLt, h.deadMono, h.iface,
    fun α hα hI => ⟨(h.loc α hα hI).1, lt_of_lt_of_le (h.loc α hα hI).2 hle⟩,
    h.inj, h.dead, h.old, h.le,
    fun z hz => h.above z (hle.trans hz),
    fun a ha => ⟨lt_of_lt_of_le (h.hiddenOk a ha).1 hle, (h.hiddenOk a ha).2⟩,
    h.hiddenTop, h.hiddenAntisym,
    fun a ha x _ hxd hle' => by
      have hxhi : x < hi := by
        by_contra hge
        exact hge ((h.above x (not_lt.mp hge)).2 a (.inl hle') ▸ h.hiddenLt ha)
      exact h.hiddenDebts a ha x hxhi hxd hle',
    fun a ha s hs => ⟨lt_of_lt_of_le (h.debtsOk a ha s hs).1 hle, (h.debtsOk a ha s hs).2⟩,
    fun a ha => ⟨lt_of_lt_of_le (h.ownedOk a ha).1 hle, (h.ownedOk a ha).2⟩,
    h.ownedLive, h.ownedSub,
    fun a ha => ⟨lt_of_lt_of_le (h.retiredOk a ha).1 hle, (h.retiredOk a ha).2⟩,
    h.unpacked⟩

/-- Retire a fresh atom `a ≥ hi` (such as `d_brk` or `a_top`) into `retired`, raising the bound to
    `a + 1` and leaving `ownedEx` unchanged. -/
theorem retire_fresh (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom}
    (ha : hi ≤ a) :
    View ρ Γ I w₀ m E₀ U₀ E ownedEx (insert a retired) debts (a + 1) w :=
  (h.raise (Nat.le_succ_of_le ha)).retire (Nat.lt_succ_self a)
    (fun hp => absurd (lt_of_lt_of_le hp.1 (h.level.trans ha)) (lt_irrefl _))
    (fun haE => absurd (h.hiddenLt haE) (not_lt.mpr ha))
    (fun haO => absurd (h.ownedOk a haO).1 (not_lt.mpr ha))
    (.inr (h.level.trans ha))

/-- **Folding (`Reorg.fold`)**: hide constraint-free local lifetimes `H ⊆ Γ.live \ Γ.frozen`, moving
    `A = H.image (fun γ => ρ (some γ))` from `ownedEx` into `E`, keeping the world `w` unchanged! -/
theorem fold (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    View (hideNaming H ρ) (Γ.kill H) I w₀ m E₀ U₀
      (E ∪ H.image (fun γ => ρ (some γ)))
      (ownedEx \ H.image (fun γ => ρ (some γ))) retired
      (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then ∅ else debts a) hi w := by
  classical
  set A : Finset Atom := H.image (fun γ => ρ (some γ)) with hAdef
  have hlive : (Γ.kill H).live = Γ.live \ H := kill_isolated_live hnc
  have hHI : ∀ γ ∈ H, γ ∉ I := fun γ hγ hγI =>
    Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨hγ, (h.iface γ hγI).1⟩)
  have hIH : ∀ γ ∈ I, γ ∉ H := fun γ hγI hγH => hHI γ hγH hγI
  have hρ' : ∀ {γ}, γ ∈ (Γ.kill H).live → hideNaming H ρ (some γ) = ρ (some γ) := fun {γ} hγ =>
    hideNaming_of_not_mem (Finset.mem_sdiff.mp (hlive ▸ hγ)).2
  have hS : ∀ {x}, Seen (hideNaming H ρ) (Γ.kill H) m U₀ x → Seen ρ Γ m U₀ x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact .inl hx
    · rw [hρ' hγ]; exact .inr ⟨γ, (Finset.mem_sdiff.mp (hlive ▸ hγ)).1, rfl⟩
  have hSnotA : ∀ {x}, Seen (hideNaming H ρ) (Γ.kill H) m U₀ x → x ∉ A := by
    intro x hx hxA
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp hxA
    rcases hx with hp | ⟨δ, hδ, e⟩
    · exact absurd hp (h.loc γ (hH hγH) (hHI γ hγH)).1
    · rw [hρ' hδ] at e
      have hδ' := Finset.mem_sdiff.mp (hlive ▸ hδ)
      exact hδ'.2 (h.inj (hH hγH) hδ'.1 (hHI γ hγH) e ▸ hγH)
  have hEA : ∀ x y, Edge (hideNaming H ρ) (Γ.kill H) m U₀ w₀ x y → x ∉ A ∧ y ∉ A := fun x y e =>
    ⟨hSnotA e.seen.1, hSnotA e.seen.2⟩
  have hE_iff : ∀ x y, Edge ρ Γ m U₀ w₀ x y ↔
      Edge (hideNaming H ρ) (Γ.kill H) m U₀ w₀ x y ∨ (x ∈ A ∧ x = y) := by
    intro x y
    constructor
    · rintro (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
      · exact .inl (.inl fr)
      by_cases hγH : γ ∈ H
      · have e := Option.some.inj (lftLe_isolated_left hH hnc k hγH rfl)
        exact .inr ⟨Finset.mem_image_of_mem _ hγH, by rw [e]⟩
      · have hδH : δ ∉ H := fun hδH =>
          hγH (Option.some.inj (lftLe_isolated_right hnc k hγ hδH rfl) ▸ hδH)
        have hγ' : γ ∈ (Γ.kill H).live := hlive ▸ Finset.mem_sdiff.mpr ⟨hγ, hγH⟩
        have hδ' : δ ∈ (Γ.kill H).live := hlive ▸ Finset.mem_sdiff.mpr ⟨hδ, hδH⟩
        exact .inl (.inr ⟨γ, hγ', δ, hδ', (hρ' hγ').symm, (hρ' hδ').symm, LftLe.killSet_mono H k⟩)
    · rintro ((fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩) | ⟨hxA, rfl⟩)
      · exact .inl fr
      · exact .inr ⟨γ, (Finset.mem_sdiff.mp (hlive ▸ hγ)).1, δ, (Finset.mem_sdiff.mp (hlive ▸ hδ)).1,
          hρ' hγ, hρ' hδ, LftLe.killSet_live_inv k hγ⟩
      · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp hxA
        exact .inr ⟨γ, hH hγH, γ, hH hγH, rfl, rfl, .reflOld rfl⟩
  have hA_iso_out : ∀ {γ y}, γ ∈ H → Seen ρ Γ m U₀ y → w.le (ρ (some γ)) y → y = ρ (some γ) := by
    intro γ y hγH hy hle
    have hp := (h.le (.inr ⟨γ, hH hγH, rfl⟩) hy (h.alive_name (hH hγH))).mp hle
    rcases (rtg_loop_pred (P := (· ∈ A)) hE_iff hEA).mp hp with p | ⟨-, e⟩
    · exact rtg_from_isolated_pred hEA (Finset.mem_image_of_mem _ hγH) p
    · exact e.symm
  have hA_iso_in : ∀ {γ x}, γ ∈ H → Seen ρ Γ m U₀ x → x ∉ w.dead → w.le x (ρ (some γ)) → x = ρ (some γ) := by
    intro γ x hγH hx hxd hle
    have hp := (h.le hx (.inr ⟨γ, hH hγH, rfl⟩) hxd).mp hle
    rcases (rtg_loop_pred (P := (· ∈ A)) hE_iff hEA).mp hp with p | ⟨-, e⟩
    · exact rtg_to_isolated_pred hEA (Finset.mem_image_of_mem _ hγH) p
    · exact e
  have hA_sub_own : A ⊆ ownedEx := by
    intro a ha
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
    exact h.ownedLive γ (hH hγH) (hHI γ hγH)
  have hA_disj_E : ∀ a ∈ E, a ∉ A := fun a haE haA => (h.ownedOk a (hA_sub_own haA)).2.2.2.1 haE
  have hA_seen : ∀ a ∈ A, Seen ρ Γ m U₀ a := by
    intro a ha
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
    exact .inr ⟨γ, hH hγH, rfl⟩
  refine ⟨h.level, h.entrySub, h.unprotLt, h.deadMono,
    fun γ hγI => ⟨by
      simp only [LftCtx.kill, Finset.mem_filter]
      refine ⟨(h.iface γ hγI).1, fun ⟨α, hαH, hl⟩ => ?_⟩
      exact hIH γ hγI (Option.some.inj (lftLe_isolated_right hnc hl (Γ.frozenLive (h.iface γ hγI).1) hαH rfl) ▸ hαH),
      by rw [hideNaming_of_not_mem (hIH γ hγI)]; exact (h.iface γ hγI).2⟩,
    fun γ hγ hγI => by rw [hρ' hγ]; exact h.loc γ (Finset.mem_sdiff.mp (hlive ▸ hγ)).1 hγI,
    fun hγ hδ hγI e => by
      rw [hρ' hγ, hρ' hδ] at e
      exact h.inj (Finset.mem_sdiff.mp (hlive ▸ hγ)).1 (Finset.mem_sdiff.mp (hlive ▸ hδ)).1 hγI e,
    fun a => ?_, h.old, fun {x y} hx hy hxd => ?_, h.above,
    fun a ha => ?_, fun a ha y hy hle => ?_, fun a₁ ha₁ a₂ ha₂ h₁₂ h₂₁ => ?_,
    fun a ha x hx hxd hle => ?_,
    fun a ha s hs => by
      rcases Finset.mem_union.mp ha with haE | haA
      · simp only [hA_disj_E a haE, ↓reduceIte] at hs
        exact h.debtsOk a haE s hs
      · simp [haA] at hs,
    fun a ha => ?_, fun γ hγ hγI => ?_, fun a ha => ?_, fun a ha => ?_, fun x hx hxd hxEA => ?_⟩
  · rcases a with _ | γ
    · rw [hideNaming_none, h.dead]
      exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    · by_cases hγH : γ ∈ H
      · rw [hideNaming_of_mem hγH]
        exact iff_of_true ((h.dead none).mpr (.emptyDead rfl))
          (.dead rfl (by rw [hlive]; simp [hγH]))
      · rw [hideNaming_of_not_mem hγH, h.dead, LftDead.some_iff, LftDead.some_iff]
        simp [LftLive, hlive, hγH]
  · rw [h.le (hS hx) (hS hy) hxd, rtg_loop_pred (P := (· ∈ A)) hE_iff hEA]
    exact ⟨fun k => k.elim id fun ⟨hxA, _⟩ => (hSnotA hx hxA).elim, .inl⟩
  · rcases Finset.mem_union.mp ha with haE | haA
    · exact h.hiddenOk a haE
    · have ho := h.ownedOk a (hA_sub_own haA)
      exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.2⟩
  · rcases Finset.mem_union.mp ha with haE | haA
    · exact h.hiddenTop a haE y (hS hy) hle
    · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp haA
      have e := hA_iso_out hγH (hS hy) hle
      exact hSnotA hy (e ▸ haA)
  · rcases Finset.mem_union.mp ha₁ with h1 | h1 <;> rcases Finset.mem_union.mp ha₂ with h2 | h2
    · exact h.hiddenAntisym a₁ h1 a₂ h2 h₁₂ h₂₁
    · exact (h.hiddenTop a₁ h1 a₂ (hA_seen a₂ h2) h₁₂).elim
    · exact (h.hiddenTop a₂ h2 a₁ (hA_seen a₁ h1) h₂₁).elim
    · obtain ⟨γ₁, hγ₁, rfl⟩ := Finset.mem_image.mp h1
      exact (hA_iso_out hγ₁ (hA_seen a₂ h2) h₁₂).symm
  · rcases Finset.mem_union.mp ha with haE | haA
    · rcases h.hiddenDebts a haE x hx hxd hle with kax | hpj | ⟨s, hs, hxs⟩
      · exact .inl kax
      · refine .inr (.inl fun z hz hzd kle => ?_)
        rcases hz with hz | hz
        · exact hpj z (.inl (hS hz)) hzd kle
        · rcases Finset.mem_union.mp hz with hzE | hzA
          · exact hpj z (.inr hzE) hzd kle
          · exact hpj z (.inl (hA_seen z hzA)) hzd kle
      · exact .inr (.inr ⟨s, by simp [hA_disj_E a haE, hs], hxs⟩)
    · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp haA
      by_cases hpj : PureJunk (hideNaming H ρ) (Γ.kill H) m U₀ (E ∪ A) w x
      · exact .inr (.inl hpj)
      · unfold PureJunk at hpj
        push Not at hpj
        obtain ⟨z, hz, hzd, hzx, -⟩ := hpj
        rcases hz with hzS' | hzEA
        · have e := hA_iso_in hγH (hS hzS') hzd (w.le_trans hzx hle)
          exact .inl (e ▸ hzx)
        · rcases Finset.mem_union.mp hzEA with hzE | hzA
          · exact (h.hiddenTop z hzE _ (.inr ⟨γ, hH hγH, rfl⟩) (w.le_trans hzx hle)).elim
          · have e := hA_iso_in hγH (hA_seen z hzA) hzd (w.le_trans hzx hle)
            exact .inl (e ▸ hzx)
  · obtain ⟨haO, haA⟩ := Finset.mem_sdiff.mp ha
    have ho := h.ownedOk a haO
    exact ⟨ho.1, ho.2.1, ho.2.2.1, fun hEA => (Finset.mem_union.mp hEA).elim ho.2.2.2.1 haA, ho.2.2.2.2⟩
  · have hγ' := Finset.mem_sdiff.mp (hlive ▸ hγ)
    rw [hρ' hγ]
    refine Finset.mem_sdiff.mpr ⟨h.ownedLive γ hγ'.1 hγI, fun hA => ?_⟩
    obtain ⟨δ, hδH, e⟩ := Finset.mem_image.mp hA
    exact hγ'.2 (h.inj hγ'.1 (hH hδH) hγI e.symm ▸ hδH)
  · obtain ⟨haO, haA⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨γ, hγ, hγI, rfl⟩ := h.ownedSub a haO
    have hγH : γ ∉ H := fun k => haA (Finset.mem_image_of_mem _ k)
    have hγ' : γ ∈ (Γ.kill H).live := hlive ▸ Finset.mem_sdiff.mpr ⟨hγ, hγH⟩
    exact ⟨γ, hγ', hγI, (hρ' hγ').symm⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.retiredOk a ha
    refine ⟨h1, h2, fun k => (Finset.mem_union.mp k).elim h3 fun kA => h4 (hA_sub_own kA),
      fun k => h4 (Finset.mem_sdiff.mp k).1, h5⟩
  · have hxE : x ∉ E := fun k => hxEA (Finset.mem_union_left _ k)
    have hxA : x ∉ A := fun k => hxEA (Finset.mem_union_right _ k)
    exact (h.unpacked x hx hxd hxE).imp_left fun hxO => Finset.mem_sdiff.mpr ⟨hxO, hxA⟩

/-- Constraining a live lifetime `β` below a list `ats` of hidden atoms `A ⊆ E` (`w.below b ats`),
    recording slot `s_b` (with `s_b.atom = ρ (some β)`) in `debts a` for each `a ∈ A`. -/
theorem constrainToHidden (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {β : Lifetime}
    (hβ : β ∈ Γ.live) {s_b : Slot} (hsb : s_b.atom = ρ (some β))
    {A : Finset Atom} (hAE : A ⊆ E) {ats : List Atom} (hats : ∀ x, x ∈ ats ↔ x ∈ A) :
    View ρ Γ I w₀ m E₀ U₀ E ownedEx retired
      (open Classical in fun a => if a ∈ A then insert s_b (debts a) else debts a)
      hi (w.below (ρ (some β)) ats) := by
  classical
  set b := ρ (some β) with hbdef
  have hnotge : ∀ a ∈ ats, ¬ w.le a b := fun a ha =>
    h.hiddenTop a (hAE ((hats a).mp ha)) b (.inr ⟨β, hβ, rfl⟩)
  have hwd : (w.below b ats).dead = w.dead :=
    World.below_dead fun a ha => h.hiddenAlive (hAE ((hats a).mp ha))
  have hle_iff : ∀ {x y}, (w.below b ats).le x y ↔ w.le x y ∨ (w.le x b ∧ ∃ a ∈ ats, w.le a y) :=
    fun {x y} => World.below_le_iff_of_not_ge hnotge
  have hle_seen : ∀ {x y}, Seen ρ Γ m U₀ y → ((w.below b ats).le x y ↔ w.le x y) := fun {x y} hy => by
    rw [hle_iff]
    exact ⟨fun k => k.elim id fun ⟨_, a, ha, hay⟩ => (h.hiddenTop a (hAE ((hats a).mp ha)) y hy hay).elim, .inl⟩
  refine ⟨h.level, h.entrySub, h.unprotLt, hwd ▸ h.deadMono, h.iface, h.loc, h.inj,
    fun a => by rw [hwd]; exact h.dead a,
    fun x hx => by rw [hwd]; exact h.old x hx,
    fun {x y} hx hy hxd => by rw [hwd] at hxd; rw [hle_seen hy]; exact h.le hx hy hxd,
    fun z hz => ?_,
    fun a ha => by rw [hwd]; exact h.hiddenOk a ha,
    fun a ha y hy hle => h.hiddenTop a ha y hy ((hle_seen hy).mp hle),
    fun a₁ ha₁ a₂ ha₂ h₁₂ h₂₁ => ?_,
    fun a ha x hx hxd hle => ?_,
    fun a ha s hs => ?_,
    fun a ha => by rw [hwd]; exact h.ownedOk a ha, h.ownedLive, h.ownedSub, h.retiredOk,
    fun x hx hxd hxE => h.unpacked x hx (by rwa [← hwd]) hxE⟩
  · have hf := h.above z hz
    refine ⟨by rw [hwd]; exact hf.1, fun y k => ?_⟩
    rcases k with k | k <;> rw [hle_iff] at k
    · rcases k with k | ⟨k, -⟩
      · exact hf.2 y (.inl k)
      · exact absurd (hf.2 b (.inl k) ▸ h.name_lt hβ) (not_lt.mpr hz)
    · rcases k with k | ⟨-, a, ha, k⟩
      · exact hf.2 y (.inr k)
      · exact absurd (hf.2 a (.inr k) ▸ h.hiddenLt (hAE ((hats a).mp ha))) (not_lt.mpr hz)
  · have k₁ : w.le a₁ a₂ := (hle_iff.mp h₁₂).elim id fun k =>
      (h.hiddenTop a₁ ha₁ b (.inr ⟨β, hβ, rfl⟩) k.1).elim
    have k₂ : w.le a₂ a₁ := (hle_iff.mp h₂₁).elim id fun k =>
      (h.hiddenTop a₂ ha₂ b (.inr ⟨β, hβ, rfl⟩) k.1).elim
    exact h.hiddenAntisym a₁ ha₁ a₂ ha₂ k₁ k₂
  · rw [hwd] at hxd
    rcases hle_iff.mp hle with hle₀ | ⟨hxb, a', ha', ha'a⟩
    · rcases h.hiddenDebts a ha x hx hxd hle₀ with kax | hpj | ⟨s, hs, hxs⟩
      · exact .inl (World.le_below kax)
      · refine .inr (.inl fun z hz hzd kle => ?_)
        rw [hwd] at hzd
        rcases hle_iff.mp kle with kle₀ | ⟨-, a', ha', ha'x⟩
        · exact hpj z hz hzd kle₀
        · exact hpj a' (.inr (hAE ((hats a').mp ha'))) (h.hiddenAlive (hAE ((hats a').mp ha'))) ha'x
      · refine .inr (.inr ⟨s, ?_, World.le_below hxs⟩)
        split_ifs
        · exact Finset.mem_insert_of_mem hs
        · exact hs
    · by_cases heq : a' = a
      · subst heq
        have haA : a' ∈ A := (hats a').mp ha'
        refine .inr (.inr ⟨s_b, by simp [haA], ?_⟩)
        rw [hsb]; exact World.le_below hxb
      · have ha'E : a' ∈ E := hAE ((hats a').mp ha')
        rcases h.hiddenDebts a ha a' (h.hiddenLt ha'E) (h.hiddenAlive ha'E) ha'a with kaa' | hpj | ⟨s, hs, ha's⟩
        · exact (heq (h.hiddenAntisym a' ha'E a ha ha'a kaa')).elim
        · exact (hpj a' (.inr ha'E) (h.hiddenAlive ha'E) (w.le_refl _)).elim
        · refine .inr (.inr ⟨s, ?_, hle_iff.mpr (.inr ⟨hxb, a', ha', ha's⟩)⟩)
          split_ifs
          · exact Finset.mem_insert_of_mem hs
          · exact hs
  · have h_old : s ∈ debts a → s.atom < hi ∧ (w.below b ats).le s.atom a ∧ ¬ (w.below b ats).le a s.atom :=
      fun hs' =>
        ⟨(h.debtsOk a ha s hs').1, World.le_below (h.debtsOk a ha s hs').2.1, fun k =>
          (hle_iff.mp k).elim (h.debtsOk a ha s hs').2.2 fun ⟨kab, _⟩ =>
            h.hiddenTop a ha b (.inr ⟨β, hβ, rfl⟩) kab⟩
    split_ifs at hs with haA
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · refine ⟨hsb ▸ h.name_lt hβ, hsb ▸ World.below_le ((hats a).mpr haA), fun k => ?_⟩
        rw [hsb, hle_seen (.inr ⟨β, hβ, rfl⟩)] at k
        exact h.hiddenTop a ha b (.inr ⟨β, hβ, rfl⟩) k
      · exact h_old hs'
    · exact h_old hs

/-- **Forgetting a mutable borrow with existential folds (`Reorg.forgetMutBorrow`)**:
    hides `H ⊆ Γ.live \ Γ.frozen` (`β ∉ H`) into `E`, constrains `ρ (some β) ≼ a` for all `a ∈ A`,
    and sets `debts' a = {s_b}` for `a ∈ A`. -/
theorem forgetMutBorrow (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {β : Lifetime}
    (hβ : β ∈ Γ.live) {s_b : Slot} (hsb : s_b.atom = ρ (some β)) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅) (hβH : β ∉ H)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {ats : List Atom} (hats : ∀ x, x ∈ ats ↔ x ∈ H.image (fun γ => ρ (some γ))) :
    View (hideNaming H ρ) (Γ.kill H) I w₀ m E₀ U₀
      (E ∪ H.image (fun γ => ρ (some γ)))
      (ownedEx \ H.image (fun γ => ρ (some γ))) retired
      (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then {s_b} else debts a)
      hi (w.below (ρ (some β)) ats) := by
  classical
  set A : Finset Atom := H.image (fun γ => ρ (some γ))
  have h1 := h.fold hH hfr hnc
  have hβ' : β ∈ (Γ.kill H).live := (kill_isolated_live hnc) ▸ Finset.mem_sdiff.mpr ⟨hβ, hβH⟩
  have hρβ : hideNaming H ρ (some β) = ρ (some β) := hideNaming_of_not_mem hβH
  have h2 := h1.constrainToHidden hβ' (hsb.trans hρβ.symm) Finset.subset_union_right hats
  rw [hρβ] at h2
  have hdebts : (fun a => if a ∈ A then insert s_b (if a ∈ A then ∅ else debts a) else if a ∈ A then ∅ else debts a) =
      (fun a => if a ∈ A then {s_b} else debts a) := by
    funext a; split_ifs <;> simp
  rwa [hdebts] at h2

/-- **Unfolding (`Reorg.unfold` / `EvalStmt.matchAdt`)**: moves `ats ⊆ E` (with all debts dead in `w`)
    from `E` into `ownedEx`, binding fresh `γs ↦ ats` into `Γ.extend γs []`. -/
theorem unfold (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γs : List Lifetime} {ats : List Atom}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hand : ats.Nodup)
    (hfr : ∀ γ ∈ γs, γ ∉ Γ.live) (has : ∀ a ∈ ats, a ∈ E)
    (hdeadDebts : ∀ a ∈ ats, ∀ s ∈ debts a, s.atom ∈ w.dead) :
    View (updateList ρ γs ats) (Γ.extend γs []) I w₀ m E₀ U₀
      (E \ ats.toFinset) (ownedEx ∪ ats.toFinset) retired debts hi w := by
  classical
  obtain ⟨hlive, hfrozen, hcons⟩ := extend_nil_fields Γ γs
  set ρ' := updateList ρ γs ats with hρ'def
  set Γ' := Γ.extend γs [] with hΓ'def
  have hmem_ρ' : ∀ {γ}, γ ∈ γs → ρ' (some γ) ∈ ats := fun {γ} hγ => by
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hγ
    rw [hρ'def, updateList_getElem hlen hγnd hi']
    exact List.getElem_mem _
  have hex_γ : ∀ {a}, a ∈ ats → ∃ γ ∈ γs, ρ' (some γ) = a := fun {a} ha => by
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨γs[i]'(hlen.symm ▸ hi'), List.getElem_mem _, updateList_getElem hlen hγnd (hlen.symm ▸ hi')⟩
  have hρ'_old : ∀ {γ}, γ ∈ Γ.live → ρ' (some γ) = ρ (some γ) := fun {γ} hγ =>
    updateList_of_not_mem fun hγ' => hfr γ hγ' hγ
  have hIl : ∀ {γ}, γ ∈ I → γ ∈ Γ.live := fun hγ => Γ.frozenLive (h.iface _ hγ).1
  have hS_iff : ∀ {x}, Seen ρ' Γ' m U₀ x ↔ Seen ρ Γ m U₀ x ∨ x ∈ ats := by
    intro x
    constructor
    · rintro (hp | ⟨γ, hγ, rfl⟩)
      · exact .inl (.inl hp)
      · rw [hlive, Finset.mem_union, List.mem_toFinset] at hγ
        rcases hγ with hγ | hγ
        · exact .inl (.inr ⟨γ, hγ, hρ'_old hγ⟩)
        · exact .inr (hmem_ρ' hγ)
    · rintro ((hp | ⟨γ, hγ, rfl⟩) | ha)
      · exact .inl hp
      · exact .inr ⟨γ, hlive ▸ Finset.mem_union_left _ hγ, (hρ'_old hγ).symm⟩
      · obtain ⟨γ, hγ, rfl⟩ := hex_γ ha
        exact .inr ⟨γ, hlive ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hγ), rfl⟩
  have hK1 : ∀ {a y}, a ∈ ats → Seen ρ Γ m U₀ y → ¬ w.le a y := fun {a y} ha hy =>
    h.hiddenTop a (has a ha) y hy
  have hK2 : ∀ {a x}, a ∈ ats → Seen ρ Γ m U₀ x → x ∉ w.dead → ¬ w.le x a := fun {a x} ha hx hxd hle => by
    rcases h.hiddenDebts a (has a ha) x (h.seen_lt hx) hxd hle with kax | hpj | ⟨s, hs, hxs⟩
    · exact hK1 ha hx kax
    · exact hpj x (.inl hx) hxd (w.le_refl _)
    · exact hxd (w.dead_down hxs (hdeadDebts a ha s hs))
  have hK3 : ∀ {a a'}, a ∈ ats → a' ∈ E → w.le a' a → a' = a := fun {a a'} ha ha' hle => by
    rcases h.hiddenDebts a (has a ha) a' (h.hiddenLt ha') (h.hiddenAlive ha') hle with kaa' | hpj | ⟨s, hs, ha's⟩
    · exact h.hiddenAntisym a' ha' a (has a ha) hle kaa'
    · exact (hpj a' (.inr ha') (h.hiddenAlive ha') (w.le_refl _)).elim
    · exact (h.hiddenAlive ha' (w.dead_down ha's (hdeadDebts a ha s hs))).elim
  have hE_disj : ∀ x y, Edge ρ Γ m U₀ w₀ x y → x ∉ ats ∧ y ∉ ats := fun x y e =>
    ⟨fun hx => hK1 hx e.seen.1 (w.le_refl _), fun hy => hK1 hy e.seen.2 (w.le_refl _)⟩
  have hE_iff : ∀ x y, Edge ρ' Γ' m U₀ w₀ x y ↔ Edge ρ Γ m U₀ w₀ x y ∨ (x ∈ ats ∧ x = y) := by
    intro x y
    constructor
    · rintro (fr | ⟨α, hα, β, hβ, rfl, rfl, k⟩)
      · exact .inl (.inl fr)
      rcases lftLe_extend_nil_fresh hfr k hα with ⟨γ, hγ, e₁, e₂⟩ | ⟨α', hα', β', hβ', e₁, e₂, k'⟩
      · cases Option.some.inj e₁; cases Option.some.inj e₂
        exact .inr ⟨hmem_ρ' hγ, rfl⟩
      · obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
        exact .inl (.inr ⟨α, hα', β, hβ', hρ'_old hα', hρ'_old hβ', k'⟩)
    · rintro ((fr | ⟨α, hα, β, hβ, rfl, rfl, k⟩) | ⟨hx, rfl⟩)
      · exact .inl fr
      · exact .inr ⟨α, hlive ▸ Finset.mem_union_left _ hα, β, hlive ▸ Finset.mem_union_left _ hβ,
          (hρ'_old hα).symm, (hρ'_old hβ).symm, lftLe_of_live (hcons ▸ Finset.Subset.refl _) k hα⟩
      · obtain ⟨γ, hγ, rfl⟩ := hex_γ hx
        exact .inr ⟨γ, hlive ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hγ),
          γ, hlive ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hγ), rfl, rfl, .reflOld rfl⟩
  have hUnion : ∀ {z}, (Seen ρ' Γ' m U₀ z ∨ z ∈ E \ ats.toFinset) ↔ (Seen ρ Γ m U₀ z ∨ z ∈ E) := by
    intro z
    rw [hS_iff, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ((hz | hza) | ⟨hzE, -⟩)
      · exact .inl hz
      · exact .inr (has z hza)
      · exact .inr hzE
    · rintro (hz | hzE)
      · exact .inl (.inl hz)
      · by_cases hza : z ∈ ats
        · exact .inl (.inr hza)
        · exact .inr ⟨hzE, hza⟩
  refine ⟨h.level, h.entrySub, h.unprotLt, h.deadMono,
    fun γ hγI => ⟨hfrozen ▸ (h.iface γ hγI).1, by rw [hρ'_old (hIl hγI)]; exact (h.iface γ hγI).2⟩,
    fun γ hγ hγI => ?_, fun {α β} hα hβ hαI e => ?_, fun a => ?_, h.old,
    fun {x y} hx hy hxd => ?_, h.above,
    fun a ha => h.hiddenOk a (Finset.mem_sdiff.mp ha).1,
    fun a ha y hy hle => ?_,
    fun a₁ ha₁ a₂ ha₂ => h.hiddenAntisym a₁ (Finset.mem_sdiff.mp ha₁).1 a₂ (Finset.mem_sdiff.mp ha₂).1,
    fun a ha x hx hxd hle => (h.hiddenDebts a (Finset.mem_sdiff.mp ha).1 x hx hxd hle).imp_right fun k =>
      k.imp_left fun hpj z hz hzd kle => hpj z (hUnion.mp hz) hzd kle,
    fun a ha => h.debtsOk a (Finset.mem_sdiff.mp ha).1,
    fun a ha => ?_, fun γ hγ hγI => ?_, fun a ha => ?_, fun a ha => ?_, fun x hx hxd hxE' => ?_⟩
  · rw [hlive, Finset.mem_union, List.mem_toFinset] at hγ
    rcases hγ with hγ | hγ
    · rw [hρ'_old hγ]; exact h.loc γ hγ hγI
    · have ha := has _ (hmem_ρ' hγ)
      exact ⟨h.hiddenNotProt ha, h.hiddenLt ha⟩
  · rw [hlive, Finset.mem_union, List.mem_toFinset] at hα hβ
    rcases hα with hα | hα <;> rcases hβ with hβ | hβ
    · rw [hρ'_old hα, hρ'_old hβ] at e; exact h.inj hα hβ hαI e
    · rw [hρ'_old hα] at e
      exact (hK1 (hmem_ρ' hβ) (.inr ⟨α, hα, e.symm⟩) (w.le_refl _)).elim
    · rw [hρ'_old hβ] at e
      exact (hK1 (hmem_ρ' hα) (.inr ⟨β, hβ, e⟩) (w.le_refl _)).elim
    · obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hα
      obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hβ
      rw [hρ'def, updateList_getElem hlen hγnd hi', updateList_getElem hlen hγnd hj'] at e
      have hij : i = j := (List.Nodup.getElem_inj_iff hand).mp e
      subst hij; rfl
  · rcases a with _ | γ
    · rw [hρ'def, updateList_none, h.dead]
      exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    · by_cases hγ : γ ∈ γs
      · exact iff_of_false (h.hiddenAlive (has _ (hmem_ρ' hγ)))
          (fun kd => kd.not_live (by show γ ∈ Γ'.live; rw [hlive]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hγ)))
      · rw [hρ'def, updateList_of_not_mem hγ, h.dead, LftDead.some_iff, LftDead.some_iff]
        simp [LftLive, hlive, hγ]
  · rw [rtg_loop_pred (P := (· ∈ ats)) hE_iff hE_disj]
    rcases hS_iff.mp hx with hx₀ | hxA <;> rcases hS_iff.mp hy with hy₀ | hyA
    · rw [h.le hx₀ hy₀ hxd]
      exact ⟨.inl, fun k => k.elim id fun ⟨hxA, _⟩ => (hK1 hxA hx₀ (w.le_refl _)).elim⟩
    · exact iff_of_false (hK2 hyA hx₀ hxd)
        fun k => k.elim (fun p => hK1 hyA (hx₀.of_rtg p) (w.le_refl _)) fun ⟨hxA, _⟩ => hK1 hxA hx₀ (w.le_refl _)
    · exact iff_of_false (hK1 hxA hy₀)
        fun k => k.elim (fun p => hK1 hxA (rtg_from_isolated_pred hE_disj hxA p ▸ hy₀) (w.le_refl _))
          fun ⟨_, e⟩ => hK1 hxA (e ▸ hy₀) (w.le_refl _)
    · refine ⟨fun k => .inr ⟨hxA, hK3 hyA (has x hxA) k⟩, ?_⟩
      rintro (p | ⟨-, rfl⟩)
      · rw [rtg_from_isolated_pred hE_disj hxA p]; exact w.le_refl _
      · exact w.le_refl _
  · obtain ⟨haE, hanot⟩ := Finset.mem_sdiff.mp ha
    rcases hS_iff.mp hy with hy₀ | hyA
    · exact h.hiddenTop a haE y hy₀ hle
    · exact hanot (List.mem_toFinset.mpr ((hK3 hyA haE hle) ▸ hyA))
  · rcases Finset.mem_union.mp ha with haO | haA
    · have ho := h.ownedOk a haO
      exact ⟨ho.1, ho.2.1, ho.2.2.1, fun k => ho.2.2.2.1 (Finset.mem_sdiff.mp k).1, ho.2.2.2.2⟩
    · have haE := has a (List.mem_toFinset.mp haA)
      have hh := h.hiddenOk a haE
      exact ⟨hh.1, hh.2.1, hh.2.2.1, fun k => (Finset.mem_sdiff.mp k).2 haA, hh.2.2.2⟩
  · rw [hlive, Finset.mem_union, List.mem_toFinset] at hγ
    rcases hγ with hγ | hγ
    · rw [hρ'_old hγ]; exact Finset.mem_union_left _ (h.ownedLive γ hγ hγI)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hmem_ρ' hγ))
  · rcases Finset.mem_union.mp ha with haO | haA
    · obtain ⟨γ, hγ, hγI, rfl⟩ := h.ownedSub a haO
      exact ⟨γ, hlive ▸ Finset.mem_union_left _ hγ, hγI, (hρ'_old hγ).symm⟩
    · obtain ⟨γ, hγ, rfl⟩ := hex_γ (List.mem_toFinset.mp haA)
      exact ⟨γ, hlive ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hγ),
        fun hγI => hfr γ hγ (hIl hγI), rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.retiredOk a ha
    refine ⟨h1, h2, fun k => h3 (Finset.mem_sdiff.mp k).1, fun k => ?_, h5⟩
    rcases Finset.mem_union.mp k with kO | kA
    · exact h4 kO
    · exact h3 (has a (List.mem_toFinset.mp kA))
  · by_cases hxA : x ∈ ats.toFinset
    · exact .inl (Finset.mem_union_right _ hxA)
    · exact (h.unpacked x hx hxd fun hxE => hxE' (Finset.mem_sdiff.mpr ⟨hxE, hxA⟩)).imp_left
        (Finset.mem_union_left _)

theorem fold_atoms_ok (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅) :
    H.image (fun γ => ρ (some γ)) ⊆ ownedEx ∧
    Disjoint E (H.image (fun γ => ρ (some γ))) ∧
    (∀ a ∈ H.image (fun γ => ρ (some γ)), a ∉ w.dead) := by
  have hHI : ∀ γ ∈ H, γ ∉ I := fun γ hγ hγI =>
    Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨hγ, (h.iface γ hγI).1⟩)
  refine ⟨fun a ha => ?_, Finset.disjoint_left.mpr fun a haE haA => ?_, fun a ha => ?_⟩
  · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
    exact h.ownedLive γ (hH hγH) (hHI γ hγH)
  · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp haA
    exact h.hiddenDisj (hH hγH) haE
  · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
    exact h.alive_name (hH hγH)

theorem map_nodup_of_not_frozen (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {γs : List Lifetime} (hnd : γs.Nodup) (hsub : ∀ γ ∈ γs, γ ∈ Γ.live)
    (hfr : ∀ γ ∈ γs, γ ∉ Γ.frozen) :
    (γs.map (fun γ => ρ (some γ))).Nodup := by
  refine List.Nodup.map_on (fun γ hγ δ hδ e => ?_) hnd
  have hγI : γ ∉ I := fun hI => hfr γ hγ (h.iface γ hI).1
  exact h.inj (hsub γ hγ) (hsub δ hδ) hγI e

theorem unfold_disj_ownedEx (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {ats : List Atom} (has : ∀ a ∈ ats, a ∈ E) :
    Disjoint ownedEx ats.toFinset :=
  Finset.disjoint_left.mpr fun a haO haA =>
    (h.ownedOk a haO).2.2.2.1 (has a (List.mem_toFinset.mp haA))

/-- The starting view for `main`: empty context, empty frame, empty existential sets, world `w` with
    `w.dead = {0}` and equality order. -/
theorem start (hl : Γ.live = ∅) (hρ : ∀ a, ρ a = 0)
    (hdead : w.dead = {0}) (hle : ∀ x y, w.le x y → x = y) :
    View ρ Γ ∅ w 0 ∅ ∅ ∅ ∅ ∅ (fun _ => ∅) 1 w where
  level := Nat.zero_le _
  entrySub := Finset.Subset.refl _
  unprotLt _ h := absurd h (Finset.notMem_empty _)
  deadMono := Set.Subset.rfl
  iface _ h := absurd h (Finset.notMem_empty _)
  loc _ h := by simp [hl] at h
  inj h := by simp [hl] at h
  dead a := by
    rw [hρ, hdead]
    refine iff_of_true rfl ?_
    rcases a with _ | a
    · exact .emptyDead rfl
    · exact .dead rfl (by simp [hl])
  old _ h := absurd h.1 (Nat.not_lt_zero _)
  le hx _ _ := by
    rcases hx with hx | ⟨_, hα, -⟩
    · exact absurd hx.1 (Nat.not_lt_zero _)
    · simp [hl] at hα
  above z hz := ⟨fun h => by rw [hdead] at h; have : z = 0 := h; omega,
    fun b hb => hb.elim (fun k => (hle z b k).symm) (fun k => hle b z k)⟩
  hiddenOk _ h := absurd h (Finset.notMem_empty _)
  hiddenTop _ h := absurd h (Finset.notMem_empty _)
  hiddenAntisym _ h := absurd h (Finset.notMem_empty _)
  hiddenDebts _ h := absurd h (Finset.notMem_empty _)
  debtsOk _ h := absurd h (Finset.notMem_empty _)
  ownedOk _ h := absurd h (Finset.notMem_empty _)
  ownedLive _ h := by simp [hl] at h
  ownedSub _ h := absurd h (Finset.notMem_empty _)
  retiredOk _ h := absurd h (Finset.notMem_empty _)
  unpacked _ h := absurd h (Finset.notMem_empty _)

/-! ### `Seen ∪ E` invariance helpers (for `ClViewInv.noJunkReach`) -/

/-- `Reorg.fold` / `Reorg.forgetMutBorrow` preserves `Seen ∪ E` identically. -/
theorem seen_or_hidden_fold_iff {H : Finset Lifetime} (hH : H ⊆ Γ.live)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) {z : Atom} :
    (Seen (hideNaming H ρ) (Γ.kill H) m U₀ z ∨ z ∈ E ∪ H.image (fun γ => ρ (some γ))) ↔
      (Seen ρ Γ m U₀ z ∨ z ∈ E) := by
  have hlive : (Γ.kill H).live = Γ.live \ H := kill_isolated_live hnc
  constructor
  · rintro ((hp | ⟨γ, hγ, rfl⟩) | hzEA)
    · exact .inl (.inl hp)
    · have hγ' := Finset.mem_sdiff.mp (hlive ▸ hγ)
      exact .inl (.inr ⟨γ, hγ'.1, hideNaming_of_not_mem hγ'.2⟩)
    · rcases Finset.mem_union.mp hzEA with hzE | hzA
      · exact .inr hzE
      · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp hzA
        exact .inl (.inr ⟨γ, hH hγH, rfl⟩)
  · rintro ((hp | ⟨γ, hγ, rfl⟩) | hzE)
    · exact .inl (.inl hp)
    · by_cases hγH : γ ∈ H
      · exact .inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγH))
      · have hγ' : γ ∈ (Γ.kill H).live := hlive ▸ Finset.mem_sdiff.mpr ⟨hγ, hγH⟩
        exact .inl (.inr ⟨γ, hγ', (hideNaming_of_not_mem hγH).symm⟩)
    · exact .inr (Finset.mem_union_left _ hzE)

/-- `Reorg.unfold` preserves `Seen ∪ E` identically. -/
theorem seen_or_hidden_unfold_iff {γs : List Lifetime} {ats : List Atom}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup)
    (hfr : ∀ γ ∈ γs, γ ∉ Γ.live) (has : ∀ a ∈ ats, a ∈ E) {z : Atom} :
    (Seen (updateList ρ γs ats) (Γ.extend γs []) m U₀ z ∨ z ∈ E \ ats.toFinset) ↔
      (Seen ρ Γ m U₀ z ∨ z ∈ E) := by
  obtain ⟨hlive, -, -⟩ := extend_nil_fields Γ γs
  have hmem_ρ' : ∀ {γ}, γ ∈ γs → updateList ρ γs ats (some γ) ∈ ats := fun {γ} hγ => by
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hγ
    rw [updateList_getElem hlen hγnd hi']
    exact List.getElem_mem _
  have hex_γ : ∀ {a}, a ∈ ats → ∃ γ ∈ γs, updateList ρ γs ats (some γ) = a := fun {a} ha => by
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨γs[i]'(hlen.symm ▸ hi'), List.getElem_mem _, updateList_getElem hlen hγnd (hlen.symm ▸ hi')⟩
  have hρ'_old : ∀ {γ}, γ ∈ Γ.live → updateList ρ γs ats (some γ) = ρ (some γ) := fun {γ} hγ =>
    updateList_of_not_mem fun hγ' => hfr γ hγ' hγ
  constructor
  · rintro ((hp | ⟨γ, hγ, rfl⟩) | hzE')
    · exact .inl (.inl hp)
    · rw [hlive, Finset.mem_union, List.mem_toFinset] at hγ
      rcases hγ with hγ | hγ
      · exact .inl (.inr ⟨γ, hγ, hρ'_old hγ⟩)
      · exact .inr (has _ (hmem_ρ' hγ))
    · exact .inr (Finset.mem_sdiff.mp hzE').1
  · rintro ((hp | ⟨γ, hγ, rfl⟩) | hzE)
    · exact .inl (.inl hp)
    · exact .inl (.inr ⟨γ, hlive ▸ Finset.mem_union_left _ hγ, (hρ'_old hγ).symm⟩)
    · by_cases hza : z ∈ ats
      · obtain ⟨γ, hγ, rfl⟩ := hex_γ hza
        exact .inl (.inr ⟨γ, hlive ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hγ), rfl⟩)
      · exact .inr (Finset.mem_sdiff.mpr ⟨hzE, List.mem_toFinset.not.mpr hza⟩)

/-- `Reorg.collapseLifetimes` shrinks `Seen`. -/
theorem seen_collapse_sub {σ : Lifetime → Lifetime} (hmap : σ α = β)
    (heq : LftEq Γ (some α) (some β)) (hfix : ∀ α' ≠ α, σ α' = α') {z : Atom}
    (hz : Seen (collapseNaming α β ρ) (Γ.substLifetimes σ) m U₀ z) : Seen ρ Γ m U₀ z := by
  rcases hz with hp | ⟨γ, hγ, rfl⟩
  · exact .inl hp
  · have hγ' := (mem_live_collapse hmap heq hfix).mp hγ
    exact .inr ⟨γ, hγ'.1, collapseNaming_of hγ'.2⟩

/-- `Reorg.eliminateLifetime` shrinks `Seen`. -/
theorem seen_elim_sub {z : Atom}
    (hz : Seen (elimNaming α ρ) (Γ.remove α) m U₀ z) : Seen ρ Γ m U₀ z := by
  rcases hz with hp | ⟨γ, hγ, rfl⟩
  · exact .inl hp
  · obtain ⟨hne, hγl⟩ := Finset.mem_erase.mp hγ
    exact .inr ⟨γ, hγl, elimNaming_of_ne hne⟩

/-- `Reorg.substLifetimes` preserves `Seen` identically. -/
theorem seen_substNaming_iff {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) {z : Atom} :
    Seen (BL.substNaming σ ρ) (Γ.substLifetimes σ) m U₀ z ↔ Seen ρ Γ m U₀ z := by
  constructor
  · rintro (hp | ⟨γ, hγ, rfl⟩)
    · exact .inl hp
    · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hγ
      exact .inr ⟨δ, hδ, substNaming_map hσ (some δ)⟩
  · rintro (hp | ⟨δ, hδ, rfl⟩)
    · exact .inl hp
    · exact .inr ⟨σ δ, Finset.mem_image_of_mem σ hδ, (substNaming_map hσ (some δ)).symm⟩

end View

/-! ### Killable hidden-atom closure (`killableFix`) and `w.hid` invariance helpers -/

/-- One step of the killable-hidden-atom closure: hidden atoms `a ∈ E` whose debts in `debts a` are
    all either dead in `w` or below some atom already in `S`. -/
noncomputable def killableStep (E : Finset Atom) (debts : Atom → Finset Slot) (w : World)
    (S : Finset Atom) : Finset Atom :=
  open Classical in
  E.filter fun a => ∀ s ∈ debts a, s.atom ∈ w.dead ∨ ∃ b ∈ S, w.le s.atom b

/-- The killable subset of `E`: least fixed point of `killableStep E debts w`. Independent of
    `(ρ, Γ, m, U₀)`, so it transfers unchanged across `View.closeAtKeep`. -/
noncomputable def killableFix (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) :
    Finset Atom :=
  (killableStep E debts w)^[E.card] ∅

section KillableFix

variable {E' S S₁ S₂ : Finset Atom} {debts' : Atom → Finset Slot} {w' : World}

theorem killableStep_subset (E : Finset Atom) (debts : Atom → Finset Slot) (w : World)
    (S : Finset Atom) : killableStep E debts w S ⊆ E := by
  classical
  exact Finset.filter_subset _ E

theorem killableStep_mono {E : Finset Atom} {debts : Atom → Finset Slot} {w : World}
    (h : S₁ ⊆ S₂) : killableStep E debts w S₁ ⊆ killableStep E debts w S₂ := by
  classical
  intro a ha
  obtain ⟨haE, hdeb⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haE, fun s hs =>
    (hdeb s hs).imp_right fun ⟨b, hb, hle⟩ => ⟨b, h hb, hle⟩⟩

private theorem killableStep_iter_sub_E (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) :
    ∀ n, (killableStep E debts w)^[n] ∅ ⊆ E
  | 0 => Finset.empty_subset E
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact killableStep_subset E debts w _

private theorem killableStep_iter_mono (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) :
    ∀ n, (killableStep E debts w)^[n] ∅ ⊆ (killableStep E debts w)^[n + 1] ∅
  | 0 => Finset.empty_subset _
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact killableStep_mono (killableStep_iter_mono E debts w n)

private theorem killableStep_iter_eq_of_fix {E : Finset Atom} {debts : Atom → Finset Slot} {w : World}
    {k : Nat} (hfix : (killableStep E debts w)^[k + 1] ∅ = (killableStep E debts w)^[k] ∅) :
    ∀ m, (killableStep E debts w)^[k + m] ∅ = (killableStep E debts w)^[k] ∅
  | 0 => rfl
  | m + 1 => by
      have h1 : k + (m + 1) = (k + m) + 1 := Nat.add_assoc k m 1
      rw [h1, Function.iterate_succ_apply', killableStep_iter_eq_of_fix hfix m]
      exact (Function.iterate_succ_apply' (killableStep E debts w) k ∅).symm.trans hfix

theorem killableFix_subset (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) :
    killableFix E debts w ⊆ E :=
  killableStep_iter_sub_E E debts w E.card

theorem killableFix_fixed (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) :
    killableStep E debts w (killableFix E debts w) = killableFix E debts w := by
  by_contra hne
  have hstrict : ∀ k ≤ E.card, (killableStep E debts w)^[k] ∅ ⊂ (killableStep E debts w)^[k + 1] ∅ := by
    intro k hk
    refine Finset.ssubset_iff_subset_ne.mpr ⟨killableStep_iter_mono E debts w k, fun heq => hne ?_⟩
    have hfix : (killableStep E debts w)^[k + 1] ∅ = (killableStep E debts w)^[k] ∅ := heq.symm
    have h1 := killableStep_iter_eq_of_fix hfix (E.card - k)
    have h2 := killableStep_iter_eq_of_fix hfix (E.card - k + 1)
    rw [Nat.add_sub_cancel' hk] at h1
    rw [show k + (E.card - k + 1) = E.card + 1 by omega] at h2
    unfold killableFix
    exact (Function.iterate_succ_apply' (killableStep E debts w) E.card ∅).symm.trans (h2.trans h1.symm)
  have hcard : ∀ k ≤ E.card + 1, k ≤ ((killableStep E debts w)^[k] ∅).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt := Finset.card_lt_card (hstrict k (Nat.le_of_succ_le_succ hk))
      have ih' := ih (Nat.le_of_succ_le hk)
      omega
  have hge := hcard (E.card + 1) le_rfl
  have hle := Finset.card_le_card (killableStep_iter_sub_E E debts w (E.card + 1))
  omega

theorem mem_killableFix_iff {E : Finset Atom} {debts : Atom → Finset Slot} {w : World} {a : Atom} :
    a ∈ killableFix E debts w ↔
      a ∈ E ∧ ∀ s ∈ debts a, s.atom ∈ w.dead ∨ ∃ b ∈ killableFix E debts w, w.le s.atom b := by
  classical
  conv_lhs => rw [← killableFix_fixed E debts w]
  exact Finset.mem_filter

theorem killableFix_ind {E : Finset Atom} {debts : Atom → Finset Slot} {w : World}
    {P : Atom → Prop}
    (hstep : ∀ a ∈ E, (∀ s ∈ debts a, s.atom ∈ w.dead ∨ ∃ b, P b ∧ w.le s.atom b) → P a) :
    ∀ a ∈ killableFix E debts w, P a := by
  have go : ∀ n, ∀ a ∈ (killableStep E debts w)^[n] ∅, P a := by
    intro n
    induction n with
    | zero => intro a ha; exact absurd ha (Finset.notMem_empty _)
    | succ n ih =>
      intro a ha
      rw [Function.iterate_succ_apply'] at ha
      classical
      obtain ⟨haE, hdeb⟩ := Finset.mem_filter.mp ha
      exact hstep a haE fun s hs => (hdeb s hs).imp_right fun ⟨b, hb, hle⟩ => ⟨b, ih b hb, hle⟩
  exact go E.card

theorem not_mem_killableFix_exists_debt {E : Finset Atom} {debts : Atom → Finset Slot} {w : World}
    {a : Atom} (haE : a ∈ E) (hanot : a ∉ killableFix E debts w) :
    ∃ s ∈ debts a, s.atom ∉ w.dead ∧ s.atom ∉ (w.setHid ↑(killableFix E debts w)).hid := by
  have hnot : ¬ ∀ s ∈ debts a, s.atom ∈ w.dead ∨ ∃ b ∈ killableFix E debts w, w.le s.atom b :=
    fun h => hanot (mem_killableFix_iff.mpr ⟨haE, h⟩)
  push Not at hnot
  obtain ⟨s, hs, hsd, hno⟩ := hnot
  exact ⟨s, hs, hsd, fun ⟨b, hb, hle⟩ => hno b hb hle⟩

@[simp] theorem killableFix_empty (debts : Atom → Finset Slot) (w : World) :
    killableFix ∅ debts w = ∅ := rfl

theorem killableFix_setHid (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) (T : Set Atom) :
    killableFix E debts (w.setHid T) = killableFix E debts w := rfl

theorem killableFix_congr_world {E : Finset Atom} {debts : Atom → Finset Slot} {w₁ w₂ : World}
    (hd : w₁.dead = w₂.dead)
    (hle : ∀ a ∈ E, ∀ s ∈ debts a, ∀ b ∈ E, w₁.le s.atom b ↔ w₂.le s.atom b) :
    killableFix E debts w₁ = killableFix E debts w₂ := by
  have hstep : ∀ S, S ⊆ E → killableStep E debts w₁ S = killableStep E debts w₂ S := by
    intro S hSE
    classical
    ext a
    simp only [killableStep, Finset.mem_filter, hd]
    exact and_congr_right fun haE => forall_congr' fun s => imp_congr_right fun hs =>
      or_congr_right (exists_congr fun b => and_congr_right fun hb => hle a haE s hs b (hSE hb))
  have go : ∀ n, (killableStep E debts w₁)^[n] ∅ = (killableStep E debts w₂)^[n] ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hstep _ (killableStep_iter_sub_E E debts w₂ n)]
  exact go E.card

theorem killableFix_mono_le_dead {E₁ E₂ : Finset Atom} {debts₁ debts₂ : Atom → Finset Slot}
    {w₁ w₂ : World} (hE : E₁ ⊆ E₂) (hdeb : ∀ a ∈ E₁, debts₂ a ⊆ debts₁ a) (hw : w₁ ≤ w₂) :
    killableFix E₁ debts₁ w₁ ⊆ killableFix E₂ debts₂ w₂ := fun a ha =>
  killableFix_ind (P := (· ∈ killableFix E₂ debts₂ w₂)) (fun b hb ih =>
    mem_killableFix_iff.mpr ⟨hE hb, fun s hs =>
      (ih s (hdeb b hb hs)).imp (fun hd => hw.2 hd) fun ⟨c, hc, hle⟩ => ⟨c, hc, hw.1 _ _ hle⟩⟩) a ha

theorem killableFix_kill_subset (E : Finset Atom) (debts : Atom → Finset Slot) (w : World) (K : Set Atom) :
    killableFix E debts w ⊆ killableFix E debts (w.kill K) :=
  killableFix_mono_le_dead Finset.Subset.rfl (fun _ _ => Finset.Subset.rfl) (w.le_kill K)

theorem killableFix_fold_subset {E A : Finset Atom} {debts : Atom → Finset Slot} {w : World}
    (hdisj : Disjoint E A) :
    killableFix E debts w ⊆
      killableFix (E ∪ A) (open Classical in fun a => if a ∈ A then ∅ else debts a) w := by
  classical
  refine killableFix_mono_le_dead Finset.subset_union_left (fun a ha => ?_) le_rfl
  simp [Finset.disjoint_left.mp hdisj ha]

theorem killableFix_fold_mem_right {E A : Finset Atom} {debts : Atom → Finset Slot} {w : World}
    {a : Atom} (ha : a ∈ A) :
    a ∈ killableFix (E ∪ A) (open Classical in fun x => if x ∈ A then ∅ else debts x) w := by
  classical
  exact mem_killableFix_iff.mpr ⟨Finset.mem_union_right _ ha, fun s hs => by simp [ha] at hs⟩

theorem killableFix_unfold_subset (E A : Finset Atom) (debts : Atom → Finset Slot) (w : World) :
    killableFix (E \ A) debts w ⊆ killableFix E debts w :=
  killableFix_mono_le_dead Finset.sdiff_subset (fun _ _ => Finset.Subset.rfl) le_rfl

/-- No live `Seen` atom lies in `(w.setHid ↑(killableFix E debts w)).hid` (discharges `clGo_openable`
    and `IslandsEx.hide_fold` / `tick_killX_ex` protected-atom checks). -/
theorem View.seen_not_mem_setHid_killableFix
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {x : Atom}
    (hx : Seen ρ Γ m U₀ x) (hxd : x ∉ w.dead) :
    x ∉ (w.setHid ↑(killableFix E debts w)).hid := by
  rintro ⟨a, ha, hxa⟩
  refine killableFix_ind (P := fun b => ∀ y, Seen ρ Γ m U₀ y → y ∉ w.dead → ¬ w.le y b) ?_ a ha x hx hxd hxa
  intro b hbE ih y hy hyd hyb
  rcases h.hiddenDebts b hbE y (h.seen_lt hy) hyd hyb with hby | hpj | ⟨s, hs, hys⟩
  · exact h.hiddenTop b hbE y hy hby
  · exact hpj y (.inl hy) hyd (w.le_refl y)
  · rcases ih s hs with hsd | ⟨c, hc, hsc⟩
    · exact hyd (w.dead_down hys hsd)
    · exact hc y hy hyd (w.le_trans hys hsc)

theorem View.live_not_mem_setHid_killableFix
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live) :
    ρ (some γ) ∉ (w.setHid ↑(killableFix E debts w)).hid :=
  h.seen_not_mem_setHid_killableFix (.inr ⟨γ, hγ, rfl⟩) (h.alive_name hγ)

/-- Any `a ∈ E` that lies in `(w.setHid ↑(killableFix E debts w)).hid` already belongs to `killableFix`
    (discharges the `setHid` closure premise of `IslandsEx.hide_fold`, `unhide`, `tick_killX_ex`). -/
theorem View.mem_killableFix_of_mem_setHid
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom} (haE : a ∈ E)
    (hmem : a ∈ (w.setHid ↑(killableFix E debts w)).hid) :
    a ∈ killableFix E debts w := by
  obtain ⟨b, hb, hab⟩ := hmem
  have go : ∀ n, ∀ b ∈ (killableStep E debts w)^[n] ∅,
      ∀ a ∈ E, w.le a b → a ∈ (killableStep E debts w)^[n] ∅ := by
    intro n
    induction n with
    | zero => intro b hb; exact absurd hb (Finset.notMem_empty _)
    | succ n ih =>
      intro b hb a haE hab
      have hb' := hb
      rw [Function.iterate_succ_apply'] at hb
      classical
      obtain ⟨hbE, hdeb⟩ := Finset.mem_filter.mp hb
      rcases h.hiddenDebts b hbE a (h.hiddenLt haE) (h.hiddenAlive haE) hab with hba | hpj | ⟨s, hs, has⟩
      · exact (h.hiddenAntisym a haE b hbE hab hba) ▸ hb'
      · exact (hpj a (.inr haE) (h.hiddenAlive haE) (w.le_refl a)).elim
      · rcases hdeb s hs with hsd | ⟨c, hc, hsc⟩
        · exact (h.hiddenAlive haE (w.dead_down has hsd)).elim
        · exact killableStep_iter_mono E debts w n (ih c hc a haE (w.le_trans has hsc))
  exact go E.card b hb a haE hab

theorem View.killableFix_addConstraint
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom} (hβ : β ∈ Γ.live) :
    killableFix E debts (w.constrain a (ρ (some β))) = killableFix E debts w := by
  have hβd := h.alive_name hβ
  have hwd : (w.constrain a (ρ (some β))).dead = w.dead := w.constrain_dead hβd
  have hβ_not_hid := h.live_not_mem_setHid_killableFix hβ
  refine Finset.Subset.antisymm ?_
    (killableFix_mono_le_dead Finset.Subset.rfl (fun _ _ => Finset.Subset.rfl) (w.le_constrain _ hβd))
  intro x hx
  refine killableFix_ind (P := (· ∈ killableFix E debts w)) (fun b hbE ih => ?_) x hx
  refine mem_killableFix_iff.mpr ⟨hbE, fun s hs => ?_⟩
  rcases ih s hs with hsd | ⟨c, hc, hle⟩
  · rw [hwd] at hsd; exact .inl hsd
  · rcases hle with hle₀ | ⟨-, hβc⟩
    · exact .inr ⟨c, hc, hle₀⟩
    · exact (hβ_not_hid ⟨c, hc, hβc⟩).elim

theorem View.hidSet_addConstraint
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {a : Atom} (hβ : β ∈ Γ.live) :
    ((w.constrain a (ρ (some β))).setHid
        ↑(killableFix E debts (w.constrain a (ρ (some β))))).hid =
      (w.setHid ↑(killableFix E debts w)).hid := by
  rw [h.killableFix_addConstraint hβ]
  have hβ_not_hid := h.live_not_mem_setHid_killableFix hβ
  ext x
  constructor
  · rintro ⟨b, hb, hle | ⟨-, hβb⟩⟩
    · exact ⟨b, hb, hle⟩
    · exact (hβ_not_hid ⟨b, hb, hβb⟩).elim
  · rintro ⟨b, hb, hle⟩
    exact ⟨b, hb, .inl hle⟩

theorem View.killableFix_forgetMutBorrow
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {β : Lifetime}
    (hβ : β ∈ Γ.live) {s_b : Slot} (hsb : s_b.atom = ρ (some β)) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅) (hβH : β ∉ H)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {ats : List Atom} (hats : ∀ x, x ∈ ats ↔ x ∈ H.image (fun γ => ρ (some γ))) :
    killableFix (E ∪ H.image (fun γ => ρ (some γ)))
        (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then {s_b} else debts a)
        (w.below (ρ (some β)) ats) =
      killableFix E debts w := by
  classical
  set A : Finset Atom := H.image (fun γ => ρ (some γ))
  have hok := h.fold_atoms_ok hH hfr
  have hdisj : Disjoint E A := hok.2.1
  have hnotge : ∀ a ∈ ats, ¬ w.le a (ρ (some β)) := fun a ha => by
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ((hats a).mp ha)
    intro hle
    have h1 := h.fold hH hfr hnc
    have hβ' : β ∈ (Γ.kill H).live := (kill_isolated_live hnc) ▸ Finset.mem_sdiff.mpr ⟨hβ, hβH⟩
    exact h1.hiddenTop _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγH)) _
      (.inr ⟨β, hβ', (hideNaming_of_not_mem hβH).symm⟩) hle
  have hwd : (w.below (ρ (some β)) ats).dead = w.dead :=
    World.below_dead fun a ha => hok.2.2 a ((hats a).mp ha)
  have hle_iff : ∀ {x y}, (w.below (ρ (some β)) ats).le x y ↔
      w.le x y ∨ (w.le x (ρ (some β)) ∧ ∃ a ∈ ats, w.le a y) :=
    fun {x y} => World.below_le_iff_of_not_ge hnotge
  have hβ_not_hid := h.live_not_mem_setHid_killableFix hβ
  have hA_not_hid : ∀ a ∈ A, a ∉ (w.setHid ↑(killableFix E debts w)).hid := fun a ha => by
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
    exact h.live_not_mem_setHid_killableFix (hH hγH)
  have hw_le : w ≤ w.below (ρ (some β)) ats := ⟨fun _ _ => World.le_below, by rw [hwd]⟩
  refine Finset.Subset.antisymm ?_
    (killableFix_mono_le_dead Finset.subset_union_left (fun a ha => by
      simp [Finset.disjoint_left.mp hdisj ha]) hw_le)
  intro a ha
  refine killableFix_ind (P := (· ∈ killableFix E debts w)) (fun b hb ih => ?_) a ha
  rcases Finset.mem_union.mp hb with hbE | hbA
  · have hbNotA : b ∉ A := Finset.disjoint_left.mp hdisj hbE
    refine mem_killableFix_iff.mpr ⟨hbE, fun s hs => ?_⟩
    rcases ih s (by simp [hbNotA, hs]) with hsd | ⟨c, hc, hle⟩
    · rw [hwd] at hsd; exact .inl hsd
    · rcases hle_iff.mp hle with hle₀ | ⟨-, a', ha', ha'c⟩
      · exact .inr ⟨c, hc, hle₀⟩
      · exact (hA_not_hid a' ((hats a').mp ha') ⟨c, hc, ha'c⟩).elim
  · rcases ih s_b (by simp [hbA]) with hsd | ⟨c, hc, hle⟩
    · rw [hwd, hsb] at hsd; exact (h.alive_name hβ hsd).elim
    · rw [hsb] at hle
      rcases hle_iff.mp hle with hle₀ | ⟨-, a', ha', ha'c⟩
      · exact (hβ_not_hid ⟨c, hc, hle₀⟩).elim
      · exact (hA_not_hid a' ((hats a').mp ha') ⟨c, hc, ha'c⟩).elim

theorem View.hidSet_forgetMutBorrow
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {β : Lifetime}
    (hβ : β ∈ Γ.live) {s_b : Slot} (hsb : s_b.atom = ρ (some β)) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅) (hβH : β ∉ H)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {ats : List Atom} (hats : ∀ x, x ∈ ats ↔ x ∈ H.image (fun γ => ρ (some γ))) :
    ((w.below (ρ (some β)) ats).setHid
        ↑(killableFix (E ∪ H.image (fun γ => ρ (some γ)))
          (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then {s_b} else debts a)
          (w.below (ρ (some β)) ats))).hid =
      (w.setHid ↑(killableFix E debts w)).hid := by
  rw [h.killableFix_forgetMutBorrow hβ hsb hH hfr hβH hnc hats]
  have hnotge : ∀ a ∈ ats, ¬ w.le a (ρ (some β)) := fun a ha => by
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ((hats a).mp ha)
    intro hle
    have h1 := h.fold hH hfr hnc
    have hβ' : β ∈ (Γ.kill H).live := (kill_isolated_live hnc) ▸ Finset.mem_sdiff.mpr ⟨hβ, hβH⟩
    exact h1.hiddenTop _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγH)) _
      (.inr ⟨β, hβ', (hideNaming_of_not_mem hβH).symm⟩) hle
  have hA_not_hid : ∀ a ∈ ats, a ∉ (w.setHid ↑(killableFix E debts w)).hid := fun a ha => by
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ((hats a).mp ha)
    exact h.live_not_mem_setHid_killableFix (hH hγH)
  ext x
  constructor
  · rintro ⟨a, ha, hle⟩
    rcases (World.below_le_iff_of_not_ge hnotge).mp hle with hle₀ | ⟨-, a', ha', ha'a⟩
    · exact ⟨a, ha, hle₀⟩
    · exact (hA_not_hid a' ha' ⟨a, ha, ha'a⟩).elim
  · rintro ⟨a, ha, hle⟩
    exact ⟨a, ha, World.le_below hle⟩

private theorem exists_min_nat {S : Finset Atom} (f : Atom → Nat) (hne : S.Nonempty) :
    ∃ b ∈ S, ∀ c ∈ S, f b ≤ f c := by
  have go : ∀ n, ∀ a ∈ S, f a ≤ n → ∃ b ∈ S, ∀ c ∈ S, f b ≤ f c := by
    intro n
    induction n with
    | zero =>
      intro a ha hfa
      exact ⟨a, ha, fun _ _ => Nat.le_trans hfa (Nat.zero_le _)⟩
    | succ n ih =>
      intro a ha hfa
      by_cases hex : ∃ c ∈ S, f c ≤ n
      · obtain ⟨c, hc, hfc⟩ := hex
        exact ih c hc hfc
      · refine ⟨a, ha, fun c hc => ?_⟩
        by_contra hlt
        exact hex ⟨c, hc, by omega⟩
  obtain ⟨a, ha⟩ := hne
  exact go (f a) a ha le_rfl

/-- Every hidden atom `a ∈ E` outside `killableFix E debts w` lies above a live, unsealed debt atom
    `s.atom ∉ E` (discharges `IslandsEx.open_frame` premise 4 cleanly for all scenarios). -/
theorem View.not_mem_killableFix_exists_unsealed_debt
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {a : Atom} (haE : a ∈ E) (hanot : a ∉ killableFix E debts w) :
    ∃ b ∈ E, w.le b a ∧ ∃ s ∈ debts b,
      s.atom < hi ∧ s.atom ∉ w.dead ∧ s.atom ∉ E ∧
      s.atom ∉ (w.setHid ↑(killableFix E debts w)).hid ∧ w.le s.atom a := by
  classical
  let S : Finset Atom := E.filter fun b => b ∉ killableFix E debts w ∧ w.le b a
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨haE, hanot, w.le_refl a⟩
  obtain ⟨b, hbS, hbMin⟩ :=
    exists_min_nat (fun c => (E.filter fun d => w.le d c).card) ⟨a, haS⟩
  obtain ⟨hbE, hbNot, hba⟩ := Finset.mem_filter.mp hbS
  obtain ⟨s, hs, hsd, hsNotHid⟩ := not_mem_killableFix_exists_debt hbE hbNot
  obtain ⟨hslt, hsb, hnbs⟩ := h.debtsOk b hbE s hs
  have hsNotE : s.atom ∉ E := by
    intro hsE
    have hsNotFix : s.atom ∉ killableFix E debts w := fun hsFix =>
      hsNotHid ⟨s.atom, hsFix, w.le_refl _⟩
    have hsS : s.atom ∈ S := Finset.mem_filter.mpr ⟨hsE, hsNotFix, w.le_trans hsb hba⟩
    have hssub : (E.filter fun d => w.le d s.atom) ⊂ (E.filter fun d => w.le d b) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => ?_, fun heq => ?_⟩
      · obtain ⟨hdE, hds⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨hdE, w.le_trans hds hsb⟩
      · have hbIn : b ∈ E.filter fun d => w.le d b := Finset.mem_filter.mpr ⟨hbE, w.le_refl b⟩
        rw [← heq] at hbIn
        exact hnbs (Finset.mem_filter.mp hbIn).2
    exact absurd (Finset.card_lt_card hssub) (not_lt.mpr (hbMin s.atom hsS))
  exact ⟨b, hbE, hba, s, hs, hslt, hsd, hsNotE, hsNotHid, w.le_trans hsb hba⟩

end KillableFix

/-- The naming of a callee: its lifetimes name the atoms of the actual lifetimes, every other name the
    empty lifetime. -/
noncomputable def callNaming {A : Type} (ρ : Option Lifetime → A) (act : Lifetime → Lifetime) (L : Finset Lifetime) :
    Option Lifetime → A :=
  open Classical in fun
  | some α => if α ∈ L then ρ (some (act α)) else ρ none
  | none => ρ none

end BorrowCheck.BL
