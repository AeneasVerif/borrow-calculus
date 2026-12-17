module

public import BorrowCheck.BL.Typing.Sim

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A lifetime context as a view of the world, inside a frame. The frame is every atom made before an
    entry level `m`, with the order and the deaths of the entry world `w₀`; the interface names `I` are
    frozen and name frame atoms; the other live names are atoms made since. On the atoms it speaks of,
    the world's order is reachability in ONE graph: the entry order between frame atoms and the
    context's order between live names. At top level the frame is empty. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC

variable {ρ ρ' : Option Lifetime → Atom} {Γ Γ' : LftCtx} {I : Finset Lifetime} {w₀ w : World} {m hi : Nat}
  {Α : Finset Lifetime} {α β : Lifetime}

/-- An atom the view speaks of: a frame atom, or the atom of a live name. -/
def Seen (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (x : Atom) : Prop :=
  x < m ∨ ∃ α ∈ Γ.live, x = ρ (some α)

/-- An edge of the glued graph. -/
def Edge (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (w₀ : World) (x y : Atom) : Prop :=
  (x < m ∧ y < m ∧ w₀.le x y) ∨
    ∃ α ∈ Γ.live, ∃ β ∈ Γ.live, x = ρ (some α) ∧ y = ρ (some β) ∧ LftLe Γ (some α) (some β)

/-- What a new atom may stand for: an old atom still alive, or the atom of a live name. -/
def Anchor (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (w : World) (x : Atom) : Prop :=
  (x < m ∧ x ∉ w.dead) ∨ ∃ β ∈ Γ.live, x = ρ (some β)

/-- JunkAt: an atom below which the view sees nothing alive (the bracket atom of a call at atoms, left alive). -/
def JunkAt (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (w : World) (z : Atom) : Prop :=
  ∀ x, Seen ρ Γ m x → x ∉ w.dead → w.le x z → False

structure View (ρ : Option Lifetime → Atom) (Γ : LftCtx) (I : Finset Lifetime) (w₀ : World) (m hi : Nat)
    (w : World) : Prop where
  level : m ≤ hi
  iface : ∀ α ∈ I, α ∈ Γ.frozen ∧ ρ (some α) < m
  loc : ∀ α ∈ Γ.live, α ∉ I → m ≤ ρ (some α) ∧ ρ (some α) < hi
  inj : ∀ {α β}, α ∈ Γ.live → β ∈ Γ.live → α ∉ I → ρ (some α) = ρ (some β) → α = β
  dead : ∀ α, ρ α ∈ w.dead ↔ LftDead Γ α
  old : ∀ x, x < m → (x ∈ w.dead ↔ x ∈ w₀.dead)
  le : ∀ {x y}, Seen ρ Γ m x → Seen ρ Γ m y → x ∉ w.dead →
    (w.le x y ↔ Relation.ReflTransGen (Edge ρ Γ m w₀) x y)
  named : ∀ {z y}, z ∉ w.dead → w.le z y → Seen ρ Γ m y →
    z < m ∨ (z < hi ∧ ((∃ x, Anchor ρ Γ m w x ∧ w.le z x ∧ w.le x z) ∨ JunkAt ρ Γ m w z))
  above : ∀ z, hi ≤ z → w.Fresh z

open Relation

section Graph
variable {x y z : Atom}

theorem rtg_mono {r s : Atom → Atom → Prop} (h : ∀ a b, r a b → s a b) (p : ReflTransGen r x y) :
    ReflTransGen s x y :=
  p.lift id h

theorem Edge.seen (e : Edge ρ Γ m w₀ x y) : Seen ρ Γ m x ∧ Seen ρ Γ m y := by
  rcases e with ⟨hx, hy, _⟩ | ⟨α, hα, β, hβ, rfl, rfl, _⟩
  exacts [⟨.inl hx, .inl hy⟩, ⟨.inr ⟨α, hα, rfl⟩, .inr ⟨β, hβ, rfl⟩⟩]

theorem Seen.of_rtg (hx : Seen ρ Γ m x) (p : ReflTransGen (Edge ρ Γ m w₀) x y) : Seen ρ Γ m y := by
  induction p with
  | refl => exact hx
  | tail _ e _ => exact e.seen.2

theorem rtg_or_via {E E' : Atom → Atom → Prop} {a b : Atom} (hE : ∀ x y, E x y → E' x y) (hab : E' a b)
    (h' : ∀ x y, E' x y → E x y ∨ (ReflTransGen E x a ∧ ReflTransGen E b y)) :
    ReflTransGen E' x y ↔ ReflTransGen E x y ∨ (ReflTransGen E x a ∧ ReflTransGen E b y) := by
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
    exacts [rtg_mono hE p, ((rtg_mono hE p).tail hab).trans (rtg_mono hE q)]

theorem rtg_to_isolated {E : Atom → Atom → Prop} {a : Atom} (hEa : ∀ x y, E x y → x ≠ a ∧ y ≠ a)
    (p : ReflTransGen E x a) : x = a := by
  induction p with
  | refl => rfl
  | tail _ e _ => exact ((hEa _ _ e).2 rfl).elim

theorem rtg_from_isolated {E : Atom → Atom → Prop} {a : Atom} (hEa : ∀ x y, E x y → x ≠ a ∧ y ≠ a)
    (p : ReflTransGen E a y) : y = a := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ((hEa _ _ e).1 ih).elim

theorem rtg_loop {E E' : Atom → Atom → Prop} {a : Atom} (hE' : ∀ x y, E' x y ↔ E x y ∨ (x = a ∧ y = a))
    (hEa : ∀ x y, E x y → x ≠ a ∧ y ≠ a) :
    ReflTransGen E' x y ↔ ReflTransGen E x y ∨ (x = a ∧ y = a) := by
  refine ⟨fun p => ?_, ?_⟩
  · induction p with
    | refl => exact .inl .refl
    | tail _ e ih =>
      rcases (hE' _ _).mp e with e | ⟨rfl, rfl⟩
      · rcases ih with ih | ⟨-, hz⟩
        exacts [.inl (ih.tail e), ((hEa _ _ e).1 hz).elim]
      · rcases ih with ih | ⟨hx, -⟩
        exacts [.inr ⟨rtg_to_isolated hEa ih, rfl⟩, .inr ⟨hx, rfl⟩]
  · rintro (p | ⟨rfl, rfl⟩)
    exacts [rtg_mono (fun x y e => (hE' x y).mpr (.inl e)) p, .refl]

end Graph

namespace View
variable {x y z : Atom}

theorem name_lt (h : View ρ Γ I w₀ m hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live) : ρ (some γ) < hi := by
  by_cases hI : γ ∈ I
  · exact lt_of_lt_of_le (h.iface γ hI).2 h.level
  · exact (h.loc γ hγ hI).2

theorem seen_lt (h : View ρ Γ I w₀ m hi w) (hx : Seen ρ Γ m x) : x < hi := by
  rcases hx with hx | ⟨γ, hγ, rfl⟩
  exacts [lt_of_lt_of_le hx h.level, h.name_lt hγ]

theorem dead_lt (h : View ρ Γ I w₀ m hi w) (hx : x ∈ w.dead) : x < hi := by
  by_contra k
  exact (h.above x (not_lt.mp k)).1 hx

theorem naming_lt (h : View ρ Γ I w₀ m hi w) (a : Option Lifetime) : ρ a < hi := by
  by_cases hd : LftDead Γ a
  · exact h.dead_lt ((h.dead a).mpr hd)
  obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
  exact h.name_lt hγ

theorem alive_name (h : View ρ Γ I w₀ m hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live) : ρ (some γ) ∉ w.dead :=
  fun k => ((h.dead _).mp k).not_live hγ

theorem le_of_rtg (h : View ρ Γ I w₀ m hi w) (hx : Seen ρ Γ m x) (hxd : x ∉ w.dead)
    (p : ReflTransGen (Edge ρ Γ m w₀) x y) : w.le x y :=
  (h.le hx (hx.of_rtg p) hxd).mpr p

theorem le_name (h : View ρ Γ I w₀ m hi w) {γ δ : Lifetime} (hγ : γ ∈ Γ.live)
    (hl : LftLe Γ (some γ) (some δ)) : w.le (ρ (some γ)) (ρ (some δ)) := by
  obtain ⟨δ', e, hδ⟩ := hl.live_right γ rfl hγ
  obtain rfl : δ = δ' := Option.some_inj.mp e
  exact h.le_of_rtg (.inr ⟨γ, hγ, rfl⟩) (h.alive_name hγ) (.single (.inr ⟨γ, hγ, δ, hδ, rfl, rfl, hl⟩))

/-- A path into the atom of a local name comes from a name below it, or passes an interface name below it. -/
theorem path_local (h : View ρ Γ I w₀ m hi w) {γ : Lifetime} (hγ : γ ∈ Γ.live)
    (p : ReflTransGen (Edge ρ Γ m w₀) x (ρ (some γ))) :
    (∃ δ ∈ Γ.live, x = ρ (some δ) ∧ LftLe Γ (some δ) (some γ)) ∨ ∃ φ ∈ I, LftLe Γ (some φ) (some γ) := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact .inl ⟨γ, hγ, rfl, .reflOld rfl⟩
  | head e _ ih =>
    rcases ih with ⟨δ, hδ, rfl, k⟩ | hφ
    · by_cases hδI : δ ∈ I
      · exact .inr ⟨δ, hδI, k⟩
      rcases e with ⟨-, hy, -⟩ | ⟨ε, hε, ζ, hζ, rfl, e, k'⟩
      · exact absurd hy (not_lt.mpr (h.loc δ hδ hδI).1)
      · cases h.inj hδ hζ hδI e
        exact .inl ⟨ε, hε, rfl, .trans k' k⟩
    · exact .inr hφ

theorem iface_not_killed (h : View ρ Γ I w₀ m hi w) (hno : NoOutliveFrozen Γ Α) {φ : Lifetime}
    (hφ : φ ∈ I) : ¬ ∃ k ∈ Α, LftLe Γ (some φ) (some k) := by
  have := hno φ (h.iface φ hφ).1
  simp only [LftLive, LftCtx.kill, Finset.mem_filter] at this
  exact this.2

/-- What is alive below a killed name is the atom of a killed local name. -/
theorem below_killed (h : View ρ Γ I w₀ m hi w) (hno : NoOutliveFrozen Γ Α) {γ : Lifetime}
    (hγ : γ ∈ Γ.live) (hk : ∃ k ∈ Α, LftLe Γ (some γ) (some k)) (hx : Seen ρ Γ m x) (hxd : x ∉ w.dead)
    (hle : w.le x (ρ (some γ))) :
    ∃ δ ∈ Γ.live, δ ∉ I ∧ x = ρ (some δ) ∧ ∃ k ∈ Α, LftLe Γ (some δ) (some k) := by
  obtain ⟨κ, hκ, k'⟩ := hk
  rcases h.path_local hγ ((h.le hx (.inr ⟨γ, hγ, rfl⟩) hxd).mp hle) with ⟨δ, hδ, rfl, k⟩ | ⟨φ, hφ, k⟩
  · exact ⟨δ, hδ, fun hI => h.iface_not_killed hno hI ⟨κ, hκ, k.trans k'⟩, rfl, κ, hκ, k.trans k'⟩
  · exact (h.iface_not_killed hno hφ ⟨κ, hκ, k.trans k'⟩).elim

theorem transfer (h : View ρ Γ I w₀ m hi w)
    (hiface : ∀ α ∈ I, α ∈ Γ'.frozen ∧ ρ' (some α) < m)
    (hloc : ∀ α ∈ Γ'.live, α ∉ I → m ≤ ρ' (some α) ∧ ρ' (some α) < hi)
    (hinj : ∀ {α β}, α ∈ Γ'.live → β ∈ Γ'.live → α ∉ I → ρ' (some α) = ρ' (some β) → α = β)
    (hdead : ∀ α, ρ' α ∈ w.dead ↔ LftDead Γ' α)
    (hS : ∀ {x}, Seen ρ' Γ' m x → Seen ρ Γ m x)
    (hE : ∀ {x y}, Edge ρ' Γ' m w₀ x y → Edge ρ Γ m w₀ x y)
    (hback : ∀ {x y}, Seen ρ' Γ' m x → Seen ρ' Γ' m y → x ∉ w.dead →
      ReflTransGen (Edge ρ Γ m w₀) x y → ReflTransGen (Edge ρ' Γ' m w₀) x y)
    (hn : ∀ {z β}, β ∈ Γ.live → z ∉ w.dead → w.le z (ρ (some β)) → w.le (ρ (some β)) z →
      ∃ β' ∈ Γ'.live, w.le z (ρ' (some β')) ∧ w.le (ρ' (some β')) z) :
    View ρ' Γ' I w₀ m hi w :=
  ⟨h.level, hiface, hloc, hinj, hdead, h.old,
    fun hx hy hxd => ⟨fun k => hback hx hy hxd ((h.le (hS hx) (hS hy) hxd).mp k),
      fun p => (h.le (hS hx) (hS hy) hxd).mpr (rtg_mono (fun _ _ => hE) p)⟩,
    fun hz hle hy => (h.named hz hle (hS hy)).imp_right fun ⟨hz', k⟩ => ⟨hz', by
      rcases k with ⟨x, hx | ⟨β, hβ, rfl⟩, k₁, k₂⟩ | hj
      · exact .inl ⟨x, .inl hx, k₁, k₂⟩
      · obtain ⟨β', hβ', k₁', k₂'⟩ := hn hβ hz k₁ k₂
        exact .inl ⟨_, .inr ⟨β', hβ', rfl⟩, k₁', k₂'⟩
      · exact .inr fun x hx hxd k => hj x (hS hx) hxd k⟩,
    h.above⟩

theorem congr (h : View ρ Γ I w₀ m hi w) (hl : Γ.live = Γ'.live) (hf : ∀ α ∈ I, α ∈ Γ'.frozen)
    (hle : ∀ {α β}, α ∈ Γ.live → β ∈ Γ.live → (LftLe Γ (some α) (some β) ↔ LftLe Γ' (some α) (some β))) :
    View ρ Γ' I w₀ m hi w := by
  have hE : ∀ {x y}, Edge ρ Γ m w₀ x y → Edge ρ Γ' m w₀ x y := by
    rintro x y (fr | ⟨α, hα, β, hβ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨α, hl ▸ hα, β, hl ▸ hβ, rfl, rfl, (hle hα hβ).mp k⟩]
  refine h.transfer (fun α hα => ⟨hf α hα, (h.iface α hα).2⟩)
    (fun α hα => h.loc α (hl ▸ hα)) (fun hα hβ => h.inj (hl ▸ hα) (hl ▸ hβ))
    (fun a => (h.dead a).trans (lftDead_congr hl)) ?_ ?_ (fun _ _ _ p => rtg_mono (fun _ _ => hE) p)
    fun hβ _ k₁ k₂ => ⟨_, hl ▸ hβ, k₁, k₂⟩
  · rintro x (hx | ⟨α, hα, rfl⟩)
    exacts [.inl hx, .inr ⟨α, hl ▸ hα, rfl⟩]
  · rintro x y (fr | ⟨α, hα, β, hβ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨α, hl ▸ hα, β, hl ▸ hβ, rfl, rfl, (hle (hl ▸ hα) (hl ▸ hβ)).mpr k⟩]

theorem models {ρ : Option Lifetime → CAtom} (h : View (catom ∘ ρ) Γ I w₀ m hi w) : FromBC.Models ρ Γ w := by
  refine ⟨fun {a b} hl v hv hb => ?_, fun hd => World.dead_iff.mpr ((h.dead _).mpr hd)⟩
  rw [World.dead_iff] at hb ⊢
  by_cases hd : LftDead Γ a
  · exact hv.2 ((h.dead _).mpr hd)
  obtain ⟨a, rfl, ha⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
  obtain ⟨b, rfl, hb'⟩ := hl.live_right a rfl ha
  exact v.dead_down (hv.1 _ _ (h.le_name ha hl)) hb

theorem equiv (h : View ρ Γ I w₀ m hi w) (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) :
    View ρ Γ' I w₀ m hi w :=
  h.congr (Finset.ext fun a => ⟨h₁.1 a, h₂.1 a⟩) (fun α hα => h₁.2.1 α (h.iface α hα).1)
    fun _ _ => ⟨h₁.2.2 _ _, h₂.2.2 _ _⟩

theorem of_le {Γ₁ : LftCtx} (h : View ρ Γ₁ I w₀ m hi w) (hle : Γ.Le Γ') (hl : Γ₁.live = Γ.live)
    (hf : ∀ α ∈ Γ₁.frozen, α ∈ Γ'.frozen)
    (hc : ∀ c, c ∈ Γ₁.constraints ↔ c ∈ Γ.constraints ∨ c ∈ Γ'.constraints) : View ρ Γ' I w₀ m hi w := by
  have hl' : Γ₁.live = Γ'.live := hl.trans (le_live_eq hle).symm
  refine h.congr hl' (fun α hα => hf α (h.iface α hα).1) fun {α β} hα _ =>
    ⟨fun k => lftLe_of_constraints hl' (fun c hc' => ?_) k,
      fun k => lftLe_of_live (fun c k => (hc c).mpr (.inr k)) k (show α ∈ Γ'.live from hl' ▸ hα)⟩
  rcases (hc c).mp hc' with k | k
  exacts [hle.2.2 _ _ (.assum k), .assum k]

/-- Ending `Α`: the atoms of the killed names die with everything below them (junk included); no frame atom
    dies. -/
theorem kill (h : View ρ Γ I w₀ m hi w) (hno : NoOutliveFrozen Γ Α) :
    View ρ (Γ.kill Α) I w₀ m hi (w.kill {x | x ∈ killed ρ Γ Α}) := by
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
  have hS : ∀ {x}, Seen ρ (Γ.kill Α) m x → Seen ρ Γ m x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    exacts [.inl hx, .inr ⟨γ, (hlive.mp hγ).1, rfl⟩]
  have hOldK : ∀ x, x < m → (x ∈ w'.dead ↔ x ∈ w.dead) := fun x hx => by
    rw [hd]
    refine ⟨fun k => k.elim id fun ⟨a, ha, k₁⟩ => ?_, .inl⟩
    by_contra hxd
    obtain ⟨δ, hδ, hk, rfl⟩ := mem_killed.mp ha
    obtain ⟨ε, hε, hεI, rfl, -⟩ := h.below_killed hno hδ hk (.inl hx) hxd k₁
    exact absurd hx (not_lt.mpr (h.loc ε hε hεI).1)
  refine ⟨h.level, fun γ hγ => ⟨by
      simp only [LftCtx.kill, Finset.mem_filter]; exact ⟨(h.iface γ hγ).1, h.iface_not_killed hno hγ⟩,
      (h.iface γ hγ).2⟩, fun γ hγ => h.loc γ (hlive.mp hγ).1,
    fun hγ hδ => h.inj (hlive.mp hγ).1 (hlive.mp hδ).1, hdeadK,
    fun x hx => (hOldK x hx).trans (h.old x hx), fun {x y} hx hy hxd => ?_, fun {z y} hz hle hy => ?_,
    fun z hz => ?_⟩
  · have hxd₀ : x ∉ w.dead := fun k => hxd (hw.2 k)
    change w.le x y ↔ _
    rw [h.le (hS hx) (hS hy) hxd₀]
    have hfw : ∀ {y}, ReflTransGen (Edge ρ Γ m w₀) x y → y ∉ w'.dead := fun p hy' =>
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
  · have hz₀ : z ∉ w.dead := fun k => hz (hw.2 k)
    change w.le z y at hle
    rcases h.named hz₀ hle (hS hy) with hzm | ⟨hzh, ⟨x, hx, k₁, k₂⟩ | hj⟩
    · exact .inl hzm
    · have hxd : x ∉ w'.dead := fun k => hz (w'.dead_down (hw.1 _ _ k₁) k)
      refine .inr ⟨hzh, .inl ⟨x, ?_, k₁, k₂⟩⟩
      rcases hx with ⟨hxm, -⟩ | ⟨β, hβ, rfl⟩
      · exact .inl ⟨hxm, hxd⟩
      · exact .inr ⟨β, hname hβ hxd, rfl⟩
    · exact .inr ⟨hzh, .inr fun x hx hxd k => hj x (hS hx) (fun k' => hxd (hw.2 k')) k⟩
  · have hf := h.above z hz
    refine ⟨fun k => ?_, fun b k => hf.2 b k⟩
    rcases (hd z).mp k with k | ⟨a, ha, k⟩
    · exact hf.1 k
    · obtain ⟨δ, hδ, -, rfl⟩ := mem_killed.mp ha
      exact absurd (hf.2 _ (.inl k) ▸ h.name_lt hδ) (not_lt.mpr hz)

theorem addConstraint (h : View ρ Γ I w₀ m hi w) (hα : α ∈ Γ.live) (hβ : β ∈ Γ.live) :
    View ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) I w₀ m hi (w.constrain (ρ (some α)) (ρ (some β))) := by
  have hβd := h.alive_name hβ
  have hwd : (w.constrain (ρ (some α)) (ρ (some β))).dead = w.dead := w.constrain_dead hβd
  have hEE : ∀ x y, Edge ρ Γ m w₀ x y → Edge ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) m w₀ x y := by
    rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨γ, hγ, δ, hδ, rfl, rfl, lftLe_of_live (Finset.subset_insert _ _) k hγ⟩]
  have hab : Edge ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) m w₀ (ρ (some α)) (ρ (some β)) :=
    .inr ⟨α, hα, β, hβ, rfl, rfl, .assum (Finset.mem_insert_self _ _)⟩
  have h' : ∀ x y, Edge ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) m w₀ x y → Edge ρ Γ m w₀ x y ∨
      (ReflTransGen (Edge ρ Γ m w₀) x (ρ (some α)) ∧ ReflTransGen (Edge ρ Γ m w₀) (ρ (some β)) y) := by
    rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    · exact .inl (.inl fr)
    rcases (lftLe_addConstraint_iff (Γ := Γ) hγ).mp k with k | ⟨k₁, k₂⟩
    · exact .inl (.inr ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    · exact .inr ⟨.single (.inr ⟨γ, hγ, α, hα, rfl, rfl, k₁⟩), .single (.inr ⟨β, hβ, δ, hδ, rfl, rfl, k₂⟩)⟩
  refine ⟨h.level, h.iface, h.loc, h.inj, fun a => ?_, fun x hx => ?_, fun {x y} hx hy hxd => ?_,
    fun {z y} hz hle hy => ?_, fun z hz => ?_⟩
  · rw [hwd]
    exact (h.dead a).trans (lftDead_congr (Γ := Γ) (Γ' := Γ.addConstraint ⟨α, β⟩ hα hβ) rfl)
  · rw [hwd]; exact h.old x hx
  · rw [hwd] at hxd
    change (w.le x y ∨ (w.le x (ρ (some α)) ∧ w.le (ρ (some β)) y)) ↔ _
    rw [rtg_or_via hEE hab h', h.le hx hy hxd, h.le hx (.inr ⟨α, hα, rfl⟩) hxd,
      h.le (.inr ⟨β, hβ, rfl⟩) hy hβd]
  · rw [hwd] at hz
    have H : z < m ∨ (z < hi ∧ ((∃ x, Anchor ρ Γ m w x ∧ w.le z x ∧ w.le x z) ∨ JunkAt ρ Γ m w z)) := by
      rcases hle with k | ⟨k, -⟩
      exacts [h.named hz k hy, h.named hz k (.inr ⟨α, hα, rfl⟩)]
    refine H.imp_right fun ⟨hz', k⟩ => ⟨hz', ?_⟩
    rcases k with ⟨x, hx, k₁, k₂⟩ | hj
    · refine .inl ⟨x, ?_, .inl k₁, .inl k₂⟩
      rcases hx with ⟨hxm, hxd⟩ | hn
      exacts [.inl ⟨hxm, by rw [hwd]; exact hxd⟩, .inr hn]
    · refine .inr fun x hx hxd k => ?_
      rw [hwd] at hxd
      rcases k with k | ⟨-, k⟩
      · exact hj x hx hxd k
      · exact hj _ (.inr ⟨β, hβ, rfl⟩) hβd k
  · have hf := h.above z hz
    refine ⟨by rw [hwd]; exact hf.1, fun b k => ?_⟩
    rcases k with (k | ⟨k, -⟩) | (k | ⟨-, k⟩)
    · exact hf.2 b (.inl k)
    · exact absurd (hf.2 _ (.inl k) ▸ h.name_lt hα) (not_lt.mpr hz)
    · exact hf.2 b (.inr k)
    · exact absurd (hf.2 _ (.inr k) ▸ h.name_lt hβ) (not_lt.mpr hz)

/-- A new lifetime is an atom not made yet. -/
theorem fresh {a : Atom} (h : View ρ Γ I w₀ m hi w) (hα : α ∉ Γ.live) (ha : hi ≤ a) :
    View (Function.update ρ (some α) a) (Γ.addLive α) I w₀ m (a + 1) w := by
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
  have hEa : ∀ x y, Edge ρ Γ m w₀ x y → x ≠ a ∧ y ≠ a := fun x y e =>
    ⟨fun k => absurd (k ▸ h.seen_lt e.seen.1) (not_lt.mpr ha),
      fun k => absurd (k ▸ h.seen_lt e.seen.2) (not_lt.mpr ha)⟩
  have hE' : ∀ x y, Edge (Function.update ρ (some α) a) (Γ.addLive α) m w₀ x y ↔
      Edge ρ Γ m w₀ x y ∨ (x = a ∧ y = a) := by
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
  have hS : ∀ {x}, Seen (Function.update ρ (some α) a) (Γ.addLive α) m x → x ≠ a → Seen ρ Γ m x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩) hxa
    · exact .inl hx
    · rcases hlive.mp hγ with rfl | hγ'
      · exact (hxa hρα).elim
      · exact .inr ⟨γ, hγ', hρ' (hne hγ')⟩
  refine ⟨h.level.trans hha, fun γ hγ => ⟨(h.iface γ hγ).1, by rw [hρ' (hne (hIl hγ))]; exact (h.iface γ hγ).2⟩,
    fun γ hγ hγI => ?_, fun {γ δ} hγ hδ hγI e => ?_, fun γ => ?_, h.old, fun {x y} hx hy hxd => ?_,
    fun {z y} hz hle hy => ?_, fun z hz => h.above z (hha.trans hz)⟩
  · rcases hlive.mp hγ with rfl | hγ'
    · rw [hρα]; exact ⟨h.level.trans ha, Nat.lt_succ_self a⟩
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
      have e := haf.2 z (.inr hle)
      exact .inr ⟨by rw [e]; exact Nat.lt_succ_self _, .inl ⟨_, .inr ⟨α, hlive.mpr (.inl rfl), rfl⟩,
        by rw [hρα, e]; exact w.le_refl _, by rw [hρα, e]; exact w.le_refl _⟩⟩
    · rcases h.named hz hle (hS hy hya) with hzm | ⟨hzh, ⟨x, (hx | ⟨γ, hγ, rfl⟩), k₁, k₂⟩ | hj⟩
      · exact .inl hzm
      · exact .inr ⟨lt_of_lt_of_le hzh hha, .inl ⟨x, .inl hx, k₁, k₂⟩⟩
      · exact .inr ⟨lt_of_lt_of_le hzh hha, .inl ⟨_, .inr ⟨γ, hlive.mpr (.inr hγ), (hρ' (hne hγ)).symm⟩, k₁, k₂⟩⟩
      · refine .inr ⟨lt_of_lt_of_le hzh hha, .inr fun x hx hxd k => ?_⟩
        by_cases hxa : x = a
        · subst hxa
          exact absurd (haf.2 z (.inl k) ▸ hzh) (not_lt.mpr ha)
        · exact hj x (hS hx hxa) hxd k

theorem substNaming {σ : Lifetime → Lifetime} (h : View ρ Γ I w₀ m hi w) (hσ : Function.Injective σ)
    (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    View (substNaming σ ρ) (Γ.substLifetimes σ) I w₀ m hi w := by
  have hρs : ∀ γ, BL.substNaming σ ρ (some (σ γ)) = ρ (some γ) := fun γ => substNaming_map hσ (some γ)
  have hfI : ∀ γ ∈ I, σ γ = γ := fun γ hγ => hf γ (h.iface γ hγ).1
  have hI : ∀ {γ}, σ γ ∉ I → γ ∉ I := fun k hγ => k (by rw [hfI _ hγ]; exact hγ)
  have hlive : ∀ {γ}, γ ∈ (Γ.substLifetimes σ).live ↔ ∃ δ ∈ Γ.live, σ δ = γ := Finset.mem_image
  have h0 : ρ none ∈ w.dead := (h.dead none).mpr (.emptyDead rfl)
  have hE : ∀ {x y}, Edge ρ Γ m w₀ x y → Edge (BL.substNaming σ ρ) (Γ.substLifetimes σ) m w₀ x y := by
    rintro x y (fr | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩)
    exacts [.inl fr, .inr ⟨σ γ, Finset.mem_image_of_mem σ hγ, σ δ, Finset.mem_image_of_mem σ hδ,
      (hρs γ).symm, (hρs δ).symm, lftLe_subst hσ k⟩]
  refine h.transfer (fun γ hγ => ⟨Finset.mem_image.mpr ⟨γ, (h.iface γ hγ).1, hfI γ hγ⟩, ?_⟩)
    (fun γ hγ hγI => ?_) (fun {γ δ} hγ hδ hγI e => ?_) (fun a => ?_) ?_ ?_
    (fun _ _ _ p => rtg_mono (fun _ _ => hE) p)
    fun {z β} hβ _ k₁ k₂ => ⟨σ β, Finset.mem_image_of_mem σ hβ, by rw [hρs]; exact k₁, by rw [hρs]; exact k₂⟩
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

theorem collapse {σ : Lifetime → Lifetime} (h : View ρ Γ I w₀ m hi w) (hmap : σ α = β)
    (heq : LftEq Γ (some α) (some β)) (hfr : α ∉ Γ.frozen) (hfix : ∀ α' ≠ α, σ α' = α') :
    View (collapseNaming α β ρ) (Γ.substLifetimes σ) I w₀ m hi w := by
  have hσ := collapse_equiv hmap heq hfix
  have hlive : ∀ {γ}, γ ∈ (Γ.substLifetimes σ).live ↔ γ ∈ Γ.live ∧ (γ = α → α = β) :=
    fun {γ} => mem_live_collapse (γ := γ) hmap heq hfix
  have hρ : ∀ {γ}, (γ = α → α = β) → collapseNaming α β ρ (some γ) = ρ (some γ) := collapseNaming_of
  have hIα : ∀ γ ∈ I, γ ≠ α := fun γ hγ e => hfr (e ▸ (h.iface γ hγ).1)
  have hαI : α ∉ I := fun k => hIα α k rfl
  let f : Atom → Atom := fun z => if α ∈ Γ.live ∧ z = ρ (some α) then ρ (some β) else z
  have hfm : ∀ {x}, x < m → f x = x := fun {x} hx => ite_eq_right_iff.mpr fun ⟨hαl, e⟩ =>
    absurd (lt_of_lt_of_le (e ▸ hx) (h.loc α hαl hαI).1) (lt_irrefl _)
  have hfn : ∀ {γ}, γ ∈ Γ.live → f (ρ (some γ)) = collapseNaming α β ρ (some (σ γ)) := fun {γ} hγ => by
    by_cases e : γ = α
    · subst e
      rw [hmap, hρ fun e => e.symm]
      exact ite_eq_left_iff.mpr fun hc => (hc ⟨hγ, rfl⟩).elim
    · rw [hfix γ e, hρ fun e' => (e e').elim]
      exact ite_eq_right_iff.mpr fun ⟨hαl, e'⟩ => (e (h.inj hαl hγ hαI e'.symm).symm).elim
  have hfx : ∀ {x}, Seen (collapseNaming α β ρ) (Γ.substLifetimes σ) m x → f x = x := by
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
  have hE : ∀ {x y}, Edge ρ Γ m w₀ x y →
      Edge (collapseNaming α β ρ) (Γ.substLifetimes σ) m w₀ (f x) (f y) := by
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
      have : ReflTransGen (Edge (collapseNaming α β ρ) (Γ.substLifetimes σ) m w₀) (f x) (f y) :=
        p.lift f fun _ _ => hE
      rwa [hfx hx, hfx hy] at this)
    fun {z γ} hγ hz k₁ k₂ => ?_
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
  · by_cases k : γ = α → α = β
    · exact ⟨γ, hlive.mpr ⟨hγ, k⟩, by rw [hρ k]; exact k₁, by rw [hρ k]; exact k₂⟩
    · have e : γ = α := by by_contra e; exact k fun e' => (e e').elim
      subst e
      obtain ⟨b, eb, hb⟩ := heq.1.live_right γ rfl hγ
      obtain rfl : β = b := Option.some_inj.mp eb
      have kb : β = γ → γ = β := fun e => e.symm
      refine ⟨β, hlive.mpr ⟨hb, kb⟩, ?_, ?_⟩ <;> rw [hρ kb]
      · exact w.le_trans k₁ (h.le_name hγ heq.1)
      · exact w.le_trans (h.le_name hb heq.2) k₂

end View

/-- The naming of a callee: its lifetimes name the atoms of the actual lifetimes, every other name the
    empty lifetime. -/
noncomputable def callNaming {A : Type} (ρ : Option Lifetime → A) (act : Lifetime → Lifetime) (L : Finset Lifetime) :
    Option Lifetime → A :=
  open Classical in fun
  | some α => if α ∈ L then ρ (some (act α)) else ρ none
  | none => ρ none

variable {Γf Γ'' : LftCtx} {act : Lifetime → Lifetime} {ρ'' : Option Lifetime → Atom} {w' : World} {hi' : Nat}

/-- A view stays one at a higher level. -/
theorem View.raise {hi' : Nat} (h : View ρ Γ I w₀ m hi w) (hle : hi ≤ hi') : View ρ Γ I w₀ m hi' w :=
  ⟨h.level.trans hle, h.iface, fun α hα hI => ⟨(h.loc α hα hI).1, lt_of_lt_of_le (h.loc α hα hI).2 hle⟩,
    h.inj, h.dead, h.old, h.le,
    fun hz hle' hy => (h.named hz hle' hy).imp_right fun ⟨hz', k⟩ => ⟨lt_of_lt_of_le hz' hle, k⟩,
    fun z hz => h.above z (hle.trans hz)⟩

end BorrowCheck.BL
