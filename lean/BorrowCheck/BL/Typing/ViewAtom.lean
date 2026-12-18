module

public import BorrowCheck.BL.Typing.View
public import BorrowCheck.BL.Spec.FnServe

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A call whose lifetime parameters are atoms of the world, some unnamed by the caller, one possibly a
    fresh bottom `d = hi` allocated below given live atoms of the caller (`World.below`). Entering
    (`View.callAt`, with caller's hidden set `E` carried into `E₀` and `callUnprot` as the unprotected set
    below `hi + 1`), returning (`View.retAt`: the reached world, bound, hidden set `E'`, `retired'`, and
    `debts'` are kept, and `ownedEx' = ∅` automatically by exactness), and closing the bracket
    (`View.closeAtKeep`: `d` stays alive as junk in `retired`, `E'` and `debts'` pass back to the caller,
    `ownedEx` is unchanged, and `retired` becomes `insert hi (retired ∪ retired')`). -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC Relation

variable {ρ : Option Lifetime → Atom} {Γ Γf Γ'' : LftCtx} {I : Finset Lifetime} {w₀ w w₁ w' : World}
  {m hi hi' : Nat} {E₀ U₀ E ownedEx retired E' retired' : Finset Atom}
  {debts debts' : Atom → Finset Slot}

/-- The naming of a callee at atoms: its lifetimes name the given atoms, every other name `a₀`. -/
noncomputable def atNaming {A : Type} (bs : Lifetime → A) (a₀ : A) (L : Finset Lifetime) :
    Option Lifetime → A :=
  open Classical in fun
  | some α => if α ∈ L then bs α else a₀
  | none => a₀

theorem atNaming_of {A : Type} {bs : Lifetime → A} {a₀ : A} {L : Finset Lifetime} {γ : Lifetime}
    (hγ : γ ∈ L) : atNaming bs a₀ L (some γ) = bs γ := by
  simp [atNaming, hγ]

theorem atNaming_le {bs : Lifetime → Atom} {a₀ : Atom}
    (hc : ∀ c ∈ Γf.constraints, w.le (bs c.shorter) (bs c.longer))
    {a b : Option Lifetime} (k : LftLe Γf a b) (ha : LftLiveOpt Γf a) :
    w.le (atNaming bs a₀ Γf.live a) (atNaming bs a₀ Γf.live b) := by
  revert ha
  induction k with
  | refl heq => intro _; subst heq; exact w.le_refl _
  | assum hc' =>
    intro _
    rw [atNaming_of (Γf.liveValid _ hc').1, atNaming_of (Γf.liveValid _ hc').2]
    exact hc _ hc'
  | trans k₁ _ ih₁ ih₂ => intro ha; exact w.le_trans (ih₁ ha) (ih₂ (ha.of_le k₁))
  | deadLe hd => intro ha; exact (ha.not_dead hd).elim

/-! ### Protected/unprotected atoms across a call boundary -/

/-- The unprotected atoms below `hi + 1` at a call boundary from `(ρ, Γ, m, U₀, w, E, hi)`:
    atoms above some hidden atom `a ∈ E`, plus live atoms `≠ hi` with no live `Seen` atom below them. -/
noncomputable def callUnprot (ρ : Option Lifetime → Atom) (Γ : LftCtx) (m : Nat) (U₀ : Finset Atom)
    (w : World) (E : Finset Atom) (hi : Nat) : Finset Atom :=
  open Classical in
  (Finset.range (hi + 1)).filter fun x =>
    (∃ a ∈ E, w.le a x) ∨
    (x ≠ hi ∧ x ∉ w.dead ∧ ¬ (∃ y, Seen ρ Γ m U₀ y ∧ y ∉ w.dead ∧ w.le y x))

theorem callUnprot_lt {x : Atom} (hx : x ∈ callUnprot ρ Γ m U₀ w E hi) : x < hi + 1 := by
  classical
  exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1

theorem View.hidden_subset_callUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) :
    E ⊆ callUnprot ρ Γ m U₀ w E hi := by
  classical
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (h.hiddenLt ha)),
    .inl ⟨a, ha, w.le_refl a⟩⟩

theorem View.seen_prot_callUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {x : Atom}
    (hx : Seen ρ Γ m U₀ x) : Prot (hi + 1) (callUnprot ρ Γ m U₀ w E hi) x := by
  classical
  refine ⟨Nat.lt_succ_of_lt (h.seen_lt hx), fun hmem => ?_⟩
  rcases (Finset.mem_filter.mp hmem).2 with ⟨a, ha, hax⟩ | ⟨-, hxd, hno⟩
  · exact h.hiddenTop a ha x hx hax
  · exact hno ⟨x, hx, hxd, w.le_refl x⟩

theorem View.prot_callUnprot_of_prot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {x : Atom}
    (hx : Prot m U₀ x) : Prot (hi + 1) (callUnprot ρ Γ m U₀ w E hi) x :=
  h.seen_prot_callUnprot (.inl hx)

theorem View.hi_prot_callUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) :
    Prot (hi + 1) (callUnprot ρ Γ m U₀ w E hi) hi := by
  classical
  refine ⟨Nat.lt_succ_self hi, fun hmem => ?_⟩
  rcases (Finset.mem_filter.mp hmem).2 with ⟨a, ha, hahi⟩ | ⟨hne, -⟩
  · have e := (h.above hi le_rfl).2 a (.inr hahi)
    exact absurd (e ▸ h.hiddenLt ha) (lt_irrefl _)
  · exact hne rfl

theorem View.dead_prot_callUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {x : Atom}
    (hx : x ∈ w.dead) : Prot (hi + 1) (callUnprot ρ Γ m U₀ w E hi) x := by
  classical
  refine ⟨Nat.lt_succ_of_lt (h.dead_lt hx), fun hmem => ?_⟩
  rcases (Finset.mem_filter.mp hmem).2 with ⟨a, ha, hax⟩ | ⟨-, hxd, -⟩
  · exact h.hiddenAlive ha (w.dead_down hax hx)
  · exact hxd hx

theorem View.frameOf_call (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {L : List Atom}
    (hL : ∀ b ∈ L, b ∉ w.dead) {v : World}
    (hv : FrameOf (w.below hi L) (hi + 1) (callUnprot ρ Γ m U₀ w E hi) v) :
    FrameOf w₀ m U₀ v :=
  frameOf_trans h.frameOf
    (fun _ hx => ⟨lt_of_lt_of_le hx.1 h.level, (h.prot_callUnprot_of_prot hx).2⟩)
    (frameOf_below hL hv)

theorem View.models_of_frameOf_call {ρ : Option Lifetime → CAtom}
    (h : View (catom ∘ ρ) Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {L : List Atom}
    (hL : ∀ b ∈ L, b ∉ w.dead) {v : World}
    (hv : FrameOf (w.below hi L) (hi + 1) (callUnprot (catom ∘ ρ) Γ m U₀ w E hi) v) :
    (∀ α ∈ Γ.live, Worlds.dead v (ρ (some α)) = false) ∧ FromBC.Models ρ Γ v := by
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead hL
  have hal : ∀ α ∈ Γ.live, Worlds.dead v (ρ (some α)) = false := fun α hα =>
    Bool.eq_false_iff.mpr fun hdv => by
      have hp := h.seen_prot_callUnprot (.inr ⟨α, hα, rfl⟩)
      exact h.alive_name hα (hd₁ ▸ (hv.1 _ hp).mp (World.dead_iff.mp hdv))
  refine ⟨hal, fun {a b} hl u hu hb => ?_, fun hd => ?_⟩
  · by_cases hd : LftDead Γ a
    · have hdw : (ρ a).atom ∈ w.dead := (h.dead a).mpr hd
      have hdv : (ρ a).atom ∈ v.dead := (hv.1 _ (h.dead_prot_callUnprot hdw)).mpr (hd₁ ▸ hdw)
      exact World.dead_iff.mpr (hu.2 hdv)
    · obtain ⟨α, rfl, hα⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
      obtain ⟨δ, rfl, hδ⟩ := hl.live_right α rfl hα
      have hle := h.le_name hα hl
      have hvle := hv.2 _ _ (h.seen_prot_callUnprot (.inr ⟨α, hα, rfl⟩))
        (h.seen_prot_callUnprot (.inr ⟨δ, hδ, rfl⟩)) (by rw [hd₁]; exact h.alive_name hα) (World.le_below hle)
      exact World.dead_iff.mpr (u.dead_down (hu.1 _ _ hvle) (World.dead_iff.mp hb))
  · have hdw : (ρ _).atom ∈ w.dead := (h.dead _).mpr hd
    exact World.dead_iff.mpr ((hv.1 _ (h.dead_prot_callUnprot hdw)).mpr (hd₁ ▸ hdw))

theorem View.not_mem_callUnprot_spec {x : Atom} (hlt : x < hi) (hxd : x ∉ w.dead)
    (hxU : x ∉ callUnprot ρ Γ m U₀ w E hi) :
    (∀ a ∈ E, ¬ w.le a x) ∧ ∃ y, Seen ρ Γ m U₀ y ∧ y ∉ w.dead ∧ w.le y x := by
  classical
  have hnot : ¬ ((∃ a ∈ E, w.le a x) ∨
      (x ≠ hi ∧ x ∉ w.dead ∧ ¬ (∃ y, Seen ρ Γ m U₀ y ∧ y ∉ w.dead ∧ w.le y x))) :=
    fun hp => hxU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), hp⟩)
  push Not at hnot
  exact ⟨hnot.1, hnot.2 (Nat.ne_of_lt hlt) hxd⟩

/-! ### Entering, returning, and closing a call bracket -/

/-- Allocating the bracket atom `d = hi` below live atoms `L` of the caller: `d` is alive and below each
    of them, and everything from `hi + 1` on is still fresh. -/
theorem View.allocAt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {L : List Atom}
    (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead) :
    hi ∉ (w.below hi L).dead ∧ (∀ b ∈ L, (w.below hi L).le hi b) ∧
      ∀ z, hi + 1 ≤ z → (w.below hi L).Fresh z := by
  have hd : w.Fresh hi := h.above hi le_rfl
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead fun b hb => (hL b hb).2
  refine ⟨by rw [hd₁]; exact hd.1, fun b hb => World.below_le hb,
    fun z hz => ⟨by rw [hd₁]; exact (h.above z (by omega)).1, fun b k => ?_⟩⟩
  have hzF := h.above z (by omega)
  rcases k with k | k <;> rw [World.below_le_iff hd] at k
  · rcases k with ⟨-, k⟩ | ⟨e, -⟩
    · exact hzF.2 b (.inl k)
    · unfold Atom at *; omega
  · rcases k with ⟨-, k⟩ | ⟨e, e' | ⟨c, hc, k⟩⟩
    · exact hzF.2 b (.inr k)
    · unfold Atom at *; omega
    · have := hzF.2 c (.inr k)
      have := (hL c hc).1
      unfold Atom at *; omega

/-- Entering a callee at atoms from a caller view `h`: the callee's lifetimes are frozen and name live
    protected atoms below `hi + 1`, related as its constraints ask; the caller's hidden set `E` and `debts`
    are handed in (`E₀ := E`, `U₀ := callUnprot ...`, `ownedEx := ∅`, `retired := ∅`). -/
theorem View.callAt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {L : List Atom}
    {bs : Lifetime → Atom} {a₀ : Atom}
    (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ m U₀ w E hi)
    (hfr : Γf.frozen = Γf.live) (h0 : a₀ ∈ (w.below hi L).dead)
    (hb : ∀ α ∈ Γf.live, Prot (hi + 1) (callUnprot ρ Γ m U₀ w E hi) (bs α) ∧
      bs α ∉ (w.below hi L).dead)
    (hc : ∀ c ∈ Γf.constraints, (w.below hi L).le (bs c.shorter) (bs c.longer)) :
    View (atNaming bs a₀ Γf.live) Γf Γf.live (w.below hi L) (hi + 1) E
      (callUnprot ρ Γ m U₀ w E hi) E ∅ ∅ debts (hi + 1) (w.below hi L) := by
  classical
  set U₁ := callUnprot ρ Γ m U₀ w E hi with hU₁def
  set w₁ := w.below hi L with hw₁def
  have hd : w.Fresh hi := h.above hi le_rfl
  have hL' : ∀ b ∈ L, b < hi ∧ b ∉ w.dead := fun b hb' => ⟨(hL b hb').1, (hL b hb').2.1⟩
  have hd₁ : w₁.dead = w.dead := World.below_dead fun b hb' => (hL b hb').2.1
  have habove : ∀ z, hi + 1 ≤ z → w₁.Fresh z := (h.allocAt hL').2.2
  have hhiU : hi ∉ U₁ := h.hi_prot_callUnprot.2
  have hSprot : ∀ {x}, Seen (atNaming bs a₀ Γf.live) Γf (hi + 1) U₁ x → Prot (hi + 1) U₁ x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact hx
    · rw [atNaming_of hγ]; exact (hb γ hγ).1
  have hle_lt : ∀ {x y}, x < hi → (w₁.le x y ↔ w.le x y) := fun {x y} hx => by
    rw [hw₁def, World.below_le_iff hd]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd k.1 (Nat.ne_of_lt hx),
      fun k => .inl ⟨Nat.ne_of_lt hx, k⟩⟩
  refine ⟨le_rfl, h.hidden_subset_callUnprot, fun x hx => callUnprot_lt hx, Set.Subset.rfl,
    fun γ hγ => ⟨by rw [hfr]; exact hγ, by rw [atNaming_of hγ]; exact (hb γ hγ).1⟩,
    fun γ hγ hγI => (hγI hγ).elim, fun hγ _ hγI => (hγI hγ).elim, fun a => ?_, fun _ _ => Iff.rfl,
    fun {x y} hx hy _ => ?_, fun {z y} hz hle hy => ?_, habove,
    fun a ha => ⟨Nat.lt_succ_of_lt (h.hiddenLt ha), by rw [hd₁]; exact h.hiddenAlive ha,
      fun hp => hp.2 (h.hidden_subset_callUnprot ha), .inl ha⟩,
    fun a ha y hy hle => ?_,
    fun a₁ ha₁ a₂ ha₂ h₁₂ h₂₁ => h.hiddenAntisym a₁ ha₁ a₂ ha₂
      ((hle_lt (h.hiddenLt ha₁)).mp h₁₂) ((hle_lt (h.hiddenLt ha₂)).mp h₂₁),
    fun a ha x hx hxd hle => ?_,
    fun a ha s hs => ⟨Nat.lt_succ_of_lt (h.debtsOk a ha s hs).1, World.le_below (h.debtsOk a ha s hs).2.1,
      fun k => (h.debtsOk a ha s hs).2.2 ((hle_lt (h.hiddenLt ha)).mp k)⟩,
    fun _ ha => absurd ha (Finset.notMem_empty _),
    fun γ hγ hγI => (hγI hγ).elim,
    fun _ ha => absurd ha (Finset.notMem_empty _),
    fun _ ha => absurd ha (Finset.notMem_empty _),
    fun x hx _ hxE => (hxE hx).elim⟩
  · rcases a with _ | γ
    · exact iff_of_true h0 (.emptyDead rfl)
    by_cases hγ : γ ∈ Γf.live
    · rw [atNaming_of hγ]
      exact iff_of_false (hb γ hγ).2 fun k => k.not_live hγ
    · have e : atNaming bs a₀ Γf.live (some γ) = a₀ := by simp [atNaming, hγ]
      rw [e]; exact iff_of_true h0 (.dead rfl hγ)
  · refine ⟨fun k => .single (.inl ⟨hSprot hx, hSprot hy, k⟩), fun p => ?_⟩
    clear hy
    induction p with
    | refl => exact w₁.le_refl _
    | tail _ e ih =>
      refine w₁.le_trans ih ?_
      rcases e with ⟨-, -, k⟩ | ⟨γ, hγ, δ, -, rfl, rfl, k⟩
      · exact k
      · exact atNaming_le hc k hγ
  · have hyP := hSprot hy
    have hzlt : z < hi + 1 := by
      by_contra k
      have e := (habove z (not_lt.mp k)).2 y (.inl hle)
      exact k (e ▸ hyP.1)
    by_cases hzU : z ∈ U₁
    · have hzne : z ≠ hi := fun e => hhiU (e ▸ hzU)
      have hzlt' : z < hi := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hzlt) hzne
      have hle₀ : w.le z y := (hle_lt hzlt').mp hle
      rcases (Finset.mem_filter.mp hzU).2 with ⟨a, ha, haz⟩ | ⟨-, -, hno⟩
      · exact (hyP.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hyP.1, .inl ⟨a, ha, w.le_trans haz hle₀⟩⟩)).elim
      · refine .inr ⟨hzlt, .inr fun x hx hxd kle => ?_⟩
        have hxP := hSprot hx
        rw [hd₁] at hxd
        rcases Nat.lt_succ_iff_lt_or_eq.mp hxP.1 with hxlt | rfl
        · obtain ⟨-, u, huS, hud, hux⟩ := View.not_mem_callUnprot_spec hxlt hxd hxP.2
          exact hno ⟨u, huS, hud, w.le_trans hux ((hle_lt hxlt).mp kle)⟩
        · rcases (World.below_le_iff hd).mp kle with ⟨hne, -⟩ | ⟨-, e | ⟨b, hbL, hbz⟩⟩
          · exact hne rfl
          · exact hzne e
          · obtain ⟨-, u, huS, hud, hub⟩ := View.not_mem_callUnprot_spec (hL b hbL).1 (hL b hbL).2.1 (hL b hbL).2.2
            exact hno ⟨u, huS, hud, w.le_trans hub hbz⟩
    · exact .inl ⟨hzlt, hzU⟩
  · have hyP := hSprot hy
    have hle₀ : w.le a y := (hle_lt (h.hiddenLt ha)).mp hle
    exact hyP.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hyP.1, .inl ⟨a, ha, hle₀⟩⟩)
  · rw [hd₁] at hxd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hxlt | rfl
    · have hle₀ : w.le x a := (hle_lt hxlt).mp hle
      rcases h.hiddenDebts a ha x hxlt hxd hle₀ with kax | hpj | ⟨s, hs, hxs⟩
      · exact .inl (World.le_below kax)
      · refine .inr (.inl fun z hz hzd kle => ?_)
        rw [hd₁] at hzd
        rcases hz with hzS | hzE
        · have hzP := hSprot hzS
          rcases Nat.lt_succ_iff_lt_or_eq.mp hzP.1 with hzlt | rfl
          · obtain ⟨-, u, huS, hud, huz⟩ := View.not_mem_callUnprot_spec hzlt hzd hzP.2
            exact hpj u (.inl huS) hud (w.le_trans huz ((hle_lt hzlt).mp kle))
          · rcases (World.below_le_iff hd).mp kle with ⟨hne, -⟩ | ⟨-, e | ⟨b, hbL, hbx⟩⟩
            · exact hne rfl
            · exact absurd (e ▸ hxlt) (lt_irrefl _)
            · obtain ⟨-, u, huS, hud, hub⟩ := View.not_mem_callUnprot_spec (hL b hbL).1 (hL b hbL).2.1 (hL b hbL).2.2
              exact hpj u (.inl huS) hud (w.le_trans hub hbx)
        · exact hpj z (.inr hzE) hzd ((hle_lt (h.hiddenLt hzE)).mp kle)
      · exact .inr (.inr ⟨s, hs, World.le_below hxs⟩)
    · rcases (World.below_le_iff hd).mp hle with ⟨hne, -⟩ | ⟨-, e | ⟨b, hbL, hba⟩⟩
      · exact (hne rfl).elim
      · exact absurd (e ▸ h.hiddenLt ha) (lt_irrefl _)
      · obtain ⟨hnot, u, huS, hud, hub⟩ := View.not_mem_callUnprot_spec (hL b hbL).1 (hL b hbL).2.1 (hL b hbL).2.2
        rcases h.hiddenDebts a ha b (hL b hbL).1 (hL b hbL).2.1 hba with kab | hpj | ⟨s, hs, hbs⟩
        · exact (hnot a ha kab).elim
        · exact (hpj u (.inl huS) hud hub).elim
        · exact .inr (.inr ⟨s, hs, w₁.le_trans (World.below_le hbL) (World.le_below hbs)⟩)

/-- What a callee entered at level `n` with entry hidden set `E₀` and unprotected set `U₀` leaves at its
    return: deaths and order on protected atoms as at entry, every live atom below a protected atom
    equivalent to a live protected atom (or junk), and the callee's final `E'`, `retired'`, and `debts'`.
    (By `View.ownedEx_eq`, the callee's `ownedEx'` is automatically `∅` when `Γ''.Le Γf`.) -/
structure RetAt (w₁ : World) (n : Nat) (E₀ U₀ E' retired' : Finset Atom)
    (debts' : Atom → Finset Slot) (hi' : Nat) (w' : World) : Prop where
  level : n ≤ hi'
  deadMono : w₁.dead ⊆ w'.dead
  old : ∀ x, Prot n U₀ x → (x ∈ w'.dead ↔ x ∈ w₁.dead)
  le : ∀ {x y}, Prot n U₀ x → Prot n U₀ y → x ∉ w'.dead → (w'.le x y ↔ w₁.le x y)
  named : ∀ {z y}, z ∉ w'.dead → w'.le z y → Prot n U₀ y →
    Prot n U₀ z ∨ (z < hi' ∧ ((∃ x, Prot n U₀ x ∧ x ∉ w'.dead ∧ w'.le z x ∧ w'.le x z) ∨
      ∀ x, Prot n U₀ x → x ∉ w'.dead → w'.le x z → False))
  above : ∀ z, hi' ≤ z → w'.Fresh z
  hiddenOk : ∀ a ∈ E', a < hi' ∧ a ∉ w'.dead ∧ ¬ Prot n U₀ a ∧ (a ∈ E₀ ∨ n ≤ a)
  hiddenTop : ∀ a ∈ E', ∀ y, Prot n U₀ y → ¬ w'.le a y
  hiddenAntisym : ∀ a₁ ∈ E', ∀ a₂ ∈ E', w'.le a₁ a₂ → w'.le a₂ a₁ → a₁ = a₂
  hiddenDebts : ∀ a ∈ E', ∀ x, x < hi' → x ∉ w'.dead → w'.le x a →
    w'.le a x ∨ (∀ z, (Prot n U₀ z ∨ z ∈ E') → z ∉ w'.dead → ¬ w'.le z x) ∨
    ∃ s ∈ debts' a, w'.le x s.atom
  debtsOk : ∀ a ∈ E', ∀ s ∈ debts' a, s.atom < hi' ∧ w'.le s.atom a ∧ ¬ w'.le a s.atom
  retiredOk : ∀ a ∈ retired', a < hi' ∧ ¬ Prot n U₀ a ∧ a ∉ E' ∧ (a ∈ E₀ ∨ n ≤ a)
  unpacked : ∀ x ∈ E₀, x ∉ w'.dead → x ∉ E' → x ∈ retired'

theorem RetAt.setHid {n : Nat} (hr : RetAt w₁ n E₀ U₀ E' retired' debts' hi' w') (S : Set Atom) :
    RetAt w₁ n E₀ U₀ E' retired' debts' hi' (w'.setHid S) :=
  ⟨hr.level, hr.deadMono, hr.old, hr.le, hr.named, hr.above, hr.hiddenOk, hr.hiddenTop,
    hr.hiddenAntisym, hr.hiddenDebts, hr.debtsOk, hr.retiredOk, hr.unpacked⟩

/-- At callee return (`Γ''.Le Γf` with `I = Γf.live`), the callee's `ownedEx'` is necessarily `∅`. -/
theorem View.retAt_ownedEx_empty {ρ'' : Option Lifetime → Atom} {ownedEx' : Finset Atom}
    (h' : View ρ'' Γ'' Γf.live w₁ hi E₀ U₀ E' ownedEx' retired' debts' hi' w') (hle : Γ''.Le Γf) :
    ownedEx' = ∅ :=
  h'.ownedEx_empty_of_live_subset (by rw [le_live_eq hle])

/-- Returning from a callee at atoms: its final view gives `RetAt` at the reached world, bound,
    and existential state. -/
theorem View.retAt {bs : Lifetime → Atom} {a₀ : Atom} {ρ'' : Option Lifetime → Atom}
    {ownedEx' : Finset Atom}
    (hb : ∀ α ∈ Γf.live, Prot hi U₀ (bs α))
    (hc : ∀ c ∈ Γf.constraints, w₁.le (bs c.shorter) (bs c.longer))
    (h' : View ρ'' Γ'' Γf.live w₁ hi E₀ U₀ E' ownedEx' retired' debts' hi' w') (hle : Γ''.Le Γf)
    (hρ : ∀ α ∈ Γf.live, ρ'' (some α) = bs α) :
    RetAt w₁ hi E₀ U₀ E' retired' debts' hi' w' := by
  have hl : Γf.live = Γ''.live := le_live_eq hle
  have hown : ownedEx' = ∅ := h'.retAt_ownedEx_empty hle
  refine ⟨h'.level, h'.deadMono, h'.old, fun {x y} hx hy hxd => ?_, fun {z y} hz k hy => ?_,
    h'.above, h'.hiddenOk, fun a ha y hy => h'.hiddenTop a ha y (.inl hy), h'.hiddenAntisym,
    fun a ha x hx hxd hle' => (h'.hiddenDebts a ha x hx hxd hle').imp_right fun k =>
      k.imp_left fun hpj z hz hzd kle => hpj z (hz.imp_left .inl) hzd kle,
    h'.debtsOk,
    fun a ha => let hr := h'.retiredOk a ha; ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2⟩,
    fun x hx hxd hxE' => (h'.unpacked x hx hxd hxE').elim
      (fun ho => absurd (hown ▸ ho) (Finset.notMem_empty _)) id⟩
  · rw [h'.le (.inl hx) (.inl hy) hxd]
    refine ⟨fun p => ?_, fun k => .single (.inl ⟨hx, hy, k⟩)⟩
    clear hy hxd
    induction p with
    | refl => exact w₁.le_refl _
    | tail _ e ih =>
      refine w₁.le_trans ih ?_
      rcases e with ⟨-, -, k⟩ | ⟨γ, hγ, δ, hδ, rfl, rfl, k⟩
      · exact k
      · have hγf : γ ∈ Γf.live := by rw [hl]; exact hγ
        have hδf : δ ∈ Γf.live := by rw [hl]; exact hδ
        rw [hρ γ hγf, hρ δ hδf, ← atNaming_of (bs := bs) (a₀ := a₀) hγf,
          ← atNaming_of (bs := bs) (a₀ := a₀) hδf]
        exact atNaming_le hc (hle.2.2 _ _ k) hγf
  · rcases h'.named hz k (.inl hy) with hzh | ⟨hzh', ⟨x, (⟨hxm, hxd⟩ | ⟨β, hβ, rfl⟩), k₁, k₂⟩ | hj⟩
    · exact .inl hzh
    · exact .inr ⟨hzh', .inl ⟨x, hxm, hxd, k₁, k₂⟩⟩
    · have hβf : β ∈ Γf.live := by rw [hl]; exact hβ
      exact .inr ⟨hzh', .inl ⟨_, by rw [hρ β hβf]; exact hb β hβf, h'.alive_name hβ, k₁, k₂⟩⟩
    · exact .inr ⟨hzh', .inr fun x hx hxd k => hj x (.inl hx) hxd k⟩

/-- Caller's `ownedEx` and callee's returned `retired'` are always disjoint. -/
theorem View.ownedEx_disj_retired_closeAtKeep (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {U₁ : Finset Atom} (hr : RetAt w₁ (hi + 1) E U₁ E' retired' debts' hi' w') :
    Disjoint ownedEx retired' := by
  refine Finset.disjoint_left.mpr fun a haO haR' => ?_
  have ho := h.ownedOk a haO
  rcases (hr.retiredOk a haR').2.2.2 with haE | hge
  · exact ho.2.2.2.1 haE
  · exact absurd ho.1 (not_lt.mpr (Nat.le_of_succ_le hge))

/-- Every atom of caller's `ownedEx` stays alive across a call (since `ownedEx ⊆ Seen` is protected). -/
theorem View.ownedEx_alive_closeAtKeep (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {L : List Atom} {U₁ : Finset Atom} (hL : ∀ b ∈ L, b ∉ w.dead)
    (hU₁_seen : ∀ {x}, Seen ρ Γ m U₀ x → Prot (hi + 1) U₁ x)
    (hr : RetAt (w.below hi L) (hi + 1) E U₁ E' retired' debts' hi' w') :
    ∀ a ∈ ownedEx, a ∉ w'.dead := fun a ha hda => by
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead hL
  exact (h.ownedOk a ha).2.1 (hd₁ ▸ (hr.old a (hU₁_seen (h.ownedEx_seen ha))).mp hda)

/-- Closing the bracket WITHOUT killing it: `d = hi` was allocated below live atoms `L` of the caller, the
    callee ran at level `hi + 1` with entry hidden set `E` and unprotected set `U₁` (containing `E` and
    protecting `Seen` and `hi`) and reached `(E', retired', debts', hi', w')`; `d` stays alive as junk in
    `retired`, `E'` and `debts'` pass back to the caller, `ownedEx` stays exact and unchanged, and
    `retired` becomes `insert hi (retired ∪ retired')`. -/
theorem View.closeAtKeep (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {L : List Atom}
    {U₁ : Finset Atom} (hL : ∀ b ∈ L, b ∉ w.dead)
    (hU₁_seen : ∀ {x}, Seen ρ Γ m U₀ x → Prot (hi + 1) U₁ x)
    (hU₁_hi : Prot (hi + 1) U₁ hi)
    (hr : RetAt (w.below hi L) (hi + 1) E U₁ E' retired' debts' hi' w') :
    View ρ Γ I w₀ m E₀ U₀ E' ownedEx (insert hi (retired ∪ retired')) debts' hi' w' := by
  classical
  have hd : w.Fresh hi := h.above hi le_rfl
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead hL
  have hhi : hi + 1 ≤ hi' := hr.level
  have F1 : ∀ x, Prot (hi + 1) U₁ x → (x ∈ w'.dead ↔ x ∈ w.dead) := fun x hx => by
    rw [hr.old x hx, hd₁]
  have F4 : ∀ {x y}, x < hi → Prot (hi + 1) U₁ x → Prot (hi + 1) U₁ y → x ∉ w'.dead →
      (w'.le x y ↔ w.le x y) := fun {x y} hx hxp hyp hxd => by
    rw [hr.le hxp hyp hxd, World.below_le_iff hd]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd k.1 (by unfold Atom at *; omega),
      fun k => .inl ⟨by unfold Atom at *; omega, k⟩⟩
  have F3 : ∀ {x}, x < hi → Prot (hi + 1) U₁ x → x ∉ w'.dead → ¬ w'.le x hi := fun {x} hx hxp hxd k => by
    have := hd.2 x (.inr ((F4 hx hxp hU₁_hi hxd).mp k))
    unfold Atom at *; omega
  have hAnchorSeen : ∀ {x}, Anchor ρ Γ m U₀ w x → Seen ρ Γ m U₀ x := by
    rintro x (⟨hp, -⟩ | hn)
    exacts [.inl hp, .inr hn]
  have hlt : ∀ {x}, Anchor ρ Γ m U₀ w x → x < hi := fun hx => h.seen_lt (hAnchorSeen hx)
  have hAlive : ∀ {x}, Anchor ρ Γ m U₀ w x → x ∉ w.dead := by
    rintro x (⟨-, hx⟩ | ⟨β, hβ, rfl⟩)
    exacts [hx, h.alive_name hβ]
  have hAn : ∀ {x}, Anchor ρ Γ m U₀ w x → Anchor ρ Γ m U₀ w' x := by
    rintro x (⟨hxm, hxd⟩ | hn)
    · exact .inl ⟨hxm, fun k => hxd ((F1 x (hU₁_seen (.inl hxm))).mp k)⟩
    · exact .inr hn
  have junkD : JunkAt ρ Γ m U₀ w' hi := fun x hx hxd k => F3 (h.seen_lt hx) (hU₁_seen hx) hxd k
  have junkTrans : ∀ {x z}, JunkAt ρ Γ m U₀ w' x → w'.le z x → JunkAt ρ Γ m U₀ w' z :=
    fun hj k x' hx' hxd' k' => hj x' hx' hxd' (w'.le_trans k' k)
  have back : ∀ {x y}, x < hi → Prot (hi + 1) U₁ x → x ∉ w'.dead → w'.le x y → Seen ρ Γ m U₀ y →
      Prot m U₀ x ∨ (∃ a, Anchor ρ Γ m U₀ w' a ∧ w'.le x a ∧ w'.le a x) ∨ JunkAt ρ Γ m U₀ w' x :=
    fun {x y} hx hxp hxd k hy => by
      have hx₀ : x ∉ w.dead := fun k' => hxd ((F1 x hxp).mpr k')
      rcases h.named hx₀ ((F4 hx hxp (hU₁_seen hy) hxd).mp k) hy with hxm | ⟨-, ⟨a, ha, k₁, k₂⟩ | hj⟩
      · exact .inl hxm
      · have hap := hU₁_seen (hAnchorSeen ha)
        have had : a ∉ w'.dead := fun k' => hAlive ha ((F1 a hap).mp k')
        exact .inr (.inl ⟨a, hAn ha, (F4 hx hxp hap hxd).mpr k₁, (F4 (hlt ha) hap hxp had).mpr k₂⟩)
      · exact .inr (.inr fun x' hx' hxd' k' => hj x' hx' (fun k'' => hxd' ((F1 x' (hU₁_seen hx')).mpr k''))
          ((F4 (h.seen_lt hx') (hU₁_seen hx') hxp hxd').mp k'))
  refine ⟨h.level.trans (by unfold Atom at *; omega), h.entrySub, h.unprotLt,
    h.deadMono.trans (hd₁ ▸ hr.deadMono), h.iface,
    fun γ hγ hγI => ⟨(h.loc γ hγ hγI).1, by have := (h.loc γ hγ hγI).2; (unfold Atom at *; omega)⟩,
    h.inj, fun a => ?_,
    fun x hx => (F1 x (hU₁_seen (.inl hx))).trans (h.old x hx), fun {x y} hx hy hxd => ?_,
    fun {z y} hz hle hy => ?_, hr.above,
    fun a ha => ?_, fun a ha y hy => hr.hiddenTop a ha y (hU₁_seen hy), hr.hiddenAntisym,
    fun a ha x hx hxd hle => (hr.hiddenDebts a ha x hx hxd hle).imp_right fun k =>
      k.imp_left fun hpj z hz hzd kle => hpj z (hz.imp_left hU₁_seen) hzd kle,
    hr.debtsOk,
    fun a ha => ?_, h.ownedLive, h.ownedSub, fun a ha => ?_, fun x hx hxd hxE' => ?_⟩
  · by_cases hd' : LftDead Γ a
    · exact iff_of_true (hr.deadMono (hd₁ ▸ (h.dead a).mpr hd')) hd'
    · obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd')
      exact iff_of_false (fun k => h.alive_name hγ ((F1 _ (hU₁_seen (.inr ⟨γ, hγ, rfl⟩))).mp k)) hd'
  · rw [F4 (h.seen_lt hx) (hU₁_seen hx) (hU₁_seen hy) hxd]
    exact h.le hx hy fun k => hxd ((F1 x (hU₁_seen hx)).mpr k)
  · rcases hr.named hz hle (hU₁_seen hy) with hzh | ⟨hzh', ⟨x, hxp, hxd, k₁, k₂⟩ | hj⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hzh.1 with hzh2 | e
      · rcases back hzh2 hzh hz hle hy with hzm | k | hj
        · exact .inl hzm
        · exact .inr ⟨by unfold Atom at *; omega, .inl k⟩
        · exact .inr ⟨by unfold Atom at *; omega, .inr hj⟩
      · subst e
        exact .inr ⟨by unfold Atom at *; omega, .inr junkD⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hxp.1 with hx2 | e
      · rcases back hx2 hxp hxd (w'.le_trans k₂ hle) hy with hxm | ⟨a, ha, k₁', k₂'⟩ | hj
        · exact .inr ⟨hzh', .inl ⟨x, .inl ⟨hxm, hxd⟩, k₁, k₂⟩⟩
        · exact .inr ⟨hzh', .inl ⟨a, ha, w'.le_trans k₁ k₁', w'.le_trans k₂' k₂⟩⟩
        · exact .inr ⟨hzh', .inr (junkTrans hj k₁)⟩
      · subst e
        exact .inr ⟨hzh', .inr (junkTrans junkD k₁)⟩
    · exact .inr ⟨hzh', .inr fun x' hx' hxd' k' => hj x' (hU₁_seen hx') hxd' k'⟩
  · obtain ⟨halt, hal, hnp, horig⟩ := hr.hiddenOk a ha
    refine ⟨halt, hal, fun hp => hnp (hU₁_seen (.inl hp)), ?_⟩
    rcases horig with haE | hge
    · exact (h.hiddenOk a haE).2.2.2
    · exact .inr (h.level.trans (by omega))
  · obtain ⟨halt, -, hnp, haE, horig⟩ := h.ownedOk a ha
    refine ⟨lt_of_lt_of_le halt (Nat.le_of_succ_le hhi),
      h.ownedEx_alive_closeAtKeep hL hU₁_seen hr a ha, hnp, fun haE' => ?_, horig⟩
    rcases (hr.hiddenOk a haE').2.2.2 with h1 | h2
    · exact haE h1
    · exact absurd halt (not_lt.mpr (Nat.le_of_succ_le h2))
  · rcases Finset.mem_insert.mp ha with haEq | haU
    · rw [haEq]
      exact ⟨Nat.lt_of_succ_le hhi,
        fun hp => absurd (lt_of_lt_of_le hp.1 h.level) (lt_irrefl _),
        fun hE' => (hr.hiddenOk hi hE').2.2.1 hU₁_hi,
        fun hO => absurd (h.ownedOk hi hO).1 (lt_irrefl _),
        .inr h.level⟩
    · rcases Finset.mem_union.mp haU with haR | haR'
      · obtain ⟨halt, hnp, haE, haO, horig⟩ := h.retiredOk a haR
        refine ⟨lt_of_lt_of_le halt (Nat.le_of_succ_le hhi), hnp, fun haE' => ?_, haO, horig⟩
        rcases (hr.hiddenOk a haE').2.2.2 with h1 | h2
        · exact haE h1
        · exact absurd halt (not_lt.mpr (Nat.le_of_succ_le h2))
      · obtain ⟨halt, hnp, haE', horig⟩ := hr.retiredOk a haR'
        refine ⟨halt, fun hp => hnp (hU₁_seen (.inl hp)), haE',
          Finset.disjoint_right.mp (h.ownedEx_disj_retired_closeAtKeep hr) haR', ?_⟩
        rcases horig with haE | hge
        · exact (h.hiddenOk a haE).2.2.2
        · exact .inr (h.level.trans (Nat.le_of_succ_le hge))
  · by_cases hxE : x ∈ E
    · exact .inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hr.unpacked x hxE hxd hxE')))
    · have hxw : x ∉ w.dead := fun k => hxd (hr.deadMono (hd₁ ▸ k))
      exact (h.unpacked x hx hxw hxE).imp_right fun hxR =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hxR)

/-- Specialization of `View.closeAtKeep` for `U₁ := callUnprot ρ Γ m U₀ w E hi`. -/
theorem View.closeAtKeepCall (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {L : List Atom}
    (hL : ∀ b ∈ L, b ∉ w.dead)
    (hr : RetAt (w.below hi L) (hi + 1) E (callUnprot ρ Γ m U₀ w E hi) E' retired' debts' hi' w') :
    View ρ Γ I w₀ m E₀ U₀ E' ownedEx (insert hi (retired ∪ retired')) debts' hi' w' :=
  h.closeAtKeep hL h.seen_prot_callUnprot h.hi_prot_callUnprot hr

/-! ### Pointer-call atom helpers -/

/-- In the concrete world, a live atom that dies in every future where `q` dies lies below `q`: test the
    future that kills `q`. -/
theorem World.le_of_outl {w : World} {p q : CAtom} (hp : p.atom ∉ w.dead)
    (h : ∀ u : World, w ≤ u → Worlds.dead u q = true → Worlds.dead u p = true) : w.le p.atom q.atom := by
  have hk := h (w.kill {q.atom}) (w.le_kill _) (World.dead_iff.mpr ⟨q.atom, .inr rfl, w.le_refl q.atom⟩)
  obtain ⟨a, ha, k⟩ := World.dead_iff.mp hk
  rcases ha with ha | ha
  · exact absurd (w.dead_down k ha) hp
  · have e : a = q.atom := ha
    exact e ▸ k

/-- BC's order in a context the world models is an edge of the world between live atoms. -/
theorem World.le_of_models {ρ' : Option Lifetime → CAtom} {Ξ : LftCtx} {w : World}
    (hm : FromBC.Models ρ' Ξ w) {a b : Option Lifetime} (hl : LftLe Ξ a b)
    (ha : (ρ' a).atom ∉ w.dead) : w.le (ρ' a).atom (ρ' b).atom :=
  World.le_of_outl ha (hm.le hl)

/-- From BC's facts at a call through a server (`Serves.call`) to the world facts the callee's entry asks:
    the callee's lifetimes read through `ρ[γ ↦ d]` are live protected atoms below `d + 1`, related as its
    constraints ask, once the bracket atom `d` lies below every live lifetime of the merged context `Γm`. -/
theorem atoms_at {ρ : Option Lifetime → CAtom} {Γm : LftCtx} {γ : Lifetime} {w₁ : World} {d : Atom}
    {U₁ : Finset Atom} {f_d : FunDecl} {lγ : List Lifetime}
    (hm : FromBC.Models ρ Γm w₁) (hγ : γ ∉ Γm.live) (hdd : d ∉ w₁.dead) (hdU : d ∉ U₁)
    (hdl : ∀ y ∈ Γm.live, w₁.le d (ρ (some y)).atom)
    (hlive : ∀ y ∈ Γm.live, (ρ (some y)).atom ∉ w₁.dead ∧ Prot (d + 1) U₁ (ρ (some y)).atom)
    (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hsub : ∀ α ∈ f_d.lifetimes, ∃ β ∈ lγ, f_d.lftSubst lγ α = some β)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer))
    (hval : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes) :
    (∀ α ∈ f_d.lifetimes, Prot (d + 1) U₁ (Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom ∧
        (Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom ∉ w₁.dead) ∧
      ∀ c ∈ f_d.lifetimeConstraints, w₁.le ((Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.shorter)).atom)
        ((Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.longer)).atom) := by
  have hmd : FromBC.Models (Function.update ρ (some γ) ⟨d, 0⟩) (Γm.freshBelow γ) w₁ :=
    FromBC.models_freshBelow hm hγ fun y hy v hv hdy =>
      World.dead_iff.mpr (v.dead_down (hv.1 _ _ (hdl y hy)) (World.dead_iff.mp hdy))
  have hat : ∀ β ∈ lγ, Prot (d + 1) U₁ (Function.update ρ (some γ) ⟨d, 0⟩ (some β)).atom ∧
      (Function.update ρ (some γ) ⟨d, 0⟩ (some β)).atom ∉ w₁.dead := fun β hβ => by
    have hβl := hl β hβ
    by_cases e : β = γ
    · subst e; rw [Function.update_self]; exact ⟨⟨Nat.lt_succ_self _, hdU⟩, hdd⟩
    · rw [Function.update_of_ne (fun k => e (Option.some.inj k))]
      have hβm : β ∈ Γm.live := by
        rcases Finset.mem_insert.mp hβl with k | k
        · exact (e k).elim
        · exact k
      exact ⟨(hlive β hβm).2, (hlive β hβm).1⟩
  refine ⟨fun α hα => ?_, fun c hc => ?_⟩
  · obtain ⟨β, hβ, e⟩ := hsub α hα
    rw [e]; exact hat β hβ
  · obtain ⟨β, hβ, e⟩ := hsub c.shorter (hval c hc)
    refine World.le_of_models hmd (hcons c hc) ?_
    rw [e]; exact (hat β hβ).2

/-- The chain at a call through a server, on the world: the bracket `d` allocated below the live protected
    atoms of the merged context gives the callee's atoms and edges that `clG_enterAt` asks. -/
theorem callPtr_atoms {ρm : Option Lifetime → CAtom} {Γm : LftCtx} {γ : Lifetime} {d : Nat} {L : List Atom}
    {f_d : FunDecl} {lγ : List Lifetime}
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts d w) (hM : FromBC.Models ρm Γm w) (hγ : γ ∉ Γm.live)
    (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ m U₀ w E d)
    (hLm : ∀ y ∈ Γm.live, (ρm (some y)).atom ∈ L)
    (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hsub : ∀ α ∈ f_d.lifetimes, ∃ β ∈ lγ, f_d.lftSubst lγ α = some β)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer))
    (hval : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes) :
    (∀ α ∈ f_d.lifetimes, Prot (d + 1) (callUnprot ρ Γ m U₀ w E d)
          (Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom ∧
        (Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom ∉ (w.below d L).dead) ∧
      ∀ c ∈ f_d.lifetimeConstraints,
        (w.below d L).le ((Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.shorter)).atom)
          ((Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.longer)).atom) := by
  have hL' : ∀ b ∈ L, b < d ∧ b ∉ w.dead := fun b hb => ⟨(hL b hb).1, (hL b hb).2.1⟩
  obtain ⟨hdd, hdl, -⟩ := h.allocAt hL'
  have hFr : w.Fresh d := h.above d le_rfl
  have hw : w ≤ w.below d L := (World.ext_below hFr fun b hb => (hL b hb).2.1).1
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead fun b hb => (hL b hb).2.1
  exact atoms_at (hM.future hw) hγ hdd h.hi_prot_callUnprot.2 (fun y hy => hdl _ (hLm y hy))
    (fun y hy => ⟨by rw [hd₁]; exact (hL _ (hLm y hy)).2.1,
      ⟨Nat.lt_succ_of_lt (hL _ (hLm y hy)).1, (hL _ (hLm y hy)).2.2⟩⟩) hl hsub hcons hval

/-- Each declared lifetime of `f_d` is read at one of the instance's lifetimes. -/
theorem lftSubst_mem {f_d : FunDecl} {lγ : List Lifetime} (hlen : lγ.length = f_d.lifetimes.length)
    {α : Lifetime} (hα : α ∈ f_d.lifetimes) : ∃ β ∈ lγ, f_d.lftSubst lγ α = some β := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.lifetimes.findIdx? (fun β => decide (β = α)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨α, hα, by simp⟩)
  have hjl : j < lγ.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  exact ⟨lγ[j], List.getElem_mem hjl, by simp [FunDecl.lftSubst, hj, List.getElem?_eq_getElem hjl]⟩

theorem comp_atNaming {A B : Type} (f : A → B) (bs : Lifetime → A) (a₀ : A) (L : Finset Lifetime) :
    f ∘ atNaming bs a₀ L = atNaming (f ∘ bs) (f a₀) L := by
  funext a; rcases a with _ | α
  · rfl
  · simp only [Function.comp, atNaming]; split <;> rfl

/-! ### Stack-frame unprotected set (`stackUnprot`) & `callAt` `hid` helpers for `ClockI` / `open_frame` -/

/-- The unprotected set `U_next d` passed to `IslandsEx.open_frame`: hidden atoms `E` together with
    live sealed atoms `< d` (`x ∈ w.hid`). Smaller than `callUnprot` (protects live unsealed debt
    atoms from prior pointer calls while still containing `E` and every live sealed atom). -/
noncomputable def stackUnprot (E : Finset Atom) (w : World) (d : Nat) : Finset Atom :=
  open Classical in
  (Finset.range (d + 1)).filter fun x => x ∈ E ∨ (x ≠ d ∧ x ∉ w.dead ∧ x ∈ w.hid)

theorem stackUnprot_lt {x d : Atom} (hx : x ∈ stackUnprot E w d) : x < d + 1 := by
  classical
  exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1

theorem View.hidden_subset_stackUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {d : Nat} (hd : hi ≤ d) : E ⊆ stackUnprot E w d := by
  classical
  intro a ha
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_of_lt_of_le (h.hiddenLt ha) hd)), .inl ha⟩

theorem View.hi_prot_stackUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {d : Nat} (hd : hi ≤ d) : Prot (d + 1) (stackUnprot E w d) d := by
  classical
  refine ⟨Nat.lt_succ_self d, fun hmem => ?_⟩
  rcases (Finset.mem_filter.mp hmem).2 with hdE | ⟨hne, -⟩
  · exact absurd (lt_of_lt_of_le (h.hiddenLt hdE) hd) (lt_irrefl _)
  · exact hne rfl

theorem View.stackUnprot_subset_callUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {d : Nat} (hhid : w.hid = (w.setHid ↑(killableFix E debts w)).hid) :
    stackUnprot E w d ⊆ callUnprot ρ Γ m U₀ w E d := by
  classical
  intro x hx
  obtain ⟨hxlt, hcond⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxlt, ?_⟩
  rcases hcond with hxE | ⟨hne, hxd, hxhid⟩
  · exact .inl ⟨x, hxE, w.le_refl x⟩
  · refine .inr ⟨hne, hxd, fun ⟨y, hyS, hyd, hyx⟩ => ?_⟩
    rw [hhid] at hxhid
    obtain ⟨a, ha, hxa⟩ := hxhid
    exact h.seen_not_mem_setHid_killableFix hyS hyd ⟨a, ha, w.le_trans hyx hxa⟩

theorem View.seen_prot_stackUnprot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {d : Nat} (hd : hi ≤ d) (hhid : w.hid = (w.setHid ↑(killableFix E debts w)).hid)
    {x : Atom} (hx : Seen ρ Γ m U₀ x) : Prot (d + 1) (stackUnprot E w d) x :=
  ((h.raise hd).seen_prot_callUnprot hx).mono_unprot (h.stackUnprot_subset_callUnprot hhid)

theorem View.prot_stackUnprot_of_prot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {d : Nat} (hd : hi ≤ d) (hhid : w.hid = (w.setHid ↑(killableFix E debts w)).hid)
    {x : Atom} (hx : Prot m U₀ x) : Prot (d + 1) (stackUnprot E w d) x :=
  h.seen_prot_stackUnprot hd hhid (.inl hx)

/-- Discharges `IslandsEx.open_frame` premise 4 in one step: every unsealed `a ∈ E` lies above a live
    atom `x` protected by `(d + 1, stackUnprot E w d)`. -/
theorem View.open_frame_unsealed_prot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {d : Nat} (hd : hi ≤ d) (hhid : w.hid = (w.setHid ↑(killableFix E debts w)).hid)
    {a : Atom} (haE : a ∈ E) (haNotHid : a ∉ w.hid) :
    ∃ x, Prot (d + 1) (stackUnprot E w d) x ∧ x ∉ w.dead ∧ w.le x a := by
  classical
  have hanot : a ∉ killableFix E debts w := fun haFix =>
    haNotHid (hhid ▸ ⟨a, haFix, w.le_refl a⟩)
  obtain ⟨-, -, -, s, -, hslt, hsd, hsNotE, hsNotHid, hsa⟩ :=
    h.not_mem_killableFix_exists_unsealed_debt haE hanot
  refine ⟨s.atom, ⟨Nat.lt_succ_of_lt (lt_of_lt_of_le hslt hd), fun hmem => ?_⟩, hsd, hsa⟩
  rcases (Finset.mem_filter.mp hmem).2 with hsE | ⟨-, -, hshid⟩
  · exact hsNotE hsE
  · exact hsNotHid (hhid ▸ hshid)

/-- Every live protected atom `b ∈ L` passed to `View.callAt` is unsealed (`b ∉ w.hid`), so
    `World.below_hid` immediately preserves `w.hid` across `w.below hi L`. -/
theorem View.callAt_L_not_hid (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {L : List Atom} (hhid : w.hid = (w.setHid ↑(killableFix E debts w)).hid)
    (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ m U₀ w E hi) :
    ∀ b ∈ L, b ∉ w.hid := by
  intro b hb hbhid
  obtain ⟨hblt, hbd, hbU⟩ := hL b hb
  obtain ⟨-, u, huS, hud, hub⟩ := View.not_mem_callUnprot_spec hblt hbd hbU
  rw [hhid] at hbhid
  obtain ⟨a, ha, hba⟩ := hbhid
  exact h.seen_not_mem_setHid_killableFix huS hud ⟨a, ha, w.le_trans hub hba⟩

theorem View.killableFix_callAt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {L : List Atom} (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead) :
    killableFix E debts (w.below hi L) = killableFix E debts w := by
  have hd : w.Fresh hi := h.above hi le_rfl
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead fun b hb => (hL b hb).2
  have hstep : ∀ S, killableStep E debts (w.below hi L) S = killableStep E debts w S := by
    intro S
    classical
    ext a
    simp only [killableStep, Finset.mem_filter, hd₁]
    refine and_congr_right fun haE => forall_congr' fun s => imp_congr_right fun hs => ?_
    have hslt : s.atom < hi := (h.debtsOk a haE s hs).1
    refine or_congr_right (exists_congr fun b => and_congr_right fun _ => ?_)
    rw [World.below_le_iff hd]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd k.1 (Nat.ne_of_lt hslt),
      fun k => .inl ⟨Nat.ne_of_lt hslt, k⟩⟩
  have go : ∀ n, (killableStep E debts (w.below hi L))^[n] ∅ = (killableStep E debts w)^[n] ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  exact go E.card

theorem View.hidSet_callAt (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {L : List Atom} (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ m U₀ w E hi) :
    ((w.below hi L).setHid ↑(killableFix E debts (w.below hi L))).hid =
      (w.setHid ↑(killableFix E debts w)).hid := by
  have hL' : ∀ b ∈ L, b < hi ∧ b ∉ w.dead := fun b hb => ⟨(hL b hb).1, (hL b hb).2.1⟩
  rw [h.killableFix_callAt hL']
  have hd : w.Fresh hi := h.above hi le_rfl
  ext x
  constructor
  · rintro ⟨a, ha, hle⟩
    rcases (World.below_le_iff hd).mp hle with ⟨-, hxa⟩ | ⟨rfl, rfl | ⟨b, hbL, hba⟩⟩
    · exact ⟨a, ha, hxa⟩
    · exact absurd (h.hiddenLt (killableFix_subset E debts w ha)) (lt_irrefl _)
    · obtain ⟨hblt, hbd, hbU⟩ := hL b hbL
      obtain ⟨-, u, huS, hud, hub⟩ := View.not_mem_callUnprot_spec hblt hbd hbU
      exact (h.seen_not_mem_setHid_killableFix huS hud ⟨a, ha, w.le_trans hub hba⟩).elim
  · rintro ⟨a, ha, hxa⟩
    exact ⟨a, ha, World.le_below hxa⟩

end BorrowCheck.BL
