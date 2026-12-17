module

public import BorrowCheck.BL.Typing.View
public import BorrowCheck.BL.Spec.FnServe

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A call whose lifetime parameters are atoms of the world, some unnamed by the caller, one possibly a
    fresh bottom `d = hi` allocated below given live atoms of the caller (`World.below`). Entering
    (`View.callAt`), returning (`View.retAt`: the reached world and bound are kept), and closing the bracket
    (`View.closeAt`: `d` is killed with everything below it, the caller's view holds again). -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC Relation

variable {ρ : Option Lifetime → Atom} {Γ Γf Γ'' : LftCtx} {I : Finset Lifetime} {w₀ w w₁ w' : World}
  {m hi hi' : Nat}

/-- The naming of a callee at atoms: its lifetimes name the given atoms, every other name `a₀`. -/
noncomputable def atNaming {A : Type} (bs : Lifetime → A) (a₀ : A) (L : Finset Lifetime) : Option Lifetime → A :=
  open Classical in fun
  | some α => if α ∈ L then bs α else a₀
  | none => a₀

theorem atNaming_of {A : Type} {bs : Lifetime → A} {a₀ : A} {L : Finset Lifetime} {γ : Lifetime} (hγ : γ ∈ L) :
    atNaming bs a₀ L (some γ) = bs γ := by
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

/-- Entering a callee at atoms: its lifetimes are frozen and name live atoms below `hi`, related as its
    constraints ask; everything below `hi` is its frame. -/
theorem View.callAt {bs : Lifetime → Atom} {a₀ : Atom} (hfr : Γf.frozen = Γf.live) (h0 : a₀ ∈ w.dead)
    (hb : ∀ α ∈ Γf.live, bs α < hi ∧ bs α ∉ w.dead)
    (hc : ∀ c ∈ Γf.constraints, w.le (bs c.shorter) (bs c.longer))
    (habove : ∀ z, hi ≤ z → w.Fresh z) :
    View (atNaming bs a₀ Γf.live) Γf Γf.live w hi hi w := by
  have hSlt : ∀ {x}, Seen (atNaming bs a₀ Γf.live) Γf hi x → x < hi := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact hx
    · rw [atNaming_of hγ]; exact (hb γ hγ).1
  refine ⟨le_rfl, fun γ hγ => ⟨by rw [hfr]; exact hγ, by rw [atNaming_of hγ]; exact (hb γ hγ).1⟩,
    fun γ hγ hγI => (hγI hγ).elim, fun hγ _ hγI => (hγI hγ).elim, fun a => ?_, fun _ _ => Iff.rfl,
    fun {x y} hx hy _ => ?_, fun {z y} _ hle hy => ?_, habove⟩
  · rcases a with _ | γ
    · exact iff_of_true h0 (.emptyDead rfl)
    by_cases hγ : γ ∈ Γf.live
    · rw [atNaming_of hγ]
      exact iff_of_false (hb γ hγ).2 fun k => k.not_live hγ
    · have e : atNaming bs a₀ Γf.live (some γ) = a₀ := by simp [atNaming, hγ]
      rw [e]; exact iff_of_true h0 (.dead rfl hγ)
  · refine ⟨fun k => .single (.inl ⟨hSlt hx, hSlt hy, k⟩), fun p => ?_⟩
    clear hy
    induction p with
    | refl => exact w.le_refl _
    | tail _ e ih =>
      refine w.le_trans ih ?_
      rcases e with ⟨-, -, k⟩ | ⟨γ, hγ, δ, -, rfl, rfl, k⟩
      · exact k
      · exact atNaming_le hc k hγ
  · refine .inl (by_contra fun k => ?_)
    have e := (habove z (not_lt.mp k)).2 y (.inl hle)
    exact k (e ▸ hSlt hy)

/-- Allocating the bracket atom `d = hi` below live atoms `L` of the caller: `d` is alive and below each
    of them, and everything from `hi + 1` on is still fresh. -/
theorem View.allocAt (h : View ρ Γ I w₀ m hi w) {L : List Atom} (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead) :
    hi ∉ (w.below hi L).dead ∧ (∀ b ∈ L, (w.below hi L).le hi b) ∧
      ∀ z, hi + 1 ≤ z → (w.below hi L).Fresh z := by
  have hd : w.Fresh hi := h.above hi le_rfl
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead fun b hb => (hL b hb).2
  refine ⟨by rw [hd₁]; exact hd.1, fun b hb => World.below_le hb, fun z hz => ⟨by rw [hd₁]; exact (h.above z (by omega)).1,
    fun b k => ?_⟩⟩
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

/-- What a callee entered at level `hi + 1` leaves at its return: deaths and order below the level as at
    entry, and every live atom below one of them equivalent to a live one of them. -/
structure RetAt (w₁ : World) (n hi' : Nat) (w' : World) : Prop where
  level : n ≤ hi'
  old : ∀ x, x < n → (x ∈ w'.dead ↔ x ∈ w₁.dead)
  le : ∀ {x y}, x < n → y < n → x ∉ w'.dead → (w'.le x y ↔ w₁.le x y)
  named : ∀ {z y}, z ∉ w'.dead → w'.le z y → y < n →
    z < n ∨ (z < hi' ∧ ((∃ x, x < n ∧ x ∉ w'.dead ∧ w'.le z x ∧ w'.le x z) ∨
      ∀ x, x < n → x ∉ w'.dead → w'.le x z → False))
  above : ∀ z, hi' ≤ z → w'.Fresh z

/-- Returning from a callee at atoms: its final view gives `RetAt` at the reached world and bound. -/
theorem View.retAt {bs : Lifetime → Atom} {a₀ : Atom} {ρ'' : Option Lifetime → Atom}
    (hb : ∀ α ∈ Γf.live, bs α < hi)
    (hc : ∀ c ∈ Γf.constraints, w₁.le (bs c.shorter) (bs c.longer))
    (h' : View ρ'' Γ'' Γf.live w₁ hi hi' w') (hle : Γ''.Le Γf)
    (hρ : ∀ α ∈ Γf.live, ρ'' (some α) = bs α) : RetAt w₁ hi hi' w' := by
  have hl : Γf.live = Γ''.live := le_live_eq hle
  refine ⟨h'.level, h'.old, fun {x y} hx hy hxd => ?_, fun {z y} hz k hy => ?_, h'.above⟩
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

/-- Closing the bracket WITHOUT killing it: `d = hi` was allocated below live atoms `L` of the caller, the
    callee ran at level `hi + 1` and reached `w'`; `d` stays alive as junk (nothing the caller sees lies below
    it) and the caller's view holds again in the reached world, at the reached bound. -/
theorem View.closeAtKeep (h : View ρ Γ I w₀ m hi w) {L : List Atom} (hL : ∀ b ∈ L, b ∉ w.dead)
    (hr : RetAt (w.below hi L) (hi + 1) hi' w') : View ρ Γ I w₀ m hi' w' := by
  have hd : w.Fresh hi := h.above hi le_rfl
  have hd₁ : (w.below hi L).dead = w.dead := World.below_dead hL
  have hhi : hi + 1 ≤ hi' := hr.level
  have F1 : ∀ x, x < hi → (x ∈ w'.dead ↔ x ∈ w.dead) := fun x hx => by
    rw [hr.old x (by unfold Atom at *; omega), hd₁]
  have F4 : ∀ {x y}, x < hi → y < hi + 1 → x ∉ w'.dead → (w'.le x y ↔ w.le x y) := fun {x y} hx hy hxd => by
    rw [hr.le (by unfold Atom at *; omega) hy hxd, World.below_le_iff hd]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd k.1 (by unfold Atom at *; omega),
      fun k => .inl ⟨by unfold Atom at *; omega, k⟩⟩
  have F3 : ∀ {x}, x < hi → x ∉ w'.dead → ¬ w'.le x hi := fun {x} hx hxd k => by
    have := hd.2 x (.inr ((F4 hx (by unfold Atom at *; omega) hxd).mp k))
    unfold Atom at *; omega
  have hlt : ∀ {x}, Anchor ρ Γ m w x → x < hi := by
    rintro x (⟨hx, -⟩ | ⟨β, hβ, rfl⟩)
    exacts [lt_of_lt_of_le hx h.level, h.name_lt hβ]
  have hAlive : ∀ {x}, Anchor ρ Γ m w x → x ∉ w.dead := by
    rintro x (⟨-, hx⟩ | ⟨β, hβ, rfl⟩)
    exacts [hx, h.alive_name hβ]
  have hAn : ∀ {x}, Anchor ρ Γ m w x → Anchor ρ Γ m w' x := by
    rintro x (⟨hxm, hxd⟩ | hn)
    · exact .inl ⟨hxm, fun k => hxd ((F1 x (lt_of_lt_of_le hxm h.level)).mp k)⟩
    · exact .inr hn
  have junkD : JunkAt ρ Γ m w' hi := fun x hx hxd k => F3 (h.seen_lt hx) hxd k
  have junkTrans : ∀ {x z}, JunkAt ρ Γ m w' x → w'.le z x → JunkAt ρ Γ m w' z := fun hj k x' hx' hxd' k' =>
    hj x' hx' hxd' (w'.le_trans k' k)
  have back : ∀ {x y}, x < hi → x ∉ w'.dead → w'.le x y → Seen ρ Γ m y →
      x < m ∨ (∃ a, Anchor ρ Γ m w' a ∧ w'.le x a ∧ w'.le a x) ∨ JunkAt ρ Γ m w' x := fun {x y} hx hxd k hy => by
    have hx₀ : x ∉ w.dead := fun k => hxd ((F1 x hx).mpr k)
    rcases h.named hx₀ ((F4 hx (by have := h.seen_lt hy; (unfold Atom at *; omega)) hxd).mp k) hy with hxm | ⟨-, ⟨a, ha, k₁, k₂⟩ | hj⟩
    · exact .inl hxm
    · have had : a ∉ w'.dead := fun k => hAlive ha ((F1 a (hlt ha)).mp k)
      exact .inr (.inl ⟨a, hAn ha, (F4 hx (by have := hlt ha; (unfold Atom at *; omega)) hxd).mpr k₁, (F4 (hlt ha) (by unfold Atom at *; omega) had).mpr k₂⟩)
    · exact .inr (.inr fun x' hx' hxd' k' => hj x' hx' (fun k'' => hxd' ((F1 x' (h.seen_lt hx')).mpr k''))
        ((F4 (h.seen_lt hx') (by unfold Atom at *; omega) hxd').mp k'))
  refine ⟨h.level.trans (by unfold Atom at *; omega), h.iface,
    fun γ hγ hγI => ⟨(h.loc γ hγ hγI).1, by have := (h.loc γ hγ hγI).2; (unfold Atom at *; omega)⟩,
    h.inj, fun a => (F1 _ (h.naming_lt a)).trans (h.dead a),
    fun x hx => (F1 x (lt_of_lt_of_le hx h.level)).trans (h.old x hx), fun {x y} hx hy hxd => ?_,
    fun {z y} hz hle hy => ?_, hr.above⟩
  · rw [F4 (h.seen_lt hx) (by have := h.seen_lt hy; (unfold Atom at *; omega)) hxd]
    exact h.le hx hy fun k => hxd ((F1 x (h.seen_lt hx)).mpr k)
  · have hy' : y < hi + 1 := by have := h.seen_lt hy; (unfold Atom at *; omega)
    rcases hr.named hz hle hy' with hzh | ⟨hzh', ⟨x, hx, hxd, k₁, k₂⟩ | hj⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hzh with hzh2 | e
      · rcases back hzh2 hz hle hy with hzm | k | hj
        · exact .inl hzm
        · exact .inr ⟨by unfold Atom at *; omega, .inl k⟩
        · exact .inr ⟨by unfold Atom at *; omega, .inr hj⟩
      · subst e
        exact .inr ⟨by unfold Atom at *; omega, .inr junkD⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx2 | e
      · rcases back hx2 hxd (w'.le_trans k₂ hle) hy with hxm | ⟨a, ha, k₁', k₂'⟩ | hj
        · exact .inr ⟨hzh', .inl ⟨x, .inl ⟨hxm, hxd⟩, k₁, k₂⟩⟩
        · exact .inr ⟨hzh', .inl ⟨a, ha, w'.le_trans k₁ k₁', w'.le_trans k₂' k₂⟩⟩
        · exact .inr ⟨hzh', .inr (junkTrans hj k₁)⟩
      · subst e
        exact .inr ⟨hzh', .inr (junkTrans junkD k₁)⟩
    · exact .inr ⟨hzh', .inr fun x' hx' hxd' k' => hj x' (by have := h.seen_lt hx'; (unfold Atom at *; omega)) hxd' k'⟩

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
theorem World.le_of_models {ρ' : Option Lifetime → CAtom} {Ξ : LftCtx} {w : World} (hm : FromBC.Models ρ' Ξ w)
    {a b : Option Lifetime} (hl : LftLe Ξ a b) (ha : (ρ' a).atom ∉ w.dead) : w.le (ρ' a).atom (ρ' b).atom :=
  World.le_of_outl ha (hm.le hl)

/-- From BC's facts at a call through a server (`Serves.call`) to the world facts the callee's entry asks:
    the callee's lifetimes read through `ρ[γ ↦ d]` are live atoms below `d + 1`, related as its constraints
    ask, once the bracket atom `d` lies below every live lifetime of the merged context `Γm`. -/
theorem atoms_at {ρ : Option Lifetime → CAtom} {Γm : LftCtx} {γ : Lifetime} {w₁ : World} {d : Atom}
    {f_d : FunDecl} {lγ : List Lifetime}
    (hm : FromBC.Models ρ Γm w₁) (hγ : γ ∉ Γm.live) (hdd : d ∉ w₁.dead)
    (hdl : ∀ y ∈ Γm.live, w₁.le d (ρ (some y)).atom)
    (hlive : ∀ y ∈ Γm.live, (ρ (some y)).atom ∉ w₁.dead ∧ (ρ (some y)).atom < d)
    (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hsub : ∀ α ∈ f_d.lifetimes, ∃ β ∈ lγ, f_d.lftSubst lγ α = some β)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer))
    (hval : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes) :
    (∀ α ∈ f_d.lifetimes, (Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom < d + 1 ∧
        (Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom ∉ w₁.dead) ∧
      ∀ c ∈ f_d.lifetimeConstraints, w₁.le ((Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.shorter)).atom)
        ((Function.update ρ (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.longer)).atom) := by
  have hmd : FromBC.Models (Function.update ρ (some γ) ⟨d, 0⟩) (Γm.freshBelow γ) w₁ :=
    FromBC.models_freshBelow hm hγ fun y hy v hv hdy =>
      World.dead_iff.mpr (v.dead_down (hv.1 _ _ (hdl y hy)) (World.dead_iff.mp hdy))
  have hat : ∀ β ∈ lγ, (Function.update ρ (some γ) ⟨d, 0⟩ (some β)).atom < d + 1 ∧
      (Function.update ρ (some γ) ⟨d, 0⟩ (some β)).atom ∉ w₁.dead := fun β hβ => by
    have hβl := hl β hβ
    by_cases e : β = γ
    · subst e; rw [Function.update_self]; exact ⟨Nat.lt_succ_self _, hdd⟩
    · rw [Function.update_of_ne (fun k => e (Option.some.inj k))]
      have hβm : β ∈ Γm.live := by
        rcases Finset.mem_insert.mp hβl with k | k
        · exact (e k).elim
        · exact k
      exact ⟨Nat.lt_succ_of_lt (hlive β hβm).2, (hlive β hβm).1⟩
  refine ⟨fun α hα => ?_, fun c hc => ?_⟩
  · obtain ⟨β, hβ, e⟩ := hsub α hα
    rw [e]; exact hat β hβ
  · obtain ⟨β, hβ, e⟩ := hsub c.shorter (hval c hc)
    refine World.le_of_models hmd (hcons c hc) ?_
    rw [e]; exact (hat β hβ).2

/-- The chain at a call through a server, on the world: the bracket `d` allocated below the atoms of the merged
    context's live names gives the callee's atoms and edges that `clG_enterAt` asks. -/
theorem callPtr_atoms {ρm : Option Lifetime → CAtom} {Γm : LftCtx} {γ : Lifetime} {d : Nat} {L : List Atom}
    {f_d : FunDecl} {lγ : List Lifetime}
    (h : View ρ Γ I w₀ m d w) (hM : FromBC.Models ρm Γm w) (hγ : γ ∉ Γm.live)
    (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead) (hLm : ∀ y ∈ Γm.live, (ρm (some y)).atom ∈ L)
    (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hsub : ∀ α ∈ f_d.lifetimes, ∃ β ∈ lγ, f_d.lftSubst lγ α = some β)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer))
    (hval : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes) :
    (∀ α ∈ f_d.lifetimes, (Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom < d + 1 ∧
        (Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ α)).atom ∉ (w.below d L).dead) ∧
      ∀ c ∈ f_d.lifetimeConstraints, (w.below d L).le ((Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.shorter)).atom)
        ((Function.update ρm (some γ) ⟨d, 0⟩ (f_d.lftSubst lγ c.longer)).atom) := by
  obtain ⟨hdd, hdl, -⟩ := h.allocAt hL
  have hFr : w.Fresh d := h.above d le_rfl
  have hw : w ≤ w.below d L := (World.ext_below hFr fun b hb => (hL b hb).2).1
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead fun b hb => (hL b hb).2
  exact atoms_at (hM.future hw) hγ hdd (fun y hy => hdl _ (hLm y hy))
    (fun y hy => ⟨by rw [hd₁]; exact (hL _ (hLm y hy)).2, (hL _ (hLm y hy)).1⟩) hl hsub hcons hval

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

end BorrowCheck.BL
