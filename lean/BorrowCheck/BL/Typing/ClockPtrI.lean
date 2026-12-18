module

public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FnServeCall

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L5: the bracket of a call through a pointer: the atoms below which it opens and the atoms of the callee are
    chosen on the world the clock reads, routing any unprotected lifetimes of the merged context `q.Γm`
    (outside `q.c '' Γc.live`) via a fresh `a_top` above `Good` (`BadAbove`) and the bracket atom `d_brk`
    (`BadLow`). -/

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC RawI
open Islands2 (Codes ExCodes)

universe uG

/-! ## `worldAbove`: constraining a fresh atom `a` above a list of live atoms `L` -/

/-- Constraining a fresh atom `a` above every atom in `L` (`b ≼ a` for each `b ∈ L`). -/
def worldAbove (w : World) (a : Atom) : List Atom → World
  | [] => w
  | b :: L => worldAbove (w.constrain b a) a L

theorem worldAbove_dead {w : World} {a : Atom} (ha : a ∉ w.dead) :
    ∀ L : List Atom, (worldAbove w a L).dead = w.dead
  | [] => rfl
  | b :: L => by
    have hd : (w.constrain b a).dead = w.dead := w.constrain_dead ha
    exact (worldAbove_dead (by rw [hd]; exact ha) L).trans hd

theorem worldAbove_hid {w : World} {a : Atom} (ha : a ∉ w.hid) :
    ∀ L : List Atom, (worldAbove w a L).hid = w.hid
  | [] => rfl
  | b :: L => by
    have hh : (w.constrain b a).hid = w.hid := w.constrain_hid ha
    exact (worldAbove_hid (by rw [hh]; exact ha) L).trans hh

theorem worldAbove_le_self {w : World} {a : Atom} :
    ∀ L : List Atom, w ≤ worldAbove w a L
  | [] => le_rfl
  | b :: L => (constrain_infl b a w).trans (worldAbove_le_self L)

theorem worldAbove_top {w : World} {a : Atom} (htop : ∀ y, w.le a y → y = a) :
    ∀ (L : List Atom) (y : Atom), (worldAbove w a L).le a y → y = a
  | [], y, h => htop y h
  | b :: L, y, h => by
    refine worldAbove_top (w := w.constrain b a) (fun z hz => ?_) L y h
    rcases hz with k | ⟨-, k⟩
    · exact htop z k
    · exact htop z k

theorem worldAbove_le_ne {w : World} {a : Atom} (htop : ∀ y, w.le a y → y = a) :
    ∀ (L : List Atom) {x y : Atom}, y ≠ a → ((worldAbove w a L).le x y ↔ w.le x y)
  | [], _, _, _ => Iff.rfl
  | b :: L, x, y, hy => by
    have htop' : ∀ z, (w.constrain b a).le a z → z = a := fun z hz => by
      rcases hz with k | ⟨-, k⟩ <;> exact htop z k
    rw [worldAbove, worldAbove_le_ne htop' L hy]
    constructor
    · rintro (k | ⟨-, k2⟩)
      · exact k
      · exact absurd (htop y k2) hy
    · exact .inl

theorem worldAbove_le_target {w : World} {a : Atom} (htop : ∀ y, w.le a y → y = a) :
    ∀ (L : List Atom) {x : Atom}, (worldAbove w a L).le x a ↔ w.le x a ∨ ∃ b ∈ L, w.le x b
  | [], x => by simp [worldAbove]
  | b :: L, x => by
    have htop' : ∀ z, (w.constrain b a).le a z → z = a := fun z hz => by
      rcases hz with k | ⟨-, k⟩ <;> exact htop z k
    rw [worldAbove, worldAbove_le_target htop' L]
    constructor
    · rintro ((k | ⟨k1, -⟩) | ⟨c, hc, k | ⟨k1, -⟩⟩)
      · exact .inl k
      · exact .inr ⟨b, List.mem_cons_self, k1⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc, k⟩
      · exact .inr ⟨b, List.mem_cons_self, k1⟩
    · rintro (k | ⟨c, hc, k⟩)
      · exact .inl (.inl k)
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact .inl (.inr ⟨k, w.le_refl a⟩)
        · exact .inr ⟨c, hc', .inl k⟩

theorem worldAbove_fresh {w : World} {a : Atom} (ha : a ∉ w.dead) (htop : ∀ y, w.le a y → y = a)
    {L : List Atom} {z : Atom} (hza : z ≠ a) (hzL : ∀ b ∈ L, z ≠ b) (hf : w.Fresh z) :
    (worldAbove w a L).Fresh z := by
  refine ⟨by rw [worldAbove_dead ha L]; exact hf.1, fun y hy => ?_⟩
  rcases hy with k | k
  · by_cases hya : y = a
    · subst hya
      rcases (worldAbove_le_target htop L).mp k with k0 | ⟨b, hb, k0⟩
      · exact absurd (hf.2 _ (.inl k0)).symm hza
      · exact absurd (hf.2 _ (.inl k0)).symm (hzL b hb)
    · exact hf.2 y (.inl ((worldAbove_le_ne htop L hya).mp k))
  · exact hf.2 y (.inr ((worldAbove_le_ne htop L hza).mp k))

/-- Extending `ClViewInv` by constraining a fresh retired atom `a_top ≥ hi` above live `Seen`-equivalent
    protected atoms `L`, recording `a_top` in `retired` and `D_dead`. -/
theorem ClViewInv.freshAbove {ρ : Option Lifetime → Atom} {Γ : LftCtx} {F : Iface}
    {E ownedEx retired D_dead : Finset Atom} {debts : Atom → Finset Slot} {hi : Nat} {w : World}
    (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) {a_top : Atom} {L : List Atom}
    (ha : hi ≤ a_top)
    (hL : ∀ b ∈ L, b < hi ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ F.level F.unprot w E hi)
    (hL_seen : ∀ b ∈ L, ∃ u, Seen ρ Γ F.level F.unprot u ∧ u ∉ w.dead ∧ w.le u b ∧ w.le b u) :
    ClViewInv ρ Γ F E ownedEx (insert a_top retired) (insert a_top D_dead) debts (a_top + 1)
      (worldAbove w a_top L) := by
  classical
  set w' := worldAbove w a_top L
  have haf : w.Fresh a_top := h.view.above a_top ha
  have htop : ∀ y, w.le a_top y → y = a_top := fun y hy => haf.2 y (.inl hy)
  have hwd : w'.dead = w.dead := worldAbove_dead haf.1 L
  have hah : a_top ∉ w.hid := by
    rw [h.hidEq]; rintro ⟨b, hb, hab⟩
    exact absurd (htop b hab ▸ h.view.hiddenLt (killableFix_subset E debts w hb)) (not_lt.mpr ha)
  have hwh : w'.hid = w.hid := worldAbove_hid hah L
  have hw_le : w ≤ w' := worldAbove_le_self L
  have hne_of_lt : ∀ {y}, y < hi → y ≠ a_top := fun hy e => absurd (e ▸ hy) (not_lt.mpr ha)
  have hle_lt : ∀ {x y}, y < hi → (w'.le x y ↔ w.le x y) := fun hy => worldAbove_le_ne htop L (hne_of_lt hy)
  have hAnchor_iff : ∀ {x}, Anchor ρ Γ F.level F.unprot w' x ↔ Anchor ρ Γ F.level F.unprot w x := fun {x} =>
    ⟨fun ha => ha.elim (fun ⟨hp, hxd⟩ => .inl ⟨hp, by rwa [hwd] at hxd⟩) .inr,
     fun ha => ha.elim (fun ⟨hp, hxd⟩ => .inl ⟨hp, by rwa [hwd]⟩) .inr⟩
  have hfix_eq : killableFix E debts w' = killableFix E debts w :=
    killableFix_congr_world hwd fun _ _ _ _ b hbE => hle_lt (h.view.hiddenLt hbE)
  have hhid_eq : w'.hid = (w'.setHid ↑(killableFix E debts w')).hid := by
    rw [hwh, h.hidEq, hfix_eq]
    ext x
    constructor
    · rintro ⟨b, hb, hxb⟩; exact ⟨b, hb, hw_le.1 _ _ hxb⟩
    · rintro ⟨b, hb, hxb⟩; exact ⟨b, hb, (hle_lt (h.view.hiddenLt (killableFix_subset E debts w hb))).mp hxb⟩
  have hv' : BL.View ρ Γ F.names F.base F.level F.hidden F.unprot E ownedEx (insert a_top retired) debts (a_top + 1) w' := by
    have hhi_le_succ : hi ≤ a_top + 1 := Nat.le_succ_of_le ha
    refine ⟨h.view.level.trans hhi_le_succ, h.view.entrySub, h.view.unprotLt,
      h.view.deadMono.trans hw_le.2, h.view.iface,
      fun γ hγ hγI => ⟨(h.view.loc γ hγ hγI).1, lt_of_lt_of_le (h.view.loc γ hγ hγI).2 hhi_le_succ⟩,
      h.view.inj, fun a => by rw [hwd]; exact h.view.dead a,
      fun x hx => by rw [hwd]; exact h.view.old x hx,
      fun {x y} hx hy hxd => by rw [hle_lt (h.view.seen_lt hy)]; exact h.view.le hx hy (by rwa [hwd] at hxd),
      fun {z y} hz hle hy => ?_,
      fun z hz => worldAbove_fresh haf.1 htop (Nat.ne_of_gt (Nat.lt_of_succ_le hz))
        (fun b hb => Nat.ne_of_gt (lt_of_lt_of_le (hL b hb).1 (ha.trans (Nat.le_of_succ_le hz))))
        (h.view.above z (ha.trans (Nat.le_of_succ_le hz))),
      fun a haE => ⟨lt_of_lt_of_le (h.view.hiddenLt haE) hhi_le_succ, by rw [hwd]; exact h.view.hiddenAlive haE,
        (h.view.hiddenOk a haE).2.2.1, (h.view.hiddenOk a haE).2.2.2⟩,
      fun a haE y hy hle => h.view.hiddenTop a haE y hy ((hle_lt (h.view.seen_lt hy)).mp hle),
      fun a₁ ha₁ a₂ ha₂ h12 h21 => h.view.hiddenAntisym a₁ ha₁ a₂ ha₂
        ((hle_lt (h.view.hiddenLt ha₂)).mp h12) ((hle_lt (h.view.hiddenLt ha₁)).mp h21),
      fun a haE x hx hxd hle => ?_,
      fun a haE s hs => ⟨lt_of_lt_of_le (h.view.debtsOk a haE s hs).1 hhi_le_succ,
        hw_le.1 _ _ (h.view.debtsOk a haE s hs).2.1,
        fun hle => (h.view.debtsOk a haE s hs).2.2 ((hle_lt (h.view.debtsOk a haE s hs).1).mp hle)⟩,
      fun a haO => ⟨lt_of_lt_of_le (h.view.ownedOk a haO).1 hhi_le_succ, by rw [hwd]; exact (h.view.ownedOk a haO).2.1,
        (h.view.ownedOk a haO).2.2.1, (h.view.ownedOk a haO).2.2.2.1, (h.view.ownedOk a haO).2.2.2.2⟩,
      h.view.ownedLive, h.view.ownedSub, fun a haR => ?_,
      fun x hx hxd hxE => (h.view.unpacked x hx (by rwa [hwd] at hxd) hxE).imp_right Finset.mem_insert_of_mem⟩
    · rw [hwd] at hz
      have hle₀ : w.le z y := (hle_lt (h.view.seen_lt hy)).mp hle
      have hzne : z ≠ a_top := fun e => absurd (htop y (e ▸ hle₀) ▸ h.view.seen_lt hy) (not_lt.mpr ha)
      rcases h.view.named hz hle₀ hy with hzm | ⟨hzlt, ⟨x, hxA, k₁, k₂⟩ | hj⟩
      · exact .inl hzm
      · refine .inr ⟨lt_of_lt_of_le hzlt hhi_le_succ, .inl ⟨x, hAnchor_iff.mpr hxA,
          hw_le.1 _ _ k₁, hw_le.1 _ _ k₂⟩⟩
      · refine .inr ⟨lt_of_lt_of_le hzlt hhi_le_succ, .inr fun x' hx' hxd' k' => ?_⟩
        exact hj x' hx' (by rwa [hwd] at hxd') ((worldAbove_le_ne htop L hzne).mp k')
    · rw [hwd] at hxd
      have hle₀ : w.le x a := (hle_lt (h.view.hiddenLt haE)).mp hle
      have hxlt : x < hi := by
        by_contra hge
        have ex := (h.view.above x (not_lt.mp hge)).2 a (.inl hle₀)
        exact hge (ex ▸ h.view.hiddenLt haE)
      rcases h.view.hiddenDebts a haE x hxlt hxd hle₀ with hax | hpj | ⟨s, hs, hxs⟩
      · exact .inl (hw_le.1 _ _ hax)
      · refine .inr (.inl fun z hz hzd kle => ?_)
        exact hpj z hz (by rwa [hwd] at hzd) ((hle_lt hxlt).mp kle)
      · exact .inr (.inr ⟨s, hs, hw_le.1 _ _ hxs⟩)
    · rcases Finset.mem_insert.mp haR with rfl | haR'
      · refine ⟨Nat.lt_succ_self _,
          fun hp => absurd (lt_of_lt_of_le hp.1 (h.view.level.trans ha)) (lt_irrefl _),
          fun haE => absurd (lt_of_lt_of_le (h.view.hiddenLt haE) ha) (lt_irrefl _),
          fun haO => absurd (lt_of_lt_of_le (h.view.ownedOk a haO).1 ha) (lt_irrefl _),
          .inr (h.view.level.trans ha)⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := h.view.retiredOk a haR'
        exact ⟨lt_of_lt_of_le h1 hhi_le_succ, h2, h3, h4, h5⟩
  refine ⟨hv', h.ifaceOk, h.baseLe.trans hw_le, hhid_eq,
    fun b hb => Finset.mem_insert_of_mem (h.deadSub b (hwd ▸ hb)),
    Finset.insert_subset_insert a_top h.retiredSub, ?_, ?_,
    fun x hx => by rw [hwd]; exact h.stackProtOld x hx,
    fun x hx hxd => by rw [hwh]; exact h.stackProtNotHid x hx (hwd ▸ hxd),
    h.entryUnsealed, fun z hz1 hz2 hz3 hzd => h.stackUnprotDichot z hz1 hz2 hz3 (hwd ▸ hzd),
    ?_, ?_, ?_, ?_⟩
  · intro z hzd hnf
    rw [hwd] at hzd
    by_cases hza : z = a_top
    · exact .inr (.inr (.inr (hza ▸ Finset.mem_insert_self _ _)))
    · by_cases hfz : w.Fresh z
      · have hzL : z ∈ L := by
          by_contra hnotL
          exact hnf (worldAbove_fresh haf.1 htop hza (fun b hb e => hnotL (e ▸ hb)) hfz)
        obtain ⟨u, huS, -, huz, -⟩ := hL_seen z hzL
        have ez : z = u := (hfz.2 u (.inr huz)).symm
        rcases ez ▸ huS with hp | ⟨γ, hγ, e⟩
        · exact .inl hp
        · by_cases hI : γ ∈ F.names
          · exact .inl (e ▸ (h.view.iface γ hI).2)
          · exact .inr (.inr (.inl (e ▸ h.view.ownedLive γ hγ hI)))
      · exact (h.allAccounted z hzd hfz).imp_right fun k => k.imp_right fun k' => k'.imp_right Finset.mem_insert_of_mem
  · intro z hz1 hz2 hz3 hfb
    have hfw := h.freshPres z hz1 hz2 hz3 hfb
    have hza : z ≠ a_top := hne_of_lt (lt_of_lt_of_le hz1 h.view.level)
    have hzL : ∀ b ∈ L, z ≠ b := fun b hb e => by
      subst e
      obtain ⟨hblt, hbd, hbU⟩ := hL z hb
      obtain ⟨-, u, huS, _, huz⟩ := View.not_mem_callUnprot_spec hblt hbd hbU
      have eu := hfw.2 u (.inr huz)
      rcases eu ▸ huS with hp | ⟨γ, hγ, e⟩
      · exact hp.2 hz2
      · by_cases hI : γ ∈ F.names
        · exact (h.view.iface γ hI).2.2 (e ▸ hz2)
        · rcases (h.view.ownedOk _ (h.view.ownedLive γ hγ hI)).2.2.2.2 with k1 | k2
          · exact hz3 (e ▸ k1)
          · exact absurd (e ▸ hz1) (not_lt.mpr k2)
    exact worldAbove_fresh haf.1 htop hza hzL hfw
  · intro z hz1 hz2 hz3 hzd hbpj u hu hud huz
    rw [hwd] at hzd hud
    exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj u hu hud ((hle_lt (lt_of_lt_of_le hz1 h.view.level)).mp huz)
  · intro x hx hxd y hy hxy
    rw [hwd] at hxd
    obtain ⟨u, huP, hud, hxu, huy⟩ := h.stackProtSeen x hx hxd y hy ((hle_lt (h.view.seen_lt hy)).mp hxy)
    exact ⟨u, huP, by rw [hwd]; exact hud, hxu, hw_le.1 _ _ huy⟩
  · intro x hx hxd b hbE hxb
    rw [hwd] at hxd
    rcases h.stackProtEx x hx hxd b hbE ((hle_lt (h.view.hiddenLt hbE)).mp hxb) with ⟨u, hu, hud, hxu, hub⟩ | ⟨s, hs, hxs⟩
    · exact .inl ⟨u, hu, by rw [hwd]; exact hud, hxu, hw_le.1 _ _ hub⟩
    · exact .inr ⟨s, hs, hw_le.1 _ _ hxs⟩
  · intro z hz1 hzd y hyd hzy
    rw [hwd] at hzd hyd
    by_cases hya : y = a_top
    · subst y
      rcases (worldAbove_le_target htop L).mp hzy with k0 | ⟨b, hbL, hzb⟩
      · have ez : z = a_top := haf.2 z (.inr k0)
        exact absurd (ez ▸ lt_of_lt_of_le (lt_of_lt_of_le hz1 h.ifaceOk.stackLe) h.view.level) (not_lt.mpr ha)
      · obtain ⟨u, huS, hud, hub, hbu⟩ := hL_seen b hbL
        have hzu : w.le z u := w.le_trans hzb hbu
        have hua' : w'.le u a_top := (worldAbove_le_target htop L).mpr (.inr ⟨b, hbL, hub⟩)
        rcases h.stackAll z hz1 hzd u hud hzu with hle0 | ⟨x, hx, hxd, hzx, hxu⟩
        · rcases huS with huP | ⟨γ, hγ, rfl⟩
          · have hud0 : u ∉ F.base.dead := fun k => hud (h.baseLe.2 k)
            have hult : u < F.stackLevel := by
              by_contra hge
              have eq := (h.ifaceOk.stackBaseAbove u (not_lt.mp hge) (h.ifaceOk.stackDeadEq ▸ hud0)).2 z (.inr hle0)
              exact absurd (eq ▸ hz1) hge
            exact .inr ⟨u, .inl ⟨⟨hult, fun k => huP.2 (h.ifaceOk.stackUnprotSub k)⟩,
              fun hbpj => hbpj u (.inl huP) hud0 (F.base.le_refl u)⟩, by rw [hwd]; exact hud, hle0, hua'⟩
          · by_cases hγI : γ ∈ F.names
            · have huP := (h.view.iface γ hγI).2
              have hud0 : ρ (some γ) ∉ F.base.dead := fun k => hud (h.baseLe.2 k)
              have hult : ρ (some γ) < F.stackLevel := by
                by_contra hge
                have eq := (h.ifaceOk.stackBaseAbove _ (not_lt.mp hge) (h.ifaceOk.stackDeadEq ▸ hud0)).2 z (.inr hle0)
                exact absurd (eq ▸ hz1) hge
              exact .inr ⟨ρ (some γ), .inl ⟨⟨hult, fun k => huP.2 (h.ifaceOk.stackUnprotSub k)⟩,
                fun hbpj => hbpj _ (.inl huP) hud0 (F.base.le_refl _)⟩, by rw [hwd]; exact hud, hle0, hua'⟩
            · rcases (h.view.ownedOk _ (h.view.ownedLive γ hγ hγI)).2.2.2.2 with hγF | hγGe
              · exact .inr ⟨ρ (some γ), .inr hγF, by rw [hwd]; exact hud, hle0, hua'⟩
              · have hud_s : ρ (some γ) ∉ F.stackBase.dead := fun k =>
                  hud (h.baseLe.2 (h.ifaceOk.stackBaseLe.2 k))
                have eq := (h.ifaceOk.stackBaseAbove _ (h.ifaceOk.stackLe.trans hγGe) hud_s).2 z (.inr hle0)
                exact absurd (eq ▸ hz1) (not_lt.mpr (h.ifaceOk.stackLe.trans hγGe))
        · exact .inr ⟨x, hx, by rw [hwd]; exact hxd, hzx, w'.le_trans (hw_le.1 _ _ hxu) hua'⟩
    · rcases h.stackAll z hz1 hzd y hyd ((worldAbove_le_ne htop L hya).mp hzy) with hle0 | ⟨x, hx, hxd, hzx, hxy⟩
      · exact .inl hle0
      · exact .inr ⟨x, hx, by rw [hwd]; exact hxd, hzx, hw_le.1 _ _ hxy⟩

/-! ## Clock facts and pointer-call helpers -/

section CorePtr

variable {GF : BundledGFunctors.{uG, uG, uG}} {ι : Interp CAtom} {F : Iface} {Γ Γf : LftCtx}
  {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc K B)]
  {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] [IslandsEx GF (LCode Loc K B) interpR]
  {P J : tProp GF (LCode Loc K B)}

/-- The served fact at a node of code `sk` and shape `sh`, with the slot atoms of a reading `τr`, by the item `g`. -/
abbrev servedRd (ι : Interp CAtom) (sk : Ty) (sh : BC.Shape) (τr : Ty) (g : String) (shs : List BC.Shape) :
    World → Prop :=
  fun w => servesBC w (.item g shs) [] (.ty sk sh) (τr.slots.map ι.lft)

/-- The served fact at the node of a pointer type `τc` read through `ι` (any type variables), by the item `g`. -/
abbrev servedNode (ι : Interp CAtom) (τc : Ty) (g : String) (shs : List BC.Shape) : World → Prop :=
  fun w => servesBC w (.item g shs) [] (.ty ((τc.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf τc))
    ((τc.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)

/-- A fact of the clock's worlds, stable along the future, enters the registry's content. -/
theorem clG_fact {φ : World → Prop}
    (hφ : ∀ w hi E ownedEx retired debts,
      BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w → φ w)
    (hst : ∀ w v, w ≤ v → φ w → φ v) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG (interpR := interpR) ι F Γ iprop(fact φ ∗ P) :=
  (clGo_now_view (interp := interpR) hφ).trans
    (clGo_mono ((sep_mono_left (fact_of_stable hst)).trans sep_left_comm.1))

/-- A fact the registry's content tells of the world comes out. -/
theorem cl_pure_out {w : World} {p : Prop} {X : tProp GF (LCode Loc K B)} :
    Cl (interp := interpR) w iprop(⌜p⌝ ∧ X) ⊢ ⌜p⌝ ∗ Cl (interp := interpR) w X := by
  have h1 : iprop(⌜p⌝ ∧ X) ⊢@{tProp GF (LCode Loc K B)} ∃ Q, ⌜p ∧ Q = X⌝ ∧ Q :=
    pure_elim_left fun hp => (and_intro (pure_intro ⟨hp, rfl⟩) .rfl).trans
      (exists_intro (Ψ := fun Q => iprop(⌜p ∧ Q = X⌝ ∧ Q)) X)
  refine (IslandsG.cl_mono h1).trans (IslandsG.cl_existsP.trans (exists_elim fun Q => pure_elim_left fun ⟨hp, e⟩ => ?_))
  subst e
  exact emp_sep.2.trans (sep_mono_left (pure_intro hp))

theorem cl_fact {w : World} {φ : World → Prop} {X : tProp GF (LCode Loc K B)} (hX : X ⊢ fact φ ∗ X) :
    Cl (interp := interpR) w X ⊢ ⌜φ w⌝ ∗ Cl (interp := interpR) w X := by
  refine IslandsG.get.trans ((IslandsG.cl_mono ?_).trans cl_pure_out)
  refine (sep_mono_right hX).trans (sep_assoc.2.trans ((sep_mono_left
    ((sep_mono_right fact_elim).trans RawI.now_sep_now)).trans (now_sep.1.trans (and_mono_left ?_))))
  exact fun _ _ => pure_mono fun ⟨e, h⟩ => e ▸ h

/-- Facts of the world, kept as persistent orders between codes. -/
theorem now_leAll {X : Type} {R : X → Prop} {r q : X → LCode Loc K B} :
    now (fun u => ∀ x, R x → Islands2.Codes.le u (r x) (q x)) ⊢@{tProp GF (LCode Loc K B)}
      □ (∀ x, ⌜R x⌝ → leF (r x) (q x)) :=
  intuitionistically_intro <| forall_intro fun x => imp_intro_swap <| pure_elim_left fun hx =>
    (now_mono fun _ k => k x hx).trans (fact_of_stable fun _ _ hv k => Islands2.Laws.le_mono hv k)

/-- Constraining a live unhidden atom `a` above every atom in `L` on a stable registry. -/
theorem cl_above (hP : Stable P) (a : Atom) : ∀ (L : List Atom) {w : World}, a ∉ w.dead → a ∉ w.hid →
    Cl (interp := interpR) w P ⊢ |==> Cl (interp := interpR) (worldAbove w a L) P
  | [], _, _, _ => BIUpdate.intro
  | b :: L, w, ha, hah => by
    refine ((IslandsG.cl_mono (stable_tick (constrain_infl b a) hP)).trans
      (IslandsG.tick_constrain b a ha hah)).trans
      ((BIUpdate.mono (cl_above hP a L (w := w.constrain b a)
        (by rw [w.constrain_dead ha]; exact ha) (by rw [w.constrain_hid hah]; exact hah))).trans BIUpdate.trans)

theorem lftSubst_callAct {f_d : FunDecl} {lγ : List Lifetime} (hlen : lγ.length = f_d.lifetimes.length)
    {α : Lifetime} (hα : α ∈ f_d.lifetimes) : f_d.lftSubst lγ α = some (callAct f_d lγ α) := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.lifetimes.findIdx? (fun β => decide (β = α)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨α, hα, by simp⟩)
  have hjl : j < lγ.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  simp [FunDecl.lftSubst, callAct, hj, List.getElem?_eq_getElem hjl]

/-- **The selection of a call through a pointer**, on the world: the callee's lifetimes read through the merged
    naming, the fresh lifetime at the bracket atom, are alive and protected below the bracket and ordered as its
    constraints ask. -/
theorem ptr_select {ρ : Option Lifetime → Atom} {ρm : Option Lifetime → CAtom} {Γm : LftCtx}
    {I : Finset Lifetime} {w₀ w : World} {m d : Nat} {E₀ U₀ E ownedEx retired : Finset Atom}
    {debts : Atom → Finset Slot} {γ : Lifetime} {L : List Atom} {f_d : FunDecl} {lγ : List Lifetime}
    (hc : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (h : BL.View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts d w) (hM : FromBC.Models ρm Γm w) (hγ : γ ∉ Γm.live)
    (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ m U₀ w E d)
    (hLm : ∀ y ∈ Γm.live, (ρm (some y)).atom ∈ L)
    (hlen : lγ.length = f_d.lifetimes.length) (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) :
    (∀ α ∈ (f_d.lftCtx hc).live,
        Prot (d + 1) (callUnprot ρ Γ m U₀ w E d)
          (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ α))).atom ∧
        (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ α))).atom ∉ (w.below d L).dead) ∧
      ∀ c ∈ (f_d.lftCtx hc).constraints, (w.below d L).le
        (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ c.shorter))).atom
        (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ c.longer))).atom := by
  obtain ⟨h₁, h₂⟩ := callPtr_atoms h hM hγ hL hLm hl (fun α hα => lftSubst_mem hlen hα) hcons
    (fun c hc' => (hc c hc').1)
  refine ⟨fun α hα => ?_, fun c hc' => ?_⟩
  · have hα' : α ∈ f_d.lifetimes := List.mem_toFinset.1 hα
    rw [← lftSubst_callAct hlen hα']; exact h₁ α hα'
  · have hc'' : c ∈ f_d.lifetimeConstraints := List.mem_toFinset.1 hc'
    rw [← lftSubst_callAct hlen (hc c hc'').1, ← lftSubst_callAct hlen (hc c hc'').2]
    exact h₂ c hc''

/-- Generalized pointer-call selection directly from a model `hmd` of `Γm.freshBelow γ` at `w₁`. -/
theorem ptr_select_of_models {ρ' : Option Lifetime → CAtom} {Γm : LftCtx} {γ : Lifetime} {w₁ : World}
    {d : Nat} {U₁ : Finset Atom} {f_d : FunDecl} {lγ : List Lifetime}
    (hc : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (hmd : FromBC.Models ρ' (Γm.freshBelow γ) w₁)
    (hat : ∀ α ∈ (Γm.freshBelow γ).live, Prot (d + 1) U₁ (ρ' (some α)).atom ∧ (ρ' (some α)).atom ∉ w₁.dead)
    (hlen : lγ.length = f_d.lifetimes.length) (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) :
    (∀ α ∈ (f_d.lftCtx hc).live,
        Prot (d + 1) U₁ (ρ' (some (callAct f_d lγ α))).atom ∧
        (ρ' (some (callAct f_d lγ α))).atom ∉ w₁.dead) ∧
      ∀ c ∈ (f_d.lftCtx hc).constraints, w₁.le
        (ρ' (some (callAct f_d lγ c.shorter))).atom
        (ρ' (some (callAct f_d lγ c.longer))).atom := by
  have hat' : ∀ α ∈ f_d.lifetimes, Prot (d + 1) U₁ (ρ' (some (callAct f_d lγ α))).atom ∧
      (ρ' (some (callAct f_d lγ α))).atom ∉ w₁.dead := fun α hα => by
    obtain ⟨β, hβ, heq⟩ := lftSubst_mem hlen hα
    have hact := lftSubst_callAct hlen hα
    rw [hact] at heq
    have hβ' := hl β hβ
    rw [← Option.some.inj heq] at hβ'
    exact hat _ hβ'
  refine ⟨fun α hα => hat' α (List.mem_toFinset.mp hα), fun c hc' => ?_⟩
  have hc'' : c ∈ f_d.lifetimeConstraints := List.mem_toFinset.mp hc'
  have h1 := lftSubst_callAct hlen (hc c hc'').1
  have h2 := lftSubst_callAct hlen (hc c hc'').2
  have hle := hcons c hc''
  rw [h1, h2] at hle
  exact World.le_of_models hmd hle (hat' c.shorter (hc c hc'').1).2

/-- What a call through a pointer chooses on a world: the merged naming and context, the collapse of the caller's
    names, the fresh lifetime and the callee's instance. -/
structure PtrQ where
  ρm : Option Lifetime → CAtom
  Γm : LftCtx
  c : Lifetime → Lifetime
  γ : Lifetime
  lγ : List Lifetime
  τv : List Ty

/-- The choice `q` is good at `w`. -/
def PtrData (ι : Interp CAtom) (Γ : LftCtx) (f_d : FunDecl) (shs : List BC.Shape) (τs : List Ty) (τ_out : Ty)
    (αs : List Lifetime) (w : World) (q : PtrQ) : Prop :=
  FromBC.Models q.ρm q.Γm w ∧ (∀ a ∈ q.Γm.live, (q.ρm (some a)).atom ∉ w.dead) ∧ q.ρm none = ι.lft none ∧
    LftMorph (Option.map q.c) Γ q.Γm ∧ (∀ a ∈ Γ.live, q.c a ∈ q.Γm.live) ∧
    (∀ a, ∀ u, w ≤ u → Worlds.dead u (q.ρm (some (q.c a))) = Worlds.dead u (ι.lft (some a))) ∧
    q.τv.map Ty.shape = shs ∧ PtrInst Adts.decls f_d q.τv τs τ_out αs q.Γm q.c q.γ q.lγ

theorem ptrData_exists {g : String} {shs : List BC.Shape} {f_d : FunDecl} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ_out : Ty} {αs : List Lifetime} {w : World}
    (hDw : Adts.decls.WellFormed) (hf : Adts.decls.HasFunDecl g f_d) (hm : FromBC.Models ι.lft Γ w)
    (hlive : ∀ a ∈ Γ.live, Worlds.dead w (ι.lft (some a)) = false)
    {sk : Ty} {sh : BC.Shape} (hS : servesBC w (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ι.lft))
    (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ q, PtrData ι Γ f_d shs τs τ_out αs w q := by
  obtain ⟨ρm, Γm, c, γ, lγ, τv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    serves_callAt hDw hf hS hrc hm hlive hτ hαlen hαlive hsat hlivek hliveout
  exact ⟨⟨ρm, Γm, c, γ, lγ, τv⟩, h₁, fun a ha hd => Bool.eq_false_iff.1 (h₂ a ha) (World.dead_iff.2 hd), h₃, h₄, h₅,
    h₆, h₇, h₈⟩

/-- A fact the registry's content tells, read at the clock's worlds, comes out as BC's. -/
theorem clG_fact_pure {φ : World → Prop} {p : Prop} {P : tProp GF (LCode Loc K B)} (hX : P ⊢ fact φ ∗ P)
    (hp : ∀ w hi E ownedEx retired debts,
      BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w → φ w → p) :
    ClG (interpR := interpR) ι F Γ P ⊢ ⌜p⌝ ∗ ClG (interpR := interpR) ι F Γ P :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    have hX' : iprop(clExRes (GF := GF) (C := LCode Loc K B) (interp := interpR) F E ownedEx D_dead debts ∗
          RdI ∗ P) ⊢@{tProp GF (LCode Loc K B)}
        fact φ ∗ iprop(clExRes (GF := GF) (C := LCode Loc K B) (interp := interpR) F E ownedEx D_dead debts ∗
          RdI ∗ P) := by
      iintro ⟨Hex, HRd, HP⟩
      ihave ⟨#Hf, HP⟩ := hX $$ HP
      isplitl []
      · iexact Hf
      · iframe
    refine (cl_fact (interpR := interpR) (w := w) hX').trans ?_
    iintro ⟨%hw, Hc⟩
    isplitr
    · ipureintro; exact hp w hi E ownedEx retired debts hinv.view hw
    · unfold ClG; iapply (clGo_intro hinv); iexact Hc

end CorePtr

/-! ## World-free pointer-type reading and frame lemmas -/

section PtrPure

/-- The world of a view is a frame of its base. -/
theorem view_frame {ρ : Option Lifetime → Atom} {Γ : LftCtx} {I : Finset Lifetime} {w₀ w : World}
    {m hi : Nat} {E₀ U₀ E ownedEx retired : Finset Atom} {debts : Atom → Finset Slot}
    (h : BL.View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) : FrameOf w₀ m U₀ w :=
  h.frameOf

/-- **The reading of a served pointer type** (§70 as revised): a served node has a closed shape, so the realisation
    of the variables gives the reading package of `CodesOk.ptrPack`. -/
theorem ptr_pack {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ₀ : Subst} {ι : Interp CAtom} {F : Iface}
    (hDw : Adts.decls.WellFormed) (hA : AgreeI D Δ ι σ₀ F) {T : Ty} (hT : T.WellFormed Adts.decls Δ)
    (X : Finset Lifetime) (hXT : ∀ x ∈ T.fullLifetimes, x ∈ X) {w : World} {g : String} {shs : List BC.Shape}
    (hS : servedNode ι T g shs w) :
    ∃ (σ : Subst) (ρ : Option Lifetime → CAtom) (N : List Lifetime),
      ρ none = ι.lft none ∧
      (∀ x ∈ X, σ.lftVars x = some x ∧ ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, x ∉ X) ∧
      (∀ x, x ∉ N → ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) ∧
      ((T.subst σ).resolveIte ι.sym).WellFormed Adts.decls TyVarCtx.empty ∧
      ((T.subst σ).resolveIte ι.sym).ReadsCode ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T) ∧
      ((T.subst σ).resolveIte ι.sym).slots.map ρ = (T.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms ∧
      (∀ {U : Ty}, U.WellFormed Adts.decls Δ → U.allTypeVars ⊆ T.allTypeVars → (∀ x ∈ U.fullLifetimes, x ∈ X) →
        shareIn ι U = shareIn { ι with lft := ρ } ((U.subst σ).resolveIte ι.sym)) ∧
      (∀ {U : Ty} {Γ : LftCtx}, U.allTypeVars ⊆ T.allTypeVars → U.LiveLifetimes Γ → (∀ x ∈ Γ.live, x ∈ X) →
        ((U.subst σ).resolveIte ι.sym).LiveLifetimes (Γ.addLives N)) ∧
      ∃ (Td : TypeDecl) (θs : List Ty), (∀ t ∈ θs, t.Closed) ∧
        ∀ U : Ty, (∀ x ∈ U.fullLifetimes, x ∈ X) → U.subst σ = U.substTy Td θs := by
  obtain ⟨vs, hvs⟩ := hA.fin
  refine (hA.codes w).ptrPack hDw hvs hT (by_contra fun hn => servesBC_not_closed hn hS) X hXT

/-- A view models its context, its live names alive. -/
theorem view_live {ρ : Option Lifetime → CAtom} {Γ : LftCtx} {I : Finset Lifetime} {w₀ w : World}
    {m hi : Nat} {E₀ U₀ E ownedEx retired : Finset Atom} {debts : Atom → Finset Slot}
    (hv : BL.View (catom ∘ ρ) Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) :
    FromBC.Models ρ Γ w ∧ ∀ a ∈ Γ.live, Worlds.dead w (ρ (some a)) = false :=
  ⟨hv.models, fun _ ha => Bool.eq_false_iff.2 fun hd => hv.alive_name ha (World.dead_iff.1 hd)⟩

/-- **The context of a reading, on the clock**, also tracking that every live atom is `Seen`. -/
theorem ptr_ctx_seen {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
    (hA : AgreeI D Δ ι σ F) {ρ : Option Lifetime → CAtom} {N : List Lifetime} (h0 : ρ none = ι.lft none)
    (hNΓ : ∀ x ∈ N, x ∉ Γ.live) (hout : ∀ x, x ∉ N → ρ (some x) = ι.lft (some x))
    (hNa : ∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) {w : World} {hi : Nat}
    {E ownedEx retired : Finset Atom} {debts : Atom → Finset Slot}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w) :
    FromBC.Models ρ (Γ.addLives N) w ∧
      ∀ a ∈ (Γ.addLives N).live, Worlds.dead w (ρ (some a)) = false ∧
        Seen (catom ∘ ι.lft) Γ F.level F.unprot (ρ (some a)).atom := by
  have hvl := view_live hv
  refine ⟨FromBC.models_addLives hvl.1 hNΓ h0 hout, fun a ha => ?_⟩
  by_cases haN : a ∈ N
  · obtain ⟨b, hb⟩ := hNa a haN
    exact ⟨hA.codeLive b _ hb w hv.frameOf, .inl (hA.codeProt b _ hb)⟩
  · rw [hout a haN]
    rw [LftCtx.addLives_live, Finset.mem_union, List.mem_toFinset] at ha
    have haΓ := ha.resolve_right haN
    exact ⟨hvl.2 a haΓ, .inr ⟨a, haΓ, rfl⟩⟩

/-- **The context of a reading, on the clock.** A naming that is `ι`'s outside fresh names `N` read at code atoms
    models `Γ` widened by `N` at every world of the clock, its live names alive. -/
theorem ptr_ctx {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
    (hA : AgreeI D Δ ι σ F) {ρ : Option Lifetime → CAtom} {N : List Lifetime} (h0 : ρ none = ι.lft none)
    (hNΓ : ∀ x ∈ N, x ∉ Γ.live) (hout : ∀ x, x ∉ N → ρ (some x) = ι.lft (some x))
    (hNa : ∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) {w : World} {hi : Nat}
    {E ownedEx retired : Finset Atom} {debts : Atom → Finset Slot}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w) :
    FromBC.Models ρ (Γ.addLives N) w ∧ ∀ a ∈ (Γ.addLives N).live, Worlds.dead w (ρ (some a)) = false := by
  obtain ⟨hm, hl⟩ := ptr_ctx_seen hA h0 hNΓ hout hNa hv
  exact ⟨hm, fun a ha => (hl a ha).1⟩

/-- **BC's facts of a call through a served pointer**, world-free: the declaration of the callee and BC's facts of the
    call at some instance in some merged context. -/
theorem ptrInst_of_served {ρ : Option Lifetime → CAtom} {Γ : LftCtx} {w : World}
    {g : String} {shs : List BC.Shape} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    {αs : List Lifetime} (hDw : Adts.decls.WellFormed) (hm : FromBC.Models ρ Γ w)
    (hlive : ∀ a ∈ Γ.live, Worlds.dead w (ρ (some a)) = false)
    {sk : Ty} {sh : BC.Shape} (hS : servesBC w (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ρ))
    (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ f_d Γm c γ lγ τv, Adts.decls.HasFunDecl g f_d ∧ τv.map Ty.shape = shs ∧
      PtrInst Adts.decls f_d τv τs τ_out αs Γm c γ lγ := by
  obtain ⟨g', shs', sk, sh, e₁, -, -, -, τv₀, τ₁, ρ₁, -, -, -, -, σ, Γ₁, ⟨f_d, βs, κs, hf, -⟩, -⟩ :=
    servesBC_iff.1 hS
  cases e₁
  obtain ⟨ρm, Γm, c, γ, lγ, τv, -, -, -, -, -, -, hsh, hI⟩ :=
    serves_callAt hDw hf hS hrc hm hlive hτ hαlen hαlive hsat hlivek hliveout
  exact ⟨f_d, Γm, c, γ, lγ, τv, hf, hsh, hI⟩

/-- **BC's facts of a call through a served open pointer type**: the callee's declaration and BC's facts of the call
    at the reading of the pointer type, whose opened inputs have the layouts of the caller's. -/
theorem ptrInst_open {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ₀ : Subst} {ι : Interp CAtom} {F : Iface}
    {Γ : LftCtx} (hDw : Adts.decls.WellFormed) (hA : AgreeI D Δ ι σ₀ F) {g : String} {shs : List BC.Shape}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    (hT : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls Δ)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ)
    {w : World} {hi : Nat} {E ownedEx retired : Finset Atom} {debts : Atom → Finset Slot}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w)
    (hS : servedNode ι (Ty.fnPtr n C τs τ_out) g shs w) :
    ∃ (f_d : FunDecl) (τr : List Ty) (τor : Ty) (Γm : LftCtx) (c : Lifetime → Lifetime) (γ : Lifetime)
      (lγ : List Lifetime) (τv : List Ty), Adts.decls.HasFunDecl g f_d ∧ τv.map Ty.shape = shs ∧
      PtrInst Adts.decls f_d τv τr τor αs Γm c γ lγ ∧ τr.length = τs.length ∧
      ∀ k (h₁ : k < τs.length) (h₂ : k < τr.length),
        ι.shapeOf (τs[k].open (αs.map some)) = ι.shapeOf (τr[k].open (αs.map some)) := by
  classical
  set T := Ty.fnPtr n C τs τ_out with hTdef
  set X : Finset Lifetime := T.fullLifetimes ∪ Γ.live ∪ αs.toFinset with hXdef
  have hTX : ∀ x ∈ T.fullLifetimes, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hΓX : ∀ x ∈ Γ.live, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hαX : ∀ x ∈ αs, x ∈ X := fun x hx => by simp [hXdef, hx]
  obtain ⟨σ, ρ, N, h0, hX, hNX, hout, hNa, hw, hrc, hsl, hsh, hlv, Td, θs, hθ, hs⟩ :=
    ptr_pack hDw hA hT X hTX hS
  have hNΓ : ∀ x ∈ N, x ∉ Γ.live := fun x hx h => hNX x hx (hΓX x h)
  obtain ⟨hm, hl⟩ := ptr_ctx hA h0 hNΓ hout hNa hv
  have hTr := fnPtr_inst hs hTX ι.sym
  have hopen : ∀ t ∈ τs, ((t.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((t.open (αs.map some)).subst σ).resolveIte ι.sym := fun t ht =>
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_arg ht hx)) hαX ι.sym
  have hopeno : ((τ_out.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((τ_out.open (αs.map some)).subst σ).resolveIte ι.sym :=
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_out hx)) hαX ι.sym
  have hvars : ∀ t ∈ τs, (t.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun t ht a ha =>
    fnPtr_allTypeVars_arg ht ((Ty.mem_allTypeVars_open _ t 0).1 ha)
  have hS' : servesBC w (.item g shs) [] (.ty ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T))
      ((Ty.fnPtr n C (τs.map fun t => (t.substTy Td θs).resolveIte ι.sym)
        ((τ_out.substTy Td θs).resolveIte ι.sym)).slots.map ρ) := by
    rw [← hTr, hsl]; exact hS
  have hlk : ∀ τ ∈ τs.map (fun t => (t.substTy Td θs).resolveIte ι.sym),
      (τ.open (αs.map some)).LiveLifetimes (Γ.addLives N) := fun τ hτ => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
    rw [hopen t ht]; exact hlv (hvars t ht) (hlivek t ht) hΓX
  have hvo : (τ_out.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun a ha =>
    fnPtr_allTypeVars_out ((Ty.mem_allTypeVars_open _ τ_out 0).1 ha)
  have hlo : (((τ_out.substTy Td θs).resolveIte ι.sym).open (αs.map some)).LiveLifetimes (Γ.addLives N) := by
    rw [hopeno]; exact hlv hvo hliveout hΓX
  obtain ⟨f_d, Γm, c, γ, lγ, τv, hf, htv, hI⟩ := ptrInst_of_served hDw hm hl hS' (hTr ▸ hrc) (hTr ▸ hw) hαlen
    (fun α hα => by
      show α ∈ (Γ.addLives N).live
      rw [LftCtx.addLives_live]; exact Finset.mem_union_left _ (hαlive α hα))
    (satisfies_addLives_fresh hNΓ (fun x hx hN => hNX x hN (hαX x hx))
      (fun x hx hN => hNX x hN (hTX x (fnPtr_fullLifetimes_constraints hx))) hsat)
    hlk hlo
  refine ⟨f_d, _, _, Γm, c, γ, lγ, τv, hf, htv, hI, by simp, fun k h₁ h₂ => ?_⟩
  rw [List.getElem_map, hopen _ (List.getElem_mem h₁)]
  have hwk : (τs[k].open (αs.map some)).WellFormed Adts.decls Δ :=
    (Ty.WellFormed.fnPtr_at hDw hT hαlen).2.1 _ (List.getElem_mem h₁)
  exact shapeOf_of_shareIn_eq (hsh hwk (hvars _ (List.getElem_mem h₁))
    (fun x hx => (Ty.mem_fullLifetimes_openBody hx).elim (fun h => hTX x (fnPtr_fullLifetimes_arg
      (List.getElem_mem h₁) h)) (hαX x)))

/-- The reading of an open pointer type ready for the call (see `ptr_read`). -/
abbrev PtrRead (ι : Interp CAtom) (Γ : LftCtx) (n : Nat) (C : List LftVarConstraint) (τs : List Ty) (τ_out : Ty)
    (αs : List Lifetime) : Prop :=
    ∃ (ρ : Option Lifetime → CAtom) (N : List Lifetime) (τr : List Ty) (τor : Ty),
      ρ none = ι.lft none ∧ (∀ x ∈ N, x ∉ Γ.live) ∧ (∀ x, x ∉ N → ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) ∧
      (Ty.fnPtr n C τr τor).WellFormed Adts.decls TyVarCtx.empty ∧
      (Ty.fnPtr n C τr τor).ReadsCode (((Ty.fnPtr n C τs τ_out).resolve ι.sym).skelIn ι.args.codeSk)
        (ι.shapeOf (Ty.fnPtr n C τs τ_out)) ∧
      (Ty.fnPtr n C τr τor).slots.map ρ =
        ((Ty.fnPtr n C τs τ_out).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms ∧
      τr.length = τs.length ∧
      (∀ α ∈ αs, LftLive (Γ.addLives N) α) ∧
      (Γ.addLives N).SatisfiesList (LftVarConstraint.openFree (αs.map some) C) ∧
      (∀ τ ∈ τr, (τ.open (αs.map some)).LiveLifetimes (Γ.addLives N)) ∧
      (τor.open (αs.map some)).LiveLifetimes (Γ.addLives N) ∧
      (∀ k (h₁ : k < τs.length) (h₂ : k < τr.length),
        shareIn ι (τs[k].open (αs.map some)) = shareIn { ι with lft := ρ } (τr[k].open (αs.map some))) ∧
      shareIn ι (τ_out.open (αs.map some)) = shareIn { ι with lft := ρ } (τor.open (αs.map some))

/-- **The reading of a served open pointer type, ready for the call**: a naming `ρ` and fresh live names `N`, the
    reading `fn(τr) → τor` of the pointer type with BC's call premises carried to `Γ` widened by `N`, and the
    caller's opened inputs and output translated alike by `ι` and by the reading under `ρ`. -/
theorem ptr_read {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ₀ : Subst} {ι : Interp CAtom} {F : Iface}
    {Γ : LftCtx} (hDw : Adts.decls.WellFormed) (hA : AgreeI D Δ ι σ₀ F) {g : String} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime} {shs : List BC.Shape}
    (hT : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls Δ)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ)
    {w : World} (hS : servedNode ι (Ty.fnPtr n C τs τ_out) g shs w) :
    PtrRead ι Γ n C τs τ_out αs := by
  classical
  set T := Ty.fnPtr n C τs τ_out with hTdef
  set X : Finset Lifetime := T.fullLifetimes ∪ Γ.live ∪ αs.toFinset with hXdef
  have hTX : ∀ x ∈ T.fullLifetimes, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hΓX : ∀ x ∈ Γ.live, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hαX : ∀ x ∈ αs, x ∈ X := fun x hx => by simp [hXdef, hx]
  obtain ⟨σ, ρ, N, h0, hX, hNX, hout, hNa, hw, hrc, hsl, hsh, hlv, Td, θs, hθ, hs⟩ :=
    ptr_pack hDw hA hT X hTX hS
  have hNΓ : ∀ x ∈ N, x ∉ Γ.live := fun x hx h => hNX x hx (hΓX x h)
  have hTr := fnPtr_inst hs hTX ι.sym
  have hopen : ∀ t ∈ τs, ((t.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((t.open (αs.map some)).subst σ).resolveIte ι.sym := fun t ht =>
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_arg ht hx)) hαX ι.sym
  have hopeno : ((τ_out.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((τ_out.open (αs.map some)).subst σ).resolveIte ι.sym :=
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_out hx)) hαX ι.sym
  have hvars : ∀ t ∈ τs, (t.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun t ht a ha =>
    fnPtr_allTypeVars_arg ht ((Ty.mem_allTypeVars_open _ t 0).1 ha)
  have hvo : (τ_out.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun a ha =>
    fnPtr_allTypeVars_out ((Ty.mem_allTypeVars_open _ τ_out 0).1 ha)
  have hlX : ∀ t ∈ τs, ∀ x ∈ (t.open (αs.map some)).fullLifetimes, x ∈ X := fun t ht x hx =>
    (Ty.mem_fullLifetimes_openBody hx).elim (fun h => hTX x (fnPtr_fullLifetimes_arg ht h)) (hαX x)
  have hlXo : ∀ x ∈ (τ_out.open (αs.map some)).fullLifetimes, x ∈ X := fun x hx =>
    (Ty.mem_fullLifetimes_openBody hx).elim (fun h => hTX x (fnPtr_fullLifetimes_out h)) (hαX x)
  have hwo := Ty.WellFormed.fnPtr_at hDw hT hαlen
  refine ⟨ρ, N, τs.map fun t => (t.substTy Td θs).resolveIte ι.sym, (τ_out.substTy Td θs).resolveIte ι.sym,
    h0, hNΓ, hout, hNa, hTr ▸ hw, hTr ▸ hrc, hTr ▸ hsl, by simp, fun α hα => ?_,
    satisfies_addLives_fresh hNΓ (fun x hx hN => hNX x hN (hαX x hx))
      (fun x hx hN => hNX x hN (hTX x (fnPtr_fullLifetimes_constraints hx))) hsat,
    fun τ hτ => ?_, ?_, fun k h₁ h₂ => ?_, ?_⟩
  · show α ∈ (Γ.addLives N).live
    rw [LftCtx.addLives_live]; exact Finset.mem_union_left _ (hαlive α hα)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
    rw [hopen t ht]; exact hlv (hvars t ht) (hlivek t ht) hΓX
  · rw [hopeno]; exact hlv hvo hliveout hΓX
  · rw [List.getElem_map, hopen _ (List.getElem_mem h₁)]
    exact hsh (hwo.2.1 _ (List.getElem_mem h₁)) (hvars _ (List.getElem_mem h₁)) (hlX _ (List.getElem_mem h₁))
  · rw [hopeno]; exact hsh hwo.2.2 hvo hlXo

/-- Frame preservation directly from a model `hmd` of `Γm.freshBelow γ` at `w₁`, where every live lifetime
    is protected and alive and every dead atom of `w₁` is protected. -/
theorem ptr_frame_at {ρ' : Option Lifetime → CAtom} {Γm : LftCtx} {γ : Lifetime} {w₁ : World}
    {m : Nat} {U₁ : Finset Atom}
    (hmd : FromBC.Models ρ' (Γm.freshBelow γ) w₁)
    (hat : ∀ α ∈ (Γm.freshBelow γ).live, Prot m U₁ (ρ' (some α)).atom ∧ (ρ' (some α)).atom ∉ w₁.dead)
    (hdeadProt : ∀ x, x ∈ w₁.dead → Prot m U₁ x) :
    (∀ α ∈ (Γm.freshBelow γ).live, Prot m U₁ (ρ' (some α)).atom) ∧
    (∀ α ∈ (Γm.freshBelow γ).live, ∀ v, FrameOf w₁ m U₁ v → Worlds.dead v (ρ' (some α)) = false) ∧
    (∀ v, FrameOf w₁ m U₁ v → FromBC.Models ρ' (Γm.freshBelow γ) v) := by
  have hal : ∀ α ∈ (Γm.freshBelow γ).live, ∀ v, FrameOf w₁ m U₁ v → Worlds.dead v (ρ' (some α)) = false :=
    fun α hα v hfv => Bool.eq_false_iff.2 fun hdv =>
      (hat α hα).2 ((hfv.1 _ (hat α hα).1).1 (World.dead_iff.1 hdv))
  refine ⟨fun α hα => (hat α hα).1, hal, fun v hfv => ⟨fun {a b} hl u hu hb => ?_, fun hd => ?_⟩⟩
  · by_cases hd : LftDead (Γm.freshBelow γ) a
    · have hx := World.dead_iff.1 (hmd.dead hd)
      exact Worlds.dead_mono hu (World.dead_iff.2 ((hfv.1 _ (hdeadProt _ hx)).2 hx))
    obtain ⟨α, rfl, hα⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
    obtain ⟨δ, rfl, hδ⟩ := hl.live_right α rfl hα
    have hw := World.le_of_models hmd hl (hat α hα).2
    have hvl := hfv.2 _ _ (hat α hα).1 (hat δ hδ).1 (hat α hα).2 hw
    exact World.dead_iff.2 (u.dead_down (hu.1 _ _ hvl) (World.dead_iff.1 hb))
  · have hx := World.dead_iff.1 (hmd.dead hd)
    exact World.dead_iff.2 ((hfv.1 _ (hdeadProt _ hx)).2 hx)

/-- What a callee entered through a pointer at the choice `k` needs of the frames of its interface `F'`: the merged
    context below the fresh lifetime, read through the merged naming with the bracket atom, protected, alive and modelled. -/
def PtrFrame (k : PtrQ × Atom) (F' : Iface) : Prop :=
  (∀ α ∈ (k.1.Γm.freshBelow k.1.γ).live, Prot F'.level F'.unprot
      (Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ (some α)).atom) ∧
  (∀ α ∈ (k.1.Γm.freshBelow k.1.γ).live, ∀ v, FrameOf F'.base F'.level F'.unprot v →
      Worlds.dead v (Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ (some α)) = false) ∧
  ∀ v, FrameOf F'.base F'.level F'.unprot v →
    FromBC.Models (Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩) (k.1.Γm.freshBelow k.1.γ) v

/-- **The callee's agreement through a pointer**: at the chosen merged naming, with the bracket atom at the fresh
    lifetime, on BC's premises for the callee's type arguments in the merged context. -/
theorem AgreeI.ptrCall {GF : BundledGFunctors.{uG, uG, uG}} {C : Type} [DecidableEq C] [Codes World C]
    [ExCodes World C] [IslandsTok GF C] [IslandsExTok GF] [IslandsTokBind GF C] {interp : C → tProp GF C} {X₀ : Type}
    [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] [IslandsEx GF C interp]
    {D : DeclCtx} [AdtsDecls D] [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) {Δ : TyVarCtx}
    {s : Subst} {ι : Interp CAtom} {F : Iface} {Γ Γf : LftCtx} (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {k : PtrQ × Atom} (hnd : f_d.typeVars.Nodup)
    (hτl : k.1.τv.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < k.1.τv.length), Ty.LiveLifetimes (k.1.Γm.freshBelow k.1.γ) k.1.τv[j])
    (hwf : ∀ j (hj : j < k.1.τv.length), Ty.WellFormed D Δ k.1.τv[j])
    (hmove : ∀ j (hj : j < k.1.τv.length), f_d.varIsMove j = true → k.1.τv[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < k.1.τv.length), f_d.varIsForget j = true →
      Forgettable D Δ (k.1.Γm.freshBelow k.1.γ) ∅ false k.1.τv[j])
    (hcopy : ∀ j (hj : j < k.1.τv.length), f_d.varIsCopy j = true → Copyable D Δ k.1.τv[j])
    (hsy : ∀ j (hj : j < k.1.τv.length), k.1.τv[j].symbolicIds = ∅) (h0 : k.1.ρm none = ι.lft none)
    {ι'' : Interp CAtom} {F' : Iface} {bd : CallBracketData (interp := interp) ι F Γ}
    (hr : ReturnsAt (interp := interp) ι Γ F Γf ι'' F' bd) (hpf : PtrFrame k F') :
    AgreeI D f_d.tyVarCtx ({ ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }.subst
      (f_d.substParams αc k.1.τv)) (f_d.substParams αp (k.1.τv.map (Ty.subst s))) F' := by
  obtain ⟨_, rfl, _, _, _⟩ := hr
  exact hA.callAtOf ts ms hnd hτl hlive hwf hmove hforget hcopy hsy
    (bd.inv.view.raise (bd.hhi_do.trans (Nat.le_of_succ_le bd.hdo_db)))
    (fun b hb => (bd.hL b hb).2.1) (by rw [Function.update_of_ne (by simp)]; exact h0)
    hpf.1 hpf.2.1 hpf.2.2

end PtrPure

/-! ## `clG_callServed`: call through a served pointer with `Good`/`BadAbove`/`BadLow` routing -/

section ServedCall

universe uG'

variable {GF : BundledGFunctors.{uG', uG', uG'}} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
  {Loc : Type} [LocGeom Loc] [DecidableEq Loc] {D : DeclCtx} [AdtsDecls D]
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK BC.Shape)]
  {interpL : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
  [IslandsG GF (LCode Loc BCK BC.Shape) interpL] [IslandsEx GF (LCode Loc BCK BC.Shape) interpL]
  {P J : tProp GF (LCode Loc BCK BC.Shape)}

/-- The callee's naming of a call through a pointer: the chosen merged naming, the fresh lifetime at the bracket
    atom, read on the callee's declared lifetimes. -/
def ptrBs (f_d : FunDecl) (k : PtrQ × Atom) : Lifetime → CAtom :=
  fun α => Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ (some (callAct f_d k.1.lγ α))

/-- The orders handed to a callee entered through a pointer: an argument of a type live in the caller's context, to
    the types above its renaming (`inl`); the callee's output, back to the caller's type (`inr`). -/
def PtrOrd (Γ : LftCtx) (k : PtrQ × Atom) : (Ty × Ty × Loc) ⊕ Loc → Prop
  | .inl x => x.1.LiveLifetimes Γ ∧ (x.1.substLifetimes k.1.c).WellFormed Adts.decls .empty ∧
      Subtype Adts.decls .empty (k.1.Γm.freshBelow k.1.γ) ∅ (x.1.substLifetimes k.1.c) x.2.1
  | .inr _ => True

def ptrOrdL (ι : Interp CAtom) (f_d : FunDecl) (k : PtrQ × Atom) : (Ty × Ty × Loc) ⊕ Loc → LCode Loc BCK BC.Shape
  | .inl x => (shareIn ι x.1, x.2.2)
  | .inr ℓ => (shareIn { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }
      (Ty.substFunDecl f_d k.1.lγ k.1.τv f_d.output), ℓ)

def ptrOrdR (ι : Interp CAtom) (τ_out : Ty) (αs : List Lifetime) (k : PtrQ × Atom) :
    (Ty × Ty × Loc) ⊕ Loc → LCode Loc BCK BC.Shape
  | .inl x => (shareIn { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ } x.2.1, x.2.2)
  | .inr ℓ => (shareIn ι (τ_out.open (αs.map some)), ℓ)

private theorem bupd_bind_ptr {A B C : IProp GF} (h1 : A ⊢ |==> B) (h2 : B ⊢ |==> C) : A ⊢ |==> C :=
  h1.trans ((BIUpdate.mono h2).trans BIUpdate.trans)

private theorem pure_sep_elim_ptr {p : Prop} {A B : IProp GF} (h : p → A ⊢ B) :
    iprop(⌜p⌝ ∗ A) ⊢ B := by
  iintro ⟨%hp, HA⟩; iapply (h hp); iexact HA

private theorem stable_onlyC_ptr {ψ : Islands2.End (LCode Loc BCK BC.Shape) → Prop}
    {Q : tProp GF (LCode Loc BCK BC.Shape)} (h : Stable Q) :
    Stable (only (fun _ e => ψ e) Q) := fun w f =>
  hence_intro_at fun _ hv => and_intro and_elim_l (and_elim_r.trans ((at₂ h w f).trans (hence_at_le hv)))

/-- Common post-`w_ext` bracket step for `clG_callServed`: given `w_ext` (either `w` or `worldAbove w a_top L_good0`),
    a list `L_good` of live protected atoms, and a routed naming `ρm'` (mapping `BadLow ↦ d_brk`,
    `BadAbove ↦ a_top`, `Good ↦ q.ρm`), opens the frame via `IslandsEx.open_frame`, allocates `d_brk`
    via `IslandsEx.freshDeadEx`, advances to `w_ext.below d_brk L_good`, and finishes the callee `ClG` state. -/
private theorem finish_ptr_call (ts : TypeSound D)
    (hco : ∀ w : World, CodesOk ι w) (hrd : ReadsOn ι.args)
    {ιc : Interp CAtom} {Γc : LftCtx} (hιa : ιc.args = ι.args) (hι0 : ιc.lft none = ι.lft none)
    {J_rem : tProp GF (LCode Loc BCK BC.Shape)} {H_halves : Finset Atom}
    {mk : PtrQ × Atom → Interp CAtom} {shs : List BC.Shape} {f_d : FunDecl}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    (hDw : Adts.decls.WellFormed)
    (hc : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (hP : Stable P) (hPnb : NoBusyT P) (hJrem : Stable J_rem) (hJnb : NoBusyT J_rem)
    (hJbind : IslandsI.BindsSub H_halves J_rem)
    (hmk : ∀ k, (mk k).lft = atNaming (ptrBs f_d k) (ι.lft none) (f_d.lftCtx hc).live)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γc)
    {w_ext : World} {hi_ext : Nat}
    {E ownedEx retired_ext D_dead_ext : Finset Atom} {debts : Atom → Finset Slot}
    {L_good : List Atom} {q : PtrQ}
    (hinv_ext : ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired_ext D_dead_ext debts hi_ext w_ext)
    (hL : ∀ b ∈ L_good, b < hi_ext ∧ b ∉ w_ext.dead ∧
      b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w_ext E hi_ext)
    (hq_data : PtrData ιc Γc f_d shs τs τ_out αs w_ext q)
    (hroute : ∀ d_brk, hi_ext ≤ d_brk →
      ∃ ρm' : Option Lifetime → CAtom,
        ρm' none = q.ρm none ∧
        (∀ a, ρm' (some (q.c a)) = q.ρm (some (q.c a))) ∧
        (∀ α ∈ (q.Γm.freshBelow q.γ).live,
          Prot (d_brk + 1) (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w_ext E d_brk)
            (Function.update ρm' (some q.γ) ⟨d_brk, 0⟩ (some α)).atom ∧
          (Function.update ρm' (some q.γ) ⟨d_brk, 0⟩ (some α)).atom ∉ (w_ext.below d_brk L_good).dead) ∧
        FromBC.Models (Function.update ρm' (some q.γ) ⟨d_brk, 0⟩) (q.Γm.freshBelow q.γ)
          (w_ext.below d_brk L_good)) :
    Cl (interp := interpL) w_ext iprop(
      clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead_ext debts ∗
      RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) ⊢
      |==> ∃ (k : PtrQ × Atom) (bd : CallBracketData (interp := interpL) ι F Γ) (F' : Iface),
        ⌜((k.1.ρm none = ι.lft none ∧ LftMorph (Option.map k.1.c) Γc k.1.Γm ∧
            (∀ a ∈ Γc.live, k.1.c a ∈ k.1.Γm.live) ∧
            k.1.τv.map Ty.shape = shs ∧
            PtrInst Adts.decls f_d k.1.τv τs τ_out αs k.1.Γm k.1.c k.1.γ k.1.lγ) ∧
            PtrFrame k F') ∧
          ReturnsAt (interp := interpL) ι Γ F (f_d.lftCtx hc) (mk k) F' bd ∧
          bd.H_halves = H_halves ∧
          Adm F' (callParked (interp := interpL) bd J_rem)⌝ ∗
        ClG (interpR := interpL) (mk k) F' (f_d.lftCtx hc) iprop(((□ ∀ x : (Ty × Ty × Loc) ⊕ Loc,
            ⌜PtrOrd Γc k x⌝ → leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x)) ∗ P) ∗
          callParked (interp := interpL) bd J_rem) := by
  classical
  have hP1 : ∀ d, hi_ext ≤ d → E ⊆ stackUnprot E w_ext d ∧ ∀ x ∈ stackUnprot E w_ext d, x < d + 1 :=
    fun d hd => ⟨hinv_ext.view.hidden_subset_stackUnprot hd, fun _ hx => stackUnprot_lt hx⟩
  have hP2 : ∀ d, hi_ext ≤ d → ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x →
      Islands2.ProtF (d + 1) (stackUnprot E w_ext d) x := by
    intro d hd x hx
    have hxlt : x < d + 1 :=
      Nat.lt_succ_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hx.1 hinv_ext.ifaceOk.stackLe) (hinv_ext.view.level.trans hd))
    refine ⟨hxlt, fun hmem => ?_⟩
    rcases (Finset.mem_filter.mp hmem).2 with hxE | ⟨-, hxd, hxh⟩
    · rcases (hinv_ext.view.hiddenOk x hxE).2.2.2 with h1 | h2
      · exact hx.2 (hinv_ext.ifaceOk.stackEntrySub h1)
      · exact absurd (lt_of_lt_of_le hx.1 hinv_ext.ifaceOk.stackLe) (not_lt.mpr h2)
    · exact hinv_ext.stackProtNotHid x hx hxd hxh
  have hP3 : ∀ d, hi_ext ≤ d → ∀ z < F.stackLevel, z ∈ F.stackUnprot → ∀ a ∈ E, z ∉ w_ext.dead → w_ext.le z a →
      ∃ x, (Islands2.ProtF F.stackLevel F.stackUnprot x ∨ x ∈ F.hidden) ∧ F.stackBase.le z x ∧ w_ext.le x a := by
    intro _ _ z hz1 _ a haE hzd hza
    obtain ⟨x, hx, -, hzx, hxa⟩ := hinv_ext.stackReach_ex hz1 hzd haE hza
    exact ⟨x, hx, hzx, hxa⟩
  have hP4 : ∀ d, hi_ext ≤ d → ∀ a ∈ E, a ∉ w_ext.hid →
      ∃ x, Islands2.ProtF (d + 1) (stackUnprot E w_ext d) x ∧ x ∉ w_ext.dead ∧ w_ext.le x a :=
    fun d hd a haE haNotHid => hinv_ext.view.open_frame_unsealed_prot hd hinv_ext.hidEq haE haNotHid
  let P_pass : tProp GF (LCode Loc BCK BC.Shape) := iprop(
    ([∗list] b ∈ D_dead_ext.toList, liftI (IslandsExTok.DeadEx b)) ∗
    ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
    RdI ∗ P)
  have hPpass_stab : Stable P_pass :=
    stable_sep (bigSepL_liftI_stable _ _) <|
      stable_sep (bigSepL_liftI_nested_stable _ _ _) <|
        stable_sep rdI_stable hP
  have hnb_pass : NoBusyT P_pass :=
    noBusyT_sep (bigSepL_liftI_only _ _) <|
      noBusyT_sep (bigSepL_liftI_nested_only _ _ _) <|
        noBusyT_sep rdI_noBusyT hPnb
  have hprep_open : iprop(
        clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead_ext debts ∗
        RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) ⊢
      iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL)
          F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
        liftI (HiddenHalf (GF := GF) E) ∗
        ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
        ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
        P_pass ∗ J_rem) := by
    unfold clExRes P_pass
    iintro ⟨⟨Htop, HH, HD, HO, HSt⟩, HRd, HHv, HP, HJr⟩
    iframe
  refine bupd_bind_ptr ((IslandsG.cl_mono hprep_open).trans
      (IslandsEx.open_frame (interp := interpL) hi_ext (stackUnprot E w_ext) hP1 hP2 hP3 hP4 hJrem hnb_pass hJnb hJbind))
    (exists_elim fun d_open => exists_elim fun fk => pure_sep_elim_ptr fun ⟨hhi_do, _, _, _⟩ => ?_)
  refine bupd_bind_ptr (IslandsEx.freshDeadEx (interp := interpL) (Finset.range (d_open + 1)))
    (exists_elim fun d_brk => pure_sep_elim_ptr fun ⟨hd_notin, _, _⟩ => ?_)
  have hdo_lt_db : d_open + 1 ≤ d_brk := not_lt.mp fun k => hd_notin (Finset.mem_range.mpr k)
  have hhi_le_db : hi_ext ≤ d_brk := hhi_do.trans (Nat.le_of_succ_le hdo_lt_db)
  have hinv_db : ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired_ext D_dead_ext debts d_brk w_ext :=
    hinv_ext.raise hhi_le_db
  have hL_db : ∀ b ∈ L_good, b < d_brk ∧ b ∉ w_ext.dead ∧
      b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w_ext E d_brk := by
    intro b hb
    obtain ⟨hlt, hal, hnotU⟩ := hL b hb
    refine ⟨lt_of_lt_of_le hlt hhi_le_db, hal, fun hmem => hnotU ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), ?_⟩
    rcases (Finset.mem_filter.mp hmem).2 with h1 | ⟨_, h2, h3⟩
    · exact .inl h1
    · exact .inr ⟨Nat.ne_of_lt hlt, h2, h3⟩
  have hL_nh : ∀ b ∈ L_good, b ∉ w_ext.hid := hinv_db.view.callAt_L_not_hid hinv_ext.hidEq hL_db
  have hStab_below : Stable iprop(liftI (IslandsExTok.DeadEx d_brk) ∗
      only (fun _ e => ¬ e.supp (W := World) d_brk)
        iprop(liftI (IslandsEx.StackTop (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL)
            (d_open + 1) E ∅ (stackUnprot E w_ext d_open) w_ext) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          only (fun _ e => ∀ a, e.supp (W := World) a → a < d_open) P_pass ∗
          IslandsEx.Parked fk F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase
            (d_open + 1) E (stackUnprot E w_ext d_open) w_ext H_halves w_ext J_rem)) :=
    stable_sep stable_liftI <| stable_onlyC_ptr <|
      stable_sep stable_liftI <| stable_sep stable_liftI <|
        stable_sep (stable_onlyC_ptr hPpass_stab)
          (IslandsEx.parked_stable _ _ _ _ _ _ _ _ _ _ _ _ _)
  refine (cl_below hStab_below d_brk L_good (fun b hb => ⟨(hL_db b hb).2.1, hL_nh b hb⟩)).trans (BIUpdate.mono ?_)
  obtain ⟨-, -, h0, hmor, hcl, hde, hsh, hI⟩ := hq_data
  obtain ⟨hγ, hlen, hl, -, hcons, -, hout, -⟩ := id hI
  obtain ⟨ρm', h0', hρc, hat, hmd⟩ := hroute d_brk hhi_le_db
  let q' : PtrQ := { q with ρm := ρm' }
  let k : PtrQ × Atom := (q', d_brk)
  let bd : CallBracketData (interp := interpL) ι F Γ :=
    ⟨w_ext, hi_ext, d_open, d_brk, fk, E, ownedEx, retired_ext, D_dead_ext, debts,
      H_halves, L_good, hinv_ext, hhi_do, hdo_lt_db, hL_db⟩
  let w₁ := w_ext.below d_brk L_good
  have hd₁ : w₁.dead = w_ext.dead := World.below_dead fun b hb => (hL_db b hb).2.1
  have hw_w₁ : w_ext ≤ w₁ := ⟨fun _ _ k => World.le_below k, by rw [hd₁]⟩
  have h0_dead : (ι.lft none).atom ∈ w₁.dead := by
    rw [hd₁]; exact (hinv_db.view.dead none).mpr (.emptyDead rfl)
  obtain ⟨hb, hcc⟩ := ptr_select_of_models hc hmd hat hlen hl hcons
  have hinv_cal := hinv_ext.callAt (Γf := f_d.lftCtx hc) (bs := fun α => (ptrBs f_d k α).atom)
    (a₀ := (ι.lft none).atom) hhi_do hdo_lt_db hL_db rfl h0_dead hb hcc
  change ClViewInv (atNaming (catom ∘ ptrBs f_d k) (catom (ι.lft none)) (f_d.lftCtx hc).live) _ _ _ _ _ _ _ _ _ at hinv_cal
  rw [← comp_atNaming, ← hmk k] at hinv_cal
  have hinv_cal' : ClViewInv (catom ∘ (mk k).lft) (f_d.lftCtx hc) (bd.calleeIface (f_d.lftCtx hc))
      E ∅ ∅ (insert d_brk D_dead_ext) debts (d_brk + 1) w₁ := hinv_cal
  have hpf : PtrFrame k (bd.calleeIface (f_d.lftCtx hc)) :=
    ptr_frame_at hmd hat (fun x hx => hinv_db.view.dead_prot_callUnprot (hd₁ ▸ hx))
  have hret : ReturnsAt (interp := interpL) ι Γ F (f_d.lftCtx hc) (mk k) (bd.calleeIface (f_d.lftCtx hc)) bd :=
    ⟨ptrBs f_d k, rfl, hmk k, fun α hα => (hb α hα).1, hcc⟩
  have hco' : ∀ u, CodesOk { ιc with lft := Function.update ρm' (some q.γ) ⟨d_brk, 0⟩ } u :=
    fun u => (hco w_ext).congr hιa (by
      show Function.update ρm' (some q.γ) ⟨d_brk, 0⟩ none = _
      rw [Function.update_of_ne (by simp)]; exact h0'.trans (h0.trans hι0))
  have hfg : Sound.ForgetsHf .empty ({ ιc with lft := Function.update ρm' (some q.γ) ⟨d_brk, 0⟩ } : Interp CAtom).args w₁ :=
    ⟨fun a ha => by simp [TyVarForget, TyVarCtx.empty] at ha, by simp [TyVarCtx.empty], by
      show ReadsOn ιc.args; rw [hιa]; exact hrd⟩
  have hde' : ∀ y, ∀ u, w₁ ≤ u →
      Worlds.dead u (ρm' (some (q.c y))) = Worlds.dead u (ιc.lft (some y)) := fun y u hu => by
    rw [hρc y]; exact hde y u (hw_w₁.trans hu)
  have hords : ∀ x : (Ty × Ty × Loc) ⊕ Loc, PtrOrd Γc k x →
      Islands2.Codes.le w₁ (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x) := by
    rintro (x | ℓ) hx
    · exact ⟨rfl, leHf_trans
        (ptr_arg_le (h0'.trans h0) hcl hγ hde' hx.1)
        (ts.subtype (AdtsDecls.decls_eq (D := D) ▸ hx.2.2) (AdtsDecls.decls_eq (D := D) ▸ hx.2.1) _ _ hfg (hco' _) hmd)⟩
    · have hwo : ((τ_out.open (αs.map some)).substLifetimes q.c).WellFormed Adts.decls .empty :=
        Ty.WellFormed.substLifetimes _ (Ty.WellFormed.fnPtr_at hDw hτ hαlen).2.2
      exact ⟨rfl, leHf_trans
        (ts.subtype (AdtsDecls.decls_eq (D := D) ▸ hout) (AdtsDecls.decls_eq (D := D) ▸ hout.wf_bwd hDw hwo) _ _ hfg (hco' _) hmd)
        (ptr_arg_ge (h0'.trans h0) hcl hγ hde' hliveout)⟩
  have hconv : Cl (interp := interpL) w₁ iprop(liftI (IslandsExTok.DeadEx d_brk) ∗
        only (fun _ e => ¬ e.supp (W := World) d_brk)
          iprop(liftI (IslandsEx.StackTop (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL)
              (d_open + 1) E ∅ (stackUnprot E w_ext d_open) w_ext) ∗
            liftI (HiddenHalf (GF := GF) E) ∗
            only (fun _ e => ∀ a, e.supp (W := World) a → a < d_open) P_pass ∗
            IslandsEx.Parked fk F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase
              (d_open + 1) E (stackUnprot E w_ext d_open) w_ext H_halves w_ext J_rem)) ⊢
      Cl (interp := interpL) w₁ iprop(
        clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL)
          (bd.calleeIface (f_d.lftCtx hc)) E ∅ (insert d_brk D_dead_ext) debts ∗
        RdI ∗ ((□ ∀ x : (Ty × Ty × Loc) ⊕ Loc, ⌜PtrOrd Γc k x⌝ →
            leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x)) ∗ P) ∗
        callParked (interp := interpL) bd J_rem) := by
    refine (cl_now (interp := interpL)
      (ν := fun u => ∀ x : (Ty × Ty × Loc) ⊕ Loc, PtrOrd Γc k x →
        Islands2.Codes.le u (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x)) hords).trans (IslandsG.cl_mono ?_)
    iintro ⟨Hn, #Hdb, Hrest⟩
    ihave ⟨Htop, HH, Hpass, Hpk⟩ :=
      (only_elim_t (GF := GF) (C := LCode Loc BCK BC.Shape) (φ := fun _ e => ¬ e.supp (W := World) d_brk)) $$ Hrest
    ihave Hpass' :=
      (only_elim_t (GF := GF) (C := LCode Loc BCK BC.Shape) (φ := fun _ e => ∀ a, e.supp (W := World) a → a < d_open)) $$ Hpass
    unfold clExRes callParked CallBracketData.calleeIface P_pass
    icases Hpass' with ⟨#HD, HSt, HRd, HP⟩
    ihave #HD' := (bigSepL_persistent_insert
      (fun b => (liftI (IslandsExTok.DeadEx b) : tProp GF (LCode Loc BCK BC.Shape)))) $$ []
    · isplitl []; iexact Hdb; iexact HD
    ihave #Hle := (now_leAll (GF := GF) (Loc := Loc) (K := BCK) (B := BC.Shape)
      (R := PtrOrd Γc k) (r := ptrOrdL ιc f_d k) (q := ptrOrdR ιc τ_out αs k)) $$ Hn
    iframe Htop HH HSt HRd HP Hpk
    isplitl []
    · isplitl []
      · iexact HD'
      · simp only [Finset.toList_empty]; iapply BigSepL.bigSepL_nil.2; iempintro
    · isplitl []
      · iexact Hle
      · iexact HD'
  refine hconv.trans ?_
  refine (clGo_intro (ι := mk k) (F := bd.calleeIface (f_d.lftCtx hc)) (Γ := f_d.lftCtx hc)
    (P := iprop(RdI ∗ ((□ ∀ x : (Ty × Ty × Loc) ⊕ Loc,
      ⌜PtrOrd Γc k x⌝ → leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x)) ∗ P) ∗
      callParked (interp := interpL) bd J_rem)) hinv_cal').trans ?_
  refine Entails.trans ?_ (exists_intro k)
  refine Entails.trans ?_ (exists_intro bd)
  refine Entails.trans ?_ (exists_intro (bd.calleeIface (f_d.lftCtx hc)))
  exact emp_sep.2.trans (sep_mono_left (pure_intro
    ⟨⟨⟨h0'.trans (h0.trans hι0), hmor, hcl, hsh, hI⟩, hpf⟩, hret, rfl, adm_callParked⟩))

/-- **The call through a served pointer, on the clock.** The registry tells that the caller's pointer type is
    served by the declared function `g` (from now on). Any unprotected lifetimes of the merged context `q.Γm`
    (which are always disjoint from `q.c '' Γc.live`) are routed to a fresh retired `a_top` (`BadAbove`) or to
    the bracket atom `d_brk` (`BadLow`), so every atom in `L_good` is live and protected below `d_brk`. -/
theorem clG_callServed (ts : TypeSound D)
    (hco : ∀ w : World, CodesOk ι w) (hrd : ReadsOn ι.args)
    {ιc : Interp CAtom} {Γc : LftCtx} (hιa : ιc.args = ι.args) (hι0 : ιc.lft none = ι.lft none)
    (hcx : ∀ w hi E ownedEx retired debts,
      BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w →
      FromBC.Models ιc.lft Γc w ∧
      ∀ a ∈ Γc.live, Worlds.dead w (ιc.lft (some a)) = false ∧
        Seen (catom ∘ ι.lft) Γ F.level F.unprot (ιc.lft (some a)).atom)
    {J_rem : tProp GF (LCode Loc BCK BC.Shape)}
    {H_halves : Finset Atom}
    {mk : PtrQ × Atom → Interp CAtom} {g : String} {shs : List BC.Shape} {f_d : FunDecl}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    (hDw : Adts.decls.WellFormed) (hf : Adts.decls.HasFunDecl g f_d)
    (hc : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (hP : Stable P) (hPnb : NoBusyT P) (hJrem : Stable J_rem) (hJnb : NoBusyT J_rem)
    (hJbind : IslandsI.BindsSub H_halves J_rem)
    (hmk : ∀ k, (mk k).lft = atNaming (ptrBs f_d k) (ι.lft none) (f_d.lftCtx hc).live)
    {sk : Ty} {sh : BC.Shape} (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γc α)
    (hsat : Γc.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γc)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γc) :
    ClG (interpR := interpL) ι F Γ iprop(
      ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
      (fact (fun w => servesBC w (.item g shs) []
        (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ∗ P) ∗ J_rem) ⊢
      |==> ∃ (k : PtrQ × Atom) (bd : CallBracketData (interp := interpL) ι F Γ) (F' : Iface),
        ⌜((k.1.ρm none = ι.lft none ∧ LftMorph (Option.map k.1.c) Γc k.1.Γm ∧
            (∀ a ∈ Γc.live, k.1.c a ∈ k.1.Γm.live) ∧
            k.1.τv.map Ty.shape = shs ∧
            PtrInst Adts.decls f_d k.1.τv τs τ_out αs k.1.Γm k.1.c k.1.γ k.1.lγ) ∧
            PtrFrame k F') ∧
          ReturnsAt (interp := interpL) ι Γ F (f_d.lftCtx hc) (mk k) F' bd ∧
          bd.H_halves = H_halves ∧
          Adm F' (callParked (interp := interpL) bd J_rem)⌝ ∗
        ClG (interpR := interpL) (mk k) F' (f_d.lftCtx hc) iprop(((□ ∀ x : (Ty × Ty × Loc) ⊕ Loc,
            ⌜PtrOrd Γc k x⌝ → leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x)) ∗
            (fact (fun w => servesBC w (.item g shs) [] (.ty sk sh)
              ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ∗ P)) ∗
          callParked (interp := interpL) bd J_rem) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    let φS : World → Prop := fun u =>
      servesBC u (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)
    have hP_fact : Stable iprop(fact φS ∗ P) := stable_sep stable_fact hP
    have hPnb_fact : NoBusyT iprop(fact φS ∗ P) := noBusyT_sep only_affine hPnb
    have hfact_step : iprop(
          clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead debts ∗
          RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ (fact φS ∗ P) ∗ J_rem) ⊢
        fact φS ∗ iprop(
          clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead debts ∗
          RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ (fact φS ∗ P) ∗ J_rem) := by
      iintro ⟨Hres, HRd, HHv, ⟨#Hf, HP⟩, HJr⟩
      isplitl []
      · iexact Hf
      · iframe Hres HRd HHv HP HJr; iexact Hf
    refine (cl_fact hfact_step).trans (pure_sep_elim_ptr fun hS => ?_)
    -- Obtain `q : PtrQ` at `w`
    obtain ⟨hMc, hlc⟩ := hcx w hi E ownedEx retired debts hinv.view
    obtain ⟨q, hq⟩ := ptrData_exists hDw hf hMc (fun a ha => (hlc a ha).1) hS hrc hτ hαlen hαlive hsat hlivek hliveout
    -- Partition `q.Γm.live` into `Good`, `BadAbove`, `BadLow` at `(w, hi)`
    obtain ⟨hM, hal, h0, hmor, hcl, hde, hsh, hI⟩ := hq
    set Good : Finset Lifetime := q.Γm.live.filter fun x =>
      (q.ρm (some x)).atom < hi ∧
      (q.ρm (some x)).atom ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E hi ∧
      ∃ u, Seen (catom ∘ ι.lft) Γ F.level F.unprot u ∧ u ∉ w.dead ∧
        w.le u (q.ρm (some x)).atom ∧ w.le (q.ρm (some x)).atom u
    set BadAbove : Finset Lifetime := (q.Γm.live \ Good).filter fun x =>
      ∃ g ∈ Good, LftLe q.Γm (some g) (some x)
    set BadLow : Finset Lifetime := (q.Γm.live \ Good).filter fun x =>
      ¬ ∃ g ∈ Good, LftLe q.Γm (some g) (some x)
    set L_good0 : List Atom := Good.toList.map fun g => (q.ρm (some g)).atom
    have hL0 : ∀ b ∈ L_good0, b < hi ∧ b ∉ w.dead ∧
        b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E hi := by
      intro b hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hgL, hglt, hgU, _⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hg)
      exact ⟨hglt, hal g hgL, hgU⟩
    have hL0_seen : ∀ b ∈ L_good0, ∃ u, Seen (catom ∘ ι.lft) Γ F.level F.unprot u ∧ u ∉ w.dead ∧
        w.le u b ∧ w.le b u := by
      intro b hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2.2.2
    -- Property 1: `q.c a ∈ Good` for all `a ∈ Γc.live`
    have hcGood : ∀ a ∈ Γc.live, q.c a ∈ Good := by
      intro a ha
      have hcaL : q.c a ∈ q.Γm.live := hcl a ha
      have hca_alive : (q.ρm (some (q.c a))).atom ∉ w.dead := hal _ hcaL
      obtain ⟨hya_alive_b, hyS⟩ := hlc a ha
      have hya_alive : (ιc.lft (some a)).atom ∉ w.dead := fun k => by
        rw [World.dead_iff.mpr k] at hya_alive_b; cases hya_alive_b
      have hle1 : w.le (q.ρm (some (q.c a))).atom (ιc.lft (some a)).atom :=
        World.le_of_outl hca_alive fun u hu hdu => by rw [hde a u hu]; exact hdu
      have hle2 : w.le (ιc.lft (some a)).atom (q.ρm (some (q.c a))).atom :=
        World.le_of_outl hya_alive fun u hu hdu => by rw [← hde a u hu]; exact hdu
      have hlt : (q.ρm (some (q.c a))).atom < hi := by
        by_contra hge
        have e := (hinv.view.above _ (not_lt.mp hge)).2 _ (.inr hle2)
        exact hge (e ▸ hinv.view.seen_lt hyS)
      refine Finset.mem_filter.mpr ⟨hcaL, hlt, fun hU => ?_, _, hyS, hya_alive, hle2, hle1⟩
      rcases (Finset.mem_filter.mp hU).2 with ⟨e, he, hep⟩ | ⟨_, _, hno⟩
      · exact hinv.view.hiddenTop e he _ hyS (w.le_trans hep hle1)
      · exact hno ⟨_, hyS, hya_alive, hle2⟩
    -- Property 2: `BadAbove` is upward-closed in `q.Γm`
    have hBA_up : ∀ x ∈ BadAbove, ∀ y ∈ q.Γm.live, LftLe q.Γm (some x) (some y) → y ∈ BadAbove := by
      intro x hx y hy hxy
      obtain ⟨hx_sdiff, g, hg, hgx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxL, hxNG⟩ := Finset.mem_sdiff.mp hx_sdiff
      obtain ⟨hgL, -, -, ug, hugS, hugd, hug_g, -⟩ := Finset.mem_filter.mp hg
      have hle_gx : w.le (q.ρm (some g)).atom (q.ρm (some x)).atom := World.le_of_models hM hgx (hal g hgL)
      have hle_xy : w.le (q.ρm (some x)).atom (q.ρm (some y)).atom := World.le_of_models hM hxy (hal x hxL)
      have hux : w.le ug (q.ρm (some x)).atom := w.le_trans hug_g hle_gx
      have hyNG : y ∉ Good := fun hyG => by
        obtain ⟨-, -, -, uy, huyS, -, -, hy_uy⟩ := Finset.mem_filter.mp hyG
        have hx_uy : w.le (q.ρm (some x)).atom uy := w.le_trans hle_xy hy_uy
        rcases hinv.view.named (hal x hxL) hx_uy huyS with hprot | ⟨hxlt, ⟨u, huA, hxu, hux'⟩ | hjunk⟩
        · have hxlt : (q.ρm (some x)).atom < hi := lt_of_lt_of_le hprot.1 hinv.view.level
          refine hxNG (Finset.mem_filter.mpr ⟨hxL, hxlt, fun hU => ?_,
            (q.ρm (some x)).atom, .inl hprot, hal x hxL, w.le_refl _, w.le_refl _⟩)
          rcases (Finset.mem_filter.mp hU).2 with ⟨e, he, hex⟩ | ⟨_, _, hno⟩
          · exact hinv.view.hiddenTop e he _ (.inl hprot) hex
          · exact hno ⟨_, .inl hprot, hal x hxL, w.le_refl _⟩
        · have huS : Seen (catom ∘ ι.lft) Γ F.level F.unprot u :=
            huA.elim (fun h => .inl h.1) (fun ⟨β, hβ, e⟩ => .inr ⟨β, hβ, e⟩)
          have hud : u ∉ w.dead :=
            huA.elim (fun h => h.2) (fun ⟨β, hβ, e⟩ => e ▸ hinv.view.alive_name hβ)
          refine hxNG (Finset.mem_filter.mpr ⟨hxL, hxlt, fun hU => ?_, u, huS, hud, hux', hxu⟩)
          rcases (Finset.mem_filter.mp hU).2 with ⟨e, he, hex⟩ | ⟨_, _, hno⟩
          · exact hinv.view.hiddenTop e he u huS (w.le_trans hex hxu)
          · exact hno ⟨u, huS, hud, hux'⟩
        · exact hjunk ug hugS hugd hux
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyNG⟩, g, hg, hgx.trans hxy⟩
    -- Case split: `BadAbove.Nonempty` vs `BadAbove = ∅`
    by_cases hBA : BadAbove.Nonempty
    · -- Branch 1: allocate retired `a_top ≥ hi` BEFORE `open_frame`, constrain `L_good0 ≤ a_top`, then `finish_ptr_call`
      obtain ⟨x₀, hx₀⟩ := hBA
      obtain ⟨-, g₀, hg₀, -⟩ := Finset.mem_filter.mp hx₀
      refine bupd_bind_ptr (IslandsEx.freshDeadEx (interp := interpL) (Finset.range hi))
        (exists_elim fun a_top => pure_sep_elim_ptr fun ⟨hat_notin, haf, hah⟩ => ?_)
      have hhi_le_at : hi ≤ a_top := not_lt.mp fun k => hat_notin (Finset.mem_range.mpr k)
      have htop : ∀ y, w.le a_top y → y = a_top := fun y hy => haf.2 y (.inl hy)
      have hStab_clEx : Stable (clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead debts) := by
        unfold clExRes
        exact stable_sep stable_liftI <| stable_sep stable_liftI <| stable_sep (bigSepL_liftI_stable _ _) <|
          stable_sep (bigSepL_liftI_stable _ _) (bigSepL_liftI_nested_stable _ _ _)
      have hStab_above : Stable iprop(liftI (IslandsExTok.DeadEx a_top) ∗
          only (fun _ e => ¬ e.supp (W := World) a_top)
            iprop(clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead debts ∗
              RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ (fact φS ∗ P) ∗ J_rem)) :=
        stable_sep stable_liftI <| stable_onlyC_ptr <|
          stable_sep hStab_clEx <| stable_sep rdI_stable <|
            stable_sep (bigSepL_liftI_stable _ _) (stable_sep hP_fact hJrem)
      refine bupd_bind_ptr (cl_above hStab_above a_top L_good0 haf.1 hah) ?_
      set w_ext := worldAbove w a_top L_good0
      have hw_ext : w ≤ w_ext := worldAbove_le_self L_good0
      have hwd_ext : w_ext.dead = w.dead := worldAbove_dead haf.1 L_good0
      have hinv_ext : ClViewInv (catom ∘ ι.lft) Γ F E ownedEx (insert a_top retired)
          (insert a_top D_dead) debts (a_top + 1) w_ext :=
        hinv.freshAbove hhi_le_at hL0 hL0_seen
      have hL_ext : ∀ b ∈ a_top :: L_good0, b < a_top + 1 ∧ b ∉ w_ext.dead ∧
          b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w_ext E (a_top + 1) := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb0
        · refine ⟨Nat.lt_succ_self _, by rw [hwd_ext]; exact haf.1, fun hU => ?_⟩
          rcases (Finset.mem_filter.mp hU).2 with ⟨e, he, hea⟩ | ⟨_, _, hno⟩
          · rcases (worldAbove_le_target htop L_good0).mp hea with k0 | ⟨c, hc, k0⟩
            · exact absurd (haf.2 e (.inr k0) ▸ hinv.view.hiddenLt he) (not_lt.mpr hhi_le_at)
            · exact (View.not_mem_callUnprot_spec (hL0 c hc).1 (hL0 c hc).2.1 (hL0 c hc).2.2).1 e he k0
          · obtain ⟨hg₀L, hg₀lt, hg₀U, _⟩ := Finset.mem_filter.mp hg₀
            obtain ⟨-, u, huS, hud, hug₀⟩ := View.not_mem_callUnprot_spec hg₀lt (hal g₀ hg₀L) hg₀U
            have hg₀_mem : (q.ρm (some g₀)).atom ∈ L_good0 :=
              List.mem_map.mpr ⟨g₀, Finset.mem_toList.mpr hg₀, rfl⟩
            exact hno ⟨u, huS, by rw [hwd_ext]; exact hud,
              (worldAbove_le_target htop L_good0).mpr (.inr ⟨_, hg₀_mem, hug₀⟩)⟩
        · obtain ⟨hblt, hbd, hbU⟩ := hL0 b hb0
          have hbne : b ≠ a_top := fun e => absurd (e ▸ hblt) (not_lt.mpr hhi_le_at)
          refine ⟨lt_of_lt_of_le hblt (Nat.le_succ_of_le hhi_le_at), by rw [hwd_ext]; exact hbd, fun hU => hbU ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hblt), ?_⟩
          rcases (Finset.mem_filter.mp hU).2 with ⟨e, he, heb⟩ | ⟨_, _, hno⟩
          · exact .inl ⟨e, he, (worldAbove_le_ne htop L_good0 hbne).mp heb⟩
          · exact .inr ⟨Nat.ne_of_lt hblt, hbd, fun ⟨u, huS, hud, hub⟩ =>
              hno ⟨u, huS, by rw [hwd_ext]; exact hud, hw_ext.1 _ _ hub⟩⟩
      have hq_ext : PtrData ιc Γc f_d shs τs τ_out αs w_ext q :=
        ⟨hM.future hw_ext, fun a ha => by rw [hwd_ext]; exact hal a ha, h0, hmor, hcl,
          fun a u hu => hde a u (hw_ext.trans hu), hsh, hI⟩
      have hmerge_at : iprop(liftI (IslandsExTok.DeadEx a_top) ∗
            only (fun _ e => ¬ e.supp (W := World) a_top)
              iprop(clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx D_dead debts ∗
                RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ (fact φS ∗ P) ∗ J_rem)) ⊢
          iprop(clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpL) F E ownedEx (insert a_top D_dead) debts ∗
            RdI ∗ ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ (fact φS ∗ P) ∗ J_rem) := by
        iintro ⟨Hat, Hrest⟩
        ihave ⟨Hres, HRd, HHv, HPf, HJr⟩ := (only_elim_t (GF := GF) (C := LCode Loc BCK BC.Shape)
          (φ := fun _ e => ¬ e.supp (W := World) a_top)) $$ Hrest
        unfold clExRes
        icases Hres with ⟨Htop, HH, HD, HO, HSt⟩
        iframe Htop HH HO HSt HRd HHv HPf HJr
        iapply (bigSepL_persistent_insert
          (fun b => (liftI (IslandsExTok.DeadEx b) : tProp GF (LCode Loc BCK BC.Shape))))
        iframe Hat HD
      refine (IslandsG.cl_mono hmerge_at).trans ?_
      refine finish_ptr_call (P := iprop(fact φS ∗ P)) (H_halves := H_halves)
        ts hco hrd hιa hι0 hDw hc hP_fact hPnb_fact hJrem hJnb hJbind hmk hτ hαlen hliveout
        hinv_ext hL_ext hq_ext ?_
      -- Build routed naming `ρm'` for `d_brk ≥ a_top + 1`
      intro d_brk hd_brk
      let w₁ := w_ext.below d_brk (a_top :: L_good0)
      have hL_db : ∀ b ∈ a_top :: L_good0, b < d_brk ∧ b ∉ w_ext.dead ∧
          b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w_ext E d_brk := by
        intro b hb
        obtain ⟨hlt, hal', hnotU⟩ := hL_ext b hb
        refine ⟨lt_of_lt_of_le hlt hd_brk, hal', fun hmem => hnotU ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), ?_⟩
        rcases (Finset.mem_filter.mp hmem).2 with h1 | ⟨_, h2, h3⟩
        · exact .inl h1
        · exact .inr ⟨Nat.ne_of_lt hlt, h2, h3⟩
      have hd₁ : w₁.dead = w_ext.dead := World.below_dead fun b hb => (hL_db b hb).2.1
      have hw₁_le : w_ext ≤ w₁ := ⟨fun _ _ k => World.le_below k, by rw [hd₁]⟩
      let ρm' : Option Lifetime → CAtom
        | none => q.ρm none
        | some x => if x ∈ BadAbove then ⟨a_top, 0⟩ else if x ∈ BadLow then ⟨d_brk, 0⟩ else q.ρm (some x)
      refine ⟨ρm', rfl, fun a => ?_, fun α hα => ?_, ?_⟩
      · by_cases ha : a ∈ Γc.live
        · have hG := hcGood a ha
          have h1 : q.c a ∉ BadAbove := fun k => (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).2 hG
          have h2 : q.c a ∉ BadLow := fun k => (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).2 hG
          simp [ρm', h1, h2]
        · have hdead_ca : q.c a ∉ q.Γm.live := (hmor.dead a ha).not_live
          have h1 : q.c a ∉ BadAbove := fun k => hdead_ca (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).1
          have h2 : q.c a ∉ BadLow := fun k => hdead_ca (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).1
          simp [ρm', h1, h2]
      · by_cases eγ : α = q.γ
        · subst eγ; rw [Function.update_self]
          exact ⟨(hinv_ext.raise hd_brk).view.hi_prot_callUnprot,
            by rw [hd₁]; exact ((hinv_ext.raise hd_brk).view.above d_brk le_rfl).1⟩
        · rw [Function.update_of_ne (fun k => eγ (Option.some.inj k))]
          have hαL : α ∈ q.Γm.live := (Finset.mem_insert.mp hα).resolve_left eγ
          by_cases h1 : α ∈ BadAbove
          · simp only [ρm', h1, ↓reduceIte]
            have h := hL_db a_top List.mem_cons_self
            exact ⟨⟨Nat.lt_succ_of_lt h.1, h.2.2⟩, by rw [hd₁]; exact h.2.1⟩
          · by_cases h2 : α ∈ BadLow
            · simp only [ρm', h1, h2, ↓reduceIte]
              exact ⟨(hinv_ext.raise hd_brk).view.hi_prot_callUnprot,
                by rw [hd₁]; exact ((hinv_ext.raise hd_brk).view.above d_brk le_rfl).1⟩
            · simp only [ρm', h1, h2, ↓reduceIte]
              have hG : α ∈ Good := by
                by_contra hNG
                by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some α)
                · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hαL, hNG⟩, hex⟩)
                · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hαL, hNG⟩, hex⟩)
              have h := hL_db _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hG, rfl⟩))
              exact ⟨⟨Nat.lt_succ_of_lt h.1, h.2.2⟩, by rw [hd₁]; exact h.2.1⟩
      · -- Prove `FromBC.Models (Function.update ρm' (some q.γ) ⟨d_brk, 0⟩) (q.Γm.freshBelow q.γ) w₁`
        have hM_qm : FromBC.Models ρm' q.Γm w₁ := by
          have hdead_qm : ∀ {a}, LftDead q.Γm a → Worlds.dead w₁ (ρm' a) = true := by
            intro a hd
            cases hd with
            | emptyDead e => subst e; exact Worlds.dead_mono (hw_ext.trans hw₁_le) (hM.dead (.emptyDead rfl))
            | @dead α e hnl =>
              subst e
              have h1 : α ∉ BadAbove := fun k => hnl (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).1
              have h2 : α ∉ BadLow := fun k => hnl (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).1
              simp only [ρm', h1, h2, ↓reduceIte]
              exact Worlds.dead_mono (hw_ext.trans hw₁_le) (hM.dead (.dead rfl hnl))
          refine ⟨fun {a b} hl u hu hb => ?_, fun hd => hdead_qm hd⟩
          by_cases hd : LftDead q.Γm a
          · exact Worlds.dead_mono hu (hdead_qm hd)
          obtain ⟨x, rfl, hxL⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
          obtain ⟨y, rfl, hyL⟩ := hl.live_right x rfl hxL
          have hle_xy : w₁.le (ρm' (some x)).atom (ρm' (some y)).atom := by
            by_cases hx1 : x ∈ BadAbove
            · have hy1 := hBA_up x hx1 y hyL hl
              simp only [ρm', hx1, hy1, ↓reduceIte]; exact w₁.le_refl _
            · by_cases hx2 : x ∈ BadLow
              · simp only [ρm', hx1, hx2, ↓reduceIte]
                by_cases hy1 : y ∈ BadAbove
                · simp only [hy1, ↓reduceIte]; exact World.below_le List.mem_cons_self
                · by_cases hy2 : y ∈ BadLow
                  · simp only [hy1, hy2, ↓reduceIte]; exact w₁.le_refl _
                  · simp only [hy1, hy2, ↓reduceIte]
                    have hyG : y ∈ Good := by
                      by_contra hNG
                      by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some y)
                      · exact hy1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyL, hNG⟩, hex⟩)
                      · exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyL, hNG⟩, hex⟩)
                    exact World.below_le (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyG, rfl⟩))
              · have hxG : x ∈ Good := by
                  by_contra hNG
                  by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some x)
                  · exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxL, hNG⟩, hex⟩)
                  · exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxL, hNG⟩, hex⟩)
                simp only [ρm', hx1, hx2, ↓reduceIte]
                by_cases hy1 : y ∈ BadAbove
                · simp only [hy1, ↓reduceIte]
                  have hx_mem : (q.ρm (some x)).atom ∈ L_good0 :=
                    List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxG, rfl⟩
                  exact World.le_below ((worldAbove_le_target htop L_good0).mpr (.inr ⟨_, hx_mem, w.le_refl _⟩))
                · by_cases hy2 : y ∈ BadLow
                  · exfalso; exact (Finset.mem_filter.mp hy2).2 ⟨x, hxG, hl⟩
                  · simp only [hy1, hy2, ↓reduceIte]
                    exact (hw_ext.trans hw₁_le).1 _ _ (World.le_of_models hM hl (hal x hxL))
          exact World.dead_iff.mpr (u.dead_down (hu.1 _ _ hle_xy) (World.dead_iff.mp hb))
        refine FromBC.models_freshBelow hM_qm hI.1 fun y hy v hv hdy => ?_
        have hle_dy : w₁.le d_brk (ρm' (some y)).atom := by
          by_cases hy1 : y ∈ BadAbove
          · simp only [ρm', hy1, ↓reduceIte]; exact World.below_le List.mem_cons_self
          · by_cases hy2 : y ∈ BadLow
            · simp only [ρm', hy1, hy2, ↓reduceIte]; exact w₁.le_refl _
            · simp only [ρm', hy1, hy2, ↓reduceIte]
              have hyG : y ∈ Good := by
                by_contra hNG
                by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some y)
                · exact hy1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hNG⟩, hex⟩)
                · exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hNG⟩, hex⟩)
              exact World.below_le (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyG, rfl⟩))
        exact World.dead_iff.mpr (v.dead_down (hv.1 _ _ hle_dy) (World.dead_iff.mp hdy))
    · -- Branch 2: `BadAbove = ∅` — no `a_top` needed!
      have hBA_empty : ∀ x, x ∉ BadAbove := fun x hx => hBA ⟨x, hx⟩
      refine finish_ptr_call (P := iprop(fact φS ∗ P)) (H_halves := H_halves)
        ts hco hrd hιa hι0 hDw hc hP_fact hPnb_fact hJrem hJnb hJbind hmk hτ hαlen hliveout
        hinv hL0 ⟨hM, hal, h0, hmor, hcl, hde, hsh, hI⟩ ?_
      intro d_brk hd_brk
      let w₁ := w.below d_brk L_good0
      have hL_db : ∀ b ∈ L_good0, b < d_brk ∧ b ∉ w.dead ∧
          b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d_brk := by
        intro b hb
        obtain ⟨hlt, hal', hnotU⟩ := hL0 b hb
        refine ⟨lt_of_lt_of_le hlt hd_brk, hal', fun hmem => hnotU ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), ?_⟩
        rcases (Finset.mem_filter.mp hmem).2 with h1 | ⟨_, h2, h3⟩
        · exact .inl h1
        · exact .inr ⟨Nat.ne_of_lt hlt, h2, h3⟩
      have hd₁ : w₁.dead = w.dead := World.below_dead fun b hb => (hL_db b hb).2.1
      have hw₁_le : w ≤ w₁ := ⟨fun _ _ k => World.le_below k, by rw [hd₁]⟩
      let ρm' : Option Lifetime → CAtom
        | none => q.ρm none
        | some x => if x ∈ BadLow then ⟨d_brk, 0⟩ else q.ρm (some x)
      refine ⟨ρm', rfl, fun a => ?_, fun α hα => ?_, ?_⟩
      · by_cases ha : a ∈ Γc.live
        · have hG := hcGood a ha
          have h2 : q.c a ∉ BadLow := fun k => (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).2 hG
          simp [ρm', h2]
        · have hdead_ca : q.c a ∉ q.Γm.live := (hmor.dead a ha).not_live
          have h2 : q.c a ∉ BadLow := fun k => hdead_ca (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).1
          simp [ρm', h2]
      · by_cases eγ : α = q.γ
        · subst eγ; rw [Function.update_self]
          exact ⟨(hinv.raise hd_brk).view.hi_prot_callUnprot,
            by rw [hd₁]; exact ((hinv.raise hd_brk).view.above d_brk le_rfl).1⟩
        · rw [Function.update_of_ne (fun k => eγ (Option.some.inj k))]
          have hαL : α ∈ q.Γm.live := (Finset.mem_insert.mp hα).resolve_left eγ
          by_cases h2 : α ∈ BadLow
          · simp only [ρm', h2, ↓reduceIte]
            exact ⟨(hinv.raise hd_brk).view.hi_prot_callUnprot,
              by rw [hd₁]; exact ((hinv.raise hd_brk).view.above d_brk le_rfl).1⟩
          · simp only [ρm', h2, ↓reduceIte]
            have hG : α ∈ Good := by
              by_contra hNG
              by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some α)
              · exact hBA_empty α (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hαL, hNG⟩, hex⟩)
              · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hαL, hNG⟩, hex⟩)
            have h := hL_db _ (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hG, rfl⟩)
            exact ⟨⟨Nat.lt_succ_of_lt h.1, h.2.2⟩, by rw [hd₁]; exact h.2.1⟩
      · have hM_qm : FromBC.Models ρm' q.Γm w₁ := by
          have hdead_qm : ∀ {a}, LftDead q.Γm a → Worlds.dead w₁ (ρm' a) = true := by
            intro a hd
            cases hd with
            | emptyDead e => subst e; exact Worlds.dead_mono hw₁_le (hM.dead (.emptyDead rfl))
            | @dead α e hnl =>
              subst e
              have h2 : α ∉ BadLow := fun k => hnl (Finset.mem_sdiff.mp (Finset.mem_filter.mp k).1).1
              simp only [ρm', h2, ↓reduceIte]
              exact Worlds.dead_mono hw₁_le (hM.dead (.dead rfl hnl))
          refine ⟨fun {a b} hl u hu hb => ?_, fun hd => hdead_qm hd⟩
          by_cases hd : LftDead q.Γm a
          · exact Worlds.dead_mono hu (hdead_qm hd)
          obtain ⟨x, rfl, hxL⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
          obtain ⟨y, rfl, hyL⟩ := hl.live_right x rfl hxL
          have hle_xy : w₁.le (ρm' (some x)).atom (ρm' (some y)).atom := by
            by_cases hx2 : x ∈ BadLow
            · simp only [ρm', hx2, ↓reduceIte]
              by_cases hy2 : y ∈ BadLow
              · simp only [hy2, ↓reduceIte]; exact w₁.le_refl _
              · simp only [hy2, ↓reduceIte]
                have hyG : y ∈ Good := by
                  by_contra hNG
                  by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some y)
                  · exact hBA_empty y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyL, hNG⟩, hex⟩)
                  · exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyL, hNG⟩, hex⟩)
                exact World.below_le (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyG, rfl⟩)
            · have hxG : x ∈ Good := by
                by_contra hNG
                by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some x)
                · exact hBA_empty x (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxL, hNG⟩, hex⟩)
                · exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxL, hNG⟩, hex⟩)
              simp only [ρm', hx2, ↓reduceIte]
              by_cases hy2 : y ∈ BadLow
              · exfalso; exact (Finset.mem_filter.mp hy2).2 ⟨x, hxG, hl⟩
              · simp only [hy2, ↓reduceIte]
                exact hw₁_le.1 _ _ (World.le_of_models hM hl (hal x hxL))
          exact World.dead_iff.mpr (u.dead_down (hu.1 _ _ hle_xy) (World.dead_iff.mp hb))
        refine FromBC.models_freshBelow hM_qm hI.1 fun y hy v hv hdy => ?_
        have hle_dy : w₁.le d_brk (ρm' (some y)).atom := by
          by_cases hy2 : y ∈ BadLow
          · simp only [ρm', hy2, ↓reduceIte]; exact w₁.le_refl _
          · simp only [ρm', hy2, ↓reduceIte]
            have hyG : y ∈ Good := by
              by_contra hNG
              by_cases hex : ∃ g ∈ Good, LftLe q.Γm (some g) (some y)
              · exact hBA_empty y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hNG⟩, hex⟩)
              · exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hNG⟩, hex⟩)
            exact World.below_le (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyG, rfl⟩)
        exact World.dead_iff.mpr (v.dead_down (hv.1 _ _ hle_dy) (World.dead_iff.mp hdy))

end ServedCall

end BorrowCheck.BL.Clock
