module

public import BorrowCheck.BL.Typing.View
public import BorrowCheck.BL.Typing.ViewAtom
public import BorrowCheck.BL.Logic.Islands
public import BorrowCheck.BL.Logic.IslandsEx
public import BorrowCheck.BL.Spec.Interp
public import BorrowCheck.BL.Typing.BCLevel
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.InterpLft
public import BorrowCheck.BL.Spec.SoundMove
public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BL.Spec.InterpCall
public import BorrowCheck.BL.Spec.SoundEndAdt
public import BorrowCheck.BL.Spec.FnRealize
public import BorrowCheck.BL.Spec.FnReadOk
public import BorrowCheck.BL.Spec.FnCodesSubst
public import BorrowCheck.BL.Spec.FnServeOpen
public import BorrowCheck.BL.Spec.SolidIn
public import BorrowCheck.BL.Sem.CopyI
public import BorrowCheck.BL.Sem.CopyRdLoc
public import BorrowCheck.BL.Sem.OwnRefinePureLoc
public import BorrowCheck.BL.Sem.OpenAdtI
public import BorrowCheck.BL.Sem.MatchOwnMidLoc
public import BorrowCheck.BL.Spec.HerMap
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L5, the clock: BC's lifetime context read on the registry, extended with existential lifetimes
    (`IslandsExTok`, `IslandsEx`). `ClGo ι F Γ P`: the clock reads `Γ` under `ι`, inside the
    interface `F` agreed with the caller, holding the existential ghost state (`StackTop`,
    `HiddenHalf E`, `DeadEx` for `D_dead`, `ExAtom` for `ownedEx`, `StoredEx` for `debts`), and
    `P` is the rest of the registry. Every world, counter, `View`, and hidden-atom detail stays
    inside L5. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC
open Islands2 (Codes ExCodes)

/-- A world with one dead atom `0` and every other atom fresh. -/
def startW : World where
  le := (· = ·)
  dead := {0}
  le_refl _ := rfl
  le_trans := Eq.trans
  dead_down h ha := h ▸ ha

/-- What a caller and its callee agree on: the frozen names, the caller's world at the call, the
    level below which every protected atom is the caller's, the entry hidden-atom set `hidden`,
    the entry unprotected-atom set `unprot`, and the call-stack frame boundary
    `(stackLevel, stackUnprot, stackBase, stackFix, stackDebts)`. -/
structure Iface where
  names : Finset Lifetime
  base : World
  level : Nat
  hidden : Finset Atom := ∅
  unprot : Finset Atom := ∅
  stackLevel : Nat := 0
  stackUnprot : Finset Atom := ∅
  stackBase : World := startW
  stackFix : Finset Atom := ∅
  stackDebts : Atom → Finset Slot := fun _ => ∅

/-- The interface of `main`: nothing frozen, nothing below, no hidden or unprotected atoms. -/
def Iface.top : Iface := ⟨∅, startW, 0, ∅, ∅, 0, ∅, startW, ∅, fun _ => ∅⟩

/-- The atoms of the lifetimes that end with `Α`: those of the live lifetimes below `Α`. -/
def ended (ι : Interp CAtom) (Γ : LftCtx) (Α : Finset Lifetime) : Finset Atom :=
  open Classical in (Γ.live.filter fun β => ∃ α ∈ Α, LftLe Γ (some β) (some α)).image fun β => (ι.lft (some β)).atom

/-- The naming of a callee: its lifetimes name the atoms of the actuals, every other name the empty lifetime. -/
def callLft (ι : Interp CAtom) (act : Lifetime → Lifetime) (L : Finset Lifetime) : Option Lifetime → CAtom :=
  callNaming ι.lft act L

/-! ## Auxiliary world-level invariant (`IfaceOk`, `ClViewInv`) -/

/-- Static well-formedness of an `Iface`'s call-stack boundary relative to its `View` boundary. -/
structure IfaceOk (F : Iface) : Prop where
  stackLe : F.stackLevel ≤ F.level
  stackBaseLe : F.stackBase ≤ F.base
  stackEntrySub : F.hidden ⊆ F.stackUnprot
  stackUnprotLt : ∀ x ∈ F.stackUnprot, x < F.stackLevel
  stackUnprotSub : F.stackUnprot ⊆ F.unprot
  stackLeEq : ∀ z, z < F.stackLevel → ∀ x, F.base.le z x ↔ F.stackBase.le z x
  stackDeadEq : F.base.dead = F.stackBase.dead
  stackDownLt : ∀ z, z < F.stackLevel → z ∈ F.stackUnprot → ∀ x, F.stackBase.le z x → x < F.stackLevel
  stackBaseAbove : ∀ a, F.stackLevel ≤ a → a ∉ F.stackBase.dead → F.stackBase.Fresh a
  stackHidSpec : ∀ x, x < F.stackLevel → x ∉ F.stackUnprot → x ∉ F.stackBase.dead →
    x ∉ F.hidden ∧ ∀ u ∈ F.stackFix, ¬ F.stackBase.le x u
  stackDebtsSpec : ∀ u ∈ F.hidden, u ∉ F.stackFix →
    ∃ s ∈ F.stackDebts u, s.atom < F.stackLevel ∧ s.atom ∉ F.stackBase.dead ∧
      (s.atom ∉ F.stackUnprot ∨
        (s.atom ∈ F.hidden ∧ s.atom ∉ F.stackFix ∧ F.stackBase.le s.atom u ∧ ¬ F.stackBase.le u s.atom))

theorem ifaceOk_top : IfaceOk Iface.top where
  stackLe := le_rfl
  stackBaseLe := le_rfl
  stackEntrySub := Finset.Subset.rfl
  stackUnprotLt _ h := absurd h (Finset.notMem_empty _)
  stackUnprotSub := Finset.Subset.rfl
  stackLeEq _ h := absurd h (Nat.not_lt_zero _)
  stackDeadEq := rfl
  stackDownLt _ h := absurd h (Nat.not_lt_zero _)
  stackBaseAbove _ _ hnd := ⟨hnd, fun _ hb => hb.elim Eq.symm id⟩
  stackHidSpec _ h := absurd h (Nat.not_lt_zero _)
  stackDebtsSpec _ h := absurd h (Finset.notMem_empty _)

/-- Static base-world pure-junk predicate on `F`: no live protected or entry-hidden atom lay below `z`
    in `F.base`. -/
def BasePureJunk (F : Iface) (z : Atom) : Prop :=
  ∀ u, (Prot F.level F.unprot u ∨ u ∈ F.hidden) → u ∉ F.base.dead → ¬ F.base.le u z

/-- Auxiliary world-level invariant kept inside `ClGo` alongside `BL.View` to discharge
    `IslandsEx.tick_killX_ex`, `IslandsEx.hide_fold`, `IslandsEx.unhide`, `IslandsEx.open_frame`,
    and `IslandsEx.close_frame` with zero sorries. -/
structure ClViewInv (ρ : Option Lifetime → Atom) (Γ : LftCtx) (F : Iface)
    (E ownedEx retired D_dead : Finset Atom) (debts : Atom → Finset Slot) (hi : Nat) (w : World) : Prop where
  view : BL.View ρ Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w
  ifaceOk : IfaceOk F
  baseLe : F.base ≤ w
  hidEq : w.hid = (w.setHid ↑(killableFix E debts w)).hid
  deadSub : ∀ b, b ∈ w.dead → b ∈ D_dead
  retiredSub : retired ⊆ D_dead
  allAccounted : ∀ z, z ∉ w.dead → ¬ w.Fresh z →
    Prot F.level F.unprot z ∨ z ∈ E ∨ z ∈ ownedEx ∨ z ∈ D_dead
  freshPres : ∀ z, z < F.level → z ∈ F.unprot → z ∉ F.hidden → F.base.Fresh z → w.Fresh z
  stackProtOld : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → (x ∈ w.dead ↔ x ∈ F.stackBase.dead)
  stackProtNotHid : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w.dead → x ∉ w.hid
  entryUnsealed : ∀ u ∈ F.hidden, u ∉ F.stackFix → u ∈ E ∧ F.stackDebts u ⊆ debts u
  stackUnprotDichot : ∀ z, z < F.stackLevel → z ∈ F.stackUnprot → z ∉ F.hidden → z ∉ w.dead →
    (∃ e ∈ F.hidden, F.stackBase.le z e ∧ F.stackBase.le e z) ∨ BasePureJunk F z
  basePureJunk : ∀ z, z < F.level → z ∈ F.unprot → z ∉ F.hidden → z ∉ w.dead →
    BasePureJunk F z → PureJunk ρ Γ F.level F.unprot E w z
  stackProtSeen : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w.dead →
    ∀ y, Seen ρ Γ F.level F.unprot y → w.le x y →
      ∃ u, Prot F.level F.unprot u ∧ u ∉ w.dead ∧ F.stackBase.le x u ∧ w.le u y
  stackProtEx : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w.dead →
    ∀ b ∈ E, w.le x b →
      (∃ u, (Prot F.level F.unprot u ∨ u ∈ F.hidden) ∧ u ∉ w.dead ∧ F.stackBase.le x u ∧ w.le u b) ∨
      (∃ s ∈ debts b, w.le x s.atom)
  stackAll : ∀ z, z < F.stackLevel → z ∉ w.dead →
    ∀ y, y ∉ w.dead → w.le z y →
      F.stackBase.le z y ∨
      ∃ x, ((Islands2.ProtF F.stackLevel F.stackUnprot x ∧ ¬ BasePureJunk F x) ∨ x ∈ F.hidden) ∧
        x ∉ w.dead ∧ F.stackBase.le z x ∧ w.le x y

section ClViewInvLaws

variable {ρ ρ' : Option Lifetime → Atom} {Γ Γ' : LftCtx} {F : Iface} {E ownedEx retired D_dead : Finset Atom}
  {debts : Atom → Finset Slot} {hi : Nat} {w : World} {Α : Finset Lifetime} {α β : Lifetime}

/-- Core `killableFix` induction: proves simultaneously that no live `Seen` or `ProtF F.stackLevel F.stackUnprot`
    atom lies below `killableFix E' debts' w'` and that no unsealed entry atom `d ∈ F.hidden \ F.stackFix`
    lies below `killableFix E' debts' w'`. -/
theorem killableFix_ind_main {E' ownedEx' retired' : Finset Atom} {debts' : Atom → Finset Slot}
    {hi' : Nat} {w' : World}
    (hv : BL.View ρ' Γ' F.names F.base F.level F.hidden F.unprot E' ownedEx' retired' debts' hi' w')
    (hF : IfaceOk F)
    (h_old : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → (x ∈ w'.dead ↔ x ∈ F.stackBase.dead))
    (h_unsealed : ∀ u ∈ F.hidden, u ∉ F.stackFix → u ∈ E' ∧ F.stackDebts u ⊆ debts' u)
    (h_sEx : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w'.dead →
      ∀ b ∈ E', w'.le x b →
        (∃ u, (Prot F.level F.unprot u ∨ u ∈ F.hidden) ∧ u ∉ w'.dead ∧ F.stackBase.le x u ∧ w'.le u b) ∨
        (∃ s ∈ debts' b, w'.le x s.atom)) :
    ∀ b ∈ killableFix E' debts' w',
      (∀ x, (Seen ρ' Γ' F.level F.unprot x ∨ Islands2.ProtF F.stackLevel F.stackUnprot x) →
        x ∉ w'.dead → ¬ w'.le x b) ∧
      (∀ d ∈ F.hidden, d ∈ E' → w'.le d b → d ∈ F.stackFix) := by
  refine killableFix_ind (P := fun b =>
      (∀ x, (Seen ρ' Γ' F.level F.unprot x ∨ Islands2.ProtF F.stackLevel F.stackUnprot x) →
        x ∉ w'.dead → ¬ w'.le x b) ∧
      (∀ d ∈ F.hidden, d ∈ E' → w'.le d b → d ∈ F.stackFix)) ?_
  intro b hbE' ih
  have h2 : ∀ d ∈ F.hidden, d ∈ E' → w'.le d b → d ∈ F.stackFix := by
    intro d hdF hdE' hdb
    by_contra hdNotFix
    rcases hv.hiddenDebts b hbE' d (hv.hiddenLt hdE') (hv.hiddenAlive hdE') hdb with hbd | hpj | ⟨s, hs, hds⟩
    · have e : d = b := hv.hiddenAntisym d hdE' b hbE' hdb hbd
      subst e
      obtain ⟨s, hsF, hslt, hsd0, hscase⟩ := hF.stackDebtsSpec d hdF hdNotFix
      have hs' : s ∈ debts' d := (h_unsealed d hdF hdNotFix).2 hsF
      rcases ih s hs' with hsd | ⟨c, hc, hsc⟩
      · rcases hscase with hsProt | ⟨hsF', hsNotFix', -, -⟩
        · exact hsd0 ((h_old s.atom ⟨hslt, hsProt⟩).mp hsd)
        · exact hv.hiddenAlive (h_unsealed s.atom hsF' hsNotFix').1 hsd
      · rcases hscase with hsProt | ⟨hsF', hsNotFix', -, -⟩
        · exact hc.1 s.atom (.inr ⟨hslt, hsProt⟩) (fun k => hsd0 ((h_old s.atom ⟨hslt, hsProt⟩).mp k)) hsc
        · exact hsNotFix' (hc.2 s.atom hsF' (h_unsealed s.atom hsF' hsNotFix').1 hsc)
    · exact hpj d (.inr hdE') (hv.hiddenAlive hdE') (w'.le_refl d)
    · rcases ih s hs with hsd | ⟨c, hc, hsc⟩
      · exact hv.hiddenAlive hdE' (w'.dead_down hds hsd)
      · exact hdNotFix (hc.2 d hdF hdE' (w'.le_trans hds hsc))
  have hSeen : ∀ x, Seen ρ' Γ' F.level F.unprot x → x ∉ w'.dead → ¬ w'.le x b := by
    intro x hxS hxd hxb
    rcases hv.hiddenDebts b hbE' x (hv.seen_lt hxS) hxd hxb with hbx | hpj | ⟨s, hs, hxs⟩
    · exact hv.hiddenTop b hbE' x hxS hbx
    · exact hpj x (.inl hxS) hxd (w'.le_refl x)
    · rcases ih s hs with hsd | ⟨c, hc, hsc⟩
      · exact hxd (w'.dead_down hxs hsd)
      · exact hc.1 x (.inl hxS) hxd (w'.le_trans hxs hsc)
  refine ⟨fun x hx hxd hxb => ?_, h2⟩
  rcases hx with hxS | hxP
  · exact hSeen x hxS hxd hxb
  · rcases h_sEx x hxP hxd b hbE' hxb with ⟨u, hu, hud, hxu, hub⟩ | ⟨s, hs, hxs⟩
    · rcases hu with huP | huH
      · exact hSeen u (.inl huP) hud hub
      · have hx0d : x ∉ F.stackBase.dead := fun k => hxd ((h_old x hxP).mpr k)
        have huNotFix : u ∉ F.stackFix := fun k => (hF.stackHidSpec x hxP.1 hxP.2 hx0d).2 u k hxu
        exact huNotFix (h2 u huH (h_unsealed u huH huNotFix).1 hub)
    · rcases ih s hs with hsd | ⟨c, hc, hsc⟩
      · exact hxd (w'.dead_down hxs hsd)
      · exact hc.1 x (.inr hxP) hxd (w'.le_trans hxs hsc)

/-- `setHid` closure for `E \ A` without requiring `A ⊆ E` upfront (discharges `IslandsEx.unhide`). -/
theorem mem_killableFix_sdiff_of_mem_setHid
    (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w) {A : Finset Atom}
    {a : Atom} (ha : a ∈ E \ A)
    (hmem : a ∈ (w.setHid ↑(killableFix (E \ A) debts w)).hid) :
    a ∈ killableFix (E \ A) debts w := by
  have hiter_mono : ∀ n, (killableStep (E \ A) debts w)^[n] ∅ ⊆ (killableStep (E \ A) debts w)^[n + 1] ∅ := by
    intro n
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact killableStep_mono ih
  obtain ⟨b, hb, hab⟩ := hmem
  have go : ∀ n, ∀ b ∈ (killableStep (E \ A) debts w)^[n] ∅,
      ∀ a ∈ E \ A, w.le a b → a ∈ (killableStep (E \ A) debts w)^[n] ∅ := by
    intro n
    induction n with
    | zero => intro b hb; exact absurd hb (Finset.notMem_empty _)
    | succ n ih =>
      intro b hb a ha' hab
      have hb' := hb
      rw [Function.iterate_succ_apply'] at hb
      classical
      obtain ⟨hbS, hdeb⟩ := Finset.mem_filter.mp hb
      have haE : a ∈ E := (Finset.mem_sdiff.mp ha').1
      have hbE : b ∈ E := (Finset.mem_sdiff.mp hbS).1
      rcases h.hiddenDebts b hbE a (h.hiddenLt haE) (h.hiddenAlive haE) hab with hba | hpj | ⟨s, hs, has⟩
      · exact (h.hiddenAntisym a haE b hbE hab hba) ▸ hb'
      · exact (hpj a (.inr haE) (h.hiddenAlive haE) (w.le_refl a)).elim
      · rcases hdeb s hs with hsd | ⟨c, hc, hsc⟩
        · exact (h.hiddenAlive haE (w.dead_down has hsd)).elim
        · exact hiter_mono n (ih c hc a ha' (w.le_trans has hsc))
  exact go (E \ A).card b hb a ha hab

/-- `open_frame` premise 3 / `hide_fold` premise 6 / `tick_killX_ex` premise 7 factorization:
    any live `z < F.stackLevel` reaching `a ∈ E` factors through `ProtF F.stackLevel F.stackUnprot ∨ F.hidden`
    in `F.stackBase`. -/
theorem ClViewInv.stackReach_ex (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    {z : Atom} (hz1 : z < F.stackLevel) (hzd : z ∉ w.dead)
    {a : Atom} (haE : a ∈ E) (hle : w.le z a) :
    ∃ x, (Islands2.ProtF F.stackLevel F.stackUnprot x ∨ x ∈ F.hidden) ∧ x ∉ w.dead ∧
      F.stackBase.le z x ∧ w.le x a := by
  rcases h.stackAll z hz1 hzd a (h.view.hiddenAlive haE) hle with hle0 | ⟨x, hx, hxd, hzx, hxa⟩
  · rcases (h.view.hiddenOk a haE).2.2.2 with haF | haGe
    · exact ⟨a, .inr haF, h.view.hiddenAlive haE, hle0, w.le_refl a⟩
    · have had0 : a ∉ F.stackBase.dead := fun k =>
        h.view.hiddenAlive haE (h.baseLe.2 (h.ifaceOk.stackBaseLe.2 k))
      have eq := (h.ifaceOk.stackBaseAbove a (h.ifaceOk.stackLe.trans haGe) had0).2 z (.inr hle0)
      exact absurd (eq ▸ hz1) (not_lt.mpr (h.ifaceOk.stackLe.trans haGe))
  · exact ⟨x, hx.imp_left And.left, hxd, hzx, hxa⟩

/-- For any sealed `a ∈ killableFix E debts w`, live `z < F.stackLevel` reaching `a` factors through
    `x ∈ F.hidden` in `F.stackBase`. -/
theorem ClViewInv.stackReach_hid (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    {z : Atom} (hz1 : z < F.stackLevel) (hzd : z ∉ w.dead)
    {a : Atom} (haFix : a ∈ killableFix E debts w) (hle : w.le z a) :
    ∃ x ∈ F.hidden, F.stackBase.le z x ∧ w.le x a := by
  obtain ⟨x, hx, hxd, hzx, hxa⟩ := h.stackReach_ex hz1 hzd (killableFix_subset E debts w haFix) hle
  rcases hx with hxP | hxH
  · exact (h.stackProtNotHid x hxP hxd (h.hidEq ▸ ⟨a, haFix, hxa⟩)).elim
  · exact ⟨x, hxH, hzx, hxa⟩

theorem ClViewInv.start (hl : Γ.live = ∅) (hρ : ∀ a, ρ a = 0) :
    ClViewInv ρ Γ Iface.top ∅ ∅ ∅ {0} (fun _ => ∅) 1 startW where
  view := View.start hl hρ rfl fun _ _ h => h
  ifaceOk := ifaceOk_top
  baseLe := le_rfl
  hidEq := by ext x; simp [startW, World.setHid]
  deadSub b hb := by have : b = 0 := hb; simp [this]
  retiredSub := Finset.empty_subset _
  allAccounted z hzd hnf := by
    exfalso; apply hnf
    exact ⟨hzd, fun b hb => hb.elim Eq.symm id⟩
  freshPres _ hlt := absurd hlt (Nat.not_lt_zero _)
  stackProtOld _ hx := absurd hx.1 (Nat.not_lt_zero _)
  stackProtNotHid _ hx := absurd hx.1 (Nat.not_lt_zero _)
  entryUnsealed _ h := absurd h (Finset.notMem_empty _)
  stackUnprotDichot _ hlt := absurd hlt (Nat.not_lt_zero _)
  basePureJunk _ hlt := absurd hlt (Nat.not_lt_zero _)
  stackProtSeen _ hx := absurd hx.1 (Nat.not_lt_zero _)
  stackProtEx _ hx := absurd hx.1 (Nat.not_lt_zero _)
  stackAll _ hlt := absurd hlt (Nat.not_lt_zero _)

theorem ClViewInv.equiv (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) :
    ClViewInv ρ Γ' F E ownedEx retired D_dead debts hi w := by
  have hS : ∀ {z}, Seen ρ Γ' F.level F.unprot z ↔ Seen ρ Γ F.level F.unprot z := fun {z} =>
    ⟨fun hz => hz.imp_right fun ⟨γ, hγ, e⟩ => ⟨γ, h₂.1 γ hγ, e⟩,
     fun hz => hz.imp_right fun ⟨γ, hγ, e⟩ => ⟨γ, h₁.1 γ hγ, e⟩⟩
  exact ⟨h.view.equiv h₁ h₂, h.ifaceOk, h.baseLe, h.hidEq, h.deadSub, h.retiredSub, h.allAccounted,
    h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hu.imp_left hS.mp) hud huz,
    fun x hx hxd y hy hxy => h.stackProtSeen x hx hxd y (hS.mp hy) hxy,
    h.stackProtEx, h.stackAll⟩

theorem ClViewInv.of_le {Γ₁ : LftCtx} (h : ClViewInv ρ Γ₁ F E ownedEx retired D_dead debts hi w)
    (hle : Γ.Le Γ') (hl : Γ₁.live = Γ.live) (hf : ∀ α ∈ Γ₁.frozen, α ∈ Γ'.frozen)
    (hc : ∀ c, c ∈ Γ₁.constraints ↔ c ∈ Γ.constraints ∨ c ∈ Γ'.constraints) :
    ClViewInv ρ Γ' F E ownedEx retired D_dead debts hi w := by
  have hl' : Γ₁.live = Γ'.live := hl.trans (le_live_eq hle).symm
  have hS : ∀ {z}, Seen ρ Γ' F.level F.unprot z ↔ Seen ρ Γ₁ F.level F.unprot z := fun {z} =>
    ⟨fun hz => hz.imp_right fun ⟨γ, hγ, e⟩ => ⟨γ, hl' ▸ hγ, e⟩,
     fun hz => hz.imp_right fun ⟨γ, hγ, e⟩ => ⟨γ, hl' ▸ hγ, e⟩⟩
  exact ⟨h.view.of_le hle hl hf hc, h.ifaceOk, h.baseLe, h.hidEq, h.deadSub, h.retiredSub, h.allAccounted,
    h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hu.imp_left hS.mp) hud huz,
    fun x hx hxd y hy hxy => h.stackProtSeen x hx hxd y (hS.mp hy) hxy,
    h.stackProtEx, h.stackAll⟩

theorem ClViewInv.kill (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) (hno : NoOutliveFrozen Γ Α)
    {A : Finset Atom} (hA : ∀ x, x ∈ A ↔ x ∈ killed ρ Γ Α) :
    ClViewInv ρ (Γ.kill Α) F E
      (open Classical in ownedEx.filter fun x => x ∉ (killT A w).dead) retired
      (open Classical in D_dead ∪ ownedEx.filter fun x => x ∈ (killT A w).dead)
      debts hi ((killT A w).setHid ↑(killableFix E debts (killT A w))) := by
  classical
  have hw : killT A w = w.kill {x | x ∈ killed ρ Γ Α} := by
    show w.kill {x | x ∈ A.toList} = _
    congr 1; ext x; simp [hA]
  set w₁ := killT A w
  set S_hid' := killableFix E debts w₁
  set w' := w₁.setHid ↑S_hid'
  set A_new := ownedEx.filter fun x => x ∈ w₁.dead
  have hle_w : w ≤ w₁ := hw ▸ World.le_kill _ _
  have hle_w' : w ≤ w' := hle_w.trans (World.le_setHid _ _)
  have hview' : BL.View ρ (Γ.kill Α) F.names F.base F.level F.hidden F.unprot E
      (ownedEx.filter fun x => x ∉ w₁.dead) retired debts hi w' :=
    (hw ▸ h.view.kill hno).setHid ↑S_hid'
  have hSsub : ∀ {y}, Seen ρ (Γ.kill Α) F.level F.unprot y → Seen ρ Γ F.level F.unprot y := fun hy =>
    hy.imp_right fun ⟨γ, hγ, e⟩ => ⟨γ, (Finset.mem_filter.mp hγ).1, e⟩
  have hstackProtOld' : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → (x ∈ w'.dead ↔ x ∈ F.stackBase.dead) := by
    intro x hx
    rw [← h.stackProtOld x hx]
    refine ⟨fun hdx => ?_, fun hdx => hle_w'.2 hdx⟩
    by_contra hxd
    change x ∈ w₁.dead at hdx
    rw [hw] at hdx
    rcases hdx with ⟨c, hc | hc, k⟩
    · exact hxd (w.dead_down k hc)
    · obtain ⟨γ, hγ, hk, rfl⟩ := mem_killed.mp hc
      obtain ⟨u, huP, hud, -, huγ⟩ := h.stackProtSeen x hx hxd _ (.inr ⟨γ, hγ, rfl⟩) k
      have hu_dead : u ∈ (w.kill {x | x ∈ killed ρ Γ Α}).dead :=
        ⟨ρ (some γ), .inr (mem_killed.mpr ⟨γ, hγ, hk, rfl⟩), huγ⟩
      exact h.view.newly_not_prot hno hu_dead hud huP
  have hstackProtEx' : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w'.dead →
      ∀ b ∈ E, w'.le x b →
        (∃ u, (Prot F.level F.unprot u ∨ u ∈ F.hidden) ∧ u ∉ w'.dead ∧ F.stackBase.le x u ∧ w'.le u b) ∨
        (∃ s ∈ debts b, w'.le x s.atom) := by
    intro x hx hxd b hbE hxb
    have hxd₀ : x ∉ w.dead := fun k => hxd (hle_w'.2 k)
    rcases h.stackProtEx x hx hxd₀ b hbE hxb with ⟨u, hu, -, hxu, hub⟩ | ⟨s, hs, hxs⟩
    · have hud' : u ∉ w'.dead := fun k =>
        hxd (w'.dead_down (hle_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hxu))) k)
      exact .inl ⟨u, hu, hud', hxu, hub⟩
    · exact .inr ⟨s, hs, hxs⟩
  have hnotHid' : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w'.dead → x ∉ w'.hid := by
    intro x hx hxd hxh
    obtain ⟨b, hb, hxb⟩ := hxh
    exact (killableFix_ind_main hview' h.ifaceOk hstackProtOld' h.entryUnsealed hstackProtEx' b hb).1
      x (.inr hx) hxd hxb
  have hdeadSub' : ∀ b, b ∈ w'.dead → b ∈ D_dead ∪ A_new := by
    intro b hb
    by_cases hbw : b ∈ w.dead
    · exact Finset.mem_union_left _ (h.deadSub b hbw)
    · by_cases hfb : w.Fresh b
      · change b ∈ w₁.dead at hb; rw [hw] at hb
        rcases hb with ⟨c, hc | hc, k⟩
        · exact (hbw (w.dead_down k hc)).elim
        · obtain ⟨γ, hγ, hk, rfl⟩ := mem_killed.mp hc
          have eb : b = ρ (some γ) := (hfb.2 _ (.inl k)).symm
          have hγI : γ ∉ F.names := fun hI => h.view.iface_not_killed hno hI hk
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨eb ▸ h.view.ownedLive γ hγ hγI, hw ▸ ⟨ρ (some γ), .inr (mem_killed.mpr ⟨γ, hγ, hk, rfl⟩), k⟩⟩)
      · rcases h.allAccounted b hbw hfb with hP | hE | hO | hD
        · exact (h.view.newly_not_prot hno (hw ▸ hb) hbw hP).elim
        · exact (hview'.hiddenAlive hE hb).elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hO, hb⟩)
        · exact Finset.mem_union_left _ hD
  refine ⟨hview', h.ifaceOk, h.baseLe.trans hle_w', by rw [killableFix_setHid]; rfl,
    hdeadSub', h.retiredSub.trans Finset.subset_union_left, ?_, ?_,
    hstackProtOld', hnotHid', h.entryUnsealed,
    fun z hz1 hz2 hz3 hzd => h.stackUnprotDichot z hz1 hz2 hz3 (fun k => hzd (hle_w'.2 k)),
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz =>
      h.basePureJunk z hz1 hz2 hz3 (fun k => hzd (hle_w'.2 k)) hbpj u (hu.imp_left hSsub)
        (fun k => hud (hle_w'.2 k)) huz,
    ?_, hstackProtEx', ?_⟩
  · intro z hzd hnf
    have hzd₀ : z ∉ w.dead := fun k => hzd (hle_w'.2 k)
    have hnf₀ : ¬ w.Fresh z := fun hf => hnf ⟨hzd, fun b hb => hf.2 b hb⟩
    rcases h.allAccounted z hzd₀ hnf₀ with hP | hE | hO | hD
    · exact .inl hP
    · exact .inr (.inl hE)
    · exact .inr (.inr (.inl (Finset.mem_filter.mpr ⟨hO, hzd⟩)))
    · exact .inr (.inr (.inr (Finset.mem_union_left _ hD)))
  · intro z hz1 hz2 hz3 hfb
    have hfw := h.freshPres z hz1 hz2 hz3 hfb
    refine ⟨fun hdz => ?_, fun b hb => hfw.2 b hb⟩
    change z ∈ w₁.dead at hdz; rw [hw] at hdz
    rcases hdz with ⟨a, ha | ha, k⟩
    · exact hfw.1 (w.dead_down k ha)
    · obtain ⟨δ, hδ, hk, rfl⟩ := mem_killed.mp ha
      have ez : z = ρ (some δ) := (hfw.2 _ (.inl k)).symm
      have hδI : δ ∉ F.names := fun hI => h.view.iface_not_killed hno hI hk
      rcases (h.view.ownedOk _ (h.view.ownedLive δ hδ hδI)).2.2.2.2 with h1 | h2
      · exact hz3 (ez ▸ h1)
      · exact absurd (ez ▸ hz1) (not_lt.mpr h2)
  · intro x hx hxd y hy hxy
    have hxd₀ : x ∉ w.dead := fun k => hxd (hle_w'.2 k)
    obtain ⟨u, huP, -, hxu, huy⟩ := h.stackProtSeen x hx hxd₀ y (hSsub hy) hxy
    have hud' : u ∉ w'.dead := fun k =>
      hxd (w'.dead_down (hle_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hxu))) k)
    exact ⟨u, huP, hud', hxu, huy⟩
  · intro z hz1 hzd y hyd hzy
    have hzd₀ : z ∉ w.dead := fun k => hzd (hle_w'.2 k)
    have hyd₀ : y ∉ w.dead := fun k => hyd (hle_w'.2 k)
    rcases h.stackAll z hz1 hzd₀ y hyd₀ hzy with hle0 | ⟨x, hx, -, hzx, hxy⟩
    · exact .inl hle0
    · have hxd' : x ∉ w'.dead := fun k =>
        hzd (w'.dead_down (hle_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hzx))) k)
      exact .inr ⟨x, hx, hxd', hzx, hxy⟩

theorem ClViewInv.addConstraint (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    (hα : α ∈ Γ.live) (hβ : β ∈ Γ.live) :
    ClViewInv ρ (Γ.addConstraint ⟨α, β⟩ hα hβ) F E ownedEx retired D_dead debts hi
      (w.constrain (ρ (some α)) (ρ (some β))) := by
  have hβd : ρ (some β) ∉ w.dead := h.view.alive_name hβ
  have hβh : ρ (some β) ∉ w.hid := h.hidEq ▸ h.view.live_not_mem_setHid_killableFix hβ
  have hwd : (w.constrain (ρ (some α)) (ρ (some β))).dead = w.dead := w.constrain_dead hβd
  have hwh : (w.constrain (ρ (some α)) (ρ (some β))).hid = w.hid := w.constrain_hid hβh
  have hle_w : w ≤ w.constrain (ρ (some α)) (ρ (some β)) := constrain_infl _ _ w
  refine ⟨h.view.addConstraint hα hβ, h.ifaceOk, h.baseLe.trans hle_w,
    by rw [hwh, h.hidEq, h.view.hidSet_addConstraint hβ],
    fun b hb => h.deadSub b (hwd ▸ hb), h.retiredSub, ?_, ?_,
    fun x hx => by rw [hwd]; exact h.stackProtOld x hx,
    fun x hx hxd => by rw [hwh]; exact h.stackProtNotHid x hx (hwd ▸ hxd),
    h.entryUnsealed, fun z hz1 hz2 hz3 hzd => h.stackUnprotDichot z hz1 hz2 hz3 (hwd ▸ hzd),
    ?_, ?_, ?_, ?_⟩
  · intro z hzd hnf
    rw [hwd] at hzd
    by_cases hfz : w.Fresh z
    · by_cases eα : z = ρ (some α)
      · by_cases hαI : α ∈ F.names
        · exact .inl (eα ▸ (h.view.iface α hαI).2)
        · exact .inr (.inr (.inl (eα ▸ h.view.ownedLive α hα hαI)))
      · by_cases eβ : z = ρ (some β)
        · by_cases hβI : β ∈ F.names
          · exact .inl (eβ ▸ (h.view.iface β hβI).2)
          · exact .inr (.inr (.inl (eβ ▸ h.view.ownedLive β hβ hβI)))
        · exfalso; apply hnf
          refine ⟨by rw [hwd]; exact hzd, fun b hb => ?_⟩
          rcases hb with (k | ⟨k1, -⟩) | (k | ⟨-, k2⟩)
          · exact hfz.2 b (.inl k)
          · exact (eα (hfz.2 _ (.inl k1)).symm).elim
          · exact hfz.2 b (.inr k)
          · exact (eβ (hfz.2 _ (.inr k2)).symm).elim
    · exact h.allAccounted z hzd hfz
  · intro z hz1 hz2 hz3 hfb
    have hfw := h.freshPres z hz1 hz2 hz3 hfb
    have hne : ∀ γ ∈ Γ.live, z ≠ ρ (some γ) := fun γ hγ e => by
      by_cases hI : γ ∈ F.names
      · exact (h.view.iface γ hI).2.2 (e ▸ hz2)
      · rcases (h.view.ownedOk _ (h.view.ownedLive γ hγ hI)).2.2.2.2 with h1 | h2
        · exact hz3 (e ▸ h1)
        · exact absurd (e ▸ hz1) (not_lt.mpr h2)
    refine ⟨by rw [hwd]; exact hfw.1, fun b hb => ?_⟩
    rcases hb with (k | ⟨k1, -⟩) | (k | ⟨-, k2⟩)
    · exact hfw.2 b (.inl k)
    · exact (hne α hα (hfw.2 _ (.inl k1)).symm).elim
    · exact hfw.2 b (.inr k)
    · exact (hne β hβ (hfw.2 _ (.inr k2)).symm).elim
  · intro z hz1 hz2 hz3 hzd hbpj u hu hud huz
    rw [hwd] at hzd hud
    rcases huz with k | ⟨-, kβz⟩
    · exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj u hu hud k
    · exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj _ (.inl (.inr ⟨β, hβ, rfl⟩)) hβd kβz
  · intro x hx hxd y hy hxy
    rw [hwd] at hxd
    rcases hxy with k | ⟨kxα, kβy⟩
    · obtain ⟨u, huP, hud, hxu, huy⟩ := h.stackProtSeen x hx hxd y hy k
      exact ⟨u, huP, by rw [hwd]; exact hud, hxu, .inl huy⟩
    · obtain ⟨u, huP, hud, hxu, huα⟩ := h.stackProtSeen x hx hxd _ (.inr ⟨α, hα, rfl⟩) kxα
      exact ⟨u, huP, by rw [hwd]; exact hud, hxu, .inr ⟨huα, kβy⟩⟩
  · intro x hx hxd b hbE hxb
    rw [hwd] at hxd
    rcases hxb with k | ⟨kxα, kβb⟩
    · rcases h.stackProtEx x hx hxd b hbE k with ⟨u, hu, hud, hxu, hub⟩ | ⟨s, hs, hxs⟩
      · exact .inl ⟨u, hu, by rw [hwd]; exact hud, hxu, .inl hub⟩
      · exact .inr ⟨s, hs, .inl hxs⟩
    · obtain ⟨u, huP, hud, hxu, huα⟩ := h.stackProtSeen x hx hxd _ (.inr ⟨α, hα, rfl⟩) kxα
      exact .inl ⟨u, .inl huP, by rw [hwd]; exact hud, hxu, .inr ⟨huα, kβb⟩⟩
  · intro z hz1 hzd y hyd hzy
    rw [hwd] at hzd hyd
    rcases hzy with k | ⟨kzα, kβy⟩
    · rcases h.stackAll z hz1 hzd y hyd k with hle0 | ⟨x, hx, hxd, hzx, hxy⟩
      · exact .inl hle0
      · exact .inr ⟨x, hx, by rw [hwd]; exact hxd, hzx, .inl hxy⟩
    · rcases h.stackAll z hz1 hzd _ (h.view.alive_name hα) kzα with hle0 | ⟨x, hx, hxd, hzx, hxα⟩
      · by_cases hαI : α ∈ F.names
        · have hαP := (h.view.iface α hαI).2
          have hαd : ρ (some α) ∉ w.dead := h.view.alive_name hα
          have hαd0 : ρ (some α) ∉ F.base.dead := fun k => hαd (h.baseLe.2 k)
          have hαlt : ρ (some α) < F.stackLevel := by
            by_contra hge
            have eq := (h.ifaceOk.stackBaseAbove _ (not_lt.mp hge)
              (h.ifaceOk.stackDeadEq ▸ hαd0)).2 z (.inr hle0)
            exact absurd (eq ▸ hz1) hge
          refine .inr ⟨ρ (some α), .inl ⟨⟨hαlt, fun k => hαP.2 (h.ifaceOk.stackUnprotSub k)⟩,
            fun hbpj => hbpj _ (.inl hαP) hαd0 (F.base.le_refl _)⟩, by rw [hwd]; exact hαd,
            hle0, .inr ⟨w.le_refl _, kβy⟩⟩
        · rcases (h.view.ownedOk _ (h.view.ownedLive α hα hαI)).2.2.2.2 with hαF | hαGe
          · exact .inr ⟨ρ (some α), .inr hαF, by rw [hwd]; exact h.view.alive_name hα,
              hle0, .inr ⟨w.le_refl _, kβy⟩⟩
          · have hαd0 : ρ (some α) ∉ F.stackBase.dead := fun k =>
              h.view.alive_name hα (h.baseLe.2 (h.ifaceOk.stackBaseLe.2 k))
            have eq := (h.ifaceOk.stackBaseAbove _ (h.ifaceOk.stackLe.trans hαGe) hαd0).2 z (.inr hle0)
            exact absurd (eq ▸ hz1) (not_lt.mpr (h.ifaceOk.stackLe.trans hαGe))
      · exact .inr ⟨x, hx, by rw [hwd]; exact hxd, hzx, .inr ⟨hxα, kβy⟩⟩

theorem ClViewInv.fresh {a : Atom} (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) (hα : α ∉ Γ.live)
    (ha : hi ≤ a) :
    ClViewInv (Function.update ρ (some α) a) (Γ.addLive α) F E (insert a ownedEx) retired D_dead debts (a + 1) w := by
  have haf : w.Fresh a := h.view.above a ha
  have hS_iff : ∀ {y}, Seen (Function.update ρ (some α) a) (Γ.addLive α) F.level F.unprot y ↔
      Seen ρ Γ F.level F.unprot y ∨ y = a := by
    intro y
    constructor
    · rintro (hp | ⟨γ, hγ, rfl⟩)
      · exact .inl (.inl hp)
      · rcases Finset.mem_insert.mp hγ with rfl | hγ'
        · exact .inr (Function.update_self _ _ _)
        · have hne : γ ≠ α := fun e => hα (e ▸ hγ')
          exact .inl (.inr ⟨γ, hγ', Function.update_of_ne (by simpa using hne) _ _⟩)
    · rintro ((hp | ⟨γ, hγ, rfl⟩) | rfl)
      · exact .inl hp
      · have hne : γ ≠ α := fun e => hα (e ▸ hγ)
        exact .inr ⟨γ, Finset.mem_insert_of_mem hγ, (Function.update_of_ne (by simpa using hne) _ _).symm⟩
      · exact .inr ⟨α, Finset.mem_insert_self _ _, (Function.update_self (some α) y ρ).symm⟩
  have hne_a_lt : ∀ {z}, z < hi → z ≠ a := fun hz e => absurd (e ▸ hz) (not_lt.mpr ha)
  refine ⟨h.view.fresh hα ha, h.ifaceOk, h.baseLe, h.hidEq, h.deadSub, h.retiredSub,
    fun z hzd hnf => (h.allAccounted z hzd hnf).imp_right fun k => k.imp_right fun k' => k'.imp_left Finset.mem_insert_of_mem,
    h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    ?_, ?_, h.stackProtEx, h.stackAll⟩
  · intro z hz1 hz2 hz3 hzd hbpj u hu hud huz
    rcases hu with hS | huE
    · rcases hS_iff.mp hS with hS₀ | rfl
      · exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (.inl hS₀) hud huz
      · exact hne_a_lt (lt_of_lt_of_le hz1 h.view.level) (haf.2 z (.inl huz))
    · exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (.inr huE) hud huz
  · intro x hx hxd y hy hxy
    rcases hS_iff.mp hy with hy₀ | rfl
    · exact h.stackProtSeen x hx hxd y hy₀ hxy
    · exact absurd (haf.2 x (.inr hxy)) (hne_a_lt (lt_of_lt_of_le (lt_of_lt_of_le hx.1 h.ifaceOk.stackLe) h.view.level))

theorem ClViewInv.substNaming {σ : Lifetime → Lifetime} (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    (hσ : Function.Injective σ) (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    ClViewInv (BL.substNaming σ ρ) (Γ.substLifetimes σ) F E ownedEx retired D_dead debts hi w := by
  have hS : ∀ {z}, Seen (BL.substNaming σ ρ) (Γ.substLifetimes σ) F.level F.unprot z ↔ Seen ρ Γ F.level F.unprot z :=
    fun {_} => View.seen_substNaming_iff hσ
  exact ⟨h.view.substNaming hσ hf, h.ifaceOk, h.baseLe, h.hidEq, h.deadSub, h.retiredSub, h.allAccounted,
    h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hu.imp_left hS.mp) hud huz,
    fun x hx hxd y hy hxy => h.stackProtSeen x hx hxd y (hS.mp hy) hxy,
    h.stackProtEx, h.stackAll⟩

theorem ClViewInv.collapse {σ : Lifetime → Lifetime} (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    (hmap : σ α = β) (heq : LftEq Γ (some α) (some β)) (hfr : α ∉ Γ.frozen)
    (hfix : ∀ α' ≠ α, σ α' = α') :
    ClViewInv (collapseNaming α β ρ) (Γ.substLifetimes σ) F E
      (open Classical in if α ∈ Γ.live ∧ α ≠ β then ownedEx.erase (ρ (some α)) else ownedEx)
      (open Classical in if α ∈ Γ.live ∧ α ≠ β then insert (ρ (some α)) retired else retired)
      (open Classical in if α ∈ Γ.live ∧ α ≠ β then insert (ρ (some α)) D_dead else D_dead)
      debts hi w := by
  classical
  have hSsub : ∀ {z}, Seen (collapseNaming α β ρ) (Γ.substLifetimes σ) F.level F.unprot z →
      Seen ρ Γ F.level F.unprot z := fun hz => View.seen_collapse_sub hmap heq hfix hz
  refine ⟨h.view.collapse hmap heq hfr hfix, h.ifaceOk, h.baseLe, h.hidEq,
    fun b hb => by split_ifs; exact Finset.mem_insert_of_mem (h.deadSub b hb); exact h.deadSub b hb,
    fun a ha => by
      split_ifs at ha ⊢ with hact
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h.retiredSub ha')
      · exact h.retiredSub ha,
    ?_, h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hu.imp_left hSsub) hud huz,
    fun x hx hxd y hy hxy => h.stackProtSeen x hx hxd y (hSsub hy) hxy,
    h.stackProtEx, h.stackAll⟩
  intro z hzd hnf
  rcases h.allAccounted z hzd hnf with hP | hE | hO | hD
  · exact .inl hP
  · exact .inr (.inl hE)
  · split_ifs with hact
    · by_cases e : z = ρ (some α)
      · exact .inr (.inr (.inr (e ▸ Finset.mem_insert_self _ _)))
      · exact .inr (.inr (.inl (Finset.mem_erase.mpr ⟨e, hO⟩)))
    · exact .inr (.inr (.inl hO))
  · split_ifs
    · exact .inr (.inr (.inr (Finset.mem_insert_of_mem hD)))
    · exact .inr (.inr (.inr hD))

theorem ClViewInv.eliminateLifetime (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    (hfr : α ∉ Γ.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ (some β) (some γ) → LftLe (Γ.remove α) (some β) (some γ)) :
    ClViewInv (elimNaming α ρ) (Γ.remove α) F E
      (open Classical in if α ∈ Γ.live then ownedEx.erase (ρ (some α)) else ownedEx)
      (open Classical in if α ∈ Γ.live then insert (ρ (some α)) retired else retired)
      (open Classical in if α ∈ Γ.live then insert (ρ (some α)) D_dead else D_dead)
      debts hi w := by
  classical
  have hSsub : ∀ {z}, Seen (elimNaming α ρ) (Γ.remove α) F.level F.unprot z →
      Seen ρ Γ F.level F.unprot z := fun hz => View.seen_elim_sub hz
  refine ⟨h.view.eliminateLifetime hfr hcons, h.ifaceOk, h.baseLe, h.hidEq,
    fun b hb => by split_ifs; exact Finset.mem_insert_of_mem (h.deadSub b hb); exact h.deadSub b hb,
    fun a ha => by
      split_ifs at ha ⊢ with hαl
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h.retiredSub ha')
      · exact h.retiredSub ha,
    ?_, h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hu.imp_left hSsub) hud huz,
    fun x hx hxd y hy hxy => h.stackProtSeen x hx hxd y (hSsub hy) hxy,
    h.stackProtEx, h.stackAll⟩
  intro z hzd hnf
  rcases h.allAccounted z hzd hnf with hP | hE | hO | hD
  · exact .inl hP
  · exact .inr (.inl hE)
  · split_ifs with hαl
    · by_cases e : z = ρ (some α)
      · exact .inr (.inr (.inr (e ▸ Finset.mem_insert_self _ _)))
      · exact .inr (.inr (.inl (Finset.mem_erase.mpr ⟨e, hO⟩)))
    · exact .inr (.inr (.inl hO))
  · split_ifs
    · exact .inr (.inr (.inr (Finset.mem_insert_of_mem hD)))
    · exact .inr (.inr (.inr hD))

theorem ClViewInv.raise {hi' : Nat} (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) (hle : hi ≤ hi') :
    ClViewInv ρ Γ F E ownedEx retired D_dead debts hi' w :=
  ⟨h.view.raise hle, h.ifaceOk, h.baseLe, h.hidEq, h.deadSub, h.retiredSub, h.allAccounted,
    h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    h.basePureJunk, h.stackProtSeen, h.stackProtEx, h.stackAll⟩

/-- Retire a fresh atom `a ≥ hi` (`d_brk` or `a_top`) into `retired` and `D_dead`. -/
theorem ClViewInv.retireFresh {a : Atom} (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    (ha : hi ≤ a) :
    ClViewInv ρ Γ F E ownedEx (insert a retired) (insert a D_dead) debts (a + 1) w :=
  ⟨h.view.retire_fresh ha, h.ifaceOk, h.baseLe, h.hidEq,
    fun b hb => Finset.mem_insert_of_mem (h.deadSub b hb),
    Finset.insert_subset_insert a h.retiredSub,
    fun z hzd hnf => (h.allAccounted z hzd hnf).imp_right fun k => k.imp_right fun k' => k'.imp_right Finset.mem_insert_of_mem,
    h.freshPres, h.stackProtOld, h.stackProtNotHid, h.entryUnsealed, h.stackUnprotDichot,
    h.basePureJunk, h.stackProtSeen, h.stackProtEx, h.stackAll⟩

/-- **Folding (`Reorg.fold`)**: 0 sorries! `(Seen' ∪ E') = (Seen ∪ E)` identically, and `killableFix_ind_main`
    preserves `stackProtNotHid`. -/
theorem ClViewInv.fold (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    ClViewInv (hideNaming H ρ) (Γ.kill H) F
      (E ∪ H.image (fun γ => ρ (some γ)))
      (ownedEx \ H.image (fun γ => ρ (some γ))) retired D_dead
      (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then ∅ else debts a) hi
      (w.setHid ↑(killableFix (E ∪ H.image (fun γ => ρ (some γ)))
        (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then ∅ else debts a) w)) := by
  classical
  set A : Finset Atom := H.image (fun γ => ρ (some γ))
  set E' : Finset Atom := E ∪ A
  set debts' : Atom → Finset Slot := fun a => if a ∈ A then ∅ else debts a
  set S_hid := killableFix E' debts' w
  set w' := w.setHid ↑S_hid
  have hok := h.view.fold_atoms_ok hH hfr
  have hdisj : Disjoint E A := hok.2.1
  have hview' : BL.View (hideNaming H ρ) (Γ.kill H) F.names F.base F.level F.hidden F.unprot
      E' (ownedEx \ A) retired debts' hi w' :=
    (h.view.fold hH hfr hnc).setHid ↑S_hid
  have hU : ∀ {z}, (Seen (hideNaming H ρ) (Γ.kill H) F.level F.unprot z ∨ z ∈ E') ↔
      (Seen ρ Γ F.level F.unprot z ∨ z ∈ E) := fun {_} => View.seen_or_hidden_fold_iff hH hnc
  have hSsub : ∀ {z}, Seen (hideNaming H ρ) (Γ.kill H) F.level F.unprot z → Seen ρ Γ F.level F.unprot z := by
    rintro z (hp | ⟨γ, hγ, rfl⟩)
    · exact .inl hp
    · have hγ' := Finset.mem_sdiff.mp (kill_isolated_live hnc ▸ hγ)
      exact .inr ⟨γ, hγ'.1, hideNaming_of_not_mem hγ'.2⟩
  have hunsealed' : ∀ u ∈ F.hidden, u ∉ F.stackFix → u ∈ E' ∧ F.stackDebts u ⊆ debts' u := by
    intro u huF huNotFix
    obtain ⟨huE, huSub⟩ := h.entryUnsealed u huF huNotFix
    have huNotA : u ∉ A := Finset.disjoint_left.mp hdisj huE
    exact ⟨Finset.mem_union_left _ huE, by simpa [debts', huNotA] using huSub⟩
  have hstackProtEx' : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w'.dead →
      ∀ b ∈ E', w'.le x b →
        (∃ u, (Prot F.level F.unprot u ∨ u ∈ F.hidden) ∧ u ∉ w'.dead ∧ F.stackBase.le x u ∧ w'.le u b) ∨
        (∃ s ∈ debts' b, w'.le x s.atom) := by
    intro x hx hxd b hbE' hxb
    rcases Finset.mem_union.mp hbE' with hbE | hbA
    · have hbNotA : b ∉ A := Finset.disjoint_left.mp hdisj hbE
      rcases h.stackProtEx x hx hxd b hbE hxb with h1 | ⟨s, hs, hxs⟩
      · exact .inl h1
      · exact .inr ⟨s, by simp [debts', hbNotA, hs], hxs⟩
    · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp hbA
      obtain ⟨u, huP, hud, hxu, huγ⟩ := h.stackProtSeen x hx hxd _ (.inr ⟨γ, hH hγH, rfl⟩) hxb
      exact .inl ⟨u, .inl huP, hud, hxu, huγ⟩
  have hnotHid' : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → x ∉ w'.dead → x ∉ w'.hid := by
    intro x hx hxd hxh
    obtain ⟨b, hb, hxb⟩ := hxh
    exact (killableFix_ind_main hview' h.ifaceOk h.stackProtOld hunsealed' hstackProtEx' b hb).1
      x (.inr hx) hxd hxb
  refine ⟨hview', h.ifaceOk, h.baseLe.trans (World.le_setHid _ _),
    by rw [killableFix_setHid]; rfl, h.deadSub, h.retiredSub, ?_, h.freshPres,
    h.stackProtOld, hnotHid', hunsealed', h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hU.mp hu) hud huz,
    fun x hx hxd y hy hxy => h.stackProtSeen x hx hxd y (hSsub hy) hxy,
    hstackProtEx', h.stackAll⟩
  intro z hzd hnf
  rcases h.allAccounted z hzd hnf with hP | hE | hO | hD
  · exact .inl hP
  · exact .inr (.inl (Finset.mem_union_left _ hE))
  · by_cases hzA : z ∈ A
    · exact .inr (.inl (Finset.mem_union_right _ hzA))
    · exact .inr (.inr (.inl (Finset.mem_sdiff.mpr ⟨hO, hzA⟩)))
  · exact .inr (.inr (.inr hD))

theorem ClViewInv.forgetMutBorrow (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) {β : Lifetime}
    (hβ : β ∈ Γ.live) {s_b : Slot} (hsb : s_b.atom = ρ (some β)) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅) (hβH : β ∉ H)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {ats : List Atom} (hats : ∀ x, x ∈ ats ↔ x ∈ H.image (fun γ => ρ (some γ))) :
    ClViewInv (hideNaming H ρ) (Γ.kill H) F
      (E ∪ H.image (fun γ => ρ (some γ)))
      (ownedEx \ H.image (fun γ => ρ (some γ))) retired D_dead
      (open Classical in fun a => if a ∈ H.image (fun γ => ρ (some γ)) then {s_b} else debts a)
      hi (w.below (ρ (some β)) ats) := by
  classical
  set A : Finset Atom := H.image (fun γ => ρ (some γ))
  set E' : Finset Atom := E ∪ A
  set debts' : Atom → Finset Slot := fun a => if a ∈ A then {s_b} else debts a
  set w₁ := w.below (ρ (some β)) ats
  have hok := h.view.fold_atoms_ok hH hfr
  have hdisj : Disjoint E A := hok.2.1
  have h1 := h.view.fold hH hfr hnc
  have hβ' : β ∈ (Γ.kill H).live := (kill_isolated_live hnc) ▸ Finset.mem_sdiff.mpr ⟨hβ, hβH⟩
  have hρβ : hideNaming H ρ (some β) = ρ (some β) := hideNaming_of_not_mem hβH
  have hnotge : ∀ a ∈ ats, ¬ w.le a (ρ (some β)) := fun a ha =>
    h1.hiddenTop a (Finset.mem_union_right _ ((hats a).mp ha)) (ρ (some β)) (.inr ⟨β, hβ', hρβ.symm⟩)
  have hwd : w₁.dead = w.dead := World.below_dead fun a ha => hok.2.2 a ((hats a).mp ha)
  have hA_not_hid : ∀ a ∈ ats, a ∉ w.hid := fun a ha => by
    obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ((hats a).mp ha)
    exact h.hidEq ▸ h.view.live_not_mem_setHid_killableFix (hH hγH)
  have hwh : w₁.hid = w.hid := World.below_hid hA_not_hid
  have hle_iff : ∀ {x y}, w₁.le x y ↔ w.le x y ∨ (w.le x (ρ (some β)) ∧ ∃ a ∈ ats, w.le a y) :=
    fun {x y} => World.below_le_iff_of_not_ge hnotge
  have hle_w : w ≤ w₁ := ⟨fun _ _ k => World.le_below k, by rw [hwd]⟩
  have hU : ∀ {z}, (Seen (hideNaming H ρ) (Γ.kill H) F.level F.unprot z ∨ z ∈ E') ↔
      (Seen ρ Γ F.level F.unprot z ∨ z ∈ E) := fun {_} => View.seen_or_hidden_fold_iff hH hnc
  have hSsub : ∀ {z}, Seen (hideNaming H ρ) (Γ.kill H) F.level F.unprot z → Seen ρ Γ F.level F.unprot z := by
    rintro z (hp | ⟨γ, hγ, rfl⟩)
    · exact .inl hp
    · have hγ' := Finset.mem_sdiff.mp (kill_isolated_live hnc ▸ hγ)
      exact .inr ⟨γ, hγ'.1, hideNaming_of_not_mem hγ'.2⟩
  have hview' := h.view.forgetMutBorrow hβ hsb hH hfr hβH hnc hats
  have hhidEq' : w₁.hid = (w₁.setHid ↑(killableFix E' debts' w₁)).hid := by
    rw [hwh, h.hidEq, h.view.hidSet_forgetMutBorrow hβ hsb hH hfr hβH hnc hats]
  have hunsealed' : ∀ u ∈ F.hidden, u ∉ F.stackFix → u ∈ E' ∧ F.stackDebts u ⊆ debts' u := by
    intro u huF huNotFix
    obtain ⟨huE, huSub⟩ := h.entryUnsealed u huF huNotFix
    have huNotA : u ∉ A := Finset.disjoint_left.mp hdisj huE
    exact ⟨Finset.mem_union_left _ huE, by simpa [debts', huNotA] using huSub⟩
  refine ⟨hview', h.ifaceOk, h.baseLe.trans hle_w, hhidEq',
    fun b hb => h.deadSub b (hwd ▸ hb), h.retiredSub, ?_, ?_,
    fun x hx => by rw [hwd]; exact h.stackProtOld x hx,
    fun x hx hxd => by rw [hwh]; exact h.stackProtNotHid x hx (hwd ▸ hxd),
    hunsealed', fun z hz1 hz2 hz3 hzd => h.stackUnprotDichot z hz1 hz2 hz3 (hwd ▸ hzd),
    ?_, ?_, ?_, ?_⟩
  · intro z hzd hnf
    rw [hwd] at hzd
    by_cases hfz : w.Fresh z
    · by_cases eβ : z = ρ (some β)
      · by_cases hβI : β ∈ F.names
        · exact .inl (eβ ▸ (h.view.iface β hβI).2)
        · have hβNotA : ρ (some β) ∉ A := fun k => by
            obtain ⟨γ, hγH, e⟩ := Finset.mem_image.mp k
            exact hβH (h.view.inj hβ (hH hγH) hβI e.symm ▸ hγH)
          exact .inr (.inr (.inl (Finset.mem_sdiff.mpr ⟨eβ ▸ h.view.ownedLive β hβ hβI, eβ ▸ hβNotA⟩)))
      · by_cases hzA : z ∈ A
        · exact .inr (.inl (Finset.mem_union_right _ hzA))
        · exfalso; apply hnf
          refine ⟨by rw [hwd]; exact hzd, fun b hb => ?_⟩
          rcases hb with k | k <;> rw [hle_iff] at k
          · rcases k with k | ⟨k1, -⟩
            · exact hfz.2 b (.inl k)
            · exact (eβ (hfz.2 _ (.inl k1)).symm).elim
          · rcases k with k | ⟨-, a, ha, k2⟩
            · exact hfz.2 b (.inr k)
            · exact (hzA ((hfz.2 a (.inr k2)).symm ▸ (hats a).mp ha)).elim
    · rcases h.allAccounted z hzd hfz with hP | hE | hO | hD
      · exact .inl hP
      · exact .inr (.inl (Finset.mem_union_left _ hE))
      · by_cases hzA : z ∈ A
        · exact .inr (.inl (Finset.mem_union_right _ hzA))
        · exact .inr (.inr (.inl (Finset.mem_sdiff.mpr ⟨hO, hzA⟩)))
      · exact .inr (.inr (.inr hD))
  · intro z hz1 hz2 hz3 hfb
    have hfw := h.freshPres z hz1 hz2 hz3 hfb
    have hzβ : z ≠ ρ (some β) := fun e => by
      by_cases hI : β ∈ F.names
      · exact (h.view.iface β hI).2.2 (e ▸ hz2)
      · rcases (h.view.ownedOk _ (h.view.ownedLive β hβ hI)).2.2.2.2 with k1 | k2
        · exact hz3 (e ▸ k1)
        · exact absurd (e ▸ hz1) (not_lt.mpr k2)
    have hzA : ∀ a ∈ ats, z ≠ a := fun a ha e => by
      have haE' : a ∈ E' := Finset.mem_union_right _ ((hats a).mp ha)
      rcases (h1.hiddenOk a haE').2.2.2 with k1 | k2
      · exact hz3 (e ▸ k1)
      · exact absurd (e ▸ hz1) (not_lt.mpr k2)
    refine ⟨by rw [hwd]; exact hfw.1, fun b hb => ?_⟩
    rcases hb with k | k <;> rw [hle_iff] at k
    · rcases k with k | ⟨k1, -⟩
      · exact hfw.2 b (.inl k)
      · exact (hzβ (hfw.2 _ (.inl k1)).symm).elim
    · rcases k with k | ⟨-, a, ha, k2⟩
      · exact hfw.2 b (.inr k)
      · exact (hzA a ha (hfw.2 a (.inr k2)).symm).elim
  · intro z hz1 hz2 hz3 hzd hbpj u hu hud huz
    rw [hwd] at hzd hud
    rcases hle_iff.mp huz with k | ⟨-, a, ha, kaz⟩
    · exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hU.mp hu) hud k
    · have haA : a ∈ A := (hats a).mp ha
      exact h.basePureJunk z hz1 hz2 hz3 hzd hbpj a (hU.mp (.inr (Finset.mem_union_right _ haA)))
        (hok.2.2 a haA) kaz
  · intro x hx hxd y hy hxy
    rw [hwd] at hxd
    rcases hle_iff.mp hxy with k | ⟨-, a, ha, kay⟩
    · obtain ⟨u, huP, hud, hxu, huy⟩ := h.stackProtSeen x hx hxd y (hSsub hy) k
      exact ⟨u, huP, by rw [hwd]; exact hud, hxu, World.le_below huy⟩
    · exact (h1.hiddenTop a (Finset.mem_union_right _ ((hats a).mp ha)) y hy kay).elim
  · intro x hx hxd b hbE' hxb
    rw [hwd] at hxd
    rcases hle_iff.mp hxb with k | ⟨kxβ, a, ha, kab⟩
    · rcases Finset.mem_union.mp hbE' with hbE | hbA
      · have hbNotA : b ∉ A := Finset.disjoint_left.mp hdisj hbE
        rcases h.stackProtEx x hx hxd b hbE k with ⟨u, hu, hud, hxu, hub⟩ | ⟨s, hs, hxs⟩
        · exact .inl ⟨u, hu, by rw [hwd]; exact hud, hxu, World.le_below hub⟩
        · exact .inr ⟨s, by simp [debts', hbNotA, hs], World.le_below hxs⟩
      · obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp hbA
        obtain ⟨u, huP, hud, hxu, huγ⟩ := h.stackProtSeen x hx hxd _ (.inr ⟨γ, hH hγH, rfl⟩) k
        exact .inl ⟨u, .inl huP, by rw [hwd]; exact hud, hxu, World.le_below huγ⟩
    · obtain ⟨u, huP, hud, hxu, huβ⟩ := h.stackProtSeen x hx hxd _ (.inr ⟨β, hβ, rfl⟩) kxβ
      exact .inl ⟨u, .inl huP, by rw [hwd]; exact hud, hxu, hle_iff.mpr (.inr ⟨huβ, a, ha, kab⟩)⟩
  · intro z hz1 hzd y hyd hzy
    rw [hwd] at hzd hyd
    rcases hle_iff.mp hzy with k | ⟨kzβ, a, ha, kay⟩
    · rcases h.stackAll z hz1 hzd y hyd k with hle0 | ⟨x, hx, hxd, hzx, hxy⟩
      · exact .inl hle0
      · exact .inr ⟨x, hx, by rw [hwd]; exact hxd, hzx, World.le_below hxy⟩
    · rcases h.stackAll z hz1 hzd _ (h.view.alive_name hβ) kzβ with hle0 | ⟨x, hx, hxd, hzx, hxβ⟩
      · by_cases hβI : β ∈ F.names
        · have hβP := (h.view.iface β hβI).2
          have hβd : ρ (some β) ∉ w.dead := h.view.alive_name hβ
          have hβd0 : ρ (some β) ∉ F.base.dead := fun k => hβd (h.baseLe.2 k)
          have hβlt : ρ (some β) < F.stackLevel := by
            by_contra hge
            have eq := (h.ifaceOk.stackBaseAbove _ (not_lt.mp hge)
              (h.ifaceOk.stackDeadEq ▸ hβd0)).2 z (.inr hle0)
            exact absurd (eq ▸ hz1) hge
          refine .inr ⟨ρ (some β), .inl ⟨⟨hβlt, fun k => hβP.2 (h.ifaceOk.stackUnprotSub k)⟩,
            fun hbpj => hbpj _ (.inl hβP) hβd0 (F.base.le_refl _)⟩, by rw [hwd]; exact hβd,
            hle0, hle_iff.mpr (.inr ⟨w.le_refl _, a, ha, kay⟩)⟩
        · rcases (h.view.ownedOk _ (h.view.ownedLive β hβ hβI)).2.2.2.2 with hβF | hβGe
          · exact .inr ⟨ρ (some β), .inr hβF, by rw [hwd]; exact h.view.alive_name hβ,
              hle0, hle_iff.mpr (.inr ⟨w.le_refl _, a, ha, kay⟩)⟩
          · have hβd0 : ρ (some β) ∉ F.stackBase.dead := fun k =>
              h.view.alive_name hβ (h.baseLe.2 (h.ifaceOk.stackBaseLe.2 k))
            have eq := (h.ifaceOk.stackBaseAbove _ (h.ifaceOk.stackLe.trans hβGe) hβd0).2 z (.inr hle0)
            exact absurd (eq ▸ hz1) (not_lt.mpr (h.ifaceOk.stackLe.trans hβGe))
      · exact .inr ⟨x, hx, by rw [hwd]; exact hxd, hzx, hle_iff.mpr (.inr ⟨hxβ, a, ha, kay⟩)⟩

/-- **Unfolding (`Reorg.unfold` / `EvalStmt.matchAdt`)**: 0 sorries! `(Seen' ∪ E') = (Seen ∪ E)`
    identically, and `w' := w.setHid ↑(killableFix (E \ ats) debts w)` shrinks `w.hid`. -/
theorem ClViewInv.unfold (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) {γs : List Lifetime}
    {ats : List Atom} (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hand : ats.Nodup)
    (hfr : ∀ γ ∈ γs, γ ∉ Γ.live) (has : ∀ a ∈ ats, a ∈ E)
    (hdeadDebts : ∀ a ∈ ats, ∀ s ∈ debts a, s.atom ∈ w.dead) :
    ClViewInv (updateList ρ γs ats) (Γ.extend γs []) F
      (E \ ats.toFinset) (ownedEx ∪ ats.toFinset) retired D_dead debts hi
      (w.setHid ↑(killableFix (E \ ats.toFinset) debts w)) := by
  classical
  set A := ats.toFinset
  set S_hid' := killableFix (E \ A) debts w
  set w' := w.setHid ↑S_hid'
  have hview' : BL.View (updateList ρ γs ats) (Γ.extend γs []) F.names F.base F.level F.hidden F.unprot
      (E \ A) (ownedEx ∪ A) retired debts hi w' :=
    (h.view.unfold hlen hγnd hand hfr has hdeadDebts).setHid ↑S_hid'
  have hU : ∀ {z}, (Seen (updateList ρ γs ats) (Γ.extend γs []) F.level F.unprot z ∨ z ∈ E \ A) ↔
      (Seen ρ Γ F.level F.unprot z ∨ z ∈ E) :=
    fun {_} => View.seen_or_hidden_unfold_iff hlen hγnd hfr has
  have hnot_unsealed : ∀ a ∈ ats, ¬ (a ∈ F.hidden ∧ a ∉ F.stackFix) := by
    intro a ha ⟨haF, haNotFix⟩
    obtain ⟨s, hsF, hslt, hsd0, hscase⟩ := h.ifaceOk.stackDebtsSpec a haF haNotFix
    have hsd := hdeadDebts a ha s ((h.entryUnsealed a haF haNotFix).2 hsF)
    rcases hscase with hsProt | ⟨hsF', hsNotFix', -, -⟩
    · exact hsd0 ((h.stackProtOld s.atom ⟨hslt, hsProt⟩).mp hsd)
    · exact h.view.hiddenAlive (h.entryUnsealed s.atom hsF' hsNotFix').1 hsd
  have hS_sub : S_hid' ⊆ killableFix E debts w := killableFix_unfold_subset E A debts w
  have hunsealed' : ∀ u ∈ F.hidden, u ∉ F.stackFix → u ∈ E \ A ∧ F.stackDebts u ⊆ debts u := by
    intro u huF huNotFix
    obtain ⟨huE, huSub⟩ := h.entryUnsealed u huF huNotFix
    exact ⟨Finset.mem_sdiff.mpr ⟨huE, fun k => hnot_unsealed u (List.mem_toFinset.mp k) ⟨huF, huNotFix⟩⟩, huSub⟩
  have hS_cases : ∀ {y}, Seen (updateList ρ γs ats) (Γ.extend γs []) F.level F.unprot y →
      Seen ρ Γ F.level F.unprot y ∨ y ∈ ats := by
    intro y hy
    obtain ⟨hlive, -, -⟩ := extend_nil_fields Γ γs
    rcases hy with hp | ⟨γ, hγ, rfl⟩
    · exact .inl (.inl hp)
    · rw [hlive, Finset.mem_union, List.mem_toFinset] at hγ
      rcases hγ with hγ | hγ
      · exact .inl (.inr ⟨γ, hγ, updateList_of_not_mem fun k => hfr γ k hγ⟩)
      · obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hγ
        rw [updateList_getElem hlen hγnd hi']
        exact .inr (List.getElem_mem _)
  refine ⟨hview', h.ifaceOk, h.baseLe.trans (World.le_setHid _ _),
    by rw [killableFix_setHid]; rfl, h.deadSub, h.retiredSub, ?_, h.freshPres,
    h.stackProtOld, fun x hx hxd ⟨b, hb, hxb⟩ => h.stackProtNotHid x hx hxd (h.hidEq ▸ ⟨b, hS_sub hb, hxb⟩),
    hunsealed', h.stackUnprotDichot,
    fun z hz1 hz2 hz3 hzd hbpj u hu hud huz => h.basePureJunk z hz1 hz2 hz3 hzd hbpj u (hU.mp hu) hud huz,
    ?_, fun x hx hxd b hb => h.stackProtEx x hx hxd b (Finset.mem_sdiff.mp hb).1, h.stackAll⟩
  · intro z hzd hnf
    rcases h.allAccounted z hzd hnf with hP | hE | hO | hD
    · exact .inl hP
    · by_cases hzA : z ∈ A
      · exact .inr (.inr (.inl (Finset.mem_union_right _ hzA)))
      · exact .inr (.inl (Finset.mem_sdiff.mpr ⟨hE, hzA⟩))
    · exact .inr (.inr (.inl (Finset.mem_union_left _ hO)))
    · exact .inr (.inr (.inr hD))
  · intro x hx hxd y hy hxy
    rcases hS_cases hy with hy₀ | hya
    · exact h.stackProtSeen x hx hxd y hy₀ hxy
    · have hyFix : y ∈ killableFix E debts w :=
        mem_killableFix_iff.mpr ⟨has y hya, fun s hs => .inl (hdeadDebts y hya s hs)⟩
      exact (h.stackProtNotHid x hx hxd (h.hidEq ▸ ⟨y, hyFix, hxy⟩)).elim

/-- Any atom in `w.hid` (`killableFix E debts w`) is either `PureJunk` or `w`-equivalent to some `a ∈ E`. -/
theorem mem_hid_dichot (h : View ρ Γ I w₀ m E₀ U₀ E ownedEx retired debts hi w)
    {z : Atom} (hzlt : z < hi) (hzd : z ∉ w.dead)
    (hzhid : z ∈ (w.setHid ↑(killableFix E debts w)).hid) :
    PureJunk ρ Γ m U₀ E w z ∨ ∃ a ∈ E, w.le z a ∧ w.le a z := by
  obtain ⟨e, he, hze⟩ := hzhid
  refine killableFix_ind (P := fun e => ∀ z, z < hi → z ∉ w.dead → w.le z e →
      PureJunk ρ Γ m U₀ E w z ∨ ∃ a ∈ E, w.le z a ∧ w.le a z) ?_ e he z hzlt hzd hze
  intro b hbE ih x hxlt hxd hxb
  rcases h.hiddenDebts b hbE x hxlt hxd hxb with hbx | hpj | ⟨s, hs, hxs⟩
  · exact .inr ⟨b, hbE, hxb, hbx⟩
  · exact .inl hpj
  · rcases ih s hs with hsd | ⟨c, hc, hsc⟩
    · exact (hxd (w.dead_down hxs hsd)).elim
    · exact hc x hxlt hxd (w.le_trans hxs hsc)

theorem ClViewInv.callAt (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w)
    {Γf : LftCtx} {L : List Atom} {bs : Lifetime → Atom} {a₀ : Atom} {d_open d_brk : Nat}
    (hhi_do : hi ≤ d_open) (hdo_db : d_open + 1 ≤ d_brk)
    (hL : ∀ b ∈ L, b < d_brk ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ F.level F.unprot w E d_brk)
    (hfr : Γf.frozen = Γf.live) (h0 : a₀ ∈ (w.below d_brk L).dead)
    (hb : ∀ α ∈ Γf.live, Prot (d_brk + 1) (callUnprot ρ Γ F.level F.unprot w E d_brk) (bs α) ∧
      bs α ∉ (w.below d_brk L).dead)
    (hc : ∀ c ∈ Γf.constraints, (w.below d_brk L).le (bs c.shorter) (bs c.longer)) :
    ClViewInv (atNaming bs a₀ Γf.live) Γf
      ⟨Γf.live, w.below d_brk L, d_brk + 1, E, callUnprot ρ Γ F.level F.unprot w E d_brk,
        d_open + 1, stackUnprot E w d_open, w, killableFix E debts w, debts⟩
      E ∅ ∅ (insert d_brk D_dead) debts (d_brk + 1) (w.below d_brk L) := by
  classical
  have hhi_db : hi ≤ d_brk := hhi_do.trans (Nat.le_of_succ_le hdo_db)
  have h_db : ClViewInv ρ Γ F E ownedEx retired D_dead debts d_brk w := h.raise hhi_db
  set U₁ := callUnprot ρ Γ F.level F.unprot w E d_brk
  set Us := stackUnprot E w d_open
  set w₁ := w.below d_brk L
  have hd : w.Fresh d_brk := h_db.view.above d_brk le_rfl
  have hL' : ∀ b ∈ L, b < d_brk ∧ b ∉ w.dead := fun b hb' => ⟨(hL b hb').1, (hL b hb').2.1⟩
  have hd₁ : w₁.dead = w.dead := World.below_dead fun b hb' => (hL b hb').2.1
  have hL_nh : ∀ b ∈ L, b ∉ w.hid := h_db.view.callAt_L_not_hid h.hidEq hL
  have hh₁ : w₁.hid = w.hid := World.below_hid hL_nh
  have hw_w₁ : w ≤ w₁ := ⟨fun _ _ => World.le_below, by rw [hd₁]⟩
  have hle_lt : ∀ {x y}, x < d_brk → (w₁.le x y ↔ w.le x y) := fun {x y} hx => by
    rw [World.below_le_iff hd]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd k.1 (Nat.ne_of_lt hx),
      fun k => .inl ⟨Nat.ne_of_lt hx, k⟩⟩
  have hSprot : ∀ {x}, Seen (atNaming bs a₀ Γf.live) Γf (d_brk + 1) U₁ x → Prot (d_brk + 1) U₁ x := by
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact hx
    · rw [atNaming_of hγ]; exact (hb γ hγ).1
  have hUs_sub : Us ⊆ U₁ := by
    intro x hx
    obtain ⟨hxlt, hcond⟩ := Finset.mem_filter.mp hx
    have hxlt' : x < d_brk := lt_of_lt_of_le (Finset.mem_range.mp hxlt) hdo_db
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hxlt'), ?_⟩
    rcases hcond with hxE | ⟨-, hxd, hxh⟩
    · exact .inl ⟨x, hxE, w.le_refl x⟩
    · refine .inr ⟨Nat.ne_of_lt hxlt', hxd, fun ⟨u, huS, hud, hux⟩ => ?_⟩
      rw [h.hidEq] at hxh
      obtain ⟨a, ha, hxa⟩ := hxh
      exact h.view.seen_not_mem_setHid_killableFix huS hud ⟨a, ha, w.le_trans hux hxa⟩
  have hIfaceOk' : IfaceOk ⟨Γf.live, w₁, d_brk + 1, E, U₁, d_open + 1, Us, w, killableFix E debts w, debts⟩ := by
    refine ⟨Nat.succ_le_succ (Nat.le_of_succ_le hdo_db), hw_w₁,
      h.view.hidden_subset_stackUnprot hhi_do, fun _ hx => stackUnprot_lt hx, hUs_sub,
      fun z hz x => hle_lt (lt_of_lt_of_le hz hdo_db), hd₁, ?_,
      fun a ha _ => h.view.above a (hhi_do.trans (Nat.le_of_succ_le ha)), ?_, ?_⟩
    · intro z hz1 hz2 x hzx
      have hz2' : z ∈ Us := hz2
      have hzne : z ≠ d_open := fun e => by subst z; exact (h.view.hi_prot_stackUnprot hhi_do).2 hz2'
      have hzlt : z < d_open := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz1) hzne
      by_contra hge
      have hxge : d_open ≤ x := Nat.le_of_succ_le (not_lt.mp hge)
      have e := (h.view.above x (hhi_do.trans hxge)).2 z (.inr hzx)
      exact absurd (e ▸ hzlt) (not_lt.mpr hxge)
    · intro x hx1 hx2 hxd
      refine ⟨fun hxE => hx2 (h.view.hidden_subset_stackUnprot hhi_do hxE), fun u hu hxu => ?_⟩
      by_cases e : x = d_open
      · subst x
        have eq := (h.view.above d_open hhi_do).2 u (.inl hxu)
        exact absurd (eq ▸ h.view.hiddenLt (killableFix_subset E debts w hu)) (not_lt.mpr hhi_do)
      · exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx1, .inr ⟨e, hxd, h.hidEq ▸ ⟨u, hu, hxu⟩⟩⟩)
    · intro u huE huNotFix
      obtain ⟨s, hs, hsd, hsNotHid⟩ := not_mem_killableFix_exists_debt huE huNotFix
      obtain ⟨hslt, hsu, hnus⟩ := h.view.debtsOk u huE s hs
      have hslt' : s.atom < d_open + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le hslt hhi_do)
      refine ⟨s, hs, hslt', hsd, ?_⟩
      by_cases hsE : s.atom ∈ E
      · exact .inr ⟨hsE, fun k => hsNotHid ⟨s.atom, k, w.le_refl _⟩, hsu, hnus⟩
      · refine .inl fun hmem => ?_
        rcases (Finset.mem_filter.mp hmem).2 with k | ⟨-, -, k⟩
        · exact hsE k
        · exact hsNotHid (h.hidEq ▸ k)
  have hview' := h_db.view.callAt hL hfr h0 hb hc
  refine ⟨hview', hIfaceOk', le_rfl,
    by rw [hh₁, h.hidEq, ← h_db.view.hidSet_callAt hL],
    fun b hb => Finset.mem_insert_of_mem (h.deadSub b (hd₁ ▸ hb)),
    Finset.empty_subset _, ?_, fun _ _ _ _ hfb => hfb,
    fun _ _ => by rw [hd₁], ?_,
    fun _ huE _ => ⟨huE, Finset.Subset.rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hzd hnf
    rw [hd₁] at hzd
    by_cases e : z = d_brk
    · exact .inr (.inr (.inr (e ▸ Finset.mem_insert_self _ _)))
    · by_cases hfz : w.Fresh z
      · have hzL : z ∈ L := by
          by_contra hnotL
          apply hnf
          refine ⟨by rw [hd₁]; exact hzd, fun b hb => ?_⟩
          rcases hb with k | k <;> rw [World.below_le_iff hd] at k
          · rcases k with ⟨-, k⟩ | ⟨ek, -⟩
            · exact hfz.2 b (.inl k)
            · exact (e ek).elim
          · rcases k with ⟨-, k⟩ | ⟨ek, eq_zb | ⟨c, hcL, k⟩⟩
            · exact hfz.2 b (.inr k)
            · exact (e eq_zb).elim
            · exact (hnotL ((hfz.2 c (.inr k)).symm ▸ hcL)).elim
        exact .inl ⟨Nat.lt_succ_of_lt (hL z hzL).1, (hL z hzL).2.2⟩
      · rcases h.allAccounted z hzd hfz with hP | hE | hO | hD
        · exact .inl (h_db.view.prot_callUnprot_of_prot hP)
        · exact .inr (.inl hE)
        · exact .inl (h_db.view.seen_prot_callUnprot (h_db.view.ownedEx_seen hO))
        · exact .inr (.inr (.inr (Finset.mem_insert_of_mem hD)))
  · intro x hx hxd
    rw [hd₁] at hxd; rw [hh₁]
    by_cases e : x = d_open
    · subst x; rw [h.hidEq]; rintro ⟨a, ha, hda⟩
      have eq := (h.view.above d_open hhi_do).2 a (.inl hda)
      exact absurd (eq ▸ h.view.hiddenLt (killableFix_subset E debts w ha)) (not_lt.mpr hhi_do)
    · intro hxh
      exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1, .inr ⟨e, hxd, hxh⟩⟩)
  · intro z hz1 hz2 hz3 hzd
    rw [hd₁] at hzd
    have hzh : z ∈ w.hid := by
      rcases (Finset.mem_filter.mp hz2).2 with k | ⟨-, -, k⟩
      · exact (hz3 k).elim
      · exact k
    have hzlt : z < hi := by
      rw [h.hidEq] at hzh
      obtain ⟨a, ha, hza⟩ := hzh
      by_contra hge
      have eq := (h.view.above z (not_lt.mp hge)).2 a (.inl hza)
      exact hge (eq ▸ h.view.hiddenLt (killableFix_subset E debts w ha))
    rcases mem_hid_dichot h.view hzlt hzd (h.hidEq ▸ hzh) with hpj₀ | ⟨a, haE, hza, haz⟩
    · refine .inr fun u hu hud huz => ?_
      rw [hd₁] at hud
      rcases hu with huP | huE
      · rcases Nat.lt_succ_iff_lt_or_eq.mp huP.1 with hult | rfl
        · obtain ⟨-, u', hu'S, hu'd, hu'u⟩ := View.not_mem_callUnprot_spec hult hud huP.2
          exact hpj₀ u' (.inl hu'S) hu'd (w.le_trans hu'u ((hle_lt hult).mp huz))
        · rcases (World.below_le_iff hd).mp huz with ⟨hne, -⟩ | ⟨-, e | ⟨b, hbL, hbz⟩⟩
          · exact hne rfl
          · exact absurd (e ▸ lt_of_lt_of_le hzlt hhi_db) (lt_irrefl _)
          · obtain ⟨-, u', hu'S, hu'd, hu'b⟩ := View.not_mem_callUnprot_spec (hL b hbL).1 (hL b hbL).2.1 (hL b hbL).2.2
            exact hpj₀ u' (.inl hu'S) hu'd (w.le_trans hu'b hbz)
      · exact hpj₀ u (.inr huE) hud ((hle_lt (lt_of_lt_of_le (h.view.hiddenLt huE) hhi_db)).mp huz)
    · exact .inl ⟨a, haE, hza, haz⟩
  · intro z _ _ _ _ hbpj u hu hud huz
    exact hbpj u (hu.imp_left hSprot) hud huz
  · intro x hx hxd y hy hxy
    have hyd : y ∉ w₁.dead := fun k => hxd (w₁.dead_down hxy k)
    exact ⟨y, hSprot hy, hyd, (hle_lt (lt_of_lt_of_le hx.1 hdo_db)).mp hxy, w₁.le_refl y⟩
  · intro x hx hxd b hbE hxb
    exact .inl ⟨b, .inr hbE, hview'.hiddenAlive hbE, (hle_lt (lt_of_lt_of_le hx.1 hdo_db)).mp hxb, w₁.le_refl b⟩
  · intro z hz1 _ y _ hzy
    exact .inl ((hle_lt (lt_of_lt_of_le hz1 hdo_db)).mp hzy)

theorem ClViewInv.closeAtKeep (h : ClViewInv ρ Γ F E ownedEx retired D_dead debts hi w) {L : List Atom}
    {Γf Γ'' : LftCtx} {bs : Lifetime → Atom} {a₀ : Atom} {ρ'' : Option Lifetime → Atom}
    {d_open d_brk : Nat} {E' ownedEx' retired' D_dead' : Finset Atom}
    {debts' : Atom → Finset Slot} {hi' : Nat} {w' : World}
    (hhi_do : hi ≤ d_open) (hdo_db : d_open + 1 ≤ d_brk)
    (hL : ∀ b ∈ L, b < d_brk ∧ b ∉ w.dead ∧ b ∉ callUnprot ρ Γ F.level F.unprot w E d_brk)
    (hb : ∀ α ∈ Γf.live, Prot (d_brk + 1) (callUnprot ρ Γ F.level F.unprot w E d_brk) (bs α))
    (hc : ∀ c ∈ Γf.constraints, (w.below d_brk L).le (bs c.shorter) (bs c.longer))
    (hc' : ClViewInv ρ'' Γ''
      ⟨Γf.live, w.below d_brk L, d_brk + 1, E, callUnprot ρ Γ F.level F.unprot w E d_brk,
        d_open + 1, stackUnprot E w d_open, w, killableFix E debts w, debts⟩
      E' ownedEx' retired' D_dead' debts' hi' w')
    (hle : Γ''.Le Γf) (hρ : ∀ α ∈ Γf.live, ρ'' (some α) = bs α) :
    ClViewInv ρ Γ F E' ownedEx (insert d_brk (retired ∪ retired')) (D_dead' ∪ insert d_brk D_dead) debts' hi' w' := by
  classical
  have hhi_db : hi ≤ d_brk := hhi_do.trans (Nat.le_of_succ_le hdo_db)
  have h_db : ClViewInv ρ Γ F E ownedEx retired D_dead debts d_brk w := h.raise hhi_db
  set U₁ := callUnprot ρ Γ F.level F.unprot w E d_brk
  set Us := stackUnprot E w d_open
  set w₁ := w.below d_brk L
  set F_cal : Iface := ⟨Γf.live, w₁, d_brk + 1, E, U₁, d_open + 1, Us, w, killableFix E debts w, debts⟩
  have hd : w.Fresh d_brk := h_db.view.above d_brk le_rfl
  have hL' : ∀ b ∈ L, b ∉ w.dead := fun b hb' => (hL b hb').2.1
  have hd₁ : w₁.dead = w.dead := World.below_dead hL'
  have hw_w₁ : w ≤ w₁ := ⟨fun _ _ k => World.le_below k, by rw [hd₁]⟩
  have hw_w' : w ≤ w' := hw_w₁.trans hc'.baseLe
  have hr : RetAt w₁ (d_brk + 1) E U₁ E' retired' debts' hi' w' :=
    View.retAt (a₀ := a₀) hc hc'.view hle hρ
  have hown'_empty : ownedEx' = ∅ := hc'.view.retAt_ownedEx_empty hle
  have hv_new : BL.View ρ Γ F.names F.base F.level F.hidden F.unprot E' ownedEx
      (insert d_brk (retired ∪ retired')) debts' hi' w' :=
    h_db.view.closeAtKeepCall hL' hr
  have hle_lt : ∀ {x y}, x < d_brk → (w₁.le x y ↔ w.le x y) := fun {x y} hx => by
    rw [World.below_le_iff hd]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd k.1 (Nat.ne_of_lt hx),
      fun k => .inl ⟨Nat.ne_of_lt hx, k⟩⟩
  have hfresh_w₁_U : ∀ z, z < d_brk → z ∈ U₁ → w.Fresh z → w₁.Fresh z := fun z hz hzU hfz => by
    refine ⟨by rw [hd₁]; exact hfz.1, fun b hb => ?_⟩
    rcases hb with k | k <;> rw [World.below_le_iff hd] at k
    · rcases k with ⟨-, k⟩ | ⟨e, -⟩
      · exact hfz.2 b (.inl k)
      · exact absurd (e ▸ hz) (lt_irrefl _)
    · rcases k with ⟨-, k⟩ | ⟨e, rfl | ⟨c, hcL, k⟩⟩
      · exact hfz.2 b (.inr k)
      · exact absurd (e ▸ hz) (lt_irrefl _)
      · have ec := hfz.2 c (.inr k)
        exact absurd (ec ▸ hzU) (hL c hcL).2.2
  have hProt_stack : ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x → Islands2.ProtF (d_open + 1) Us x := by
    intro x hx
    have hxlt : x < d_open + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hx.1 h.ifaceOk.stackLe) (h.view.level.trans hhi_do))
    refine ⟨hxlt, fun hmem => ?_⟩
    rcases (Finset.mem_filter.mp hmem).2 with hxE | ⟨-, hxd, hxh⟩
    · rcases (h.view.hiddenOk x hxE).2.2.2 with h1 | h2
      · exact hx.2 (h.ifaceOk.stackEntrySub h1)
      · exact absurd (lt_of_lt_of_le hx.1 h.ifaceOk.stackLe) (not_lt.mpr h2)
    · exact h.stackProtNotHid x hx hxd hxh
  have hS_cal_iff : ∀ {y}, Seen ρ'' Γ'' (d_brk + 1) U₁ y ↔ Prot (d_brk + 1) U₁ y := by
    intro y
    constructor
    · rintro (hp | ⟨γ, hγ, rfl⟩)
      · exact hp
      · have hγf : γ ∈ Γf.live := le_live_eq hle ▸ hγ
        rw [hρ γ hγf]; exact hb γ hγf
    · exact .inl
  have hbpj_to_cal : ∀ {z}, z < F.level → z ∈ F.unprot → z ∉ F.hidden → z ∉ w.dead →
      BasePureJunk F z → z < d_brk + 1 ∧ z ∈ U₁ ∧ z ∉ E ∧ BasePureJunk F_cal z := by
    intro z hz1 hz2 hz3 hzd₀ hbpj
    have hpj_w : PureJunk ρ Γ F.level F.unprot E w z := h.basePureJunk z hz1 hz2 hz3 hzd₀ hbpj
    have hzlt : z < d_brk := lt_of_lt_of_le hz1 (h.view.level.trans hhi_db)
    have hzU₁ : z ∈ U₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hzlt),
        .inr ⟨Nat.ne_of_lt hzlt, hzd₀, fun ⟨u, huS, hud, huz⟩ => hpj_w u (.inl huS) hud huz⟩⟩
    have hzE : z ∉ E := fun k => by
      rcases (h.view.hiddenOk z k).2.2.2 with h1 | h2
      · exact hz3 h1
      · exact absurd hz1 (not_lt.mpr h2)
    refine ⟨Nat.lt_succ_of_lt hzlt, hzU₁, hzE, fun u hu hud huz => ?_⟩
    rw [hd₁] at hud
    rcases hu with huP | huE
    · rcases Nat.lt_succ_iff_lt_or_eq.mp huP.1 with hult | rfl
      · obtain ⟨-, u', hu'S, hu'd, hu'u⟩ := View.not_mem_callUnprot_spec hult hud huP.2
        exact hpj_w u' (.inl hu'S) hu'd (w.le_trans hu'u ((hle_lt hult).mp huz))
      · rcases (World.below_le_iff hd).mp huz with ⟨hne, -⟩ | ⟨-, e | ⟨b, hbL, hbz⟩⟩
        · exact hne rfl
        · exact absurd (e ▸ hzlt) (lt_irrefl _)
        · obtain ⟨-, u', hu'S, hu'd, hu'b⟩ := View.not_mem_callUnprot_spec (hL b hbL).1 (hL b hbL).2.1 (hL b hbL).2.2
          exact hpj_w u' (.inl hu'S) hu'd (w.le_trans hu'b hbz)
    · exact hpj_w u (.inr huE) hud ((hle_lt (lt_of_lt_of_le (h.view.hiddenLt huE) hhi_db)).mp huz)
  refine ⟨hv_new, h.ifaceOk, h.baseLe.trans hw_w', hc'.hidEq,
    fun b hb => Finset.mem_union_left _ (hc'.deadSub b hb), ?_, ?_, ?_,
    fun x hx => (hc'.stackProtOld x (hProt_stack x hx)).trans (h.stackProtOld x hx),
    fun x hx hxd => hc'.stackProtNotHid x (hProt_stack x hx) hxd, ?_,
    fun z hz1 hz2 hz3 hzd => h.stackUnprotDichot z hz1 hz2 hz3 (fun k => hzd (hw_w'.2 k)),
    ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.mp ha' with ha1 | ha2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (h.retiredSub ha1))
      · exact Finset.mem_union_left _ (hc'.retiredSub ha2)
  · intro z hzd hnf
    have hzd₀ : z ∉ w.dead := fun k => hzd (hw_w'.2 k)
    by_cases hlt : z < d_brk
    · by_cases hfz : w.Fresh z
      · by_cases hzU : z ∈ U₁
        · by_cases hzE : z ∈ E
          · by_cases hzE' : z ∈ E'
            · exact .inr (.inl hzE')
            · rcases hc'.view.unpacked z hzE hzd hzE' with hzO' | hzR'
              · rw [hown'_empty] at hzO'; exact absurd hzO' (Finset.notMem_empty _)
              · exact .inr (.inr (.inr (Finset.mem_union_left _ (hc'.retiredSub hzR'))))
          · exact (hnf (hc'.freshPres z (Nat.lt_succ_of_lt hlt) hzU hzE (hfresh_w₁_U z hlt hzU hfz))).elim
        · obtain ⟨-, u, huS, -, huz⟩ := View.not_mem_callUnprot_spec hlt hzd₀ hzU
          have ez : z = u := (hfz.2 u (.inr huz)).symm
          rcases ez ▸ huS with hp | ⟨γ, hγ, e⟩
          · exact .inl hp
          · by_cases hI : γ ∈ F.names
            · exact .inl (e ▸ (h.view.iface γ hI).2)
            · exact .inr (.inr (.inl (e ▸ h.view.ownedLive γ hγ hI)))
      · rcases h.allAccounted z hzd₀ hfz with hP | hE | hO | hD
        · exact .inl hP
        · by_cases hzE' : z ∈ E'
          · exact .inr (.inl hzE')
          · rcases hc'.view.unpacked z hE hzd hzE' with hzO' | hzR'
            · rw [hown'_empty] at hzO'; exact absurd hzO' (Finset.notMem_empty _)
            · exact .inr (.inr (.inr (Finset.mem_union_left _ (hc'.retiredSub hzR'))))
        · exact .inr (.inr (.inl hO))
        · exact .inr (.inr (.inr (Finset.mem_union_right _ (Finset.mem_insert_of_mem hD))))
    · by_cases e : z = d_brk
      · exact .inr (.inr (.inr (Finset.mem_union_right _ (e ▸ Finset.mem_insert_self _ _))))
      · have hge : d_brk + 1 ≤ z := by unfold Atom at *; omega
        rcases hc'.allAccounted z hzd hnf with hP | hE' | hO' | hD'
        · exact absurd hP.1 (not_lt.mpr hge)
        · exact .inr (.inl hE')
        · rw [hown'_empty] at hO'; exact absurd hO' (Finset.notMem_empty _)
        · exact .inr (.inr (.inr (Finset.mem_union_left _ hD')))
  · intro z hz1 hz2 hz3 hfb
    have hfw : w.Fresh z := h.freshPres z hz1 hz2 hz3 hfb
    have hzlt : z < d_brk := lt_of_lt_of_le hz1 (h.view.level.trans hhi_db)
    have hzE : z ∉ E := fun k => by
      rcases (h.view.hiddenOk z k).2.2.2 with h1 | h2
      · exact hz3 h1
      · exact absurd hz1 (not_lt.mpr h2)
    have hzU : z ∈ U₁ := by
      by_contra hnotU
      obtain ⟨-, u, huS, -, huz⟩ := View.not_mem_callUnprot_spec hzlt hfw.1 hnotU
      have ez : z = u := (hfw.2 u (.inr huz)).symm
      rcases ez ▸ huS with hp | ⟨γ, hγ, e⟩
      · exact hp.2 hz2
      · by_cases hI : γ ∈ F.names
        · exact (h.view.iface γ hI).2.2 (e ▸ hz2)
        · rcases (h.view.ownedOk _ (h.view.ownedLive γ hγ hI)).2.2.2.2 with h1 | h2
          · exact hz3 (e ▸ h1)
          · exact absurd (e ▸ hz1) (not_lt.mpr h2)
    exact hc'.freshPres z (Nat.lt_succ_of_lt hzlt) hzU hzE (hfresh_w₁_U z hzlt hzU hfw)
  · intro u huF huNotFix
    obtain ⟨huE, huSub⟩ := h.entryUnsealed u huF huNotFix
    have huNotFix_cal : u ∉ killableFix E debts w := fun huFix =>
      huNotFix ((killableFix_ind_main h.view h.ifaceOk h.stackProtOld h.entryUnsealed h.stackProtEx u huFix).2
        u huF huE (w.le_refl u))
    obtain ⟨huE', huSub'⟩ := hc'.entryUnsealed u huE huNotFix_cal
    exact ⟨huE', huSub.trans huSub'⟩
  · intro z hz1 hz2 hz3 hzd hbpj u hu hud huz
    have hzd₀ : z ∉ w.dead := fun k => hzd (hw_w'.2 k)
    obtain ⟨hzlt', hzU₁, hzE, hbpj_cal⟩ := hbpj_to_cal hz1 hz2 hz3 hzd₀ hbpj
    exact hc'.basePureJunk z hzlt' hzU₁ hzE hzd hbpj_cal u
      (hu.imp_left fun huS => hS_cal_iff.mpr (h_db.view.seen_prot_callUnprot huS)) hud huz
  · intro x hx hxd y hy hxy
    have hxd₀ : x ∉ w.dead := fun k => hxd (hw_w'.2 k)
    have hyP : Prot (d_brk + 1) U₁ y := h_db.view.seen_prot_callUnprot hy
    obtain ⟨v, hvP, hvd, hxv, hvy⟩ := hc'.stackProtSeen x (hProt_stack x hx) hxd y (.inl hyP) hxy
    have hxv' : w.le x v := hxv
    have hvlt : v < d_brk := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hvP.1 with hlt | hv_eq
      · exact hlt
      · have ex : x = d_brk := hd.2 x (.inr (hv_eq ▸ hxv'))
        exact absurd (ex ▸ lt_of_lt_of_le (lt_of_lt_of_le hx.1 h.ifaceOk.stackLe) (h.view.level.trans hhi_db)) (lt_irrefl _)
    have hvy₁ : w₁.le v y := (hr.le hvP hyP hvd).mp hvy
    have hvy₀ : w.le v y := (hle_lt hvlt).mp hvy₁
    obtain ⟨u, huP, -, hxu, huy⟩ := h.stackProtSeen x hx hxd₀ y hy (w.le_trans hxv' hvy₀)
    have hud' : u ∉ w'.dead := fun k =>
      hxd (w'.dead_down (hw_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hxu))) k)
    exact ⟨u, huP, hud', hxu, hw_w'.1 _ _ huy⟩
  · intro x hx hxd b hbE' hxb
    have hxd₀ : x ∉ w.dead := fun k => hxd (hw_w'.2 k)
    rcases hc'.stackProtEx x (hProt_stack x hx) hxd b hbE' hxb with ⟨v, hv, hvd, hxv, hvb⟩ | ⟨s, hs, hxs⟩
    · rcases hv with hvP | hvE
      · have hvlt : v < hi' := lt_of_lt_of_le hvP.1 hc'.view.level
        rcases hc'.view.hiddenDebts b hbE' v hvlt hvd hvb with hbv | hpj | ⟨s, hs, hvs⟩
        · exact (hc'.view.hiddenTop b hbE' v (.inl hvP) hbv).elim
        · exact (hpj v (.inl (.inl hvP)) hvd (w'.le_refl v)).elim
        · exact .inr ⟨s, hs, w'.le_trans (hw_w'.1 _ _ hxv) hvs⟩
      · rcases h.stackProtEx x hx hxd₀ v hvE hxv with ⟨u, hu, -, hxu, huv⟩ | ⟨s, hs, hxs⟩
        · have hud' : u ∉ w'.dead := fun k =>
            hxd (w'.dead_down (hw_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hxu))) k)
          exact .inl ⟨u, hu, hud', hxu, w'.le_trans (hw_w'.1 _ _ huv) hvb⟩
        · have hvNotFix : v ∉ killableFix E debts w := fun hvFix =>
            h.stackProtNotHid x hx hxd₀ (h.hidEq ▸ ⟨v, hvFix, hxv⟩)
          obtain ⟨hvE', hvSub⟩ := hc'.entryUnsealed v hvE hvNotFix
          rcases hc'.view.hiddenDebts b hbE' v (hc'.view.hiddenLt hvE') hvd hvb with hbv | hpj | ⟨s', hs', hvs'⟩
          · have e : b = v := hc'.view.hiddenAntisym b hbE' v hvE' hbv hvb
            subst e
            exact .inr ⟨s, hvSub hs, hw_w'.1 _ _ hxs⟩
          · exact (hpj v (.inr hvE') hvd (w'.le_refl v)).elim
          · exact .inr ⟨s', hs', w'.le_trans (hw_w'.1 _ _ hxv) hvs'⟩
    · exact .inr ⟨s, hs, hxs⟩
  · intro z hz1 hzd y hyd hzy
    have hzd₀ : z ∉ w.dead := fun k => hzd (hw_w'.2 k)
    have hyd₀ : y ∉ w.dead := fun k => hyd (hw_w'.2 k)
    have hzlt_cal : z < d_open + 1 :=
      Nat.lt_succ_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hz1 h.ifaceOk.stackLe) (h.view.level.trans hhi_do))
    rcases hc'.stackAll z hzlt_cal hzd y hyd hzy with hle_w | ⟨x', hx', hx'd, hzx', hx'y⟩
    · rcases h.stackAll z hz1 hzd₀ y hyd₀ hle_w with hle0 | ⟨x, hx, -, hzx, hxy⟩
      · exact .inl hle0
      · have hxd' : x ∉ w'.dead := fun k =>
          hzd (w'.dead_down (hw_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hzx))) k)
        exact .inr ⟨x, hx, hxd', hzx, hw_w'.1 _ _ hxy⟩
    · have hx'd₀ : x' ∉ w.dead := fun k => hx'd (hw_w'.2 k)
      rcases h.stackAll z hz1 hzd₀ x' hx'd₀ hzx' with hle0 | ⟨x, hx, -, hzx, hxx'⟩
      · by_cases hx'lt : x' < F.stackLevel
        · by_cases hx'U : x' ∈ F.stackUnprot
          · by_cases hx'F : x' ∈ F.hidden
            · exact .inr ⟨x', .inr hx'F, hx'd, hle0, hx'y⟩
            · have hx'NotE : x' ∉ E := fun k => by
                rcases (h.view.hiddenOk x' k).2.2.2 with h1 | h2
                · exact hx'F h1
                · exact absurd (lt_of_lt_of_le hx'lt h.ifaceOk.stackLe) (not_lt.mpr h2)
              have hnotbpj_cal : ¬ BasePureJunk F_cal x' :=
                hx'.elim (fun k => k.2) fun k => (hx'NotE k).elim
              rcases h.stackUnprotDichot x' hx'lt hx'U hx'F hx'd₀ with ⟨e, heF, hx'e, hex'⟩ | hbpj
              · have hed' : e ∉ w'.dead := fun k =>
                  hx'd (w'.dead_down (hw_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hx'e))) k)
                exact .inr ⟨e, .inr heF, hed', F.stackBase.le_trans hle0 hx'e,
                  w'.le_trans (hw_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hex'))) hx'y⟩
              · exact (hnotbpj_cal (hbpj_to_cal (lt_of_lt_of_le hx'lt h.ifaceOk.stackLe)
                  (h.ifaceOk.stackUnprotSub hx'U) hx'F hx'd₀ hbpj).2.2.2).elim
          · refine .inr ⟨x', .inl ⟨⟨hx'lt, hx'U⟩, fun hbpj => ?_⟩, hx'd, hle0, hx'y⟩
            have hx'NotF : x' ∉ F.hidden := fun k => hx'U (h.ifaceOk.stackEntrySub k)
            have hx'NotE : x' ∉ E := fun k => by
              rcases (h.view.hiddenOk x' k).2.2.2 with h1 | h2
              · exact hx'NotF h1
              · exact absurd (lt_of_lt_of_le hx'lt h.ifaceOk.stackLe) (not_lt.mpr h2)
            have hnotbpj_cal : ¬ BasePureJunk F_cal x' :=
              hx'.elim (fun k => k.2) fun k => (hx'NotE k).elim
            by_cases hx'Un : x' ∈ F.unprot
            · exact hnotbpj_cal (hbpj_to_cal (lt_of_lt_of_le hx'lt h.ifaceOk.stackLe)
                hx'Un hx'NotF hx'd₀ hbpj).2.2.2
            · exact hbpj x' (.inl ⟨lt_of_lt_of_le hx'lt h.ifaceOk.stackLe, hx'Un⟩)
                (fun k => hx'd₀ (h.baseLe.2 k)) (F.base.le_refl x')
        · have hx'd_s : x' ∉ F.stackBase.dead := fun k =>
            hx'd₀ (h.baseLe.2 (h.ifaceOk.stackBaseLe.2 k))
          have eq := (h.ifaceOk.stackBaseAbove x' (not_lt.mp hx'lt) hx'd_s).2 z (.inr hle0)
          exact absurd (eq ▸ hz1) hx'lt
      · have hxd' : x ∉ w'.dead := fun k =>
          hzd (w'.dead_down (hw_w'.1 _ _ (h.baseLe.1 _ _ (h.ifaceOk.stackBaseLe.1 _ _ hzx))) k)
        exact .inr ⟨x, hx, hxd', hzx, w'.le_trans (hw_w'.1 _ _ hxx') hx'y⟩

end ClViewInvLaws

/-! ## `BigSepL` helpers for `Finset` atom/slot collections -/

universe uG

section BigSepHelpers

variable {GF : BundledGFunctors.{uG, uG, uG}} {C : Type} [DecidableEq C]

local notation "T" => tProp GF C

theorem stable_of_bientails {P Q : T} (h : P ⊣⊢ Q) (hP : Stable P) : Stable Q :=
  fun w f => (h.2 w f).trans <| hence_intro_at fun _ hv => ((at₂ hP w f).trans (hence_at_le hv)).trans (h.1 _ _)

theorem bigSepL_stable {α : Type _} {P : α → T} (hP : ∀ x, Stable (P x)) :
    ∀ (l : List α), Stable (([∗list] x ∈ l, P x) : T)
  | [] => stable_of_bientails BigSepL.bigSepL_nil.symm stable_emp
  | x :: l =>
    stable_of_bientails (BigSepL.bigSepL_cons (Φ := fun _ y => P y)).symm
      (stable_sep (hP x) (bigSepL_stable hP l))

theorem bigSepL_liftI_stable {α : Type _} (Φ : α → IProp GF) (l : List α) :
    Stable (([∗list] x ∈ l, liftI (Φ x)) : T) :=
  bigSepL_stable (fun _ => stable_liftI) l

theorem bigSepL_liftI_only {α : Type _} {φ : World → Islands2.End C → Prop} (Φ : α → IProp GF) :
    ∀ (l : List α), (([∗list] x ∈ l, liftI (Φ x)) : T) ⊢ only φ ([∗list] x ∈ l, liftI (Φ x))
  | [] => BigSepL.bigSepL_nil.1.trans (only_emp.2.trans (only_mono BigSepL.bigSepL_nil.2))
  | _ :: l =>
    BigSepL.bigSepL_cons.1.trans <|
      (sep_mono only_liftI (bigSepL_liftI_only Φ l)).trans <|
        only_sep.2.trans (only_mono BigSepL.bigSepL_cons.2)

theorem bigSepL_liftI_nested_only {α β : Type _} {φ : World → Islands2.End C → Prop}
    (g : α → List β) (Φ : α → β → IProp GF) :
    ∀ (l : List α),
      (([∗list] a ∈ l, [∗list] b ∈ g a, liftI (Φ a b)) : T) ⊢
        only φ ([∗list] a ∈ l, [∗list] b ∈ g a, liftI (Φ a b))
  | [] => BigSepL.bigSepL_nil.1.trans (only_emp.2.trans (only_mono BigSepL.bigSepL_nil.2))
  | a :: l =>
    BigSepL.bigSepL_cons.1.trans <|
      (sep_mono (bigSepL_liftI_only (Φ a) (g a)) (bigSepL_liftI_nested_only g Φ l)).trans <|
        only_sep.2.trans (only_mono BigSepL.bigSepL_cons.2)

theorem bigSepL_liftI_nested_stable {α β : Type _} (g : α → List β) (Φ : α → β → IProp GF) :
    ∀ (l : List α), Stable (([∗list] a ∈ l, [∗list] b ∈ g a, liftI (Φ a b)) : T) :=
  fun l => bigSepL_stable (fun a => bigSepL_liftI_stable (Φ a) (g a)) l

theorem bigSepL_mono_mem {α : Type _} {P Q : α → T} :
    ∀ {l : List α}, (∀ a ∈ l, P a ⊢@{T} Q a) → ([∗list] a ∈ l, P a) ⊢@{T} ([∗list] a ∈ l, Q a)
  | [], _ => .rfl
  | a :: _, h =>
    (BigSepL.bigSepL_cons (Φ := fun _ x => P x)).1.trans <|
      (sep_mono (h a List.mem_cons_self) (bigSepL_mono_mem fun b hb => h b (List.mem_cons_of_mem _ hb))).trans
        (BigSepL.bigSepL_cons (Φ := fun _ x => Q x)).2

theorem only_liftI_t {φ : World → Islands2.End C → Prop} {A : IProp GF} :
    (liftI A : T) ⊢@{T} only φ (liftI A) := only_liftI

theorem only_affine_t {φ : World → Islands2.End C → Prop} {P : T} [Affine P] :
    P ⊢@{T} only φ P := only_affine

theorem only_sep_t {φ : World → Islands2.End C → Prop} {P Q : T} :
    iprop(only φ P ∗ only φ Q) ⊢@{T} only φ iprop(P ∗ Q) := only_sep.2

theorem only_mono_t {φ : World → Islands2.End C → Prop} {P Q : T} (h : P ⊢@{T} Q) :
    only φ P ⊢@{T} only φ Q := only_mono h

theorem only_elim_t {φ : World → Islands2.End C → Prop} {P : T} :
    only φ P ⊢@{T} P := only_elim

theorem now_intro_t {ν : World → Prop} (h : ∀ w, ν w) :
    (emp : T) ⊢@{T} now ν := now_intro h

theorem now_mono_t {ν μ : World → Prop} (h : ∀ w, ν w → μ w) :
    (now ν : T) ⊢@{T} now μ := now_mono h

theorem bigSepL_finset_split {α : Type _} [DecidableEq α] (P : α → T) (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    ([∗list] a ∈ S.toList, P a) ⊣⊢@{T}
      ([∗list] a ∈ (S.filter p).toList, P a) ∗ ([∗list] a ∈ (S.filter fun a => ¬ p a).toList, P a) := by
  have hperm : S.toList.Perm ((S.filter p).toList ++ (S.filter fun a => ¬ p a).toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList S) ?_).mpr fun x => ?_
    · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb e => ?_⟩
      subst e
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    · simp only [Finset.mem_toList, List.mem_append, Finset.mem_filter]
      by_cases hp : p x <;> simp [hp]
  exact (BigSepL.bigSepL_perm hperm).trans BigSepL.bigSepL_append

theorem bigSepL_finset_sdiff {α : Type _} [DecidableEq α] (P : α → T) {S A : Finset α} (hA : A ⊆ S) :
    ([∗list] a ∈ S.toList, P a) ⊣⊢@{T}
      ([∗list] a ∈ A.toList, P a) ∗ ([∗list] a ∈ (S \ A).toList, P a) := by
  have hperm : S.toList.Perm (A.toList ++ (S \ A).toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList S) ?_).mpr fun x => ?_
    · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb e => ?_⟩
      subst e
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
    · simp only [Finset.mem_toList, List.mem_append, Finset.mem_sdiff]
      constructor
      · intro hx; by_cases hxA : x ∈ A <;> simp [hx, hxA]
      · rintro (hxA | ⟨hxS, -⟩)
        · exact hA hxA
        · exact hxS
  exact (BigSepL.bigSepL_perm hperm).trans BigSepL.bigSepL_append

theorem bigSepL_finset_union_disj {α : Type _} [DecidableEq α] (P : α → T) {A B : Finset α}
    (hd : Disjoint A B) :
    ([∗list] a ∈ A.toList, P a) ∗ ([∗list] a ∈ B.toList, P a) ⊣⊢@{T}
      ([∗list] a ∈ (A ∪ B).toList, P a) := by
  have hperm : (A.toList ++ B.toList).Perm (A ∪ B).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
    · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb e => ?_⟩
      subst e
      exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    · simp [Finset.mem_union]
  exact BigSepL.bigSepL_append.symm.trans (BigSepL.bigSepL_perm hperm)

theorem bigSepL_finset_insert {α : Type _} [DecidableEq α] (P : α → T) {a : α} {S : Finset α}
    (ha : a ∉ S) :
    P a ∗ ([∗list] x ∈ S.toList, P x) ⊣⊢@{T} ([∗list] x ∈ (insert a S).toList, P x) := by
  have hperm : (a :: S.toList).Perm (insert a S).toList := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simpa using ha, Finset.nodup_toList _⟩)
      (Finset.nodup_toList _)).mpr fun x => by simp
  exact BigSepL.bigSepL_cons.symm.trans (BigSepL.bigSepL_perm hperm)

theorem bigSepL_finset_subset_affine {α : Type _} [DecidableEq α] (P : α → T) [∀ a, Affine (P a)]
    {A B : Finset α} (hsub : A ⊆ B) :
    ([∗list] a ∈ B.toList, P a) ⊢@{T} ([∗list] a ∈ A.toList, P a) :=
  (bigSepL_finset_sdiff P hsub).1.trans sep_elim_left

theorem bigSepL_persistent_mem {α : Type _} {P : α → T} [∀ a, Persistent (P a)] [∀ a, Affine (P a)] :
    ∀ {l : List α} {a : α}, a ∈ l → ([∗list] x ∈ l, P x) ⊢@{T} P a
  | [], _, h => by cases h
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact BigSepL.bigSepL_cons.1.trans sep_elim_left
    · exact BigSepL.bigSepL_cons.1.trans (sep_elim_right.trans (bigSepL_persistent_mem h'))

theorem bigSepL_persistent_sub {α : Type _} {P : α → T} [∀ a, Persistent (P a)] [∀ a, Affine (P a)] :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₂, a ∈ l₁) → ([∗list] x ∈ l₁, P x) ⊢@{T} ([∗list] x ∈ l₂, P x)
  | _, [], _ => Affine.affine.trans BigSepL.bigSepL_nil.2
  | l₁, a :: l₂, hsub => by
    iintro #H
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iapply (bigSepL_persistent_mem (P := P) (hsub a List.mem_cons_self)); iexact H
    · iapply (bigSepL_persistent_sub (P := P) (l₁ := l₁) (l₂ := l₂) fun b hb => hsub b (List.mem_cons_of_mem _ hb))
      iexact H

theorem bigSepL_list_toFinset_perm {α : Type _} [DecidableEq α] (P : α → T) {l : List α} (hnd : l.Nodup) :
    ([∗list] x ∈ l, P x) ⊣⊢@{T} ([∗list] x ∈ l.toFinset.toList, P x) :=
  BigSepL.bigSepL_perm ((List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x => by simp)

theorem bigSepL_map_eq {α β : Type _} (f : α → β) (P : β → T) :
    ∀ (l : List α), ([∗list] x ∈ l, P (f x)) ⊣⊢@{T} ([∗list] y ∈ l.map f, P y)
  | [] => BigSepL.bigSepL_nil.trans BigSepL.bigSepL_nil.symm
  | x :: l => by
    simp only [List.map_cons]
    exact (BigSepL.bigSepL_cons (Φ := fun _ a => P (f a))).trans <|
      (sep_congr .rfl (bigSepL_map_eq f P l)).trans (BigSepL.bigSepL_cons (Φ := fun _ b => P b)).symm

theorem bigSepL_exAtom_nodup [IslandsExTok GF] :
    ∀ (l : List Atom),
      (([∗list] a ∈ l, liftI (IslandsExTok.ExAtom a)) : T) ⊢@{T}
        iprop(⌜l.Nodup⌝ ∧ [∗list] a ∈ l, liftI (IslandsExTok.ExAtom a))
  | [] => and_intro (pure_intro List.nodup_nil) .rfl
  | a :: l => by
    have hnotin : iprop(liftI (IslandsExTok.ExAtom a) ∗ ([∗list] x ∈ l, liftI (IslandsExTok.ExAtom x))) ⊢@{T}
        ⌜a ∉ l⌝ := by
      by_cases ha : a ∈ l
      · suffices iprop(liftI (IslandsExTok.ExAtom a) ∗ ([∗list] x ∈ l, liftI (IslandsExTok.ExAtom x))) ⊢@{T} False from
          this.trans false_elim
        have hex : ∀ {xs : List Atom}, a ∈ xs →
            (([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x)) : T) ⊢@{T} liftI (IslandsExTok.ExAtom a) := by
          intro xs hxs
          induction xs with
          | nil => cases hxs
          | cons y ys ih =>
            rcases List.mem_cons.mp hxs with rfl | hys
            · exact BigSepL.bigSepL_cons.1.trans sep_elim_left
            · exact BigSepL.bigSepL_cons.1.trans (sep_elim_right.trans (ih hys))
        exact (sep_mono_right (hex ha)).trans (liftI_sep.2.trans (liftI_mono (IslandsExTok.exAtom_excl a) |>.trans liftI_pure_false))
      · exact pure_intro ha
    refine BigSepL.bigSepL_cons.1.trans ?_
    refine (and_intro hnotin .rfl).trans (pure_elim_left fun hna => ?_)
    refine (sep_mono_right (bigSepL_exAtom_nodup l)).trans ?_
    iintro ⟨Ha, %hnd, Hl⟩
    isplit
    · ipureintro; exact List.nodup_cons.mpr ⟨hna, hnd⟩
    · iapply BigSepL.bigSepL_cons.2; iframe Ha Hl
where
  liftI_pure_false : (liftI (iprop(False) : IProp GF) : T) ⊢@{T} iprop(False) :=
    fun _ _ => and_elim_r

theorem bigSepL_stored_fold [IslandsExTok GF] {E A : Finset Atom} {debts : Atom → Finset Slot}
    (hdisj : Disjoint A E) :
    (([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) : T) ⊢@{T}
      ([∗list] a ∈ (E ∪ A).toList,
        [∗list] s ∈ (open Classical in (if a ∈ A then (∅ : Finset Slot) else debts a)).toList,
          liftI (IslandsExTok.StoredEx s a)) := by
  classical
  have h1 : (([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) : T) ⊢@{T}
      ([∗list] a ∈ E.toList, [∗list] s ∈ (if a ∈ A then (∅ : Finset Slot) else debts a).toList,
        liftI (IslandsExTok.StoredEx s a)) := by
    refine bigSepL_mono_mem fun a ha => ?_
    have haA : a ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_toList.mp ha)
    simp only [haA, ↓reduceIte]; exact .rfl
  have h2 : (emp : T) ⊢@{T} ([∗list] a ∈ A.toList,
      [∗list] s ∈ (if a ∈ A then (∅ : Finset Slot) else debts a).toList,
        liftI (IslandsExTok.StoredEx s a)) := by
    let Φ : Atom → T := fun a =>
      [∗list] s ∈ (if a ∈ A then (∅ : Finset Slot) else debts a).toList, liftI (IslandsExTok.StoredEx s a)
    have go : ∀ l : List Atom, (∀ a ∈ l, a ∈ A) → (emp : T) ⊢@{T} ([∗list] a ∈ l, Φ a) := by
      intro l hl
      induction l with
      | nil => exact BigSepL.bigSepL_nil.2
      | cons a l ih =>
        have haA : a ∈ A := hl a List.mem_cons_self
        refine emp_sep.2.trans ((sep_mono ?_ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))).trans
          (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).2)
        simp only [Φ, haA, ↓reduceIte, Finset.toList_empty]; exact BigSepL.bigSepL_nil.2
    exact go A.toList fun _ ha => Finset.mem_toList.mp ha
  exact sep_emp.2.trans ((sep_mono h1 h2).trans (bigSepL_finset_union_disj _ hdisj.symm).1)

theorem bigSepL_stored_forgetMutBorrow [IslandsExTok GF] {E A : Finset Atom} {debts : Atom → Finset Slot}
    {s_b : Slot} (hdisj : Disjoint A E) :
    (([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
      ([∗list] a ∈ A.toList, liftI (IslandsExTok.StoredEx s_b a)) : T) ⊢@{T}
      ([∗list] a ∈ (E ∪ A).toList,
        [∗list] s ∈ (open Classical in (if a ∈ A then ({s_b} : Finset Slot) else debts a)).toList,
          liftI (IslandsExTok.StoredEx s a)) := by
  classical
  have h1 : (([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) : T) ⊢@{T}
      ([∗list] a ∈ E.toList, [∗list] s ∈ (if a ∈ A then ({s_b} : Finset Slot) else debts a).toList,
        liftI (IslandsExTok.StoredEx s a)) := by
    refine bigSepL_mono_mem fun a ha => ?_
    have haA : a ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_toList.mp ha)
    simp only [haA, ↓reduceIte]; exact .rfl
  have h2 : (([∗list] a ∈ A.toList, liftI (IslandsExTok.StoredEx s_b a)) : T) ⊢@{T}
      ([∗list] a ∈ A.toList, [∗list] s ∈ (if a ∈ A then ({s_b} : Finset Slot) else debts a).toList,
        liftI (IslandsExTok.StoredEx s a)) := by
    refine bigSepL_mono_mem fun a ha => ?_
    have haA : a ∈ A := Finset.mem_toList.mp ha
    simp only [haA, ↓reduceIte, Finset.toList_singleton]
    exact sep_emp.2.trans ((sep_mono .rfl BigSepL.bigSepL_nil.2).trans
      (BigSepL.bigSepL_cons (Φ := fun _ s => (liftI (IslandsExTok.StoredEx s a) : T))).2)
  exact (sep_mono h1 h2).trans (bigSepL_finset_union_disj _ hdisj.symm).1

theorem bigSepL_finset_erase {α : Type _} [DecidableEq α] (P : α → T) {a : α} {S : Finset α}
    (ha : a ∈ S) :
    ([∗list] x ∈ S.toList, P x) ⊣⊢@{T} P a ∗ ([∗list] x ∈ (S.erase a).toList, P x) := by
  have h := bigSepL_finset_insert P (a := a) (S := S.erase a) (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at h
  exact h.symm

theorem bigSepL_persistent_union {α : Type _} [DecidableEq α] (P : α → T) [∀ a, Persistent (P a)]
    [∀ a, Affine (P a)] {A B : Finset α} :
    ([∗list] a ∈ A.toList, P a) ∗ ([∗list] a ∈ B.toList, P a) ⊢@{T} ([∗list] a ∈ (A ∪ B).toList, P a) := by
  have go : ∀ l : List α, (∀ a ∈ l, a ∈ A ∨ a ∈ B) →
      ([∗list] a ∈ A.toList, P a) ∗ ([∗list] a ∈ B.toList, P a) ⊢@{T} ([∗list] a ∈ l, P a) := by
    intro l hl
    induction l with
    | nil => exact Affine.affine.trans BigSepL.bigSepL_nil.2
    | cons a l ih =>
      iintro ⟨#HA, #HB⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · rcases hl a List.mem_cons_self with haA | haB
        · iapply (bigSepL_persistent_mem (P := P) (Finset.mem_toList.mpr haA)); iexact HA
        · iapply (bigSepL_persistent_mem (P := P) (Finset.mem_toList.mpr haB)); iexact HB
      · iapply (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
        isplitl []; iexact HA; iexact HB
  exact go (A ∪ B).toList fun a ha => Finset.mem_union.mp (Finset.mem_toList.mp ha)

theorem bigSepL_persistent_insert {α : Type _} [DecidableEq α] (P : α → T) [∀ a, Persistent (P a)]
    [∀ a, Affine (P a)] {a : α} {S : Finset α} :
    P a ∗ ([∗list] x ∈ S.toList, P x) ⊢@{T} ([∗list] x ∈ (insert a S).toList, P x) := by
  by_cases ha : a ∈ S
  · rw [Finset.insert_eq_of_mem ha]; exact sep_elim_right
  · exact (bigSepL_finset_insert P ha).1

theorem bigSepL_liftI_comm {α : Type _} (Φ : α → IProp GF) :
    ∀ (l : List α), (([∗list] a ∈ l, liftI (Φ a)) : T) ⊢@{T} liftI ([∗list] a ∈ l, Φ a)
  | [] => BigSepL.bigSepL_nil.1.trans (by rw [← liftI_emp]; exact liftI_mono BigSepL.bigSepL_nil.2)
  | _ :: l =>
    BigSepL.bigSepL_cons.1.trans <|
      (sep_mono_right (bigSepL_liftI_comm Φ l)).trans <|
        liftI_sep.2.trans (liftI_mono BigSepL.bigSepL_cons.2)

theorem build_liveDebts [IslandsExTok GF] {w : World} {E S : Finset Atom} {debts : Atom → Finset Slot}
    (hsub : S ⊆ E) (hdeb : ∀ a ∈ S, ∃ s ∈ debts a, s.atom ∉ w.dead) :
    (([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) : T) ⊢@{T}
      liftI (IslandsI.LiveDebts (GF := GF) w S) := by
  unfold IslandsI.LiveDebts
  have go : ∀ l : List Atom, (∀ a ∈ l, a ∈ S) →
      (([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) : T) ⊢@{T}
        ([∗list] a ∈ l, liftI (iprop(∃ s_b : Slot, ⌜s_b.atom ∉ w.dead⌝ ∧ IslandsExTok.StoredEx s_b a))) := by
    intro l hl
    induction l with
    | nil => exact Affine.affine.trans BigSepL.bigSepL_nil.2
    | cons a l ih =>
      have haS : a ∈ S := hl a List.mem_cons_self
      obtain ⟨s, hs, hsd⟩ := hdeb a haS
      iintro #HSt
      iapply (BigSepL.bigSepL_cons (Φ := fun _ x =>
        (liftI (iprop(∃ s_b : Slot, ⌜s_b.atom ∉ w.dead⌝ ∧ IslandsExTok.StoredEx s_b x)) : T))).2
      isplitl []
      · ihave #Hda := (bigSepL_persistent_mem (P := fun x =>
          (([∗list] t ∈ (debts x).toList, liftI (IslandsExTok.StoredEx t x)) : T))
          (Finset.mem_toList.mpr (hsub haS))) $$ HSt
        ihave #Hs := (bigSepL_persistent_mem (P := fun t => (liftI (IslandsExTok.StoredEx t a) : T))
          (Finset.mem_toList.mpr hs)) $$ Hda
        have hstep : IslandsExTok.StoredEx (GF := GF) s a ⊢
            (iprop(∃ s_b : Slot, ⌜s_b.atom ∉ w.dead⌝ ∧ IslandsExTok.StoredEx s_b a) : IProp GF) :=
          (and_intro (pure_intro hsd) .rfl).trans
            (exists_intro (Ψ := fun s_b : Slot => iprop(⌜s_b.atom ∉ w.dead⌝ ∧ IslandsExTok.StoredEx s_b a)) s)
        iapply (liftI_mono (ι := Islands2.End C) hstep)
        iexact Hs
      · iapply (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
        iexact HSt
  exact (go S.toList fun _ ha => Finset.mem_toList.mp ha).trans (bigSepL_liftI_comm _ _)

theorem only_zero_bindsSub [Codes World C] [IslandsExTok GF] {H' : Finset Atom} {P : T}
    (h : P ⊢ only (fun _ _ => False) P) : IslandsI.BindsSub H' P := fun w f => by
  refine (h w f).trans ?_
  show Graded.only (fun _ => False) (P w) f ⊢ _
  rw [Graded.only_at]
  iintro ⟨%hf, -⟩
  have hfe : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => hf e he
  subst hfe
  simp only [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

theorem only_zero_readyOrSealedAt [Codes World C] [ExCodes World C] [IslandsExTok GF]
    {step F : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))} {S : Finset Atom} {P : T}
    (h : P ⊢ only (fun _ _ => False) P) :
    tick F P ⊢ IslandsI.readyOrSealedAt step Zs S (tick F P) := fun w f => by
  refine and_intro .rfl ((h (F w) f).trans ?_)
  show Graded.only (fun _ => False) (P (F w)) f ⊢ _
  rw [Graded.only_at]
  iintro ⟨%hf, -⟩
  have hfe : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => hf e he
  subst hfe
  simp only [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

theorem only_readyOrSealedAt_of_both [Codes World C] [ExCodes World C] [IslandsExTok GF]
    {φ : World → Islands2.End C → Prop} {step : World → World}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {S : Finset Atom} {P Q : T}
    (h1 : P ⊢ only φ Q) (h2 : P ⊢ IslandsI.readyOrSealedAt step Zs S Q) :
    P ⊢ only φ (IslandsI.readyOrSealedAt step Zs S Q) := fun w f =>
  and_intro ((h1 w f).trans and_elim_l) (h2 w f)

theorem readyOrSealedAt_mono_Zs [Codes World C] [ExCodes World C] [Islands2.Laws World C]
    [IslandsExTok GF] {step : World → World}
    {Zs₁ Zs₂ : List (Slot × C × Finset (Islands2.End C))} {S : Finset Atom} {P : T}
    (hsub : ∀ z ∈ Zs₁, z ∈ Zs₂) :
    IslandsI.readyOrSealedAt step Zs₁ S P ⊢@{T} IslandsI.readyOrSealedAt step Zs₂ S P := by
  have hfin : ∀ t c, finOf Zs₁ t c → finOf Zs₂ t c := fun t c ⟨f, hf⟩ => ⟨f, hsub _ hf⟩
  have hEnd : ∀ (w : World) (K : Finset Atom) (e : Islands2.End C),
      IslandsI.EndReadyOrSealed (GF := GF) Zs₁ w K e ⊢ IslandsI.EndReadyOrSealed (GF := GF) Zs₂ w K e := by
    intro w K e
    cases e with
    | key s m c p =>
      exact or_mono (pure_mono fun hr => hr.mono hfin fun _ h => h) .rfl
    | «show» s c =>
      exact or_mono (pure_mono fun hr => hr.mono hfin fun _ h => h) .rfl
    | claim s p =>
      exact or_mono (pure_mono fun hr => hr.mono hfin fun _ h => h) .rfl
    | busy s => exact .rfl
  intro w f
  refine and_intro and_elim_l (and_elim_r.trans (sep_mono_left ?_))
  have go : ∀ l : List (Islands2.End C),
      ([∗list] e ∈ l, IslandsI.endReadyOrSealedAll (GF := GF) Zs₁ S (step w) e) ⊢
        [∗list] e ∈ l, IslandsI.endReadyOrSealedAll (GF := GF) Zs₂ S (step w) e := by
    intro l
    induction l with
    | nil => exact .rfl
    | cons x l ih =>
      refine (BigSepL.bigSepL_cons (Φ := fun _ e => IslandsI.endReadyOrSealedAll (GF := GF) Zs₁ S (step w) e)).1.trans ?_
      refine (sep_mono ?_ ih).trans
        (BigSepL.bigSepL_cons (Φ := fun _ e => IslandsI.endReadyOrSealedAll (GF := GF) Zs₂ S (step w) e)).2
      exact and_intro and_elim_l (and_elim_r.trans (and_intro (and_elim_l.trans (hEnd _ _ _))
        (and_elim_r.trans (forall_mono fun a => imp_mono .rfl (hEnd _ _ _)))))
  exact go f.toList

end BigSepHelpers

/-! ## `ClGo` and core clock laws -/

section Core

variable {GF : BundledGFunctors.{uG, uG, uG}} {C : Type} [DecidableEq C] [Codes World C]
  [ExCodes World C] [IslandsTok GF C] [IslandsExTok GF] [IslandsTokBind GF C]
  {interp : C → tProp GF C} {X₀ : Type}
  [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] [IslandsEx GF C interp]

/-- The existential ghost resources owned internally by `ClGo`. -/
def clExRes (F : Iface) (E ownedEx D_dead : Finset Atom)
    (debts : Atom → Finset Slot) : tProp GF C :=
  iprop(liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp)
      F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
    liftI (HiddenHalf (GF := GF) E) ∗
    ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
    ([∗list] a ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom a)) ∗
    ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)))

theorem clExRes_stable {F : Iface} {E ownedEx D_dead : Finset Atom}
    {debts : Atom → Finset Slot} :
    Stable (clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts) :=
  stable_sep stable_liftI <| stable_sep stable_liftI <|
    stable_sep (bigSepL_liftI_stable _ _) <|
      stable_sep (bigSepL_liftI_stable _ _) (bigSepL_liftI_nested_stable _ _ _)

theorem clExRes_only {φ : World → Islands2.End C → Prop} {F : Iface}
    {E ownedEx D_dead : Finset Atom} {debts : Atom → Finset Slot} :
    clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ⊢
      only φ (clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts) :=
  (sep_mono only_liftI <| sep_mono only_liftI <|
    sep_mono (bigSepL_liftI_only _ _) <|
      sep_mono (bigSepL_liftI_only _ _) (bigSepL_liftI_nested_only _ _ _)).trans <|
    (sep_mono_right <| sep_mono_right <| sep_mono_right only_sep.2).trans <|
      (sep_mono_right <| sep_mono_right only_sep.2).trans <|
        (sep_mono_right only_sep.2).trans only_sep.2

/-- The clock reads `Γ` under `ι` inside `F`, and `P` is the whole registry (the OPEN form: the
    reader's token is not hidden). -/
def ClGo (ι : Interp CAtom) (F : Iface) (Γ : LftCtx) (P : tProp GF C) : IProp GF :=
  iprop(∃ (w : World) (hi : Nat) (E ownedEx retired D_dead : Finset Atom) (debts : Atom → Finset Slot),
    ⌜ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts hi w⌝ ∗
    Cl (interp := interp) w iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P))

variable {ι ι' : Interp CAtom} {F F' : Iface} {Γ Γ' Γf : LftCtx} {P Q : tProp GF C} {R : IProp GF}
  {Α : Finset Lifetime} {α β : Lifetime}

section Internal

theorem clGo_intro {w : World} {hi : Nat} {E ownedEx retired D_dead : Finset Atom}
    {debts : Atom → Finset Slot}
    (hinv : ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts hi w) :
    Cl (interp := interp) w
        iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P) ⊢
      ClGo ι F Γ P := by
  unfold ClGo
  iintro Hc
  iexists w, hi, E, ownedEx, retired, D_dead, debts
  isplitr
  · ipureintro; exact hinv
  · iexact Hc

theorem clGo_elim {Q' : IProp GF}
    (h : ∀ w hi E ownedEx retired D_dead debts,
      ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts hi w →
      Cl (interp := interp) w
        iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P) ⊢ Q') :
    ClGo ι F Γ P ⊢ Q' := by
  unfold ClGo
  iintro ⟨%w, %hi, %E, %ownedEx, %retired, %D_dead, %debts, %hinv, Hc⟩
  iapply (h w hi E ownedEx retired D_dead debts hinv)
  iexact Hc

theorem clGo_now_inv {φ : World → Prop}
    (hφ : ∀ w hi E ownedEx retired D_dead debts,
      ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts hi w → φ w) :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(now φ ∗ P) :=
  clGo_elim fun _ _ _ _ _ _ _ hinv => IslandsG.get.trans <|
    (IslandsG.cl_mono ((sep_mono_left (now_mono fun _ e => e ▸ hφ _ _ _ _ _ _ _ hinv)).trans sep_left_comm.1)).trans
      (clGo_intro hinv)

theorem clGo_now_view {φ : World → Prop}
    (hφ : ∀ w hi E ownedEx retired debts,
      BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w → φ w) :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(now φ ∗ P) :=
  clGo_now_inv fun _ _ _ _ _ _ _ hinv => hφ _ _ _ _ _ _ hinv.view

/-- Lift an update on `Cl w (P ∗ X)` (for any zero-footprint `X`) to `ClGo ι F Γ P`. -/
theorem clGo_cl_upd {A B : IProp GF}
    (h : ∀ w (X : tProp GF C), (X ⊢ only (fun _ _ => False) X) →
      Cl (interp := interp) w iprop(P ∗ X) ∗ A ⊢ |==> (B ∗ Cl (interp := interp) w iprop(Q ∗ X))) :
    ClGo ι F Γ P ∗ A ⊢ |==> (B ∗ ClGo ι F Γ Q) := by
  unfold ClGo
  iintro ⟨⟨%w, %hi, %E, %ownedEx, %retired, %D_dead, %debts, %hinv, Hc⟩, HA⟩
  ihave Hc := IslandsG.cl_mono (interp := interp) sep_comm.1 $$ Hc
  imod (h w _ clExRes_only) $$ [Hc HA] with ⟨HB, Hc⟩
  · iframe
  imodintro
  iframe HB
  iexists w, hi, E, ownedEx, retired, D_dead, debts
  isplitr
  · ipureintro; exact hinv
  · iapply (IslandsG.cl_mono (interp := interp) sep_comm.1); iexact Hc

end Internal

/-! ## Structure -/

theorem clGo_mono (h : P ⊢ Q) : ClGo ι F Γ P ⊢ ClGo ι F Γ Q :=
  clGo_elim fun _ _ _ _ _ _ _ hinv => (IslandsG.cl_mono (sep_mono_right h)).trans (clGo_intro hinv)

theorem clGo_run : ClGo ι F Γ (upd (interp := interp) P) ⊢ |==> ClGo ι F Γ P :=
  clGo_elim fun _ _ _ _ _ _ _ hinv =>
    (IslandsG.cl_mono (sep_comm.1.trans (IslandsG.upd_frame_r.trans (IslandsG.upd_mono sep_comm.1)))).trans <|
      IslandsG.run.trans (BIUpdate.mono (clGo_intro hinv))

theorem clGo_embed : ClGo ι F Γ iprop(liftI R ∗ P) ⊣⊢ R ∗ ClGo ι F Γ P := by
  constructor
  · exact clGo_elim fun _ _ _ _ _ _ _ hinv =>
      (IslandsG.cl_mono sep_left_comm.1).trans <| IslandsG.cl_embed.mp.trans (sep_mono_right (clGo_intro hinv))
  · iintro ⟨HR, Hc⟩
    unfold ClGo
    icases Hc with ⟨%w, %hi, %E, %ownedEx, %retired, %D_dead, %debts, %hinv, Hc⟩
    iexists w, hi, E, ownedEx, retired, D_dead, debts
    isplitr
    · ipureintro; exact hinv
    · iapply (IslandsG.cl_mono sep_left_comm.1)
      iapply IslandsG.cl_embed.mpr
      iframe HR Hc

/-- The sealed state commutes with an existential over the universe of the propositions. -/
def ClExists.{u} (GF : BundledGFunctors.{u, u, u}) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : C → tProp GF C) {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] : Prop :=
  ∀ (w : World) (X : Type u) (P : X → tProp GF C), Cl (interp := interp) w iprop(∃ x, P x) ⊢ ∃ x, Cl (interp := interp) w (P x)

theorem clExists : ClExists GF C interp := fun _ _ _ => IslandsI.cl_exists

theorem clGo_existsU (hE : ClExists GF C interp) {X : Type uG} {P : X → tProp GF C} :
    ClGo ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClGo ι F Γ (P x) :=
  clGo_elim fun w _ _ _ _ _ _ hinv =>
    (IslandsG.cl_mono sep_exists_left.1).trans <| (hE w X _).trans (exists_mono fun _ => clGo_intro hinv)

theorem clGo_exists (hE : ClExists GF C interp) {X : Type} {P : X → tProp GF C} :
    ClGo ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClGo ι F Γ (P x) :=
  (clGo_mono (exists_elim fun x => exists_intro (Ψ := fun y : ULift.{uG} X => P y.down) ⟨x⟩)).trans <|
    (clGo_existsU hE).trans (exists_elim fun y => exists_intro (Ψ := fun x => ClGo ι F Γ (P x)) y.down)

/-! ## Facts -/

theorem clGo_alive (hα : LftLive Γ α) : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.alive (ι.lft (some α)).atom ∗ P) :=
  clGo_now_view fun _ _ _ _ _ _ hv => hv.alive_name hα

theorem clGo_openable (hα : LftLive Γ α) : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.openable (ι.lft (some α)).atom ∗ P) :=
  clGo_now_inv fun _ _ _ _ _ _ _ hinv =>
    ⟨hinv.view.alive_name hα, hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix hα⟩

theorem clGo_openable_all :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(□ (∀ a : CAtom, ⌜∃ α ∈ Γ.live, a = ι.lft (some α)⌝ → Timed.openable a.atom) ∗ P) := by
  refine (clGo_now_inv (φ := fun w => ∀ a : CAtom, (∃ α ∈ Γ.live, a = ι.lft (some α)) → a.atom ∉ w.dead ∧ a.atom ∉ w.hid)
    fun _ _ _ _ _ _ _ hinv a ⟨α, hα, e⟩ => by
      subst e
      exact ⟨hinv.view.alive_name hα, hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix hα⟩).trans (clGo_mono ?_)
  unfold Timed.openable
  iintro ⟨#H, HP⟩
  iframe HP
  imodintro
  iintro %a %ha
  iapply (now_mono_t (GF := GF) (C := C)
    (ν := fun w => ∀ a : CAtom, (∃ α ∈ Γ.live, a = ι.lft (some α)) → a.atom ∉ w.dead ∧ a.atom ∉ w.hid)
    (μ := fun w => a.atom ∉ w.dead ∧ a.atom ∉ w.hid) fun _ h => h a ha)
  iexact H

theorem clGo_openable_opt :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(□ (∀ a : Option Lifetime, ⌜LftLiveOpt Γ a⌝ → Timed.openable (ι.lft a).atom) ∗ P) := by
  refine (clGo_now_inv (φ := fun w => ∀ a : Option Lifetime, LftLiveOpt Γ a → (ι.lft a).atom ∉ w.dead ∧ (ι.lft a).atom ∉ w.hid)
    fun _ _ _ _ _ _ _ hinv a ha => by
      obtain ⟨α, rfl, hα⟩ := LftLiveOpt.iff_exists.mp ha
      exact ⟨hinv.view.alive_name hα, hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix hα⟩).trans (clGo_mono ?_)
  unfold Timed.openable
  iintro ⟨#H, HP⟩
  iframe HP
  imodintro
  iintro %a %ha
  iapply (now_mono_t (GF := GF) (C := C)
    (ν := fun w => ∀ a : Option Lifetime, LftLiveOpt Γ a → (ι.lft a).atom ∉ w.dead ∧ (ι.lft a).atom ∉ w.hid)
    (μ := fun w => (ι.lft a).atom ∉ w.dead ∧ (ι.lft a).atom ∉ w.hid) fun _ h => h a ha)
  iexact H

/-- Every live lifetime of `Γ` is openable (alive and unhidden), every dead one dead. -/
def Lives (ι : Interp CAtom) (Γ : LftCtx) : tProp GF C :=
  iprop(□ (∀ α, ⌜LftLive Γ α⌝ → Timed.openable (ι.lft (some α)).atom) ∗ □ (∀ a, ⌜LftDead Γ a⌝ → Timed.dead (ι.lft a).atom))

instance lives_persistent : Persistent (Lives (GF := GF) (C := C) ι Γ) := by unfold Lives; infer_instance
instance lives_affine : Affine (Lives (GF := GF) (C := C) ι Γ) := by unfold Lives; infer_instance

theorem Lives.toAlive : Lives (GF := GF) (C := C) ι Γ ⊢
    iprop(□ (∀ α, ⌜LftLive Γ α⌝ → Timed.alive (ι.lft (some α)).atom) ∗ □ (∀ a, ⌜LftDead Γ a⌝ → Timed.dead (ι.lft a).atom)) := by
  unfold Lives
  iintro ⟨#H, #H'⟩
  isplitl []
  · imodintro; iintro %α %hα
    iapply (Timed.openable_alive (a := (ι.lft (some α)).atom) : _ ⊢@{tProp GF C} _)
    iapply H; ipureintro; exact hα
  · iexact H'

theorem clGo_lives : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Lives ι Γ ∗ P) := by
  refine (clGo_now_view (φ := fun w => ∀ a, LftDead Γ a → (ι.lft a).atom ∈ w.dead) fun _ _ _ _ _ _ hv a ha => (hv.dead a).mpr ha).trans
    ((clGo_now_inv (φ := fun w => ∀ α, LftLive Γ α → (ι.lft (some α)).atom ∉ w.dead ∧ (ι.lft (some α)).atom ∉ w.hid)
      fun _ _ _ _ _ _ _ hinv _ hα =>
        ⟨hinv.view.alive_name hα, hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix hα⟩).trans (clGo_mono ?_))
  unfold Lives Timed.openable Timed.dead
  iintro ⟨#H, #H', HP⟩
  iframe HP
  isplitl []
  · imodintro
    iintro %α %hα
    have h : now (fun w => ∀ α, LftLive Γ α → (ι.lft (some α)).atom ∉ w.dead ∧ (ι.lft (some α)).atom ∉ w.hid) ⊢@{tProp GF C}
        now (fun w => (ι.lft (some α)).atom ∉ w.dead ∧ (ι.lft (some α)).atom ∉ w.hid) := now_mono fun _ h => h α hα
    iapply h
    iexact H
  · imodintro
    iintro %a %ha
    have h : now (fun w => ∀ a, LftDead Γ a → (ι.lft a).atom ∈ w.dead) ⊢@{tProp GF C}
        now (fun w => (ι.lft a).atom ∈ w.dead) := now_mono fun _ h => h a ha
    iapply h
    iexact H'

theorem clGo_dead {a : Option Lifetime} (ha : LftDead Γ a) : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.dead (ι.lft a).atom ∗ P) :=
  clGo_now_view fun _ _ _ _ _ _ hv => (hv.dead a).mpr ha

theorem clGo_incl {b : Option Lifetime} (hα : LftLive Γ α) (hl : LftLe Γ (some α) b) :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.incl (ι.lft (some α)).atom (ι.lft b).atom ∗ P) :=
  clGo_now_view fun _ _ _ _ _ _ hv => by
    obtain ⟨δ, rfl, -⟩ := hl.live_right α rfl hα
    exact hv.le_name hα hl

/-! ## Basic Reorganisations -/

theorem clGo_equiv (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) : ClGo ι F Γ P ⊢ ClGo ι F Γ' P :=
  clGo_elim fun _ _ _ _ _ _ _ hinv => clGo_intro (hinv.equiv h₁ h₂)

private theorem mem_ended {x : Atom} : x ∈ ended ι Γ Α ↔ x ∈ killed (catom ∘ ι.lft) Γ Α := by
  classical
  simp only [ended, Finset.mem_image, Finset.mem_filter, mem_killed]
  constructor
  · rintro ⟨β, ⟨hβ, hk⟩, e⟩; exact ⟨β, hβ, hk, e⟩
  · rintro ⟨β, hβ, hk, e⟩; exact ⟨β, ⟨hβ, hk⟩, e⟩

/-- Reorg-AddConstraint: the tick `constrain` on the atoms of `α ⊑ β`. -/
theorem clGo_constrain (hα : LftLive Γ α) (hβ : LftLive Γ β) :
    ClGo ι F Γ (tick (Islands.IWorld.constrain · (ι.lft (some α)).atom (ι.lft (some β)).atom) P) ⊢
      |==> ClGo ι F (Γ.addConstraint ⟨α, β⟩ hα hβ) P :=
  clGo_elim fun _ _ _ _ _ _ _ hinv =>
    (IslandsG.cl_mono ((sep_mono_left (stable_tick (constrain_infl _ _) clExRes_stable)).trans tick_sep.2)).trans <|
      (IslandsG.tick_constrain _ _ (hinv.view.alive_name hβ)
        (hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix hβ)).trans <|
        BIUpdate.mono (clGo_intro (hinv.addConstraint hα hβ))

/-! ## The start -/

/-- The clock of `main` from the registry at `startW` with initial existential tokens
    (`StackTop 0 ∅ ∅ ∅ startW`, `HiddenHalf ∅`, `DeadEx 0`). -/
theorem clGo_start (hl : Γ.live = ∅) (hι : ∀ a, (ι.lft a).atom = 0) :
    Cl (interp := interp) startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗
      liftI (IslandsExTok.DeadEx 0) ∗ P) ⊢ ClGo ι Iface.top Γ P := by
  refine (IslandsG.cl_mono ?_).trans (clGo_intro (hi := 1) (E := ∅) (ownedEx := ∅)
    (retired := ∅) (D_dead := {0}) (debts := fun _ => ∅) (ClViewInv.start hl hι))
  unfold clExRes Iface.top
  iintro ⟨Htop, HH, Hd0, HP⟩
  iframe Htop HH HP
  isplitl [Hd0]
  · simp only [Finset.toList_singleton]
    iapply BigSepL.bigSepL_cons.2
    iframe Hd0
    iapply BigSepL.bigSepL_nil.2; iempintro
  · isplitl []
    · simp only [Finset.toList_empty]; iapply BigSepL.bigSepL_nil.2; iempintro
    · simp only [Finset.toList_empty]; iapply BigSepL.bigSepL_nil.2; iempintro

/-! ## Frames, agreement, and admissibility -/

/-- The type arguments of `ι` agree with PL's substitution `σ` inside the interface `F`, and each has a head
    once every atom is dead. -/
structure AgreeI (D : DeclCtx) [AdtsDecls D] (Δ : TyVarCtx) (ι : Interp CAtom) (σ : Subst) (F : Iface) : Prop where
  shape : ∀ a ∈ Δ.names, ι.args.shp a = (σ.tyVars a).shape
  ground : ∀ a ∈ Δ.names, (σ.tyVars a).WellFormed D .empty
  frameH : ∀ a v, FrameOf F.base F.level F.unprot v → (ι.args.ty a).SettlesLiveH v
  forgetH : ∀ a, TyVarForget Δ a → ∀ v, FrameOf F.base F.level F.unprot v → (ι.args.ty a).DroppableH v
  move : ∀ a, TyVarMove Δ a → ∀ v : World, (∀ x, Prot F.level F.unprot x → x ∈ F.base.dead → x ∈ v.dead) →
    (ι.args.ty a).Movable v
  solid : ∀ a, (ι.args.ty a).silent (fun _ => true) = false
  copy : ∀ a, TyVarCopy Δ a → (ι.args.ty a).Dup
  codes : ∀ w : World, CodesOk ι w
  fin : ∃ vs : List String, ∀ a ∈ Δ.names, a ∈ vs
  reads : ReadsOn ι.args
  /-- The atoms of the type arguments' codes stay alive for the frame. -/
  codeLive : ∀ a, ∀ b ∈ ι.args.codeAtoms a, ∀ v, FrameOf F.base F.level F.unprot v → Worlds.dead v b = false
  /-- The atoms of the type arguments' codes are protected by the frame. -/
  codeProt : ∀ a, ∀ b ∈ ι.args.codeAtoms a, Prot F.level F.unprot b.atom
  /-- The reference leaves on a copy route of a copyable type argument stay alive for the frame. -/
  copyRd : ∀ a, TyVarCopy Δ a → ∀ b, (ι.args.ty a).CopyRd b → ∀ v, FrameOf F.base F.level F.unprot v →
    Worlds.dead v b = false
  /-- A variable with a forget bound is a variable of the context. -/
  forgetNames : ∀ a, TyVarForget Δ a → a ∈ Δ.names
  /-- Each variable of `Δ` has a reading of its code that satisfies BC's clauses for its bounds, in a context its
      naming models on the frames, its live names alive. -/
  readOk : ∀ a ∈ Δ.names, ∃ (τ : Ty) (ρ : Option Lifetime → CAtom) (Γa : LftCtx),
    CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) τ ρ ∧
    τ.resolveIte (fun _ _ => default) = τ ∧ none ∉ τ.slots ∧ τ.LiveLifetimes Γa ∧
    (∀ v, FrameOf F.base F.level F.unprot v → Models ρ Γa v ∧ ∀ x ∈ Γa.live, Worlds.dead v (ρ (some x)) = false) ∧
    (TyVarMove Δ a → τ.Moveable D .empty) ∧ (TyVarCopy Δ a → Copyable D .empty τ) ∧
    (TyVarForget Δ a → Forgettable D .empty Γa ∅ false τ)

theorem AgreeI.forgetsHf {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {w : World} (hA : AgreeI D Δ ι σ F)
    (hv : FrameOf F.base F.level F.unprot w) : Sound.ForgetsHf Δ ι.args w := ⟨fun a ha => hA.forgetH a ha w hv,
  let ⟨vs, h⟩ := hA.fin; vs.finite_toSet.subset fun a ha => h a ha, hA.reads⟩

theorem AgreeI.aliveHf {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {w : World} (hA : AgreeI D Δ ι σ F)
    (hv : FrameOf F.base F.level F.unprot w) : Sound.ArgsAliveHf World CAtom ι.args w := fun a => hA.frameH a w hv

/-- `ι'` keeps the type arguments of `ι`, the atoms of the interface names and the atom of `∅`. -/
def Iface.Keeps (F : Iface) (ι ι' : Interp CAtom) : Prop :=
  ι'.args = ι.args ∧ (∀ α ∈ F.names, ι'.lft (some α) = ι.lft (some α)) ∧ ι'.lft none = ι.lft none

theorem Iface.Keeps.refl : F.Keeps ι ι := ⟨rfl, fun _ _ => rfl, rfl⟩

theorem Iface.Keeps.trans {ι'' : Interp CAtom} (h₁ : F.Keeps ι ι') (h₂ : F.Keeps ι' ι'') : F.Keeps ι ι'' :=
  ⟨h₂.1.trans h₁.1, fun α hα => (h₂.2.1 α hα).trans (h₁.2.1 α hα), h₂.2.2.trans h₁.2.2⟩

theorem AgreeI.keeps {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} (h : AgreeI D Δ ι σ F)
    (hk : F.Keeps ι ι') : AgreeI D Δ ι' σ F := by
  obtain ⟨l, A, s⟩ := ι'
  obtain ⟨e, -, h0⟩ := hk
  subst e
  exact ⟨h.shape, h.ground, h.frameH, h.forgetH, h.move, h.solid, h.copy,
    fun w => (h.codes w).congr rfl h0, h.fin, h.reads, h.codeLive, h.codeProt, h.copyRd, h.forgetNames,
    fun a ha => by rw [h0]; exact h.readOk a ha⟩

theorem AgreeI.args_congr {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {ι₁ ι₂ : Interp CAtom}
    (he : ι₁.args = ι₂.args) (h0 : ι₁.lft none = ι₂.lft none) (h : AgreeI D Δ ι₁ σ F) : AgreeI D Δ ι₂ σ F where
  shape a ha := by rw [← he]; exact h.shape a ha
  ground := h.ground
  frameH a v hv := by rw [← he]; exact h.frameH a v hv
  forgetH a ha v hv := by rw [← he]; exact h.forgetH a ha v hv
  move a ha v hv := by rw [← he]; exact h.move a ha v hv
  solid a := by rw [← he]; exact h.solid a
  copy a ha := by rw [← he]; exact h.copy a ha
  codes w := (h.codes w).congr he.symm h0.symm
  fin := h.fin
  reads := by rw [← he]; exact h.reads
  codeLive a b hb v hv := by rw [← he] at hb; exact h.codeLive a b hb v hv
  codeProt a b hb := by rw [← he] at hb; exact h.codeProt a b hb
  copyRd a ha b hb v hv := by rw [← he] at hb; exact h.copyRd a ha b hb v hv
  forgetNames := h.forgetNames
  readOk a ha := by rw [← he, ← h0]; exact h.readOk a ha

/-- The frame of a body in the interface `F`: every end it holds mentions only protected atoms of `F`. -/
def frameI (F : Iface) (J₀ : tProp GF C) : tProp GF C :=
  only (fun _ e => (∀ a, e.supp (W := World) a → Prot F.level F.unprot a) ∧ ∀ t, e ≠ Islands2.End.busy t) J₀

/-- `R` holds no busy end. -/
abbrev NoBusyT (R : tProp GF C) : Prop := R ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) R

theorem only_and_of {φ ψ : World → Islands2.End C → Prop} {R : tProp GF C} (h : R ⊢ only ψ R) :
    only φ R ⊢ only (fun w e => φ w e ∧ ψ w e) R := fun w f => by
  show Graded.only (φ w) (R w) f ⊢ Graded.only _ (R w) f
  rw [Graded.only_at, Graded.only_at]
  refine pure_elim_left fun h₁ => (h w f).trans ?_
  show Graded.only (ψ w) (R w) f ⊢ _
  rw [Graded.only_at]
  exact pure_elim_left fun h₂ => and_intro (pure_intro fun i hi => ⟨h₁ i hi, h₂ i hi⟩) .rfl

/-- Splitting a `liftI` prefix off an `only φ` proposition preserves `only φ` on the remainder. -/
theorem only_split_liftI {φ : World → Islands2.End C → Prop} {X : IProp GF} {P Q : tProp GF C}
    (h : P ⊢ iprop(liftI X ∗ Q)) : only φ P ⊢ iprop(liftI X ∗ only φ Q) := fun w f => by
  show Graded.only (φ w) (P w) f ⊢ _
  rw [Graded.only_at]
  refine pure_elim_left fun hφ => (h w f).trans (Graded.sep_elim_at fun f₁ f₂ hf hd => ?_)
  refine (sep_mono_left (show (liftI X : tProp GF C) w f₁ ⊢ iprop(⌜f₁ = ∅⌝ ∧ liftI X w f₁) from
    and_intro and_elim_l .rfl)).trans ?_
  iintro ⟨⟨%hf₁, HX⟩, HQ⟩
  subst hf₁ hf
  rw [Finset.empty_union] at hφ ⊢
  iapply (Graded.sep_intro_at (P := (liftI X : tProp GF C) w) (Q := (only φ Q : tProp GF C) w)
    (f₁ := ∅) (f₂ := f₂) (Finset.empty_union f₂).symm (Finset.disjoint_empty_left f₂))
  isplitl [HX]
  · iexact HX
  · have hgoal : Q w f₂ ⊢ (only φ Q : tProp GF C) w f₂ := by
      show Q w f₂ ⊢ Graded.only (φ w) (Q w) f₂
      rw [Graded.only_at]
      exact and_intro (pure_intro hφ) .rfl
    iapply hgoal; iexact HQ

/-- An admissible frame: stable and zero `End` footprint (satisfied by `emp`, `callParked`, `fact`, `liftI`). -/
def Adm (_ : Iface) (J : tProp GF C) : Prop := Stable J ∧ (J ⊢ only (fun _ _ => False) J)

/-- The registry mentions boundedly many atoms. -/
def ClBound.{u} (GF : BundledGFunctors.{u, u, u}) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : C → tProp GF C) {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] : Prop :=
  ∀ (w : World) (P : tProp GF C),
    Cl (interp := interp) w P ⊢ ∃ L : Nat, Cl (interp := interp) w (only (fun _ e => ∀ a, e.supp (W := World) a → a < L) P)

theorem clBound : ClBound GF C interp := fun _ _ => IslandsG.cl_bound

private theorem stable_onlyC {ψ : Islands2.End C → Prop} {P : tProp GF C} (h : Stable P) :
    Stable (only (fun _ e => ψ e) P) := fun w f =>
  hence_intro_at fun _ hv => and_intro and_elim_l (and_elim_r.trans ((at₂ h w f).trans (hence_at_le hv)))

theorem stable_frameI {J₀ : tProp GF C} (h : Stable J₀) : Stable (frameI F J₀) := stable_onlyC h

theorem adm_emp : Adm F (emp : tProp GF C) := ⟨stable_emp, only_emp.2⟩

theorem parked_fp0 {fk : IslandsEx.FrameTk (GF := GF) (C := C) (interp := interp)}
    {d₀ d : Nat} {H₀ O₀ U₀ H U H_halves : Finset Atom} {w₀ w_e w : World} {J : tProp GF C} :
    IslandsEx.Parked (GF := GF) (C := C) (interp := interp) fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J ⊢
      only (fun _ _ => False) (IslandsEx.Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J) :=
  (IslandsEx.parked_frameI fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J 0).trans <|
    only_imp fun _ e h =>
      Nat.not_lt_zero _ (h.1 e.slot.atom (by cases e <;> simp [Islands2.End.supp, Islands2.End.slot]))

theorem adm_parked {fk : IslandsEx.FrameTk (GF := GF) (C := C) (interp := interp)}
    {d₀ d : Nat} {H₀ O₀ U₀ H U H_halves : Finset Atom} {w₀ w_e w : World} {J : tProp GF C} :
    Adm F (IslandsEx.Parked (GF := GF) (C := C) (interp := interp) fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J) :=
  ⟨IslandsEx.parked_stable fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J, parked_fp0⟩

theorem adm_sep_liftI {X : IProp GF} {J : tProp GF C} (hJ : Adm F J) :
    Adm F iprop(liftI X ∗ J) :=
  ⟨stable_sep stable_liftI hJ.1, (sep_mono only_liftI hJ.2).trans only_sep.2⟩

theorem adm_sep {J₁ J₂ : tProp GF C} (h₁ : Adm F J₁) (h₂ : Adm F J₂) : Adm F iprop(J₁ ∗ J₂) :=
  ⟨stable_sep h₁.1 h₂.1, (sep_mono h₁.2 h₂.2).trans only_sep.2⟩

theorem adm_fact {φ : World → Prop} : Adm F (fact (PROP := IProp GF) (ι := Islands2.End C) φ) :=
  ⟨stable_fact, only_affine⟩

theorem adm_frameI {J : tProp GF C} (h : Adm F J) : J ⊢ frameI F J :=
  h.2.trans (only_imp fun _ _ h => h.elim)

theorem frameI_elim {J₀ : tProp GF C} : frameI F J₀ ⊢ J₀ := only_elim

theorem adm_noBusy {J : tProp GF C} (h : Adm F J) : NoBusyT J := h.2.trans (only_imp fun _ _ h => h.elim)

theorem adm_bindsSub {H' : Finset Atom} {J : tProp GF C} (h : Adm F J) : IslandsI.BindsSub H' J :=
  only_zero_bindsSub h.2

theorem adm_readyOrSealedAt {step F' : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S : Finset Atom} {J : tProp GF C} (h : Adm F J) :
    tick F' J ⊢ IslandsI.readyOrSealedAt step Zs S (tick F' J) :=
  only_zero_readyOrSealedAt h.2

theorem noBusyT_sep {A B : tProp GF C} (hA : NoBusyT A) (hB : NoBusyT B) : NoBusyT iprop(A ∗ B) :=
  (sep_mono hA hB).trans only_sep.2

/-! ## Killing lifetimes (`clGo_endJX_gen`, via `IslandsEx.tick_killX_ex`) -/

/-- General lifetime-ending step on `ClGo` using Phase 5a's `IslandsEx.tick_killX_ex`:
    takes a caller-supplied readiness builder `hReady` producing `ReadyOnLiveX` + `readyOrSealedAt`
    for the newly-computed killable set `S_hid' = killableFix E debts (killT A w)`. -/
theorem clGo_endJX_gen {J : tProp GF C} (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J)
    (hReady : ∀ (S D_dead A_new : Finset Atom),
      now (fun v =>
        (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ (killT (ended ι Γ Α) v).dead →
          ¬ (killT (ended ι Γ Α) v).le x a) ∧
        (∀ γ ∈ (Γ.kill Α).live, ∀ a ∈ S, ¬ (killT (ended ι Γ Α) v).le (ι.lft (some γ)).atom a) ∧
        (∀ a ∈ S, a ∉ (killT (ended ι Γ Α) v).dead) ∧
        (∀ b, b ∈ (killT (ended ι Γ Α) v).dead → b ∈ D_dead ∪ A_new) ∧
        FrameOf F.base F.level F.unprot (killT (ended ι Γ Α) v) ∧
        FromBC.Models ι.lft (Γ.kill Α) (killT (ended ι Γ Α) v) ∧
        (∀ b, (ι.lft b).atom ∈ (killT (ended ι Γ Α) v).dead ↔ LftDead (Γ.kill Α) b)) ∗
      ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
      ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗ P ⊢
        ∃ Zs,
          ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
          ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
          evFin Zs ∗
          only (fun v e => Islands2.ReadyOnLiveX (finOf Zs) (Islands.IWorld.dead v)
            (killT (ended ι Γ Α) v) (Islands.Newly v (killT (ended ι Γ Α) v)) e)
            (IslandsI.readyOrSealedAt (killT (ended ι Γ Α)) Zs S
              (tick (fun v => (killT (ended ι Γ Α) v).setHid S) P))) :
    ClGo ι F Γ iprop(P ∗ J) ⊢ |==> ClGo ι F (Γ.kill Α) iprop(P ∗ J) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    set A := ended ι Γ Α
    set w₁ := killT A w
    set S_hid' := killableFix E debts w₁
    set w' := w₁.setHid ↑S_hid'
    set ownedEx_keep := ownedEx.filter fun x => x ∉ w₁.dead
    set A_new := ownedEx.filter fun x => x ∈ w₁.dead
    have hinv' := hinv.kill hno (A := A) fun _ => mem_ended
    have hle_w : w ≤ w₁ := by
      have hw : w₁ = w.kill {x | x ∈ killed (catom ∘ ι.lft) Γ Α} := by
        show w.kill {x | x ∈ A.toList} = _; congr 1; ext x; simp [A, mem_ended]
      exact hw ▸ World.le_kill _ _
    have hle_w' : w ≤ w' := hle_w.trans (World.le_setHid _ _)
    have hw : w₁ = w.kill {x | x ∈ killed (catom ∘ ι.lft) Γ Α} := by
      show w.kill {x | x ∈ A.toList} = _; congr 1; ext x; simp [A, mem_ended]
    have hKill : ∀ z, Islands.Newly w w₁ z →
        z ∉ E ∧ (z ∈ A_new ∨ z ∈ D_dead) ∧ ¬ Islands2.ProtF F.stackLevel F.stackUnprot z ∧
        (z < F.stackLevel → ∃ a ∈ F.hidden, Islands.Newly w w₁ a ∧ F.stackBase.le z a) := by
      intro z ⟨hd, hnd⟩
      have hd' : z ∈ w₁.dead := hd
      have hnd' : z ∉ w.dead := hnd
      have hzE : z ∉ E := fun k => hinv'.view.hiddenAlive k hd'
      have hzMem : z ∈ D_dead ∪ A_new := hinv'.deadSub z hd'
      have hzAD : z ∈ A_new ∨ z ∈ D_dead := (Finset.mem_union.mp hzMem).symm
      have hzNotP : ¬ Islands2.ProtF F.stackLevel F.stackUnprot z := fun hp =>
        hnd' ((hinv.stackProtOld z hp).mpr ((hinv'.stackProtOld z hp).mp hd'))
      refine ⟨hzE, hzAD, hzNotP, fun hzlt => ?_⟩
      have hbelow : ∃ γ ∈ Γ.live, (∃ α ∈ Α, LftLe Γ (some γ) (some α)) ∧ w.le z (ι.lft (some γ)).atom := by
        rw [hw] at hd'
        rcases hd' with ⟨b, hb | hb, k⟩
        · exact (hnd' (w.dead_down k hb)).elim
        · obtain ⟨γ, hγ, hk, rfl⟩ := mem_killed.mp hb
          exact ⟨γ, hγ, hk, k⟩
      obtain ⟨γ, hγ, hk, hle_zγ⟩ := hbelow
      have hγ_dead : (ι.lft (some γ)).atom ∈ w₁.dead := by
        rw [hw]; exact ⟨_, .inr (mem_killed.mpr ⟨γ, hγ, hk, rfl⟩), w.le_refl _⟩
      rcases hinv.stackAll z hzlt hnd' (ι.lft (some γ)).atom (hinv.view.alive_name hγ) hle_zγ with
        hle0 | ⟨x, hx, hxd, hzx, hxγ⟩
      · have hγI : γ ∉ F.names := fun hI => hinv.view.iface_not_killed hno hI hk
        rcases (hinv.view.ownedOk _ (hinv.view.ownedLive γ hγ hγI)).2.2.2.2 with hγF | hγGe
        · exact ⟨_, hγF, ⟨hγ_dead, hinv.view.alive_name hγ⟩, hle0⟩
        · have hγd0 : (ι.lft (some γ)).atom ∉ F.stackBase.dead := fun k =>
            hinv.view.alive_name hγ (hinv.baseLe.2 (hinv.ifaceOk.stackBaseLe.2 k))
          have eq := (hinv.ifaceOk.stackBaseAbove _ (hinv.ifaceOk.stackLe.trans hγGe) hγd0).2 z (.inr hle0)
          exact absurd (eq ▸ hzlt) (not_lt.mpr (hinv.ifaceOk.stackLe.trans hγGe))
      · have hxd₁ : x ∈ w₁.dead := w₁.dead_down (hle_w.1 _ _ hxγ) hγ_dead
        rcases hx with ⟨hxP, -⟩ | hxF
        · exact absurd ((hinv.stackProtOld x hxP).mpr ((hinv'.stackProtOld x hxP).mp hxd₁)) hxd
        · exact ⟨x, hxF, ⟨hxd₁, hxd⟩, hzx⟩
    have hS_sub : S_hid' ⊆ E := killableFix_subset E debts w₁
    have hS_prev : ∀ a ∈ E, a ∈ w.hid → a ∈ S_hid' := fun a haE hahid => by
      rw [hinv.hidEq] at hahid
      have hsub_fix : killableFix E debts w ⊆ S_hid' :=
        killableFix_mono_le_dead Finset.Subset.rfl (fun _ _ => Finset.Subset.rfl) hle_w
      exact hinv'.view.mem_killableFix_of_mem_setHid haE
        (let ⟨b, hb, hab⟩ := hahid; ⟨b, hsub_fix hb, hle_w.1 _ _ hab⟩)
    have hS_closed : ∀ a ∈ E, a ∈ (w₁.setHid ↑S_hid').hid → a ∈ S_hid' := fun a haE ha =>
      hinv'.view.mem_killableFix_of_mem_setHid haE ha
    have hS_notProt : ∀ a ∈ S_hid', ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x →
        x ∉ w₁.dead → ¬ w₁.le x a := fun a ha x hx hxd hxa =>
      hinv'.stackProtNotHid x hx hxd ⟨a, ha, hxa⟩
    have hS_factor : ∀ a ∈ S_hid', ∀ z < F.stackLevel, z ∈ F.stackUnprot → z ∉ w₁.dead → w₁.le z a →
        ∃ x ∈ F.hidden, F.stackBase.le z x ∧ w₁.le x a := fun a ha z hz1 _ hzd hza =>
      hinv'.stackReach_hid hz1 hzd ha hza
    have hnow_w :
        (∀ x, Prot F.level F.unprot x → ∀ a ∈ S_hid', x ∉ w₁.dead → ¬ w₁.le x a) ∧
        (∀ γ ∈ (Γ.kill Α).live, ∀ a ∈ S_hid', ¬ w₁.le (ι.lft (some γ)).atom a) ∧
        (∀ a ∈ S_hid', a ∉ w₁.dead) ∧
        (∀ b, b ∈ w₁.dead → b ∈ D_dead ∪ A_new) ∧
        FrameOf F.base F.level F.unprot w₁ ∧
        FromBC.Models ι.lft (Γ.kill Α) w₁ ∧
        (∀ b, (ι.lft b).atom ∈ w₁.dead ↔ LftDead (Γ.kill Α) b) :=
      ⟨fun x hx a ha hxd hxa => hinv'.view.seen_not_mem_setHid_killableFix (.inl hx) hxd ⟨a, ha, hxa⟩,
       fun γ hγ a ha hle => hinv'.view.live_not_mem_setHid_killableFix hγ ⟨a, ha, hle⟩,
       fun a ha => hinv'.view.hiddenAlive (hS_sub ha),
       hinv'.deadSub, hinv'.view.frameOf, hinv'.view.models.future (World.setHid_le _ _), hinv'.view.dead⟩
    have hdeb_live : ∀ a ∈ E \ S_hid', ∃ s ∈ debts a, s.atom ∉ w₁.dead := fun a ha => by
      obtain ⟨haE, hanot⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨s, hs, hsd, -⟩ := not_mem_killableFix_exists_debt haE hanot
      exact ⟨s, hs, hsd⟩
    let P_body : tProp GF C := iprop(
      ([∗list] a ∈ ownedEx_keep.toList, liftI (IslandsExTok.ExAtom a)) ∗
      ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
      P ∗ J)
    have hstep1 : Cl (interp := interp) w iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P ∗ J) ⊢
        ∃ Zs, Cl (interp := interp) w iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          liftI (IslandsI.LiveDebts (GF := GF) w₁ (E \ S_hid')) ∗
          ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
          ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
          evFin Zs ∗
          only (fun v e => Islands2.ReadyOnLiveX (finOf Zs) (Islands.IWorld.dead v)
            (killT A v) (Islands.Newly v (killT A v)) e)
            (IslandsI.readyOrSealedAt (killT A) Zs S_hid'
              (tick (fun v => (killT A v).setHid S_hid') P_body))) := by
      refine IslandsG.get.trans ((IslandsG.cl_mono ?_).trans IslandsI.cl_exists)
      unfold clExRes
      iintro ⟨#Hw, ⟨Htop, HH, HD, HO, #HSt⟩, HP, HJ⟩
      icases (bigSepL_finset_split (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C))
        ownedEx (fun x => x ∈ w₁.dead)).1 $$ HO with ⟨HAnew, HOkeep⟩
      ihave ⟨%Zs, HD, HAnew, HZ, HP'⟩ := hReady S_hid' D_dead A_new $$ [HD HAnew HP]
      · isplitl []
        · iapply (now_mono_t (GF := GF) (C := C) (ν := fun v => v = w) fun _ e => e ▸ hnow_w); iexact Hw
        · iframe HD HAnew HP
      iexists Zs
      ihave HLD := (build_liveDebts (C := C) Finset.sdiff_subset hdeb_live) $$ HSt
      iframe Htop HH HLD HD HAnew HZ
      let φ : World → Islands2.End C → Prop := fun v e =>
        Islands2.ReadyOnLiveX (finOf Zs) (Islands.IWorld.dead v) (killT A v) (Islands.Newly v (killT A v)) e
      let F_t : World → World := fun v => (killT A v).setHid S_hid'
      have hFinfl : ∀ v, v ≤ F_t v := fun v => (killT_infl A v).trans (World.le_setHid _ _)
      have hO : ([∗list] a ∈ ownedEx_keep.toList, (liftI (IslandsExTok.ExAtom a) : tProp GF C)) ⊢
          only φ (IslandsI.readyOrSealedAt (killT A) Zs S_hid'
            (tick F_t ([∗list] a ∈ ownedEx_keep.toList, liftI (IslandsExTok.ExAtom a)))) :=
        only_readyOrSealedAt_of_both
          ((bigSepL_liftI_only _ _).trans (only_mono (stable_tick hFinfl (bigSepL_liftI_stable _ _))))
          ((stable_tick hFinfl (bigSepL_liftI_stable _ _)).trans (only_zero_readyOrSealedAt (bigSepL_liftI_only _ _)))
      have hS : ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, (liftI (IslandsExTok.StoredEx s a) : tProp GF C)) ⊢
          only φ (IslandsI.readyOrSealedAt (killT A) Zs S_hid'
            (tick F_t ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)))) :=
        only_readyOrSealedAt_of_both
          ((bigSepL_liftI_nested_only _ _ _).trans (only_mono (stable_tick hFinfl (bigSepL_liftI_nested_stable _ _ _))))
          ((stable_tick hFinfl (bigSepL_liftI_nested_stable _ _ _)).trans (only_zero_readyOrSealedAt (bigSepL_liftI_nested_only _ _ _)))
      have hJ' : J ⊢ only φ (IslandsI.readyOrSealedAt (killT A) Zs S_hid' (tick F_t J)) :=
        only_readyOrSealedAt_of_both
          ((hJ.2.trans (only_imp fun _ _ k => k.elim)).trans (only_mono (stable_tick hFinfl hJ.1)))
          ((stable_tick hFinfl hJ.1).trans (adm_readyOrSealedAt hJ))
      ihave HO' := hO $$ HOkeep
      ihave HS' := hS $$ HSt
      ihave HJ' := hJ' $$ HJ
      have hcomb : ∀ {X Y : tProp GF C},
          iprop(only φ (IslandsI.readyOrSealedAt (killT A) Zs S_hid' (tick F_t X)) ∗
            only φ (IslandsI.readyOrSealedAt (killT A) Zs S_hid' (tick F_t Y))) ⊢
          only φ (IslandsI.readyOrSealedAt (killT A) Zs S_hid' (tick F_t iprop(X ∗ Y))) :=
        fun {X Y} => only_sep.2.trans (only_mono (IslandsI.readyOrSealedAt_sep.trans
          (fun v f => and_intro (and_elim_l.trans (tick_sep.2 v f)) and_elim_r)))
      iapply hcomb; iframe HO'
      iapply hcomb; iframe HS'
      iapply hcomb; iframe HP' HJ'
    refine hstep1.trans (exists_elim fun Zs => ?_)
    have hpost : iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx \ A_new) F.stackUnprot F.stackBase) ∗
        liftI (HiddenHalf (GF := GF) E) ∗
        ([∗list] b ∈ (D_dead ∪ A_new).toList, liftI (IslandsExTok.DeadEx b)) ∗ P_body) ⊢
        iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx_keep (D_dead ∪ A_new) debts ∗ P ∗ J) := by
      have hdiff : ownedEx \ A_new = ownedEx_keep := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, A_new, ownedEx_keep]; tauto
      rw [hdiff]
      unfold clExRes P_body
      iintro ⟨Htop, HH, HD', HOkeep, HSt, HP, HJ⟩
      iframe
    refine (IslandsEx.tick_killX_ex (interp := interp) A A_new D_dead S_hid' Zs
      hKill hinv.deadSub hS_sub hS_prev hS_closed hS_notProt hS_factor).trans ?_
    exact BIUpdate.mono ((IslandsG.cl_mono hpost).trans (clGo_intro hinv'))

/-- Reorg-FreshLifetime, the interface kept, allocating `ExAtom a` via `IslandsEx.freshEx`. -/
theorem clGo_freshK (hα : α ∉ Γ) :
    ClGo ι F Γ P ⊢ |==> ∃ a, ⌜F.Keeps ι { ι with lft := Function.update ι.lft (some α) a }⌝ ∗
      ClGo { ι with lft := Function.update ι.lft (some α) a } F (Γ.addLive α) P :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    have hprep : Cl (interp := interp) w iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P) ⊢
        Cl (interp := interp) w iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          (liftI (HiddenHalf (GF := GF) E) ∗
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] a ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom a)) ∗
            ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P)) :=
      IslandsG.cl_mono (by unfold clExRes; iintro ⟨⟨Htop, HH, HD, HO, HSt⟩, HP⟩; iframe)
    refine hprep.trans ((IslandsEx.freshEx (interp := interp) (Finset.range hi)).trans (BIUpdate.mono ?_))
    iintro ⟨%a, %ha, Hc⟩
    have ha_ge : hi ≤ a := not_lt.mp fun k => ha.1 (Finset.mem_range.mpr k)
    have ha_notOwn : a ∉ ownedEx := ha.2.2.2
    iexists ⟨a, 0⟩
    isplitr
    · ipureintro
      refine ⟨rfl, fun β hβ => Function.update_of_ne ?_ _ _, by simp⟩
      intro e
      cases Option.some_inj.mp e
      exact hα (Γ.frozenLive (hinv.view.iface _ hβ).1)
    · have hinv' : ClViewInv (catom ∘ Function.update ι.lft (some α) ⟨a, 0⟩) (Γ.addLive α) F
          E (insert a ownedEx) retired D_dead debts (a + 1) w := by
        rw [Function.comp_update]
        exact hinv.fresh hα ha_ge
      have hm : iprop(
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (insert a ownedEx) F.stackUnprot F.stackBase) ∗
            liftI (IslandsExTok.ExAtom a) ∗
            only (fun _ e => ¬ e.supp (W := World) a)
              iprop(liftI (HiddenHalf (GF := GF) E) ∗
                ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
                ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
                ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗ P)) ⊢
          iprop(clExRes (GF := GF) (C := C) (interp := interp) F E (insert a ownedEx) D_dead debts ∗ P) := by
        iintro ⟨Htop, Ha, Hrest⟩
        ihave ⟨HH, HD, HO, HSt, HP⟩ :=
          (only_elim_t (GF := GF) (C := C) (φ := fun _ e => ¬ e.supp (W := World) a)) $$ Hrest
        unfold clExRes
        iframe Htop HH HD HSt HP
        iapply (bigSepL_finset_insert (fun x => (liftI (IslandsExTok.ExAtom x) : tProp GF C)) ha_notOwn).1
        iframe Ha HO
      iapply (clGo_intro (ι := { ι with lft := Function.update ι.lft (some α) ⟨a, 0⟩ }) hinv')
      iapply (IslandsG.cl_mono hm)
      iexact Hc

/-- Reorg-AddConstraint on a stable registry. -/
theorem clGo_constrainS (hα : LftLive Γ α) (hβ : LftLive Γ β) (hP : Stable P) :
    ClGo ι F Γ P ⊢ |==> ClGo ι F (Γ.addConstraint ⟨α, β⟩ hα hβ) P :=
  (clGo_mono (stable_tick (constrain_infl _ _) hP)).trans (clGo_constrain hα hβ)

private theorem clGo_addAll (hP : Stable P) : ∀ (cs : List LftConstraint) {Γ : LftCtx},
    (∀ c ∈ cs, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live) →
    ClGo ι F Γ P ⊢ |==> ∃ Γc : LftCtx, ⌜Γc.live = Γ.live ∧ Γc.frozen = Γ.frozen ∧
      ∀ c, c ∈ Γc.constraints ↔ c ∈ Γ.constraints ∨ c ∈ cs⌝ ∗ ClGo ι F Γc P
  | [], Γ, _ => by
    iintro H
    imodintro
    iexists Γ
    isplitr
    · ipureintro; exact ⟨rfl, rfl, fun c => by simp⟩
    · iexact H
  | c :: cs, Γ, h => by
    have hc := h c List.mem_cons_self
    refine (clGo_constrainS (α := c.shorter) (β := c.longer) hc.1 hc.2 hP).trans
      ((BIUpdate.mono ((clGo_addAll hP cs (Γ := Γ.addConstraint ⟨c.shorter, c.longer⟩ hc.1 hc.2)
        fun d hd => h d (List.mem_cons_of_mem _ hd)).trans (BIUpdate.mono ?_))).trans BIUpdate.trans)
    iintro ⟨%Γc, %⟨hl, hf, hcs⟩, H⟩
    iexists Γc
    isplitr
    · ipureintro
      refine ⟨hl, hf, fun d => ?_⟩
      rw [hcs d]
      simp only [LftCtx.addConstraint, Finset.mem_insert, List.mem_cons]
      have : (⟨c.shorter, c.longer⟩ : LftConstraint) = c := rfl
      rw [this]
      tauto
    · iexact H

/-- More constraints on the same live lifetimes, on a stable registry (`Eval-Loop`). -/
theorem clGo_enter {Γ₂ : LftCtx} (hle : Γ.Le Γ₂) (hP : Stable P) : ClGo ι F Γ P ⊢ |==> ClGo ι F Γ₂ P := by
  have hl := le_live_eq hle
  refine (clGo_addAll hP Γ₂.constraints.toList fun c hc => by
    rw [← hl]; exact Γ₂.liveValid c (Finset.mem_toList.mp hc)).trans (BIUpdate.mono ?_)
  iintro ⟨%Γc, %h, H⟩
  obtain ⟨hl', hf, hcs⟩ := h
  iapply (clGo_elim (Γ := Γc) (P := P) fun _ _ _ _ _ _ _ hinv =>
    clGo_intro (hinv.of_le hle hl' (fun α hα => hle.2.1 α (hf ▸ hα))
      fun c => (hcs c).trans (by rw [Finset.mem_toList])))
  iexact H

/-- Reorg-CollapseLifetimes, retiring the collapsed atom `(ι.lft (some α)).atom` from `ownedEx` into
    `retired` / `D_dead` via `IslandsEx.retireEx` when `α ∈ Γ.live ∧ α ≠ β`. -/
theorem clGo_collapseK {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfr : α ∉ Γ.frozen) (hfix : ∀ α' ≠ α, σ α' = α') :
    ClGo ι F Γ P ⊢ |==> (⌜F.Keeps ι { ι with lft := collapseNaming α β ι.lft }⌝ ∗
      ClGo { ι with lft := collapseNaming α β ι.lft } F (Γ.substLifetimes σ) P) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    have hkeeps : F.Keeps ι { ι with lft := collapseNaming α β ι.lft } :=
      ⟨rfl, fun γ hγ => collapseNaming_of fun e => by subst e; exact (hfr (hinv.view.iface _ hγ).1).elim,
        by simp [collapseNaming]⟩
    have hinv' := hinv.collapse hmap heq hfr hfix
    rw [← comp_collapseNaming] at hinv'
    by_cases hact : α ∈ Γ.live ∧ α ≠ β
    · have hαI : α ∉ F.names := fun hI => hfr (hinv.view.iface α hI).1
      have hαOwn : (ι.lft (some α)).atom ∈ ownedEx := hinv.view.ownedLive α hact.1 hαI
      have hprep : Cl (interp := interp) w iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P) ⊢
          Cl (interp := interp) w iprop(
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
            liftI (IslandsExTok.ExAtom (ι.lft (some α)).atom) ∗
            (liftI (HiddenHalf (GF := GF) E) ∗
              ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
              ([∗list] a ∈ (ownedEx.erase (ι.lft (some α)).atom).toList, liftI (IslandsExTok.ExAtom a)) ∗
              ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P)) :=
        IslandsG.cl_mono (by
          unfold clExRes
          iintro ⟨⟨Htop, HH, HD, HO, HSt⟩, HP⟩
          icases (bigSepL_finset_erase (fun x => (liftI (IslandsExTok.ExAtom x) : tProp GF C)) hαOwn).1 $$ HO with ⟨Ha, HO'⟩
          iframe)
      refine hprep.trans ((IslandsEx.retireEx (interp := interp) (ι.lft (some α)).atom).trans (BIUpdate.mono ?_))
      have hinv'' : ClViewInv (catom ∘ collapseNaming α β ι.lft) (Γ.substLifetimes σ) F E
          (ownedEx.erase (ι.lft (some α)).atom) (insert (ι.lft (some α)).atom retired)
          (insert (ι.lft (some α)).atom D_dead) debts hi w := by
        rw [ite_eq_left hact, ite_eq_left hact, ite_eq_left hact] at hinv'
        exact hinv'
      have hpost : iprop(
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx.erase (ι.lft (some α)).atom) F.stackUnprot F.stackBase) ∗
            liftI (IslandsExTok.DeadEx (ι.lft (some α)).atom) ∗
            (liftI (HiddenHalf (GF := GF) E) ∗
              ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
              ([∗list] a ∈ (ownedEx.erase (ι.lft (some α)).atom).toList, liftI (IslandsExTok.ExAtom a)) ∗
              ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P)) ⊢
          iprop(clExRes (GF := GF) (C := C) (interp := interp) F E (ownedEx.erase (ι.lft (some α)).atom)
              (insert (ι.lft (some α)).atom D_dead) debts ∗ P) := by
        unfold clExRes
        iintro ⟨Htop, Hda, HH, HD, HO', HSt, HP⟩
        iframe Htop HH HO' HSt HP
        iapply (bigSepL_persistent_insert (fun b => (liftI (IslandsExTok.DeadEx b) : tProp GF C)))
        iframe Hda HD
      refine (IslandsG.cl_mono hpost).trans
        ((clGo_intro (ι := { ι with lft := collapseNaming α β ι.lft }) hinv'').trans ?_)
      exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))
    · have hinv'' : ClViewInv (catom ∘ collapseNaming α β ι.lft) (Γ.substLifetimes σ) F E
          ownedEx retired D_dead debts hi w := by
        simpa only [hact, ↓reduceIte] using hinv'
      refine ((clGo_intro (ι := { ι with lft := collapseNaming α β ι.lft }) hinv'').trans ?_).trans BIUpdate.intro
      exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))

/-- Reorg-EliminateLifetime, retiring the eliminated atom `(ι.lft (some α)).atom` from `ownedEx` into
    `retired` / `D_dead` via `IslandsEx.retireEx` when `α ∈ Γ.live`. -/
theorem clGo_eliminateK (hfr : α ∉ Γ.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ (some β) (some γ) → LftLe (Γ.remove α) (some β) (some γ)) :
    ClGo ι F Γ P ⊢ |==> (⌜F.Keeps ι { ι with lft := elimNaming α ι.lft }⌝ ∗
      ClGo { ι with lft := elimNaming α ι.lft } F (Γ.remove α) P) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    have hkeeps : F.Keeps ι { ι with lft := elimNaming α ι.lft } :=
      ⟨rfl, fun γ hγ => elimNaming_of_ne fun e => hfr (e ▸ (hinv.view.iface _ hγ).1),
        by simp [elimNaming]⟩
    have hinv' := hinv.eliminateLifetime hfr hcons
    rw [← comp_elimNaming] at hinv'
    by_cases hαl : α ∈ Γ.live
    · have hαI : α ∉ F.names := fun hI => hfr (hinv.view.iface α hI).1
      have hαOwn : (ι.lft (some α)).atom ∈ ownedEx := hinv.view.ownedLive α hαl hαI
      have hprep : Cl (interp := interp) w iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P) ⊢
          Cl (interp := interp) w iprop(
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
            liftI (IslandsExTok.ExAtom (ι.lft (some α)).atom) ∗
            (liftI (HiddenHalf (GF := GF) E) ∗
              ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
              ([∗list] a ∈ (ownedEx.erase (ι.lft (some α)).atom).toList, liftI (IslandsExTok.ExAtom a)) ∗
              ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P)) :=
        IslandsG.cl_mono (by
          unfold clExRes
          iintro ⟨⟨Htop, HH, HD, HO, HSt⟩, HP⟩
          icases (bigSepL_finset_erase (fun x => (liftI (IslandsExTok.ExAtom x) : tProp GF C)) hαOwn).1 $$ HO with ⟨Ha, HO'⟩
          iframe)
      refine hprep.trans ((IslandsEx.retireEx (interp := interp) (ι.lft (some α)).atom).trans (BIUpdate.mono ?_))
      have hinv'' : ClViewInv (catom ∘ elimNaming α ι.lft) (Γ.remove α) F E
          (ownedEx.erase (ι.lft (some α)).atom) (insert (ι.lft (some α)).atom retired)
          (insert (ι.lft (some α)).atom D_dead) debts hi w := by
        rw [ite_eq_left hαl, ite_eq_left hαl, ite_eq_left hαl] at hinv'
        exact hinv'
      have hpost : iprop(
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx.erase (ι.lft (some α)).atom) F.stackUnprot F.stackBase) ∗
            liftI (IslandsExTok.DeadEx (ι.lft (some α)).atom) ∗
            (liftI (HiddenHalf (GF := GF) E) ∗
              ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
              ([∗list] a ∈ (ownedEx.erase (ι.lft (some α)).atom).toList, liftI (IslandsExTok.ExAtom a)) ∗
              ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P)) ⊢
          iprop(clExRes (GF := GF) (C := C) (interp := interp) F E (ownedEx.erase (ι.lft (some α)).atom)
              (insert (ι.lft (some α)).atom D_dead) debts ∗ P) := by
        unfold clExRes
        iintro ⟨Htop, Hda, HH, HD, HO', HSt, HP⟩
        iframe Htop HH HO' HSt HP
        iapply (bigSepL_persistent_insert (fun b => (liftI (IslandsExTok.DeadEx b) : tProp GF C)))
        iframe Hda HD
      refine (IslandsG.cl_mono hpost).trans
        ((clGo_intro (ι := { ι with lft := elimNaming α ι.lft }) hinv'').trans ?_)
      exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))
    · have hinv'' : ClViewInv (catom ∘ elimNaming α ι.lft) (Γ.remove α) F E
          ownedEx retired D_dead debts hi w := by
        simpa only [hαl, ↓reduceIte] using hinv'
      refine ((clGo_intro (ι := { ι with lft := elimNaming α ι.lft }) hinv'').trans ?_).trans BIUpdate.intro
      exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))

/-- Reorg-SubstLifetimes, the interface kept. -/
theorem clGo_substK {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    ClGo ι F Γ P ⊢ ⌜F.Keeps ι { ι with lft := substNaming σ ι.lft }⌝ ∗
      ClGo { ι with lft := substNaming σ ι.lft } F (Γ.substLifetimes σ) P :=
  clGo_elim fun _ _ _ _ _ _ _ hinv => by
    iintro Hc
    isplitr
    · ipureintro
      refine ⟨rfl, fun γ hγ => ?_, rfl⟩
      have k := substNaming_map (ρ := ι.lft) hσ (some γ)
      rwa [Option.map_some, hf γ (hinv.view.iface γ hγ).1] at k
    · iapply (clGo_intro (ι := { ι with lft := substNaming σ ι.lft })
        (by rw [comp_substNaming]; exact hinv.substNaming hσ hf))
      iexact Hc

/-! ## Existential Reorganisations (`clGo_fold`, `clGo_forgetMutBorrow`, `clGo_unfold`) -/

/-- Allocating below live unhidden atoms on the registry: a stable `P` survives the constraints `d ≼ b`. -/
theorem cl_below (hP : Stable P) (d : Atom) : ∀ (L : List Atom) {w : World}, (∀ b ∈ L, b ∉ w.dead ∧ b ∉ w.hid) →
    Cl (interp := interp) w P ⊢ |==> Cl (w.below d L) P
  | [], _, _ => BIUpdate.intro
  | b :: L, w, h => by
    have hb := h b List.mem_cons_self
    refine ((IslandsG.cl_mono (stable_tick (constrain_infl d b) hP)).trans
      (IslandsG.tick_constrain d b hb.1 hb.2)).trans
      ((BIUpdate.mono (cl_below hP d L (w := w.constrain d b) fun c hc => ?_)).trans BIUpdate.trans)
    rw [World.constrain_dead _ hb.1, World.constrain_hid _ hb.2]
    exact h c (List.mem_cons_of_mem _ hc)

theorem cl_below' {L : List Atom} {w : World} (hP : L = [] ∨ Stable P) (d : Atom)
    (hL : ∀ b ∈ L, b ∉ w.dead ∧ b ∉ w.hid) :
    Cl (interp := interp) w P ⊢ |==> Cl (w.below d L) P := by
  rcases hP with rfl | hP
  · exact BIUpdate.intro
  · exact cl_below hP d L hL

private theorem bupd_bind {P Q R : IProp GF} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) : P ⊢ |==> R :=
  h1.trans ((BIUpdate.mono h2).trans BIUpdate.trans)

private theorem pure_sep_elim {p : Prop} {P Q : IProp GF} (h : p → P ⊢ Q) :
    iprop(⌜p⌝ ∗ P) ⊢ Q := by
  iintro ⟨%hp, HP⟩
  iapply (h hp)
  iexact HP

private theorem cl_pure_out_core {w : World} {p : Prop} {X : tProp GF C} :
    Cl (interp := interp) w iprop(⌜p⌝ ∧ X) ⊢ ⌜p⌝ ∗ Cl (interp := interp) w X := by
  have h1 : iprop(⌜p⌝ ∧ X) ⊢@{tProp GF C} ∃ Q, ⌜p ∧ Q = X⌝ ∧ Q :=
    pure_elim_left fun hp => (and_intro (pure_intro ⟨hp, rfl⟩) .rfl).trans
      (exists_intro (Ψ := fun Q => iprop(⌜p ∧ Q = X⌝ ∧ Q)) X)
  refine (IslandsG.cl_mono h1).trans (IslandsG.cl_existsP.trans (exists_elim fun Q => pure_elim_left fun ⟨hp, e⟩ => ?_))
  subst e
  exact emp_sep.2.trans (sep_mono_left (pure_intro hp))

/-- **Reorg-Fold (`γs ≠ []`)**: extracts `[∗list] γ ∈ γs, liftI (ExAtom (ι.lft (some γ)).atom)`
    from `ownedEx` to pack `P_before ⇛ P_folded`, builds `readyOrSealed Zs S_hid` on `P_folded ∗ P_rest`,
    hides `A` via `IslandsEx.hide_fold`, and updates `E ↦ E ∪ A`, `ι ↦ hideNaming γs.toFinset ι.lft`,
    `Γ ↦ Γ.kill γs.toFinset`. -/
theorem clGo_fold_gen {γs : List Lifetime} {P_before P_folded P_rest J : tProp GF C}
    (hnd : γs.Nodup) (hsub : γs.toFinset ⊆ Γ.live) (hfr : γs.toFinset ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hJ : Adm F J)
    (hpack : ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗ P_before ⊢
      upd (interp := interp) P_folded)
    (hReady : ∀ (S : Finset Atom),
      now (fun v =>
        (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ v.dead → ¬ v.le x a) ∧
        (∀ γ ∈ (Γ.kill γs.toFinset).live, ∀ a ∈ S, ¬ v.le (hideNaming γs.toFinset ι.lft (some γ)).atom a) ∧
        (∀ a ∈ S, a ∉ v.dead) ∧
        FrameOf F.base F.level F.unprot v ∧
        FromBC.Models (hideNaming γs.toFinset ι.lft) (Γ.kill γs.toFinset) v ∧
        (∀ b, (hideNaming γs.toFinset ι.lft b).atom ∈ v.dead ↔ LftDead (Γ.kill γs.toFinset) b)) ∗
      P_folded ∗ P_rest ⊢
        ∃ Zs, evFin Zs ∗
          IslandsI.readyOrSealed Zs S (tick (·.setHid S) iprop(P_folded ∗ P_rest))) :
    ClGo ι F Γ iprop(P_before ∗ P_rest ∗ J) ⊢
      |==> (⌜F.Keeps ι { ι with lft := hideNaming γs.toFinset ι.lft }⌝ ∗
        ClGo { ι with lft := hideNaming γs.toFinset ι.lft } F (Γ.kill γs.toFinset)
          iprop(P_folded ∗ P_rest ∗ J)) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    set H := γs.toFinset
    set A := H.image (fun γ => (ι.lft (some γ)).atom)
    set debts' : Atom → Finset Slot := fun a => if a ∈ A then ∅ else debts a
    set S_hid := killableFix (E ∪ A) debts' w
    have hA_eq : H.image (fun γ => (catom ∘ ι.lft) (some γ)) = A := rfl
    obtain ⟨hA_sub, hEA_disj, hA_alive⟩ := hinv.view.fold_atoms_ok hsub hfr
    rw [hA_eq] at hA_sub hEA_disj hA_alive
    have hkeeps : F.Keeps ι { ι with lft := hideNaming H ι.lft } := by
      refine ⟨rfl, fun γ hγ => hideNaming_of_not_mem fun hγH => ?_, rfl⟩
      exact Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨hγH, (hinv.view.iface γ hγ).1⟩)
    have hmap_nd : (γs.map fun γ => (ι.lft (some γ)).atom).Nodup :=
      hinv.view.map_nodup_of_not_frozen hnd (fun γ hγ => hsub (List.mem_toFinset.mpr hγ))
        (fun γ hγ hγf => Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hγf⟩))
    have hA_toFin : (γs.map fun γ => (ι.lft (some γ)).atom).toFinset = A := by
      ext a; simp [A, H]
    have hEx_eq : ([∗list] a ∈ A.toList, (liftI (IslandsExTok.ExAtom a) : tProp GF C)) ⊣⊢
        ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) := by
      rw [← hA_toFin]
      exact (bigSepL_list_toFinset_perm (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hmap_nd).symm.trans
        (bigSepL_map_eq (fun γ => (ι.lft (some γ)).atom) (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) γs).symm
    have hinv' : ClViewInv (catom ∘ hideNaming H ι.lft) (Γ.kill H) F (E ∪ A) (ownedEx \ A) retired D_dead
        debts' hi (w.setHid ↑S_hid) := by
      rw [comp_hideNaming]; exact hinv.fold hsub hfr hnc
    have hS_sub : S_hid ⊆ E ∪ A := killableFix_subset (E ∪ A) debts' w
    have hS_closed : ∀ a ∈ E ∪ A, a ∈ (w.setHid ↑S_hid).hid → a ∈ S_hid := fun a haE ha =>
      hinv'.view.mem_killableFix_of_mem_setHid haE ha
    have hS_notProt : ∀ a ∈ S_hid, ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x →
        x ∉ w.dead → ¬ w.le x a := fun a ha x hx hxd hxa =>
      hinv'.stackProtNotHid x hx hxd ⟨a, ha, hxa⟩
    have hS_factor : ∀ a ∈ S_hid, ∀ z < F.stackLevel, z ∈ F.stackUnprot → z ∉ w.dead → w.le z a →
        ∃ x ∈ F.hidden, F.stackBase.le z x ∧ w.le x a := fun a ha z hz1 _ hzd hza =>
      hinv'.stackReach_hid hz1 hzd ha hza
    have hnow_w :
        (∀ x, Prot F.level F.unprot x → ∀ a ∈ S_hid, x ∉ w.dead → ¬ w.le x a) ∧
        (∀ γ ∈ (Γ.kill H).live, ∀ a ∈ S_hid, ¬ w.le (hideNaming H ι.lft (some γ)).atom a) ∧
        (∀ a ∈ S_hid, a ∉ w.dead) ∧
        FrameOf F.base F.level F.unprot w ∧
        FromBC.Models (hideNaming H ι.lft) (Γ.kill H) w ∧
        (∀ b, (hideNaming H ι.lft b).atom ∈ w.dead ↔ LftDead (Γ.kill H) b) :=
      ⟨fun x hx a ha hxd hxa => hinv'.view.seen_not_mem_setHid_killableFix (.inl hx) hxd ⟨a, ha, hxa⟩,
       fun γ hγ a ha hle => hinv'.view.live_not_mem_setHid_killableFix hγ ⟨a, ha, hle⟩,
       fun a ha => hinv'.view.hiddenAlive (hS_sub ha),
       hinv'.view.frameOf, hinv'.view.models.future (World.setHid_le _ _), hinv'.view.dead⟩
    have hdeb_live : ∀ a ∈ (E ∪ A) \ S_hid, ∃ s ∈ debts' a, s.atom ∉ w.dead := fun a ha => by
      obtain ⟨haE, hanot⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨s, hs, hsd, -⟩ := not_mem_killableFix_exists_debt haE hanot
      exact ⟨s, hs, hsd⟩
    let P_body : tProp GF C := iprop(
      ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
      ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
      ([∗list] a ∈ (E ∪ A).toList, [∗list] s ∈ (debts' a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
      (P_folded ∗ P_rest) ∗ J)
    have hstep1 : Cl (interp := interp) w iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗
          P_before ∗ P_rest ∗ J) ⊢
        |==> ∃ Zs, Cl (interp := interp) w iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          liftI (IslandsI.LiveDebts (GF := GF) w ((E ∪ A) \ S_hid)) ∗
          evFin Zs ∗
          IslandsI.readyOrSealed Zs S_hid (tick (·.setHid S_hid) P_body)) := by
      refine IslandsG.get.trans ((IslandsG.cl_mono ?_).trans (IslandsG.run.trans (BIUpdate.mono IslandsI.cl_exists)))
      unfold clExRes
      iintro ⟨#Hw, ⟨Htop, HH, HD, HO, HSt⟩, HPb, HPr, HJ⟩
      icases (bigSepL_finset_sdiff (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hA_sub).1 $$ HO with ⟨HA, HO'⟩
      ihave Hγs := hEx_eq.1 $$ HA
      ihave HPf := hpack $$ [Hγs HPb]
      · isplitl [Hγs]; iexact Hγs; iexact HPb
      ihave #HSt' := (bigSepL_stored_fold (C := C) hEA_disj.symm) $$ HSt
      ihave HLD := (build_liveDebts (C := C) Finset.sdiff_subset hdeb_live) $$ HSt'
      let R_fr : tProp GF C := iprop(
        now (· = w) ∗
        liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
        liftI (HiddenHalf (GF := GF) E) ∗
        liftI (IslandsI.LiveDebts (GF := GF) w ((E ∪ A) \ S_hid)) ∗
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
        ([∗list] a ∈ (E ∪ A).toList, [∗list] s ∈ (debts' a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
        P_rest ∗ J)
      have hrot : iprop(P_folded ∗ R_fr) ⊢@{tProp GF C}
          iprop(∃ Zs,
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
            liftI (HiddenHalf (GF := GF) E) ∗
            liftI (IslandsI.LiveDebts (GF := GF) w ((E ∪ A) \ S_hid)) ∗
            evFin Zs ∗
            IslandsI.readyOrSealed Zs S_hid (tick (·.setHid S_hid) P_body)) := by
        unfold R_fr
        iintro ⟨HPf, #Hw', Htop, HH, HLD, HD, HO', HSt', HPr, HJ⟩
        ihave ⟨%Zs, HZ, HPR⟩ := hReady S_hid $$ [HPf HPr]
        · isplitl []
          · iapply (now_mono_t (GF := GF) (C := C) (ν := fun v => v = w) fun _ e => e ▸ hnow_w); iexact Hw'
          · iframe HPf HPr
        iexists Zs
        iframe Htop HH HLD HZ
        let F_t : World → World := (·.setHid S_hid)
        have hFinfl : ∀ v, v ≤ F_t v := fun v => World.le_setHid v _
        have hcomb : ∀ {X Y : tProp GF C},
            iprop(IslandsI.readyOrSealed Zs S_hid (tick F_t X) ∗
              IslandsI.readyOrSealed Zs S_hid (tick F_t Y)) ⊢
            IslandsI.readyOrSealed Zs S_hid (tick F_t iprop(X ∗ Y)) :=
          fun {X Y} => IslandsI.readyOrSealedAt_sep.trans
            (fun v f => and_intro (and_elim_l.trans (tick_sep.2 v f)) and_elim_r)
        iapply hcomb
        isplitl [HD]
        · iapply ((stable_tick hFinfl (bigSepL_liftI_stable _ _)).trans
            (only_zero_readyOrSealedAt (bigSepL_liftI_only _ _)))
          iexact HD
        iapply hcomb
        isplitl [HO']
        · iapply ((stable_tick hFinfl (bigSepL_liftI_stable _ _)).trans
            (only_zero_readyOrSealedAt (bigSepL_liftI_only _ _)))
          iexact HO'
        iapply hcomb
        isplitl [HSt']
        · iapply ((stable_tick hFinfl (bigSepL_liftI_nested_stable _ _ _)).trans
            (only_zero_readyOrSealedAt (bigSepL_liftI_nested_only _ _ _)))
          iexact HSt'
        iapply hcomb
        isplitl [HPR]
        · iexact HPR
        · iapply ((stable_tick hFinfl hJ.1).trans (adm_readyOrSealedAt hJ))
          iexact HJ
      iapply (IslandsG.upd_mono hrot)
      iapply (IslandsG.upd_frame_r (P := P_folded) (Q := R_fr))
      unfold R_fr
      iframe HPf Htop HH HLD HD HO' HPr HJ
      isplitl []; iexact Hw; iexact HSt'
    refine bupd_bind hstep1 (exists_elim fun Zs => ?_)
    refine (IslandsEx.hide_fold (interp := interp) hEA_disj.symm hA_alive hS_sub hS_closed hS_notProt hS_factor).trans
      (BIUpdate.mono ?_)
    have hpost_fold : iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx \ A) F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) (E ∪ A)) ∗ P_body) ⊢
        iprop(clExRes (GF := GF) (C := C) (interp := interp) F (E ∪ A) (ownedEx \ A) D_dead debts' ∗
          P_folded ∗ P_rest ∗ J) := by
      unfold clExRes P_body
      iintro ⟨Htop, HH', HD, HO', HSt', ⟨HPf, HPr⟩, HJ⟩
      iframe
    refine (IslandsG.cl_mono hpost_fold).trans
      ((clGo_intro (ι := { ι with lft := hideNaming H ι.lft }) (P := iprop(P_folded ∗ P_rest ∗ J)) hinv').trans ?_)
    exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))

/-- **Reorg-ForgetMutBorrow (`H ≠ ∅`)**: extracts `ExAtom`s for `γs` (with `H = γs.toFinset`),
    packs them into `C_packed` stored under `Key s_b .edit C_packed p_b`, advances the world via
    `cl_below` to add `β ≼ a` for all `a ∈ A`, obtains `inertX s_b C_packed p_b`, and atomically
    drops `s_b` as `.inert`, minting `StoredEx s_b a` and hiding `A` into `E ∪ A`. -/
theorem clGo_forgetMutBorrow {β : Lifetime} {γs : List Lifetime} {P_before P_final : tProp GF C}
    {P_mid : Slot → C → C → tProp GF C}
    (hβ : β ∈ Γ.live) (hnd : γs.Nodup) (hsub : γs.toFinset ⊆ Γ.live)
    (hfr : γs.toFinset ∩ Γ.frozen = ∅) (hβH : β ∉ γs.toFinset)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hpack : ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗ P_before ⊢
      upd (interp := interp) iprop(∃ (s_b : Slot) (C_packed p_b : C),
        ⌜s_b.atom = (ι.lft (some β)).atom ∧
          ∀ a ∈ γs.toFinset.image (fun γ => (ι.lft (some γ)).atom), ExCodes.exIn (W := World) C_packed a⌝ ∧
        (IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b)))
    (hmidS : ∀ s_b C_packed p_b, Stable (P_mid s_b C_packed p_b))
    (hinert : ∀ s_b C_packed p_b,
      now (fun u => FromBC.Models ι.lft
          (Γ.extendConstraints (γs.toFinset.image fun γ => (⟨β, γ⟩ : LftConstraint))) u ∧
        (∀ v, u ≤ v → (ι.lft (some β)).atom ∈ v.dead → FromBC.Models ι.lft (Γ.killOpt (some β)) v) ∧
        FrameOf F.base F.level F.unprot u) ∗
      P_mid s_b C_packed p_b ⊢
      iprop(inertX s_b C_packed p_b ∗ P_final)) :
    ClGo ι F Γ P_before ⊢
      |==> (⌜F.Keeps ι { ι with lft := hideNaming γs.toFinset ι.lft }⌝ ∗
        ClGo { ι with lft := hideNaming γs.toFinset ι.lft } F (Γ.kill γs.toFinset) P_final) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    set H := γs.toFinset
    set A := H.image (fun γ => (ι.lft (some γ)).atom)
    set ats := γs.map fun γ => (ι.lft (some γ)).atom
    have hA_eq : H.image (fun γ => (catom ∘ ι.lft) (some γ)) = A := rfl
    obtain ⟨hA_sub, hEA_disj, hA_alive⟩ := hinv.view.fold_atoms_ok hsub hfr
    rw [hA_eq] at hA_sub hEA_disj hA_alive
    have hats_iff : ∀ x, x ∈ ats ↔ x ∈ A := fun x => by simp [ats, A, H]
    have hA_not_hid : ∀ a ∈ A, a ∉ w.hid := fun a ha => by
      obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
      exact hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix (hsub hγH)
    have hkeeps : F.Keeps ι { ι with lft := hideNaming H ι.lft } := by
      refine ⟨rfl, fun γ hγ => hideNaming_of_not_mem fun hγH => ?_, rfl⟩
      exact Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨hγH, (hinv.view.iface γ hγ).1⟩)
    have hmap_nd : ats.Nodup :=
      hinv.view.map_nodup_of_not_frozen hnd (fun γ hγ => hsub (List.mem_toFinset.mpr hγ))
        (fun γ hγ hγf => Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hγf⟩))
    have hA_toFin : ats.toFinset = A := by ext a; simp [ats, A, H]
    have hEx_eq : ([∗list] a ∈ A.toList, (liftI (IslandsExTok.ExAtom a) : tProp GF C)) ⊣⊢
        ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) := by
      rw [← hA_toFin]
      exact (bigSepL_list_toFinset_perm (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hmap_nd).symm.trans
        (bigSepL_map_eq (fun γ => (ι.lft (some γ)).atom) (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) γs).symm
    have hstep1 : Cl (interp := interp) w
          iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P_before) ⊢
        |==> ∃ (s_b : Slot) (C_packed p_b : C),
          ⌜s_b.atom = (ι.lft (some β)).atom ∧ ∀ a ∈ A, ExCodes.exIn (W := World) C_packed a⌝ ∗
          Cl (interp := interp) w iprop(
            liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
            liftI (HiddenHalf (GF := GF) E) ∗
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
            ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
            IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b) := by
      have hup : iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗ P_before) ⊢
          upd (interp := interp) iprop(∃ (s_b : Slot) (C_packed p_b : C),
            ⌜s_b.atom = (ι.lft (some β)).atom ∧ ∀ a ∈ A, ExCodes.exIn (W := World) C_packed a⌝ ∧
            (liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
              liftI (HiddenHalf (GF := GF) E) ∗
              ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
              ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
              ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
              IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b)) := by
        unfold clExRes
        iintro ⟨⟨Htop, HH, HD, HO, HSt⟩, HPb⟩
        icases (bigSepL_finset_sdiff (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hA_sub).1 $$ HO with ⟨HA, HO'⟩
        ihave Hγs := hEx_eq.1 $$ HA
        ihave Hpk := hpack $$ [Hγs HPb]
        · isplitl [Hγs]; iexact Hγs; iexact HPb
        let Q : tProp GF C := iprop(∃ (s_b : Slot) (C_packed p_b : C),
          ⌜s_b.atom = (ι.lft (some β)).atom ∧ ∀ a ∈ A, ExCodes.exIn (W := World) C_packed a⌝ ∧
          (IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b))
        let R_fr : tProp GF C := iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
          ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
          ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)))
        have hrot : iprop(Q ∗ R_fr) ⊢@{tProp GF C}
            iprop(∃ (s_b : Slot) (C_packed p_b : C),
              ⌜s_b.atom = (ι.lft (some β)).atom ∧ ∀ a ∈ A, ExCodes.exIn (W := World) C_packed a⌝ ∧
              (liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
                liftI (HiddenHalf (GF := GF) E) ∗
                ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
                ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
                ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
                IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b)) := by
          iintro ⟨⟨%s_b, %C_packed, %p_b, %hinfo, HK, HM⟩, Htop, HH, HD, HO', HSt⟩
          iexists s_b, C_packed, p_b
          isplit; ipureintro; exact hinfo
          iframe
        iapply (IslandsG.upd_mono hrot)
        iapply (IslandsG.upd_frame_r (P := Q) (Q := R_fr))
        unfold R_fr
        iframe
      refine (IslandsG.cl_mono hup).trans (IslandsG.run.trans (BIUpdate.mono ?_))
      refine IslandsI.cl_exists.trans (exists_mono fun s_b =>
        IslandsI.cl_exists.trans (exists_mono fun C_packed =>
          IslandsI.cl_exists.trans (exists_mono fun p_b => cl_pure_out_core)))
    refine bupd_bind hstep1 (exists_elim fun s_b => exists_elim fun C_packed =>
      exists_elim fun p_b => pure_sep_elim fun ⟨hsb, hEx⟩ => ?_)
    set w₁ := w.below (ι.lft (some β)).atom ats
    have hwd₁ : w₁.dead = w.dead := World.below_dead fun a ha => hA_alive a ((hats_iff a).mp ha)
    have hwh₁ : w₁.hid = w.hid := World.below_hid fun a ha => hA_not_hid a ((hats_iff a).mp ha)
    have hstab_mid : Stable iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
        liftI (HiddenHalf (GF := GF) E) ∗
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
        ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
        IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b) :=
      stable_sep stable_liftI <| stable_sep stable_liftI <|
        stable_sep (bigSepL_liftI_stable _ _) <|
          stable_sep (bigSepL_liftI_stable _ _) <|
            stable_sep (bigSepL_liftI_nested_stable _ _ _) <|
              stable_sep stable_lift (hmidS s_b C_packed p_b)
    have hinv' : ClViewInv (catom ∘ hideNaming H ι.lft) (Γ.kill H) F (E ∪ A) (ownedEx \ A) retired D_dead
        (open Classical in fun a => if a ∈ A then {s_b} else debts a) hi w₁ := by
      rw [comp_hideNaming]; exact hinv.forgetMutBorrow hβ hsb hsub hfr hβH hnc hats_iff
    have hfacts_w₁ : FromBC.Models ι.lft (Γ.extendConstraints (H.image fun γ => (⟨β, γ⟩ : LftConstraint))) w₁ ∧
        (∀ v, w₁ ≤ v → (ι.lft (some β)).atom ∈ v.dead → FromBC.Models ι.lft (Γ.killOpt (some β)) v) ∧
        FrameOf F.base F.level F.unprot w₁ := by
      classical
      have hw_w₁ : w ≤ w₁ := ⟨fun _ _ k => World.le_below k, by rw [hwd₁]⟩
      have hM_Γ : FromBC.Models ι.lft Γ w₁ := hinv.view.models.future hw_w₁
      set C_ext : Finset LftConstraint := H.image fun γ => (⟨β, γ⟩ : LftConstraint)
      have hC_live : ∀ c ∈ C_ext, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live := fun c hc => by
        obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨hβ, hsub hγH⟩
      have hExt_live : (Γ.extendConstraints C_ext).live = Γ.live := by
        ext x
        simp only [LftCtx.extendConstraints, LftCtx.extend, LftCtx.kill, List.toFinset_nil, Finset.union_empty,
          Finset.mem_filter]
        constructor
        · exact fun h => h.1
        · intro hx
          refine ⟨hx, fun ⟨α, hα, _⟩ => ?_⟩
          obtain ⟨_, c, hc, _, hdead⟩ := hα
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hdead.not_live (hC_live c' (Finset.mem_toList.mp hc')).2
      have hExt_cons : ∀ c ∈ (Γ.extendConstraints C_ext).constraints, c ∈ Γ.constraints ∨ c ∈ C_ext := by
        intro c hc
        simp only [LftCtx.extendConstraints, LftCtx.extend, LftCtx.kill, List.toFinset_nil, Finset.union_empty,
          Finset.mem_filter, Finset.mem_union, List.mem_toFinset, List.mem_filterMap, List.mem_map] at hc
        rcases hc.1 with hc₀ | ⟨⟨c', ⟨c'', hc'', rfl⟩, heq⟩, -⟩
        · exact .inl hc₀
        · cases heq; exact .inr (Finset.mem_toList.mp hc'')
      have hdead_ext : ∀ {a}, LftDead (Γ.extendConstraints C_ext) a → LftDead Γ a := by
        intro a hd
        cases hd with
        | emptyDead e => exact .emptyDead e
        | dead e hnl => exact .dead e (hExt_live ▸ hnl)
      have hM_ext : FromBC.Models ι.lft (Γ.extendConstraints C_ext) w₁ := by
        refine ⟨fun {a b} hl u hu hb => ?_, fun hd => hM_Γ.dead (hdead_ext hd)⟩
        induction hl with
        | refl he => subst he; exact hb
        | assum hc =>
          rcases hExt_cons _ hc with hc₀ | hcH
          · exact hM_Γ.le (.assum hc₀) u hu hb
          · obtain ⟨γ, hγH, e⟩ := Finset.mem_image.mp hcH
            have hle_bγ : w₁.le (ι.lft (some β)).atom (ι.lft (some γ)).atom :=
              World.below_le ((hats_iff _).mpr (Finset.mem_image_of_mem _ hγH))
            cases e
            exact World.dead_iff.mpr (u.dead_down (hu.1 _ _ hle_bγ) (World.dead_iff.mp hb))
        | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hb)
        | deadLe hd => exact Worlds.dead_mono hu (hM_Γ.dead (hdead_ext hd))
      have hM_kill : ∀ v, w₁ ≤ v → (ι.lft (some β)).atom ∈ v.dead →
          FromBC.Models ι.lft (Γ.killOpt (some β)) v := fun v hv hβv => by
        have hMv : FromBC.Models ι.lft Γ v := hM_Γ.future hv
        have hdead : ∀ {a}, LftDead (Γ.killOpt (some β)) a → Worlds.dead v (ι.lft a) = true := by
          intro a hd
          cases hd with
          | emptyDead e => subst e; exact hMv.dead (.emptyDead rfl)
          | @dead γ e hnl =>
            subst e
            by_cases hγ : γ ∈ Γ.live
            · have hk : ∃ α ∈ ({β} : Finset Lifetime), LftLe Γ (some γ) (some α) := by
                by_contra hno
                exact hnl (Finset.mem_filter.mpr ⟨hγ, hno⟩)
              obtain ⟨α, hα, hl⟩ := hk
              rw [Finset.mem_singleton] at hα; subst hα
              exact hMv.le hl v le_rfl (World.dead_iff.mpr hβv)
            · exact hMv.dead (.dead rfl hγ)
        refine ⟨fun {a b} hl u hu hb => ?_, fun hd => hdead hd⟩
        induction hl with
        | refl he => subst he; exact hb
        | assum hc => exact hMv.le (.assum (Finset.mem_filter.mp hc).1) u hu hb
        | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hb)
        | deadLe hd => exact Worlds.dead_mono hu (hdead hd)
      exact ⟨hM_ext, hM_kill, hinv'.view.frameOf⟩
    refine bupd_bind (cl_below hstab_mid (ι.lft (some β)).atom ats
      (fun a ha => ⟨hA_alive a ((hats_iff a).mp ha), hA_not_hid a ((hats_iff a).mp ha)⟩)) ?_
    have hstep3 : Cl (interp := interp) w₁ iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
        liftI (HiddenHalf (GF := GF) E) ∗
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
        ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
        IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b) ⊢
        Cl (interp := interp) w₁ iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗ alive s_b.atom ∗
          IslandsI.Key s_b .edit C_packed p_b ∗ inertX s_b C_packed p_b ∗
          (([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
            ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
            P_final)) := by
      refine IslandsG.get.trans (IslandsG.cl_mono ?_)
      iintro ⟨#Hw, Htop, HH, HD, HO', HSt, HK, HM⟩
      have hsb_alive : s_b.atom ∉ w₁.dead := by rw [hwd₁, hsb]; exact hinv.view.alive_name hβ
      ihave ⟨Hin, HPf⟩ := hinert s_b C_packed p_b $$ [HM]
      · isplitl []
        · iapply (now_mono_t (GF := GF) (C := C) (ν := fun u => u = w₁) fun u e => e ▸ hfacts_w₁); iexact Hw
        · iexact HM
      iframe Htop HH HK Hin HD HO' HSt HPf
      unfold alive
      iapply (now_mono_t (GF := GF) (C := C) (ν := fun u => u = w₁) fun u e => e ▸ hsb_alive); iexact Hw
    refine hstep3.trans ?_
    refine (IslandsEx.hide_forgetMutBorrow (interp := interp) hEA_disj.symm
      (fun a ha => ⟨by rw [hwd₁]; exact hA_alive a ha, by rw [hwh₁]; exact hA_not_hid a ha⟩) hEx).trans
      (BIUpdate.mono ?_)
    have hpost_fmb : iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx \ A) F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) (E ∪ A)) ∗
          ([∗list] a ∈ A.toList, liftI (IslandsExTok.StoredEx s_b a)) ∗
          (([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] a ∈ (ownedEx \ A).toList, liftI (IslandsExTok.ExAtom a)) ∗
            ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
            P_final)) ⊢
        iprop(clExRes (GF := GF) (C := C) (interp := interp) F (E ∪ A) (ownedEx \ A) D_dead
            (open Classical in fun a => if a ∈ A then {s_b} else debts a) ∗
          P_final) := by
      unfold clExRes
      iintro ⟨Htop, HH', HStNew, HD, HO', HSt, HPf⟩
      ihave HSt' := (bigSepL_stored_forgetMutBorrow (C := C) hEA_disj.symm) $$ [HSt HStNew]
      · isplitl [HSt]; iexact HSt; iexact HStNew
      iframe
    refine (IslandsG.cl_mono hpost_fmb).trans
      ((clGo_intro (ι := { ι with lft := hideNaming H ι.lft }) (P := P_final) hinv').trans ?_)
    exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))

private theorem storedEx_dead_list {w : World} {P : tProp GF C} {a : Atom} :
    ∀ (l : List Slot),
      Cl (interp := interp) w iprop(
        ([∗list] s ∈ l, liftI (IslandsExTok.StoredEx s a)) ∗
        liftI (IslandsExTok.ExAtom a) ∗ P) ⊢
      ⌜∀ s ∈ l, s.atom ∈ w.dead⌝ ∗
        Cl (interp := interp) w iprop(liftI (IslandsExTok.ExAtom a) ∗ P)
  | [] =>
    (IslandsG.cl_mono sep_elim_right).trans <| emp_sep.2.trans (sep_mono_left (pure_intro fun _ h => by cases h))
  | s :: l => by
    refine (IslandsG.cl_mono ((sep_mono_left BigSepL.bigSepL_cons.1).trans sep_assoc.1)).trans ?_
    refine IslandsG.cl_embed.1.trans ?_
    refine (sep_mono_right (storedEx_dead_list l)).trans ?_
    iintro ⟨#Hs, %hl, Hc⟩
    ihave ⟨%hs, Hc⟩ := (IslandsEx.storedEx_dead (interp := interp) s a) $$ [Hc]
    · isplitl []; iexact Hs; iexact Hc
    isplitr
    · ipureintro
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hs
      · exact hl t ht'
    · iexact Hc

private theorem storedEx_dead_all {w : World} {P : tProp GF C} {E : Finset Atom}
    {debts : Atom → Finset Slot} :
    ∀ (l : List Atom), (∀ a ∈ l, a ∈ E) →
      Cl (interp := interp) w iprop(
        ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
        ([∗list] a ∈ l, liftI (IslandsExTok.ExAtom a)) ∗ P) ⊢
      ⌜∀ a ∈ l, ∀ s ∈ debts a, s.atom ∈ w.dead⌝ ∗
        Cl (interp := interp) w iprop(
          ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
          ([∗list] a ∈ l, liftI (IslandsExTok.ExAtom a)) ∗ P)
  | [], _ => emp_sep.2.trans (sep_mono_left (pure_intro fun _ h => by cases h))
  | a :: l, hE => by
    have haE : a ∈ E.toList := Finset.mem_toList.mpr (hE a List.mem_cons_self)
    have hdup : Cl (interp := interp) w iprop(
        ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
        ([∗list] x ∈ (a :: l), liftI (IslandsExTok.ExAtom x)) ∗ P) ⊢
        Cl (interp := interp) w iprop(
          ([∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗
          liftI (IslandsExTok.ExAtom a) ∗
          (([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
            ([∗list] x ∈ l, liftI (IslandsExTok.ExAtom x)) ∗ P)) :=
      IslandsG.cl_mono (by
        iintro ⟨#HSt, HEx, HP⟩
        icases BigSepL.bigSepL_cons.1 $$ HEx with ⟨Ha, Hl⟩
        ihave #Hda := (bigSepL_persistent_mem (P := fun x =>
          (([∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) : tProp GF C)) haE) $$ HSt
        iframe Ha Hl HP
        isplitl []; iexact Hda; iexact HSt)
    refine hdup.trans <| (storedEx_dead_list (debts a).toList).trans ?_
    iintro ⟨%hda, Hc⟩
    have hre : Cl (interp := interp) w iprop(liftI (IslandsExTok.ExAtom a) ∗
        (([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
          ([∗list] x ∈ l, liftI (IslandsExTok.ExAtom x)) ∗ P)) ⊢
        Cl (interp := interp) w iprop(
          ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
          ([∗list] x ∈ l, liftI (IslandsExTok.ExAtom x)) ∗ (liftI (IslandsExTok.ExAtom a) ∗ P)) :=
      IslandsG.cl_mono (by iintro ⟨Ha, HSt, Hl, HP⟩; iframe)
    ihave Hc := hre $$ Hc
    ihave ⟨%hl, Hc⟩ := (storedEx_dead_all l fun b hb => hE b (List.mem_cons_of_mem _ hb)) $$ Hc
    isplitr
    · ipureintro
      intro b hb s hs
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hda s (Finset.mem_toList.mpr hs)
      · exact hl b hb' s hs
    · have hpost : iprop(([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
            ([∗list] x ∈ l, liftI (IslandsExTok.ExAtom x)) ∗ (liftI (IslandsExTok.ExAtom a) ∗ P)) ⊢
          iprop(([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
            ([∗list] x ∈ a :: l, liftI (IslandsExTok.ExAtom x)) ∗ P) := by
        iintro ⟨HSt, Hl, Ha, HP⟩
        iframe HSt HP
        iapply (BigSepL.bigSepL_cons (Φ := fun _ x => (liftI (IslandsExTok.ExAtom x) : tProp GF C))).2
        iframe Ha Hl
      iapply (IslandsG.cl_mono hpost)
      iexact Hc

/-- **Reorg-Unfold / EvalStmt-MatchAdt** (with optional post-unhide unbinding callback `hunbind`):
    unhides `ats` from `E` via `IslandsEx.unhide` (which outputs `⌜A ⊆ E ∧ Disjoint ownedEx A⌝` with
    ZERO sorries!), proves all debts of `ats` are dead via `IslandsEx.storedEx_dead`, shrinks `w.hid`,
    runs `hunbind` (e.g. `ownO_unbind_ex` with `HiddenHalf (E \ A)` and `openable`!), and binds fresh
    `γs ↦ ats` into `Γ.extend γs []`, keeping `F`. -/
theorem clGo_unfold_with {γs : List Lifetime} {ats : List CAtom} {Q_in Q_out : tProp GF C}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hfr : ∀ γ ∈ γs, γ ∉ Γ.live)
    (hQ : Stable Q_in) (hP : Stable P)
    (hunbind : ∀ (H' : Finset Atom), Disjoint (ats.map (·.atom)).toFinset H' →
      ([∗list] a ∈ (ats.map (·.atom)).toFinset.toList, Timed.openable a) ∗
        liftI (HiddenHalf (GF := GF) H') ∗
        ([∗list] a ∈ (ats.map (·.atom)).toFinset.toList, liftI (IslandsExTok.ExAtom a)) ∗
        Q_in ⊢ upd (interp := interp) iprop(liftI (HiddenHalf (GF := GF) H') ∗
          ([∗list] a ∈ (ats.map (·.atom)).toFinset.toList, liftI (IslandsExTok.ExAtom a)) ∗ Q_out)) :
    ClGo ι F Γ iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ Q_in ∗ P) ⊢
      |==> (⌜F.Keeps ι { ι with lft := updateList ι.lft γs ats }⌝ ∗
        ClGo { ι with lft := updateList ι.lft γs ats } F (Γ.extend γs []) iprop(Q_out ∗ P)) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    set atms := ats.map (·.atom)
    set A := atms.toFinset
    set S_hid' := killableFix (E \ A) debts w
    set w' := w.setHid ↑S_hid'
    have hkeeps : F.Keeps ι { ι with lft := updateList ι.lft γs ats } := by
      refine ⟨rfl, fun γ hγ => updateList_of_not_mem fun hγm => hfr γ hγm (Γ.frozenLive (hinv.view.iface γ hγ).1),
        updateList_none γs ats⟩
    have hS_sub : S_hid' ⊆ E \ A := killableFix_subset (E \ A) debts w
    have hS_old : ∀ a ∈ S_hid', a ∈ w.hid := fun a ha =>
      hinv.hidEq ▸ ⟨a, killableFix_unfold_subset E A debts w ha, w.le_refl a⟩
    have hS_closed : ∀ a ∈ E \ A, a ∈ w'.hid → a ∈ S_hid' := fun a ha hmem =>
      mem_killableFix_sdiff_of_mem_setHid hinv.view ha hmem
    have hdeb_live : ∀ a ∈ (E \ A) \ S_hid', ∃ s ∈ debts a, s.atom ∉ w.dead := fun a ha => by
      obtain ⟨haS, hanot⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨s, hs, hsd, -⟩ := not_mem_killableFix_exists_debt haS hanot
      exact ⟨s, hs, hsd⟩
    have hnd_step : Cl (interp := interp) w
          iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗
            ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ Q_in ∗ P) ⊢
        ⌜atms.Nodup⌝ ∗
        Cl (interp := interp) w iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          liftI (IslandsI.LiveDebts (GF := GF) w ((E \ A) \ S_hid')) ∗
          ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
          ([∗list] a ∈ atms, liftI (IslandsExTok.ExAtom a)) ∗
          tick (·.setHid S_hid') iprop(
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
            Q_in ∗ P)) := by
      have hm : iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗
            ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ Q_in ∗ P) ⊢
          iprop(⌜atms.Nodup⌝ ∧
            (liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
              liftI (HiddenHalf (GF := GF) E) ∗
              liftI (IslandsI.LiveDebts (GF := GF) w ((E \ A) \ S_hid')) ∗
              ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
              ([∗list] a ∈ atms, liftI (IslandsExTok.ExAtom a)) ∗
              tick (·.setHid S_hid') iprop(
                ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
                ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
                Q_in ∗ P))) := by
        unfold clExRes
        iintro ⟨⟨Htop, HH, HD, HO, #HSt⟩, Hats, HQ, HP⟩
        ihave Has := (bigSepL_map_eq (·.atom) (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) ats).1 $$ Hats
        icases (bigSepL_exAtom_nodup (C := C) atms) $$ Has with ⟨%hnd, Has⟩
        isplit; ipureintro; exact hnd
        ihave HLD := (build_liveDebts (C := C) (Finset.sdiff_subset.trans Finset.sdiff_subset) hdeb_live) $$ HSt
        iframe Htop HH HLD HO Has
        iapply (stable_tick (World.le_setHid · ↑S_hid') (stable_sep (bigSepL_liftI_stable _ _)
          (stable_sep (bigSepL_liftI_nested_stable _ _ _) (stable_sep hQ hP))))
        iframe HD HQ HP; iexact HSt
      exact (IslandsG.cl_mono hm).trans cl_pure_out_core
    refine hnd_step.trans (pure_sep_elim fun hand => ?_)
    have hpermA : Cl (interp := interp) w iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          liftI (IslandsI.LiveDebts (GF := GF) w ((E \ A) \ S_hid')) ∗
          ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
          ([∗list] a ∈ atms, liftI (IslandsExTok.ExAtom a)) ∗
          tick (·.setHid S_hid') iprop(
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
            Q_in ∗ P)) ⊢
        Cl (interp := interp) w iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          liftI (IslandsI.LiveDebts (GF := GF) w ((E \ A) \ S_hid')) ∗
          ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
          ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
          tick (·.setHid S_hid') iprop(
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
            Q_in ∗ P)) :=
      IslandsG.cl_mono (by
        iintro ⟨Htop, HH, HLD, HO, Has, Hrest⟩
        iframe Htop HH HLD HO Hrest
        iapply (bigSepL_list_toFinset_perm (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hand).1
        iexact Has)
    refine bupd_bind (hpermA.trans (IslandsEx.unhide (interp := interp) hS_sub hS_old hS_closed))
      (pure_sep_elim fun ⟨hAsub, hdisj_own⟩ => ?_)
    have hasE : ∀ a ∈ atms, a ∈ E := fun a ha => hAsub (List.mem_toFinset.mpr ha)
    have hprep_deb : Cl (interp := interp) w' iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx ∪ A) F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) (E \ A)) ∗
          ([∗list] x ∈ (ownedEx ∪ A).toList, liftI (IslandsExTok.ExAtom x)) ∗
          ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
          ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
          Q_in ∗ P) ⊢
        Cl (interp := interp) w' iprop(
          ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
          ([∗list] a ∈ atms, liftI (IslandsExTok.ExAtom a)) ∗
          (liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx ∪ A) F.stackUnprot F.stackBase) ∗
            liftI (HiddenHalf (GF := GF) (E \ A)) ∗
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
            Q_in ∗ P)) :=
      IslandsG.cl_mono (by
        iintro ⟨Htop, HH', HOA, HD, HSt, HQ, HP⟩
        icases (bigSepL_finset_union_disj (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hdisj_own).2 $$ HOA with ⟨HO, HA⟩
        iframe HSt Htop HH' HD HO HQ HP
        iapply (bigSepL_list_toFinset_perm (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hand).2
        iexact HA)
    refine (hprep_deb.trans (storedEx_dead_all atms hasE)).trans (pure_sep_elim fun hdeadDebts => ?_)
    have hinv' : ClViewInv (catom ∘ updateList ι.lft γs ats) (Γ.extend γs []) F
        (E \ A) (ownedEx ∪ A) retired D_dead debts hi w' := by
      rw [comp_updateList]
      exact hinv.unfold (by simpa [atms] using hlen) hγnd hand hfr hasE hdeadDebts
    have hA_open : ∀ a ∈ A, a ∉ w'.dead ∧ a ∉ w'.hid := fun a ha => by
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
      have hiγ : i < γs.length := by rw [hlen]; simpa [atms] using hi'
      have hγmem : γs[i] ∈ (Γ.extend γs []).live := by
        rw [(extend_nil_fields Γ γs).1]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hiγ))
      have heq : (catom ∘ updateList ι.lft γs ats) (some γs[i]) = atms[i] := by
        rw [comp_updateList, updateList_getElem (by simpa [atms] using hlen) hγnd hiγ]
      rw [← heq]
      exact ⟨hinv'.view.alive_name hγmem, hinv'.hidEq ▸ hinv'.view.live_not_mem_setHid_killableFix hγmem⟩
    have hstep_unbind : Cl (interp := interp) w' iprop(
          ([∗list] x ∈ E.toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗
          ([∗list] a ∈ atms, liftI (IslandsExTok.ExAtom a)) ∗
          (liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx ∪ A) F.stackUnprot F.stackBase) ∗
            liftI (HiddenHalf (GF := GF) (E \ A)) ∗
            ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
            Q_in ∗ P)) ⊢
        |==> Cl (interp := interp) w' iprop(
          clExRes (GF := GF) (C := C) (interp := interp) F (E \ A) (ownedEx ∪ A) D_dead debts ∗
          Q_out ∗ P) := by
      refine IslandsG.get.trans ((IslandsG.cl_mono ?_).trans IslandsG.run)
      iintro ⟨#Hw', #HSt, Has, Htop, HH', HD, HO, HQ, HP⟩
      have hOps : now (· = w') ⊢@{tProp GF C} ([∗list] a ∈ A.toList, Timed.openable a) := by
        have go : ∀ l : List Atom, (∀ a ∈ l, a ∈ A) → now (· = w') ⊢@{tProp GF C} ([∗list] a ∈ l, Timed.openable a) := by
          intro l hl
          induction l with
          | nil => exact Affine.affine.trans BigSepL.bigSepL_nil.2
          | cons a l ih =>
            iintro #H
            iapply BigSepL.bigSepL_cons.2
            isplitl []
            · unfold Timed.openable
              iapply (now_mono_t (GF := GF) (C := C) (ν := fun v => v = w') fun _ e => e ▸ hA_open a (hl a List.mem_cons_self))
              iexact H
            · iapply (ih fun b hb => hl b (List.mem_cons_of_mem _ hb)); iexact H
        exact go A.toList fun _ ha => Finset.mem_toList.mp ha
      ihave HOp := hOps $$ Hw'
      ihave HA := (bigSepL_list_toFinset_perm (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hand).1 $$ Has
      ihave Hres := hunbind (E \ A) Finset.disjoint_sdiff $$ [HOp HH' HA HQ]
      · iframe HOp HH' HA HQ
      let R_fr : tProp GF C := iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden (ownedEx ∪ A) F.stackUnprot F.stackBase) ∗
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
        ([∗list] x ∈ (E \ A).toList, [∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) ∗ P)
      have hrot : iprop((liftI (HiddenHalf (GF := GF) (E \ A)) ∗
            ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ Q_out) ∗ R_fr) ⊢@{tProp GF C}
          iprop(clExRes (GF := GF) (C := C) (interp := interp) F (E \ A) (ownedEx ∪ A) D_dead debts ∗ Q_out ∗ P) := by
        unfold clExRes R_fr
        iintro ⟨⟨HH', HA, HQo⟩, Htop, HD, HO, HSt', HP⟩
        iframe Htop HH' HD HSt' HQo HP
        iapply (bigSepL_finset_union_disj (fun a => (liftI (IslandsExTok.ExAtom a) : tProp GF C)) hdisj_own).1
        iframe HO HA
      iapply (IslandsG.upd_mono hrot)
      iapply (IslandsG.upd_frame_r (P := iprop(liftI (HiddenHalf (GF := GF) (E \ A)) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ Q_out)) (Q := R_fr))
      unfold R_fr
      iframe Hres Htop HD HO HP
      iapply (bigSepL_persistent_sub (P := fun x =>
          (([∗list] s ∈ (debts x).toList, liftI (IslandsExTok.StoredEx s x)) : tProp GF C))
        (l₁ := E.toList) (l₂ := (E \ A).toList)
        fun x hx => Finset.mem_toList.mpr (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1)
      iexact HSt
    refine hstep_unbind.trans (BIUpdate.mono ?_)
    refine (clGo_intro (ι := { ι with lft := updateList ι.lft γs ats }) (P := iprop(Q_out ∗ P)) hinv').trans ?_
    exact emp_sep.2.trans (sep_mono_left (pure_intro hkeeps))

/-- **Reorg-Unfold** (without an attached `ownCell_at` unbinding step): specialization of `clGo_unfold_with`. -/
theorem clGo_unfold {γs : List Lifetime} {ats : List CAtom}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hfr : ∀ γ ∈ γs, γ ∉ Γ.live) (hP : Stable P) :
    ClGo ι F Γ iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ P) ⊢
      |==> (⌜F.Keeps ι { ι with lft := updateList ι.lft γs ats }⌝ ∗
        ClGo { ι with lft := updateList ι.lft γs ats } F (Γ.extend γs []) P) := by
  have h1 : iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ P) ⊢@{tProp GF C}
      iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ emp ∗ P) := by
    iintro ⟨Ha, HP⟩; iframe Ha HP
  refine (clGo_mono h1).trans ?_
  refine (clGo_unfold_with (Q_in := emp) (Q_out := emp) hlen hγnd hfr stable_emp hP
    (fun _ _ => by iintro ⟨-, HH, HA, -⟩; imodintro; iframe HH HA)).trans ?_
  exact BIUpdate.mono (sep_mono_right (clGo_mono emp_sep.1))

/-! ## Call Bracket (`clGo_openBracket_ex`, `clGo_closeBracket_ex`) -/

/-- Witness data carried from `clGo_openBracket_ex` (or pointer-call bracket entry) to
    `clGo_closeBracket_ex` across a function call. -/
structure CallBracketData {GF : BundledGFunctors.{uG, uG, uG}} {C : Type} [DecidableEq C] [Codes World C]
    [ExCodes World C] [IslandsTok GF C] [IslandsExTok GF] [IslandsTokBind GF C]
    {interp : C → tProp GF C} {X₀ : Type}
    [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] [IslandsEx GF C interp]
    (ι : Interp CAtom) (F : Iface) (Γ : LftCtx) where
  w : World
  hi : Nat
  d_open : Nat
  d_brk : Nat
  fk : IslandsEx.FrameTk (GF := GF) (C := C) (interp := interp)
  E : Finset Atom
  ownedEx : Finset Atom
  retired : Finset Atom
  D_dead : Finset Atom
  debts : Atom → Finset Slot
  H_halves : Finset Atom
  L : List Atom
  inv : ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts hi w
  hhi_do : hi ≤ d_open
  hdo_db : d_open + 1 ≤ d_brk
  hL : ∀ b ∈ L, b < d_brk ∧ b ∉ w.dead ∧ b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d_brk

/-- The callee interface built from a `CallBracketData`. -/
def CallBracketData.calleeIface (bd : CallBracketData (interp := interp) ι F Γ) (Γf : LftCtx) : Iface :=
  ⟨Γf.live, bd.w.below bd.d_brk bd.L, bd.d_brk + 1, bd.E,
    callUnprot (catom ∘ ι.lft) Γ F.level F.unprot bd.w bd.E bd.d_brk,
    bd.d_open + 1, stackUnprot bd.E bd.w bd.d_open, bd.w, killableFix bd.E bd.debts bd.w, bd.debts⟩

/-- The parked callee frame constructed at call entry: combines persistent `DeadEx`s for
    `insert bd.d_brk bd.D_dead` and `IslandsEx.Parked` holding `J_rem`. Zero `End` footprint and `Stable`. -/
def callParked (bd : CallBracketData (interp := interp) ι F Γ) (J_rem : tProp GF C) : tProp GF C :=
  iprop(([∗list] b ∈ (insert bd.d_brk bd.D_dead).toList, liftI (IslandsExTok.DeadEx b)) ∗
    IslandsEx.Parked (GF := GF) (C := C) (interp := interp) bd.fk
      F.stackLevel F.hidden bd.ownedEx F.stackUnprot F.stackBase
      (bd.d_open + 1) bd.E (stackUnprot bd.E bd.w bd.d_open) bd.w
      bd.H_halves bd.w J_rem)

theorem adm_callParked {bd : CallBracketData (interp := interp) ι F Γ} {J_rem : tProp GF C} {F' : Iface} :
    Adm F' (callParked (interp := interp) bd J_rem) :=
  ⟨stable_sep (bigSepL_liftI_stable _ _) (IslandsEx.parked_stable _ _ _ _ _ _ _ _ _ _ _ _ _),
    (sep_mono (bigSepL_liftI_only _ _) parked_fp0).trans only_sep.2⟩

/-- `ReturnsAt ι Γ F Γf ι' F' bd` witnesses that `(ι', F', bd)` is a valid call bracket opened from
    `(ι, Γ, F)` into callee `(ι', Γf, F')`, abstracting all world/view data for L6 call rules. -/
def ReturnsAt (ι : Interp CAtom) (Γ : LftCtx) (F : Iface) (Γf : LftCtx) (ι' : Interp CAtom)
    (F' : Iface) (bd : CallBracketData (interp := interp) ι F Γ) : Prop :=
  ∃ bs : Lifetime → CAtom,
    F' = bd.calleeIface Γf ∧
    ι'.lft = atNaming bs (ι.lft none) Γf.live ∧
    (∀ α ∈ Γf.live, Prot (bd.d_brk + 1)
      (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot bd.w bd.E bd.d_brk) (bs α).atom) ∧
    (∀ c ∈ Γf.constraints, (bd.w.below bd.d_brk bd.L).le (bs c.shorter).atom (bs c.longer).atom)

/-- **Open call bracket (`IslandsEx.open_frame` + `freshDeadEx` for `d_brk` + `cl_below`)**:
    parks `J_rem` and lent `ExHalf`s for concrete `H_halves` (ZERO `ReadyOnLiveX`, ZERO `evFin Zs`!),
    allocates fresh retired bracket atom `d_brk` with `DeadEx d_brk`, constrains `d_brk ≼ L`,
    and enters the callee at `bd.calleeIface Γf`. -/
theorem clGo_openBracket_ex {J_rem : tProp GF C} {L : World → List Atom}
    {H_halves : Finset Atom}
    {bs : World → Nat → Lifetime → CAtom} {mk : World → Nat → Interp CAtom}
    (hP : Stable P) (hPnb : NoBusyT P) (hJrem : Stable J_rem) (hJnb : NoBusyT J_rem)
    (hJbind : IslandsI.BindsSub H_halves J_rem)
    (hfr : Γf.frozen = Γf.live)
    (hL : ∀ w hi E ownedEx retired D_dead debts,
      ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts hi w →
      ∀ b ∈ L w, b < hi ∧ b ∉ w.dead ∧ b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E hi)
    (hmk : ∀ w d, (mk w d).lft = atNaming (bs w d) (ι.lft none) Γf.live)
    (hb : ∀ w d E ownedEx retired D_dead debts,
      ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts d w →
      (∀ b ∈ L w, b < d ∧ b ∉ w.dead ∧ b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d) →
      ∀ α ∈ Γf.live, Prot (d + 1) (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d) (bs w d α).atom ∧
        (bs w d α).atom ∉ (w.below d (L w)).dead)
    (hc : ∀ w d E ownedEx retired D_dead debts,
      ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts d w →
      (∀ b ∈ L w, b < d ∧ b ∉ w.dead ∧ b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d) →
      ∀ c ∈ Γf.constraints, (w.below d (L w)).le (bs w d c.shorter).atom (bs w d c.longer).atom) :
    ClGo ι F Γ iprop(([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) ⊢
      |==> ∃ (bd : CallBracketData (interp := interp) ι F Γ),
        ⌜bd.L = L bd.w ∧ bd.H_halves = H_halves⌝ ∗
        ClGo (mk bd.w bd.d_brk) (bd.calleeIface Γf) Γf
          iprop(P ∗ callParked (interp := interp) bd J_rem) :=
  clGo_elim fun w hi E ownedEx retired D_dead debts hinv => by
    classical
    have hP1 : ∀ d, hi ≤ d → E ⊆ stackUnprot E w d ∧ ∀ x ∈ stackUnprot E w d, x < d + 1 :=
      fun d hd => ⟨hinv.view.hidden_subset_stackUnprot hd, fun _ hx => stackUnprot_lt hx⟩
    have hP2 : ∀ d, hi ≤ d → ∀ x, Islands2.ProtF F.stackLevel F.stackUnprot x →
        Islands2.ProtF (d + 1) (stackUnprot E w d) x := by
      intro d hd x hx
      have hxlt : x < d + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hx.1 hinv.ifaceOk.stackLe) (hinv.view.level.trans hd))
      refine ⟨hxlt, fun hmem => ?_⟩
      rcases (Finset.mem_filter.mp hmem).2 with hxE | ⟨-, hxd, hxh⟩
      · rcases (hinv.view.hiddenOk x hxE).2.2.2 with h1 | h2
        · exact hx.2 (hinv.ifaceOk.stackEntrySub h1)
        · exact absurd (lt_of_lt_of_le hx.1 hinv.ifaceOk.stackLe) (not_lt.mpr h2)
      · exact hinv.stackProtNotHid x hx hxd hxh
    have hP3 : ∀ d, hi ≤ d → ∀ z < F.stackLevel, z ∈ F.stackUnprot → ∀ a ∈ E, z ∉ w.dead → w.le z a →
        ∃ x, (Islands2.ProtF F.stackLevel F.stackUnprot x ∨ x ∈ F.hidden) ∧ F.stackBase.le z x ∧ w.le x a := by
      intro _ _ z hz1 _ a haE hzd hza
      obtain ⟨x, hx, -, hzx, hxa⟩ := hinv.stackReach_ex hz1 hzd haE hza
      exact ⟨x, hx, hzx, hxa⟩
    have hP4 : ∀ d, hi ≤ d → ∀ a ∈ E, a ∉ w.hid →
        ∃ x, Islands2.ProtF (d + 1) (stackUnprot E w d) x ∧ x ∉ w.dead ∧ w.le x a :=
      fun d hd a haE haNotHid => hinv.view.open_frame_unsealed_prot hd hinv.hidEq haE haNotHid
    let P_pass : tProp GF C := iprop(
      ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
      ([∗list] a ∈ E.toList, [∗list] s ∈ (debts a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P)
    have hnb_pass : NoBusyT P_pass :=
      noBusyT_sep (bigSepL_liftI_only _ _) (noBusyT_sep (bigSepL_liftI_nested_only _ _ _) hPnb)
    have hprep_m : iprop(clExRes (GF := GF) (C := C) (interp := interp) F E ownedEx D_dead debts ∗
          ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) ⊢
        iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase) ∗
          liftI (HiddenHalf (GF := GF) E) ∗
          ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
          ([∗list] x ∈ ownedEx.toList, liftI (IslandsExTok.ExAtom x)) ∗
          P_pass ∗ J_rem) := by
      unfold clExRes P_pass
      iintro ⟨⟨Htop, HH, HD, HO, HSt⟩, HHv, HP, HJr⟩
      iframe
    refine bupd_bind ((IslandsG.cl_mono hprep_m).trans
        (IslandsEx.open_frame (interp := interp) hi (stackUnprot E w) hP1 hP2 hP3 hP4 hJrem hnb_pass hJnb hJbind))
      (exists_elim fun d_open => exists_elim fun fk => pure_sep_elim fun ⟨hhi_do, _, _, _⟩ => ?_)
    refine bupd_bind (IslandsEx.freshDeadEx (interp := interp) (Finset.range (d_open + 1)))
      (exists_elim fun d_brk => pure_sep_elim fun ⟨hd_notin, _, _⟩ => ?_)
    have hdo_lt_db : d_open + 1 ≤ d_brk := not_lt.mp fun k => hd_notin (Finset.mem_range.mpr k)
    have hhi_le_db : hi ≤ d_brk := hhi_do.trans (Nat.le_of_succ_le hdo_lt_db)
    have hinv_db : ClViewInv (catom ∘ ι.lft) Γ F E ownedEx retired D_dead debts d_brk w := hinv.raise hhi_le_db
    have hL_db : ∀ b ∈ L w, b < d_brk ∧ b ∉ w.dead ∧
        b ∉ callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d_brk := by
      intro b hb
      obtain ⟨hlt, hal, hnotU⟩ := hL w hi E ownedEx retired D_dead debts hinv b hb
      refine ⟨lt_of_lt_of_le hlt hhi_le_db, hal, fun hmem => hnotU ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), ?_⟩
      rcases (Finset.mem_filter.mp hmem).2 with h1 | ⟨_, h2, h3⟩
      · exact .inl h1
      · exact .inr ⟨Nat.ne_of_lt hlt, h2, h3⟩
    have hL_nh : ∀ b ∈ L w, b ∉ w.hid := hinv_db.view.callAt_L_not_hid hinv.hidEq hL_db
    have hStab_below : Stable iprop(liftI (IslandsExTok.DeadEx d_brk) ∗
        only (fun _ e => ¬ e.supp (W := World) d_brk)
          iprop(liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) (d_open + 1) E ∅ (stackUnprot E w d_open) w) ∗
            liftI (HiddenHalf (GF := GF) E) ∗
            only (fun _ e => ∀ a, e.supp (W := World) a → a < d_open) P_pass ∗
            IslandsEx.Parked fk F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase
              (d_open + 1) E (stackUnprot E w d_open) w H_halves w J_rem)) :=
      stable_sep stable_liftI <| stable_onlyC <|
        stable_sep stable_liftI <| stable_sep stable_liftI <|
          stable_sep (stable_onlyC (stable_sep (bigSepL_liftI_stable _ _)
            (stable_sep (bigSepL_liftI_nested_stable _ _ _) hP)))
            (IslandsEx.parked_stable _ _ _ _ _ _ _ _ _ _ _ _ _)
    refine (cl_below hStab_below d_brk (L w) (fun b hb => ⟨(hL_db b hb).2.1, hL_nh b hb⟩)).trans (BIUpdate.mono ?_)
    let bd : CallBracketData (interp := interp) ι F Γ :=
      ⟨w, hi, d_open, d_brk, fk, E, ownedEx, retired, D_dead, debts, H_halves, L w, hinv, hhi_do, hdo_lt_db, hL_db⟩
    have hd₁ : (w.below d_brk (L w)).dead = w.dead := World.below_dead fun b hb => (hL_db b hb).2.1
    have h0 : (ι.lft none).atom ∈ (w.below d_brk (L w)).dead := by
      rw [hd₁]; exact (hinv_db.view.dead none).mpr (.emptyDead rfl)
    have hinv_cal := hinv.callAt hhi_do hdo_lt_db hL_db hfr h0
      (hb w d_brk E ownedEx retired D_dead debts hinv_db hL_db)
      (hc w d_brk E ownedEx retired D_dead debts hinv_db hL_db)
    change ClViewInv (atNaming (catom ∘ bs w d_brk) (catom (ι.lft none)) Γf.live) _ _ _ _ _ _ _ _ _ at hinv_cal
    rw [← comp_atNaming, ← hmk w d_brk] at hinv_cal
    have hinv_cal' : ClViewInv (catom ∘ (mk w d_brk).lft) Γf (bd.calleeIface Γf) E ∅ ∅ (insert d_brk D_dead) debts
        (d_brk + 1) (w.below d_brk (L w)) := hinv_cal
    have hpost_cal : iprop(liftI (IslandsExTok.DeadEx d_brk) ∗
          only (fun _ e => ¬ e.supp (W := World) d_brk)
            iprop(liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) (d_open + 1) E ∅ (stackUnprot E w d_open) w) ∗
              liftI (HiddenHalf (GF := GF) E) ∗
              only (fun _ e => ∀ a, e.supp (W := World) a → a < d_open) P_pass ∗
              IslandsEx.Parked fk F.stackLevel F.hidden ownedEx F.stackUnprot F.stackBase
                (d_open + 1) E (stackUnprot E w d_open) w H_halves w J_rem)) ⊢
        iprop(clExRes (GF := GF) (C := C) (interp := interp) (bd.calleeIface Γf) E ∅ (insert d_brk D_dead) debts ∗
          P ∗ callParked (interp := interp) bd J_rem) := by
      iintro ⟨#Hd_dead, Hrest⟩
      ihave ⟨Htop, HH, Hpass, Hpk⟩ := (only_elim_t (GF := GF) (C := C) (φ := fun _ e => ¬ e.supp (W := World) d_brk)) $$ Hrest
      ihave Hpass' := (only_elim_t (GF := GF) (C := C) (φ := fun _ e => ∀ a, e.supp (W := World) a → a < d_open)) $$ Hpass
      unfold clExRes callParked CallBracketData.calleeIface P_pass
      icases Hpass' with ⟨#HD, HSt, HP⟩
      ihave #HD' := (bigSepL_persistent_insert (fun b => (liftI (IslandsExTok.DeadEx b) : tProp GF C))) $$ []
      · isplitl []; iexact Hd_dead; iexact HD
      iframe Htop HH HSt HP Hpk
      isplitl []
      · isplitl []
        · iexact HD'
        · simp only [Finset.toList_empty]; iapply BigSepL.bigSepL_nil.2; iempintro
      · iexact HD'
    refine (IslandsG.cl_mono hpost_cal).trans ?_
    refine (clGo_intro (ι := mk w d_brk) (F := bd.calleeIface Γf) hinv_cal').trans ?_
    refine Entails.trans ?_ (exists_intro bd)
    exact emp_sep.2.trans (sep_mono_left (pure_intro ⟨rfl, rfl⟩))

/-- **Close call bracket (`IslandsEx.close_frame` + `ClViewInv.closeAtKeep`)**:
    unparks caller's `ownedEx` and `J_rem`, restores `ExHalf`s for `bd.H_halves`,
    restores `StackTop F.stackLevel F.hidden bd.ownedEx F.stackUnprot F.stackBase`,
    and merges `D_dead' ∪ insert bd.d_brk bd.D_dead`. -/
theorem clGo_closeBracket_ex {J_rem : tProp GF C} {Γ'' : LftCtx} {ι'' : Interp CAtom}
    {bs : Lifetime → CAtom} (bd : CallBracketData (interp := interp) ι F Γ)
    (hJrem : Stable J_rem)
    (hb : ∀ α ∈ Γf.live, Prot (bd.d_brk + 1)
      (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot bd.w bd.E bd.d_brk) (bs α).atom)
    (hc : ∀ c ∈ Γf.constraints, (bd.w.below bd.d_brk bd.L).le (bs c.shorter).atom (bs c.longer).atom)
    (hle : Γ''.Le Γf) (hρ : ∀ α ∈ Γf.live, ι''.lft (some α) = bs α) :
    ClGo ι'' (bd.calleeIface Γf) Γ'' iprop(P ∗ callParked (interp := interp) bd J_rem) ⊢
      |==> ClGo ι F Γ iprop(([∗list] a ∈ bd.H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) :=
  clGo_elim fun w' hi' E' ownedEx' retired' D_dead' debts' hinv' => by
    classical
    have hd₁ : (bd.w.below bd.d_brk bd.L).dead = bd.w.dead :=
      World.below_dead fun b hb' => (bd.hL b hb').2.1
    have hw_w₁ : bd.w ≤ bd.w.below bd.d_brk bd.L := ⟨fun _ _ k => World.le_below k, by rw [hd₁]⟩
    have hw_le_w' : bd.w ≤ w' := hw_w₁.trans hinv'.baseLe
    have hown'_empty : ownedEx' = ∅ := hinv'.view.retAt_ownedEx_empty hle
    have hinv_ret : ClViewInv (catom ∘ ι.lft) Γ F E' bd.ownedEx
        (insert bd.d_brk (bd.retired ∪ retired')) (D_dead' ∪ insert bd.d_brk bd.D_dead) debts' hi' w' :=
      bd.inv.closeAtKeep (a₀ := (ι.lft none).atom) (bs := catom ∘ bs) bd.hhi_do bd.hdo_db bd.hL hb hc hinv' hle
        fun α hα => congrArg Slot.atom (hρ α hα)
    have hprep : Cl (interp := interp) w' iprop(
          clExRes (GF := GF) (C := C) (interp := interp) (bd.calleeIface Γf) E' ownedEx' D_dead' debts' ∗
          P ∗ callParked (interp := interp) bd J_rem) ⊢
        Cl (interp := interp) w' iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := C) (interp := interp) (bd.d_open + 1) bd.E ownedEx'
            (stackUnprot bd.E bd.w bd.d_open) bd.w) ∗
          ([∗list] a ∈ ownedEx'.toList, liftI (IslandsExTok.ExAtom a)) ∗
          (liftI (HiddenHalf (GF := GF) E') ∗
            ([∗list] b ∈ D_dead'.toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] b ∈ (insert bd.d_brk bd.D_dead).toList, liftI (IslandsExTok.DeadEx b)) ∗
            ([∗list] a ∈ E'.toList, [∗list] s ∈ (debts' a).toList, liftI (IslandsExTok.StoredEx s a)) ∗ P) ∗
          IslandsEx.Parked bd.fk F.stackLevel F.hidden bd.ownedEx F.stackUnprot F.stackBase
            (bd.d_open + 1) bd.E (stackUnprot bd.E bd.w bd.d_open) bd.w bd.H_halves bd.w J_rem) :=
      IslandsG.cl_mono (by
        unfold clExRes callParked CallBracketData.calleeIface
        iintro ⟨⟨Htop, HH, HD', HO', HSt⟩, HP, HD_pk, Hpk⟩
        iframe)
    refine hprep.trans <| (IslandsEx.close_frame (interp := interp) hw_le_w' hJrem).trans (BIUpdate.mono ?_)
    refine pure_sep_elim fun _ => (IslandsG.cl_mono ?_).trans (clGo_intro hinv_ret)
    rw [hown'_empty, Finset.union_empty]
    unfold clExRes
    iintro ⟨Htop, HHv, HO, ⟨HH, HD', HD_pk, HSt, HP⟩, HJr⟩
    iframe Htop HH HO HSt HHv HP HJr
    iapply (bigSepL_persistent_union (fun b => (liftI (IslandsExTok.DeadEx b) : tProp GF C)))
    iframe HD' HD_pk

end Core

/-! ## BC's type-level judgements read on the clock -/

section Types

open RawI

variable {GF : BundledGFunctors.{uG, uG, uG}} {Loc : Type} [LocGeom Loc] [DecidableEq Loc]
  {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {s : Subst} {ι ι' : Interp CAtom} {F F' : Iface}
  {Γ Γ' Γf : LftCtx} {Α : Finset Lifetime} {α β : Lifetime}
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF] [IslandsTokBind GF (LCode Loc BCK BC.Shape)]
  {interpL : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
  [IslandsG GF (LCode Loc BCK BC.Shape) interpL] [IslandsEx GF (LCode Loc BCK BC.Shape) interpL]
  {PL : tProp GF (LCode Loc BCK BC.Shape)}

private theorem clGo_leAll {X : Type} {R : X → Prop} {r q : X → LCode Loc BCK BC.Shape}
    (h : ∀ w hi E ownedEx retired debts,
      BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts hi w →
      ∀ x, R x → Codes.le w (r x) (q x)) :
    ClGo (interp := interpL) ι F Γ PL ⊢
      ClGo (interp := interpL) ι F Γ iprop(□ (∀ x, ⌜R x⌝ → leF (r x) (q x)) ∗ PL) :=
  (clGo_now_view (φ := fun w => ∀ x, R x → Codes.le w (r x) (q x)) h).trans <| clGo_mono <| sep_mono_left <|
    intuitionistically_intro <| forall_intro fun x => imp_intro_swap <| pure_elim_left fun hx =>
      (now_mono fun _ k => k x hx).trans (fact_of_stable fun _ _ hv k => Islands2.Laws.le_mono hv k)

/-- BC's subtyping, read on the clock: every subtyping judgement of `Γ` is an order between shares. -/
theorem clGo_subtype (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClGo (interp := interpL) ι F Γ PL ⊢
      ClGo (interp := interpL) ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc),
        ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  clGo_leAll fun w _ _ _ _ _ hv _ hx => ⟨rfl, ts.subtype hx.1 hx.2 ι w (hA.forgetsHf hv.frameOf) (hA.codes w) hv.models⟩

/-- BC's ending of lifetimes in a type, read on the clock. -/
theorem clGo_endLft (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClGo (interp := interpL) ι F Γ PL ⊢
      ClGo (interp := interpL) ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc),
        ⌜Ty.EndLifetimes D Γ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  clGo_leAll fun w _ _ _ _ _ hv _ hx => ⟨rfl, (ts.endLft hx.1 (let ⟨vs, h⟩ := hA.fin; vs.finite_toSet.subset fun a ha => h a ha)
    hx.2 ι w hA.reads (hA.codes w) hv.models).1⟩

/-- BC's endability after ending `Α`, read on the clock: the shares settle their live-existential
    dues once the atoms that end are dead. -/
theorem clGo_endable (ts : TypeSound D) (hA : AgreeI D Δ ι s F) (hno : NoOutliveFrozen Γ Α) :
    ClGo (interp := interpL) ι F Γ PL ⊢
      ClGo (interp := interpL) ι F Γ iprop(□ (∀ (x : Ty × Loc),
        ⌜Ty.Endable D Δ (Γ.kill Α) x.1 ∧ x.1.WellFormed D Δ⌝ →
          settledLiveAfter (ended ι Γ Α) (shareIn ι x.1, x.2)) ∗ PL) :=
  (clGo_now_view (φ := fun w => ∀ x : Ty × Loc, Ty.Endable D Δ (Γ.kill Α) x.1 ∧ x.1.WellFormed D Δ →
      (shareIn ι x.1).SettlesLiveH (killT (ended ι Γ Α) w))
    fun w _ _ _ _ _ hv x hx => by
      have hw : killT (ended ι Γ Α) w = w.kill {x | x ∈ killed (catom ∘ ι.lft) Γ Α} := by
        show w.kill {x | x ∈ (ended ι Γ Α).toList} = _
        congr 1; ext y; simp [mem_ended]
      have hv' := hw ▸ hv.kill hno
      exact ts.endable hx.1 hx.2 ι _ (hA.forgetsHf hv'.frameOf) (hA.codes _) (hA.aliveHf hv'.frameOf)
        hv'.models fun a hd => (hv'.dead a).mp (World.dead_iff.mp hd)).trans <| clGo_mono <| sep_mono_left <|
    intuitionistically_intro <| forall_intro fun x => imp_intro_swap <| pure_elim_left fun hx => now_mono fun _ k => k x hx

theorem endable_kill_subset_of_valid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {H K : Finset Lifetime} (hKH : K ⊆ H) {τ : Ty}
    (hend : Ty.Endable D Δ Γ τ) (hval : τ.ValidLifetimes (Γ.kill H)) :
    Ty.Endable D Δ (Γ.kill K) τ := by
  classical
  have hle : Ctx.Le Γ (Γ.kill K) := Ctx.Le.killSet_self Γ K
  have hdead_iff : ∀ α : Option Lifetime, LftValid (Γ.kill H) α → (LftDead (Γ.kill K) α → LftDead Γ α) := by
    intro α hv hd
    rcases α with _ | δ
    · exact .emptyDead rfl
    · have hδH : δ ∈ (Γ.kill H).live := by simpa [LftValid, LftLiveOpt, LftLive] using hv
      rw [LftCtx.kill, Finset.mem_filter] at hδH
      have hδK : δ ∈ (Γ.kill K).live := by
        rw [LftCtx.kill, Finset.mem_filter]
        exact ⟨hδH.1, fun ⟨α', hα', hl⟩ => hδH.2 ⟨α', hKH hα', hl⟩⟩
      exact (hd.not_live hδK).elim
  induction hend with
  | lit e => exact .lit e
  | var e => exact .var e
  | tuple e _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    exact .tuple rfl fun i hi => ih i hi (hval _ (List.getElem_mem hi))
  | @mutBorrow _ α _ _ e hsub _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    obtain ⟨hαv, -, hτcv⟩ := hval
    have hαv' : LftValid (Γ.kill H) α := by cases α with | none => trivial | some _ => exact hαv
    exact .mutBorrow rfl (fun hd => (hsub (hdead_iff _ hαv' hd)).mono hle) (ih hτcv)
  | shrBorrow e => exact .shrBorrow e
  | @resBorrow _ _ β _ _ e _ hsub ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    obtain ⟨-, hτpv, hβv, -⟩ := hval
    have hβv' : LftValid (Γ.kill H) β := by cases β with | none => trivial | some _ => exact hβv
    exact .resBorrow rfl (ih hτpv) (fun hd => (hsub (hdead_iff _ hβv' hd)).mono hle)
  | mutLoan e _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    exact .mutLoan rfl (ih hval.2)
  | shrLoan e _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    exact .shrLoan rfl (ih hval.2)
  | @resLoan _ α _ _ _ _ e _ _ hsub ih₁ ih₂ =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    obtain ⟨hαv, -, hτcv, -, hτfv⟩ := hval
    have hαv' : LftValid (Γ.kill H) α := by cases α with | none => trivial | some _ => exact hαv
    exact .resLoan rfl (ih₁ hτcv) (ih₂ hτfv) (fun hd => (hsub (hdead_iff _ hαv' hd)).mono hle)
  | box e _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    exact .box rfl (ih hval)
  | bot e => exact .bot e
  | fnPtr e => exact .fnPtr e
  | adtPending e htd hpend hfg =>
    subst e
    refine .adtPending rfl htd ?_ (hfg.mono hle)
    obtain ⟨i, hi, hd⟩ := hpend
    refine ⟨i, hi, ?_⟩
    cases hd with
    | emptyDead he => exact .emptyDead he
    | dead he hnl => exact he ▸ hle.2 _ hnl
  | @adt _ _ _ αs _ e htd hnpend _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    obtain ⟨hαsv, hτsv⟩ := hval
    refine .adt rfl htd (fun ⟨i, hi, hd⟩ => hnpend ⟨i, hi, ?_⟩) fun j hj hf =>
      ih j hj hf (hτsv _ (List.getElem_mem hj))
    have hmem := hαsv _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    have hmem' : LftValid (Γ.kill H) αs[i] := by
      cases h : αs[i] with
      | none => simp [LftValid]
      | some _ => simp only [LftVar.ofOpt, LftVar.toFree?, h] at hmem; exact hmem
    exact hdead_iff _ hmem' hd
  | cons e _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    exact .cons rfl fun k hk => ih k hk (hval _ (List.getElem_mem hk))
  | symbolic e => exact .symbolic e
  | ifThenElse e _ _ ih₀ ih₁ =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    exact .ifThenElse rfl (ih₀ hval.1) (ih₁ hval.2)
  | @variants _ _ _ V e _ ih =>
    subst e
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    refine .variants rfl fun n υs hlu k hk => ih n υs hlu k hk (hval υs ?_ _ (List.getElem_mem hk))
    unfold Variants.lookup at hlu
    cases hget : V[n]? with
    | none => simp [hget] at hlu
    | some o =>
      simp only [hget, Option.join_some] at hlu
      subst hlu
      exact List.mem_of_getElem? hget

/-- For `Reorg.fold`: if `τ` is `Endable D Δ Γ` and `ValidLifetimes (Γ.kill H)` (with isolated `H`),
    then `shareIn ι τ` settles its live-existential dues after killing `{a}` for every
    `a ∈ H.image (ι.lft ∘ some)`. -/
theorem clGo_endable_fold (ts : TypeSound D) (hA : AgreeI D Δ ι s F) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    ClGo (interp := interpL) ι F Γ PL ⊢
      ClGo (interp := interpL) ι F Γ iprop(□ (∀ (x : Ty × Loc) (a : Atom),
        ⌜a ∈ H.image (fun γ => (ι.lft (some γ)).atom) ∧
          Ty.Endable D Δ Γ x.1 ∧ x.1.ValidLifetimes (Γ.kill H) ∧ x.1.WellFormed D Δ⌝ →
          settledLiveAfter {a} (shareIn ι x.1, x.2)) ∗ PL) :=
  (clGo_now_view (φ := fun w => ∀ (x : Ty × Loc) (a : Atom),
      a ∈ H.image (fun γ => (ι.lft (some γ)).atom) ∧
        Ty.Endable D Δ Γ x.1 ∧ x.1.ValidLifetimes (Γ.kill H) ∧ x.1.WellFormed D Δ →
        (shareIn ι x.1).SettlesLiveH (killT {a} w))
    fun w _ _ _ _ _ hv x a ⟨ha, hend, hval, hwf⟩ => by
      obtain ⟨γ, hγH, rfl⟩ := Finset.mem_image.mp ha
      have hno : NoOutliveFrozen Γ {γ} := fun φ hφ => by
        simp only [LftLive, LftCtx.kill, Finset.mem_filter]
        refine ⟨Γ.frozenLive hφ, fun ⟨α', hα', hl⟩ => ?_⟩
        rw [Finset.mem_singleton] at hα'; subst α'
        have e := Option.some.inj (lftLe_isolated_right hnc hl (Γ.frozenLive hφ) hγH rfl)
        exact Finset.notMem_empty γ (hfr ▸ Finset.mem_inter.mpr ⟨hγH, e ▸ hφ⟩)
      have hw : killT {(ι.lft (some γ)).atom} w = w.kill {x | x ∈ killed (catom ∘ ι.lft) Γ {γ}} := by
        show w.kill {x | x ∈ ({(ι.lft (some γ)).atom} : Finset Atom).toList} = _
        congr 1; ext y
        simp only [Finset.toList_singleton, List.mem_singleton, mem_killed, Finset.mem_singleton, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; exact ⟨γ, hH hγH, ⟨γ, rfl, .reflOld rfl⟩, rfl⟩
        · rintro ⟨δ, hδ, ⟨_, rfl, hl⟩, rfl⟩
          have e := Option.some.inj (lftLe_isolated_right hnc hl hδ hγH rfl)
          exact congrArg (fun z => (ι.lft (some z)).atom) e
      have hv' := hw ▸ hv.kill hno
      have hend_γ : Ty.Endable D Δ (Γ.kill {γ}) x.1 :=
        endable_kill_subset_of_valid (Finset.singleton_subset_iff.mpr hγH) hend hval
      exact ts.endable hend_γ hwf ι _ (hA.forgetsHf hv'.frameOf) (hA.codes _) (hA.aliveHf hv'.frameOf)
        hv'.models fun b hd => (hv'.dead b).mp (World.dead_iff.mp hd)).trans <| clGo_mono <| sep_mono_left <|
    intuitionistically_intro <| forall_intro fun x => forall_intro fun a => imp_intro_swap <|
      pure_elim_left fun hx => now_mono fun _ k => k x a hx

/-- Collapsing `α` into `β`: the shares of the context before are below their renaming after. -/
theorem clGo_collapse_le {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α') :
    ClGo (interp := interpL) ι F Γ PL ⊢ ClGo (interp := interpL) ι F Γ iprop(□ (∀ (x : Ty × Loc),
      leF (shareIn ι x.1, x.2) (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2)) ∗ PL) :=
  (clGo_leAll (R := fun _ => True) (r := fun x : Ty × Loc => (shareIn ι x.1, x.2))
    (q := fun x : Ty × Loc => (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2))
    fun w _ _ _ _ _ hv x _ => ⟨rfl, (shareIn_rename_deathEqH (ρ := collapseNaming α β ι.lft) (c := σ) (fun v hvv a => by
      rcases a with _ | z
      · show Worlds.dead v (collapseNaming α β ι.lft none) = Worlds.dead v (ι.lft none)
        rw [collapseNaming_none]
      by_cases e : z = α
      · subst e
        show Worlds.dead v (collapseNaming z β ι.lft (some (σ z))) = Worlds.dead v (ι.lft (some z))
        rw [hmap, collapseNaming_of fun e => e.symm]
        exact Bool.eq_iff_iff.mpr ⟨hv.models.le heq.1 v hvv, hv.models.le heq.2 v hvv⟩
      · show Worlds.dead v (collapseNaming α β ι.lft (some (σ z))) = Worlds.dead v (ι.lft (some z))
        rw [hfix z e, collapseNaming_of fun e' => (e e').elim]) x.1).2⟩).trans <|
    clGo_mono <| sep_mono_left <| intuitionistically_mono (forall_mono fun _ => pure_imp_elim trivial)

/-- BC's moveability read on shares. -/
def MoveSound (D : DeclCtx) [AdtsDecls D] : Prop :=
  ∀ {Δ : TyVarCtx} {τ : Ty}, Ty.Moveable D Δ τ → Sound.MoveSem World CAtom Δ τ

/-- BC's `Ty.Moveable`, read on the clock: the share is complete now. -/
theorem clGo_complete (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {τ : Ty} (hm : Ty.Moveable D Δ τ) :
    ClGo (interp := interpL) ι F Γ PL ⊢
      ClGo (interp := interpL) ι F Γ iprop(completeN (GF := GF) (Loc := Loc) (shareIn ι τ) ∗ PL) :=
  clGo_now_view fun w _ _ _ _ _ hv => (ms hm ι w (fun a ha => hA.move a ha w fun x hx hd => (hv.old x hx).2 hd)
    (World.dead_iff.mpr ((hv.dead none).mpr (.emptyDead rfl)))).complete

/-! ## The agreement of a callee -/

private theorem tyVarCopy_idx {f_d : FunDecl} {a : String} (h : TyVarCopy f_d.tyVarCtx a) :
    ∃ i, ∃ hi : i < f_d.typeVars.length, f_d.varIsCopy i = true ∧ a = f_d.typeVars[i] := by
  simp only [TyVarCopy, FunDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨_, _, _, he⟩ | ⟨i, hi, hm, he⟩ | ⟨_, _, _, he⟩
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)
  · exact ⟨i, hi, hm, (TyVarConstraint.mk.inj he).1⟩
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)

/-- The callee's interpretation `ι.subst σc` agrees with PL's substitution of the call in an interface `F'`. -/
theorem AgreeI.callOf [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    (hfr : ∀ v, FrameOf F'.base F'.level F'.unprot v → FrameOf F.base F.level F.unprot v)
    (hprot : ∀ x, Prot F.level F.unprot x → Prot F'.level F'.unprot x)
    (hprotL : ∀ α ∈ Γ.live, Prot F'.level F'.unprot (ι.lft (some α)).atom)
    (hdd : ∀ v : World, (∀ x, Prot F'.level F'.unprot x → x ∈ F'.base.dead → x ∈ v.dead) →
      ∀ x, Prot F.level F.unprot x → x ∈ F.base.dead → x ∈ v.dead)
    (hn : ∀ v : World, (∀ x, Prot F'.level F'.unprot x → x ∈ F'.base.dead → x ∈ v.dead) →
      (ι.lft none).atom ∈ v.dead)
    (hal : ∀ α ∈ Γ.live, ∀ v, FrameOf F'.base F'.level F'.unprot v → Worlds.dead v (ι.lft (some α)) = false)
    (hmo : ∀ v, FrameOf F'.base F'.level F'.unprot v → Models ι.lft Γ v) :
    AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams αc τs)) (f_d.substParams αp (τs.map (Ty.subst s))) F' := by
  have hmem : ∀ τ ∈ τs, τ.WellFormed D Δ ∧ τ.LiveLifetimes Γ := fun τ hτ => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact ⟨hwf j hj, hlive j hj⟩
  have hin : ∀ a ∈ f_d.typeVars, (f_d.substParams αc τs).tyVars a ∈ τs := fun a ha =>
    callSubst_tyVars_mem hτl ha
  have hget : ∀ i (hi : i < f_d.typeVars.length),
      (ι.subst (f_d.substParams αc τs)).args.ty f_d.typeVars[i] = shareIn ι (τs[i]'(hτl ▸ hi)) := fun i hi => by
    rw [Interp.subst_ty, callSubst_tyVars_get hnd hτl hi]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a v hfv => ?_, fun a ha v hfv => ?_, fun a ha v hdv => ?_,
    fun a => shareIn_solid ι hA.solid _, fun a ha => ?_, fun v => ?_, ⟨f_d.typeVars, fun a ha => ha⟩,
    ReadsOn.subst (AdtsDecls.decls_eq (D := D) ▸ PLDecls.wf) hA.reads
      (let ⟨vs, h⟩ := hA.fin; vs.finite_toSet.subset fun a ha => h a ha) fun b => by
        by_cases hb : b ∈ f_d.typeVars
        · exact .inl (AdtsDecls.decls_eq (D := D) ▸ (hmem _ (hin b hb)).1)
        · exact .inr ⟨b, callSubst_tyVars_not hb⟩,
    fun a b hb v hfv => ?_, fun a b hb => ?_, fun a ha b hb v hfv => ?_, fun a ha => by
      obtain ⟨i, hi, -, rfl⟩ := tyVarForget_idx ha
      exact List.getElem_mem hi, fun b hb => ?_⟩
  · have hw := (hmem _ (hin a ha)).1
    show ι.shapeOf _ = _
    rw [callSubst_tyVars_map (αs := αc) _ hτl ha, Interp.shapeOf, Ty.shape_subst]
    exact shapeSubst_shape_congr _ fun b hb => hA.shape b (allTypeVars_of_wellFormed hw b hb)
  · rw [callSubst_tyVars_map (αs := αc) _ hτl ha]
    exact (hmem _ (hin a ha)).1.subst_ground PLDecls.wf hA.ground
  · have hfv' := hfr v hfv
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨hw, hl⟩ := hmem _ (hin a ha)
      exact Sound.settlesLiveH_shareIn_live PLDecls.wf hw (fun α hα => hal α hα v hfv) (fun b => hA.frameH b v hfv') hl
    · rw [Interp.subst_ty, callSubst_tyVars_not ha, shareIn_var]
      exact hA.frameH a v hfv'
  · obtain ⟨i, hi, hf, rfl⟩ := tyVarForget_idx ha
    rw [hget i hi]
    exact ts.forget (hforget i (hτl ▸ hi) hf) (hwf i (hτl ▸ hi)) ι v
      (hA.forgetsHf (hfr v hfv)) (hA.codes v) (hmo v hfv)
  · obtain ⟨i, hi, hm, rfl⟩ := tyVarMove_idx ha
    rw [hget i hi]
    exact ms (hmove i (hτl ▸ hi) hm) ι v (fun b hb => hA.move b hb v (hdd v hdv)) (World.dead_iff.2 (hn v hdv))
  · obtain ⟨i, hi, hc, rfl⟩ := tyVarCopy_idx ha
    rw [hget i hi]
    exact Sound.dup_of_copyable (A := CAtom) PLDecls.wf (hcopy i (hτl ▸ hi) hc) (hwf i (hτl ▸ hi)).formed hA.copy
  · obtain ⟨vs, hvs⟩ := hA.fin
    refine CodesOk.subst (AdtsDecls.decls_eq (D := D) ▸ PLDecls.wf) (hA.codes v) hvs fun b => ?_
    by_cases hb : b ∈ f_d.typeVars
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hin b hb)
      exact .inl ⟨AdtsDecls.decls_eq (D := D) ▸ (hmem _ (hin b hb)).1, e ▸ hsy j hj,
        fun hn => Ty.slots_live _ (hmem _ (hin b hb)).2 none hn⟩
    · exact .inr ⟨b, callSubst_tyVars_not hb⟩
  · have hfv' := hfr v hfv
    simp only [Interp.subst_codeAtoms] at hb
    refine Ty.atomsIn_forall (P := fun b => Worlds.dead v b = false) _ (fun x hx => ?_)
      (fun c _ b hb => hA.codeLive c b hb v hfv') b hb
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨-, hl⟩ := hmem _ (hin a ha)
      rw [← Ty.slots_resolveIte_eq_resolve] at hx
      have hlx := Ty.slots_live _ (Ty.LiveLifetimes.resolveIte ι.sym hl) x hx
      rcases x with _ | α
      · exact absurd hlx (by simp [LftLiveOpt])
      · exact hal α hlx v hfv
    · rw [callSubst_tyVars_not ha] at hx; simp [Ty.resolve, Ty.slots] at hx
  · simp only [Interp.subst_codeAtoms] at hb
    refine Ty.atomsIn_forall (P := fun b => Prot F'.level F'.unprot b.atom) _ (fun x hx => ?_)
      (fun c _ b hb => hprot _ (hA.codeProt c b hb)) b hb
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨-, hl⟩ := hmem _ (hin a ha)
      rw [← Ty.slots_resolveIte_eq_resolve] at hx
      have hlx := Ty.slots_live _ (Ty.LiveLifetimes.resolveIte ι.sym hl) x hx
      rcases x with _ | α
      · exact absurd hlx (by simp [LftLiveOpt])
      · exact hprotL α hlx
    · rw [callSubst_tyVars_not ha] at hx; simp [Ty.resolve, Ty.slots] at hx
  · have hfv' := hfr v hfv
    obtain ⟨i, hi, hc, rfl⟩ := tyVarCopy_idx ha
    rw [hget i hi] at hb
    have hj : i < τs.length := hτl ▸ hi
    rcases RawI.copyRd_of_step (fun _ hx => RawI.good_step PLDecls.wf hx) hb
      (.top (hcopy i hj hc) (Ty.LiveLifetimes.allValid _ (hlive i hj)) (hwf i hj).formed) with ⟨α, hα, rfl⟩ | ⟨c, hc', hr⟩
    · exact hal α hα v hfv
    · exact hA.copyRd c hc' b hr v hfv'
  · have hbv : b ∈ f_d.typeVars := by simpa [FunDecl.tyVarCtx, TyVarCtx.names] using hb
    obtain ⟨T, hT⟩ : ∃ T, (f_d.substParams αc τs).tyVars b = T := ⟨_, rfl⟩
    have hTm : T ∈ τs := hT ▸ hin b hbv
    obtain ⟨hTw, hTl⟩ := hmem T hTm
    obtain ⟨j₀, hj₀, hTj⟩ := List.getElem_of_mem hTm
    have hTs : T.symbolicIds = ∅ := hTj ▸ hsy j₀ hj₀
    have hidx : ∀ i (hi : i < f_d.typeVars.length), b = f_d.typeVars[i] → T = τs[i]'(hτl ▸ hi) :=
      fun i hi e => by rw [← hT, e, callSubst_tyVars_get hnd hτl hi]
    have hDA : Adts.decls = D := AdtsDecls.decls_eq
    have hD : D.WellFormed := PLDecls.wf
    have hDw : Adts.decls.WellFormed := hDA ▸ hD
    obtain ⟨vs, hvs⟩ := hA.fin
    have hTvΔ : ∀ a ∈ T.allTypeVars.toList, a ∈ Δ.names := fun a ha =>
      allTypeVars_of_wellFormed hTw a (Finset.mem_toList.1 ha)
    obtain ⟨θ, R, G, ρ, P⟩ := Packed.exists (D := D) (Δ := Δ) (ι := ι)
      (S := fun v => FrameOf F.base F.level F.unprot v)
      T.allTypeVars.toList (Finset.nodup_toList _) (fun a ha => hA.readOk a (hTvΔ a ha)) (T.fullLifetimes ∪ Γ.live)
    have hTvs : ∀ a ∈ T.allTypeVars.toList, a ∈ vs := fun a ha => hvs a (hTvΔ a ha)
    have hUv : ∀ a ∈ T.allTypeVars, a ∈ T.allTypeVars.toList := fun a ha => Finset.mem_toList.2 ha
    have hUX : ∀ x ∈ T.fullLifetimes, x ∈ T.fullLifetimes ∪ Γ.live := fun x hx => Finset.mem_union_left _ hx
    have hΓX : ∀ x ∈ Γ.live, x ∈ T.fullLifetimes ∪ Γ.live := fun x hx => Finset.mem_union_right _ hx
    have hcode := P.code hTvs hUv hUX hTs
    have hTwA : T.WellFormed Adts.decls Δ := hDA ▸ hTw
    simp only [Interp.subst_codeSk, Interp.subst_codeAtoms, Interp.subst_ty, hT]
    refine ⟨_, ρ, LftCtx.unionOn Γ G T.allTypeVars.toList,
      ⟨P.wellFormed hDw hTwA hvs, hcode.1, hcode.2, P.h0, P.share hDw hTvs hvs hTwA hUv hUX hTs,
        (P.subst_sym T hTs).1⟩, (P.subst_sym T hTs).2 _, P.noneSlot hUX fun h => Ty.slots_live _ hTl none h,
      P.live hTvs hΓX hTl hUv hTs, P.models hΓX (fun v hv => hfr v hv) (fun v hv => ⟨hmo v hv, fun x hx => hal x hx v hv⟩),
      fun hm => ?_, fun hc => ?_, fun hf => ?_⟩
    · obtain ⟨i, hi, hmv, e⟩ := tyVarMove_idx hm
      have e' := hidx i hi e
      exact P.move hvs (e' ▸ hmove i (hτl ▸ hi) hmv) hTw hUX
    · obtain ⟨i, hi, hcv, e⟩ := tyVarCopy_idx hc
      have e' := hidx i hi e
      exact P.copy hvs (e' ▸ hcopy i (hτl ▸ hi) hcv) hTw hUX
    · obtain ⟨i, hi, hfv, e⟩ := tyVarForget_idx hf
      have e' := hidx i hi e
      exact P.forget hD hDA hvs P.leExcept hΓX hA.forgetNames
        (fun a ha hfa => P.forget_union hD hDA hΓX ha hfa) (e' ▸ hforget i (hτl ▸ hi) hfv) hTw

/-- The type arguments agree in every interface whose frames are frames of `F` and whose protected
    atoms include those of `F`. -/
theorem AgreeI.mono {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} (hA : AgreeI D Δ ι σ F)
    (hfr : ∀ v, FrameOf F'.base F'.level F'.unprot v → FrameOf F.base F.level F.unprot v)
    (hprot : ∀ x, Prot F.level F.unprot x → Prot F'.level F'.unprot x)
    (hdd : ∀ v : World, (∀ x, Prot F'.level F'.unprot x → x ∈ F'.base.dead → x ∈ v.dead) →
      ∀ x, Prot F.level F.unprot x → x ∈ F.base.dead → x ∈ v.dead) :
    AgreeI D Δ ι σ F' :=
  ⟨hA.shape, hA.ground, fun a v h => hA.frameH a v (hfr v h), fun a ha v h => hA.forgetH a ha v (hfr v h),
    fun a ha v h => hA.move a ha v (hdd v h), hA.solid, hA.copy, hA.codes,
    hA.fin, hA.reads, fun a b hb v hv => hA.codeLive a b hb v (hfr v hv),
    fun a b hb => hprot _ (hA.codeProt a b hb),
    fun a ha b hb v hv => hA.copyRd a ha b hb v (hfr v hv), hA.forgetNames, fun a ha => by
      obtain ⟨τ, ρ, Γa, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hA.readOk a ha
      exact ⟨τ, ρ, Γa, h₁, h₂, h₃, h₄, fun v hv => h₅ v (hfr v hv), h₆⟩⟩

/-- The callee's type arguments agree in the bracket interface of a call at atoms (`callUnprot`). -/
theorem AgreeI.callAt [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {w wb : World} {d sl : Nat} {E ownedEx retired su sf : Finset Atom} {debts sd : Atom → Finset Slot} {L : List Atom}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts d w)
    (hL : ∀ b ∈ L, b ∉ w.dead) :
    AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams αc τs)) (f_d.substParams αp (τs.map (Ty.subst s)))
      ⟨Γf.live, w.below d L, d + 1, E, callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d, sl, su, wb, sf, sd⟩ := by
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead hL
  refine hA.callOf ts ms hnd hτl hlive hwf hmove hforget hcopy hsy
    (fun v hfv => hv.frameOf_call hL hfv)
    (fun _ hx => hv.prot_callUnprot_of_prot hx)
    (fun α hα => hv.seen_prot_callUnprot (.inr ⟨α, hα, rfl⟩))
    (fun v hdv x hx hd => hdv x (hv.prot_callUnprot_of_prot hx) (by show x ∈ (w.below d L).dead; rw [hd₁]; exact (hv.old x hx).2 hd))
    (fun v hdv => hdv _ (hv.dead_prot_callUnprot ((hv.dead none).mpr (.emptyDead rfl)))
      (by show (ι.lft none).atom ∈ (w.below d L).dead; rw [hd₁]; exact (hv.dead none).mpr (.emptyDead rfl)))
    (fun α hα v hfv => (hv.models_of_frameOf_call hL hfv).1 α hα)
    (fun v hfv => (hv.models_of_frameOf_call hL hfv).2)

/-- The callee's type arguments agree in the bracket interface of a call at atoms, read through a naming `ρ'` that
    models a context `Γ'` on the frames of the bracket, its live lifetimes alive and protected there. -/
theorem AgreeI.callAtOf [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} {ρ' : Option Lifetime → CAtom} {Γ' : LftCtx}
    (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ' τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ' ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {w wb : World} {d sl : Nat} {E ownedEx retired su sf : Finset Atom} {debts sd : Atom → Finset Slot} {L : List Atom}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F.hidden F.unprot E ownedEx retired debts d w)
    (hL : ∀ b ∈ L, b ∉ w.dead) (h0 : ρ' none = ι.lft none)
    (hprotL : ∀ α ∈ Γ'.live, Prot (d + 1) (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d) (ρ' (some α)).atom)
    (hal : ∀ α ∈ Γ'.live, ∀ v, FrameOf (w.below d L) (d + 1)
      (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d) v → Worlds.dead v (ρ' (some α)) = false)
    (hmo : ∀ v, FrameOf (w.below d L) (d + 1)
      (callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d) v → Models ρ' Γ' v) :
    AgreeI D f_d.tyVarCtx ({ ι with lft := ρ' }.subst (f_d.substParams αc τs))
      (f_d.substParams αp (τs.map (Ty.subst s)))
      ⟨Γf.live, w.below d L, d + 1, E, callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d, sl, su, wb, sf, sd⟩ := by
  have hA' : AgreeI D Δ { ι with lft := ρ' } s F := AgreeI.args_congr (ι₁ := ι) (ι₂ := { ι with lft := ρ' }) rfl h0.symm hA
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead hL
  refine hA'.callOf (F' := ⟨Γf.live, w.below d L, d + 1, E,
      callUnprot (catom ∘ ι.lft) Γ F.level F.unprot w E d, sl, su, wb, sf, sd⟩) ts ms hnd hτl hlive hwf hmove hforget hcopy hsy
    (fun v hfv => hv.frameOf_call hL hfv)
    (fun _ hx => hv.prot_callUnprot_of_prot hx)
    hprotL
    (fun v hdv x hx hd => hdv x (hv.prot_callUnprot_of_prot hx)
      (by show x ∈ (w.below d L).dead; rw [hd₁]; exact (hv.old x hx).2 hd))
    (fun v hdv => hdv _ (by dsimp only; rw [h0]; exact hv.dead_prot_callUnprot ((hv.dead none).mpr (.emptyDead rfl)))
      (by show (ρ' none).atom ∈ (w.below d L).dead; rw [hd₁, h0]; exact (hv.dead none).mpr (.emptyDead rfl)))
    hal hmo

/-- Direct-call agreement from `ReturnsAt` (world/view-free for L6). -/
theorem AgreeI.callAt_of_returnsAt [PLDecls D] (ts : TypeSound D) (ms : MoveSound D)
    (hA : AgreeI D Δ ι s F) {f_d : FunDecl} {αc αp : List (Option Lifetime)} {τs : List Ty}
    (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {bd : CallBracketData (interp := interpL) ι F Γ}
    (hr : ReturnsAt (interp := interpL) ι Γ F Γf ι' F' bd) :
    AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams αc τs)) (f_d.substParams αp (τs.map (Ty.subst s))) F' := by
  obtain ⟨_, rfl, _, _, _⟩ := hr
  have hv_db := bd.inv.view.raise (bd.hhi_do.trans (Nat.le_of_succ_le bd.hdo_db))
  exact hA.callAt ts ms hnd hτl hlive hwf hmove hforget hcopy hsy hv_db (fun b hb => (bd.hL b hb).2.1)

end Types

/-! ## The clock with the reader's token hidden (`ClG`) -/

section Reading

open RawI

variable {GF : BundledGFunctors.{uG, uG, uG}} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc K B)]
  {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] [IslandsEx GF (LCode Loc K B) interpR]
  {ι ι' : Interp CAtom} {F F' : Iface} {Γ Γ' Γf : LftCtx} {P Q J : tProp GF (LCode Loc K B)}
  {R : IProp GF} {Α : Finset Lifetime} {α β : Lifetime}

/-- The clock of the judgements: the reader's token `RdI` is in the registry, hidden. -/
def ClG (ι : Interp CAtom) (F : Iface) (Γ : LftCtx) (P : tProp GF (LCode Loc K B)) : IProp GF :=
  ClGo (interp := interpR) ι F Γ iprop(RdI ∗ P)

theorem clG_open : ClG (interpR := interpR) ι F Γ P ⊣⊢ ClGo ι F Γ iprop(RdI ∗ P) := .rfl

theorem clG_mono (h : P ⊢ Q) : ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ Q := clGo_mono (sep_mono_right h)

theorem clG_run : ClG ι F Γ (upd (interp := interpR) P) ⊢ |==> ClG ι F Γ P :=
  (clGo_mono (sep_comm.1.trans (IslandsG.upd_frame_r.trans (IslandsG.upd_mono sep_comm.1)))).trans clGo_run

theorem clG_embed : ClG (interpR := interpR) ι F Γ iprop(liftI R ∗ P) ⊣⊢ R ∗ ClG ι F Γ P :=
  ⟨(clGo_mono sep_left_comm.1).trans clGo_embed.1, clGo_embed.2.trans (clGo_mono sep_left_comm.1)⟩

theorem clG_existsU (hE : ClExists GF (LCode Loc K B) interpR) {X : Type uG} {P : X → tProp GF (LCode Loc K B)} :
    ClG (interpR := interpR) ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClG ι F Γ (P x) :=
  (clGo_mono sep_exists_left.1).trans (clGo_existsU hE)

theorem clG_exists (hE : ClExists GF (LCode Loc K B) interpR) {X : Type} {P : X → tProp GF (LCode Loc K B)} :
    ClG (interpR := interpR) ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClG ι F Γ (P x) :=
  (clGo_mono sep_exists_left.1).trans (clGo_exists hE)

private theorem clG_front {A : tProp GF (LCode Loc K B)}
    (h : ClGo (interp := interpR) ι F Γ iprop(RdI ∗ P) ⊢ ClGo ι F Γ iprop(A ∗ (RdI ∗ P))) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(A ∗ P) :=
  h.trans (clGo_mono sep_left_comm.1)

theorem clG_alive (hα : LftLive Γ α) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.alive (ι.lft (some α)).atom ∗ P) := clG_front (clGo_alive hα)

theorem clG_openable (hα : LftLive Γ α) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.openable (ι.lft (some α)).atom ∗ P) :=
  clG_front (clGo_openable hα)

theorem clG_openable_all :
    ClG (interpR := interpR) ι F Γ P ⊢
      ClG ι F Γ iprop(□ (∀ a : CAtom, ⌜∃ α ∈ Γ.live, a = ι.lft (some α)⌝ → Timed.openable a.atom) ∗ P) :=
  clG_front clGo_openable_all

theorem clG_openable_opt :
    ClG (interpR := interpR) ι F Γ P ⊢
      ClG ι F Γ iprop(□ (∀ a : Option Lifetime, ⌜LftLiveOpt Γ a⌝ → Timed.openable (ι.lft a).atom) ∗ P) :=
  clG_front clGo_openable_opt

theorem clG_lives : ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Lives ι Γ ∗ P) := clG_front clGo_lives

theorem clG_dead {a : Option Lifetime} (ha : LftDead Γ a) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.dead (ι.lft a).atom ∗ P) := clG_front (clGo_dead ha)

theorem clG_incl {b : Option Lifetime} (hα : LftLive Γ α) (hl : LftLe Γ (some α) b) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.incl (ι.lft (some α)).atom (ι.lft b).atom ∗ P) :=
  clG_front (clGo_incl hα hl)

theorem clG_equiv (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) : ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ' P :=
  clGo_equiv h₁ h₂

/-- The clock of `main`: the registry starts with the initial existential tokens and `RdI`. -/
theorem clG_start (hl : Γ.live = ∅) (hι : ∀ a, (ι.lft a).atom = 0) :
    Cl (interp := interpR) startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := LCode Loc K B) (interp := interpR) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗
      liftI (IslandsExTok.DeadEx 0) ∗ RdI ∗ P) ⊢ ClG (interpR := interpR) ι Iface.top Γ P :=
  clGo_start hl hι

/-- Zero-footprint witness for the reader's token `IslandsIdxTok0.RdI n` (satisfied in 1 line by
    `only_liftI` in `ModelLdInst.islandsIdxTok0LR`, where `RdI n = liftI ...`). -/
class RdIEmpty (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C]
    [IslandsTok GF C] [IslandsIdxTok0 GF C] : Prop where
  rdI_empty (n : Nat) :
    IslandsIdxTok0.RdI (GF := GF) (C := C) n ⊢ only (fun _ _ => False) (IslandsIdxTok0.RdI n)

theorem rdI_fp0 [RdIEmpty GF (LCode Loc K B)] :
    RdI (GF := GF) (Loc := Loc) (K := K) (B := B) ⊢
      only (fun _ _ => False) (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  unfold RdI
  exact exists_elim fun n => (RdIEmpty.rdI_empty n).trans (only_mono (exists_intro n))

theorem rdI_noBusyT : NoBusyT (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  unfold RdI
  exact exists_elim fun n => (IslandsIdxTok0.rdI_nobusy n).trans (only_mono (exists_intro n))

theorem rdI_bindsSub [RdIEmpty GF (LCode Loc K B)] {H' : Finset Atom} :
    IslandsI.BindsSub H' (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) :=
  only_zero_bindsSub rdI_fp0

theorem rdI_readyOrSealedAt [RdIEmpty GF (LCode Loc K B)] {step F' : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))} {S : Finset Atom} :
    tick F' (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) ⊢
      IslandsI.readyOrSealedAt step Zs S (tick F' RdI) :=
  only_zero_readyOrSealedAt (C := LCode Loc K B) rdI_fp0

/-- `clG_endJX_gen`: `ClG`-level wrapper around `clGo_endJX_gen`. -/
theorem clG_endJX_gen [RdIEmpty GF (LCode Loc K B)] (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J)
    (hReady : ∀ (S D_dead A_new : Finset Atom),
      now (fun v =>
        (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ (killT (ended ι Γ Α) v).dead →
          ¬ (killT (ended ι Γ Α) v).le x a) ∧
        (∀ γ ∈ (Γ.kill Α).live, ∀ a ∈ S, ¬ (killT (ended ι Γ Α) v).le (ι.lft (some γ)).atom a) ∧
        (∀ a ∈ S, a ∉ (killT (ended ι Γ Α) v).dead) ∧
        (∀ b, b ∈ (killT (ended ι Γ Α) v).dead → b ∈ D_dead ∪ A_new) ∧
        FrameOf F.base F.level F.unprot (killT (ended ι Γ Α) v) ∧
        FromBC.Models ι.lft (Γ.kill Α) (killT (ended ι Γ Α) v) ∧
        (∀ b, (ι.lft b).atom ∈ (killT (ended ι Γ Α) v).dead ↔ LftDead (Γ.kill Α) b)) ∗
      ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
      ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗ P ⊢
        ∃ Zs,
          ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
          ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
          evFin Zs ∗
          only (fun v e => Islands2.ReadyOnLiveX (finOf Zs) (Islands.IWorld.dead v)
            (killT (ended ι Γ Α) v) (Islands.Newly v (killT (ended ι Γ Α) v)) e)
            (IslandsI.readyOrSealedAt (killT (ended ι Γ Α)) Zs S
              (tick (fun v => (killT (ended ι Γ Α) v).setHid S) P))) :
    ClG (interpR := interpR) ι F Γ iprop(P ∗ J) ⊢
      |==> ClG (interpR := interpR) ι F (Γ.kill Α) iprop(P ∗ J) := by
  unfold ClG
  refine (clGo_mono sep_assoc.2).trans ?_
  refine (clGo_endJX_gen (P := iprop(RdI ∗ P)) hno hJ fun S D_dead A_new => ?_).trans
    (BIUpdate.mono (clGo_mono sep_assoc.1))
  iintro ⟨#HN, HD, HA, HRd, HP⟩
  ihave ⟨%Zs, HD, HA, HZ, HP'⟩ := hReady S D_dead A_new $$ [HD HA HP]
  · isplitl []; iexact HN; iframe HD HA HP
  iexists Zs
  iframe HD HA HZ
  let φ : World → Islands2.End (LCode Loc K B) → Prop := fun v e =>
    Islands2.ReadyOnLiveX (finOf Zs) (Islands.IWorld.dead v)
      (killT (ended ι Γ Α) v) (Islands.Newly v (killT (ended ι Γ Α) v)) e
  let F_t : World → World := fun v => (killT (ended ι Γ Α) v).setHid S
  have hFinfl : ∀ v, v ≤ F_t v := fun v => (killT_infl (ended ι Γ Α) v).trans (World.le_setHid _ _)
  have hRd : (RdI : tProp GF (LCode Loc K B)) ⊢
      only φ (IslandsI.readyOrSealedAt (killT (ended ι Γ Α)) Zs S (tick F_t RdI)) :=
    only_readyOrSealedAt_of_both
      ((rdI_fp0.trans (only_imp fun _ _ k => k.elim)).trans (only_mono (stable_tick hFinfl rdI_stable)))
      ((stable_tick hFinfl rdI_stable).trans rdI_readyOrSealedAt)
  ihave HRd' := hRd $$ HRd
  have hcomb : iprop(only φ (IslandsI.readyOrSealedAt (killT (ended ι Γ Α)) Zs S (tick F_t RdI)) ∗
      only φ (IslandsI.readyOrSealedAt (killT (ended ι Γ Α)) Zs S (tick F_t P))) ⊢@{tProp GF (LCode Loc K B)}
      only φ (IslandsI.readyOrSealedAt (killT (ended ι Γ Α)) Zs S (tick F_t iprop(RdI ∗ P))) :=
    only_sep.2.trans (only_mono (IslandsI.readyOrSealedAt_sep.trans
      (fun v f => and_intro (and_elim_l.trans (tick_sep.2 v f)) and_elim_r)))
  iapply hcomb
  iframe HRd' HP'

theorem clG_freshK (hα : α ∉ Γ) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ∃ a, ⌜F.Keeps ι { ι with lft := Function.update ι.lft (some α) a }⌝ ∗
      ClG { ι with lft := Function.update ι.lft (some α) a } F (Γ.addLive α) P :=
  clGo_freshK hα

theorem clG_constrainS (hα : LftLive Γ α) (hβ : LftLive Γ β) (hP : Stable P) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ClG ι F (Γ.addConstraint ⟨α, β⟩ hα hβ) P :=
  clGo_constrainS hα hβ (stable_sep rdI_stable hP)

theorem clG_enter {Γ₂ : LftCtx} (hle : Γ.Le Γ₂) (hP : Stable P) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ClG ι F Γ₂ P :=
  clGo_enter hle (stable_sep rdI_stable hP)

theorem clG_collapseK {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfr : α ∉ Γ.frozen) (hfix : ∀ α' ≠ α, σ α' = α') :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> (⌜F.Keeps ι { ι with lft := collapseNaming α β ι.lft }⌝ ∗
      ClG { ι with lft := collapseNaming α β ι.lft } F (Γ.substLifetimes σ) P) :=
  clGo_collapseK hmap heq hfr hfix

theorem clG_eliminateK (hfr : α ∉ Γ.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ (some β) (some γ) → LftLe (Γ.remove α) (some β) (some γ)) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> (⌜F.Keeps ι { ι with lft := elimNaming α ι.lft }⌝ ∗
      ClG { ι with lft := elimNaming α ι.lft } F (Γ.remove α) P) :=
  clGo_eliminateK hfr hcons

theorem clG_substK {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    ClG (interpR := interpR) ι F Γ P ⊢ ⌜F.Keeps ι { ι with lft := substNaming σ ι.lft }⌝ ∗
      ClG { ι with lft := substNaming σ ι.lft } F (Γ.substLifetimes σ) P :=
  clGo_substK hσ hf

/-- `clG_fold_gen`: `ClG`-level wrapper around `clGo_fold_gen`. -/
theorem clG_fold_gen [RdIEmpty GF (LCode Loc K B)] {γs : List Lifetime} {P_before P_folded P_rest : tProp GF (LCode Loc K B)}
    (hnd : γs.Nodup) (hsub : γs.toFinset ⊆ Γ.live) (hfr : γs.toFinset ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hJ : Adm F J)
    (hpack : ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗ P_before ⊢
      upd (interp := interpR) P_folded)
    (hReady : ∀ (S : Finset Atom),
      now (fun v =>
        (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ v.dead → ¬ v.le x a) ∧
        (∀ γ ∈ (Γ.kill γs.toFinset).live, ∀ a ∈ S, ¬ v.le (hideNaming γs.toFinset ι.lft (some γ)).atom a) ∧
        (∀ a ∈ S, a ∉ v.dead) ∧
        FrameOf F.base F.level F.unprot v ∧
        FromBC.Models (hideNaming γs.toFinset ι.lft) (Γ.kill γs.toFinset) v ∧
        (∀ b, (hideNaming γs.toFinset ι.lft b).atom ∈ v.dead ↔ LftDead (Γ.kill γs.toFinset) b)) ∗
      P_folded ∗ P_rest ⊢
        ∃ Zs, evFin Zs ∗
          IslandsI.readyOrSealed Zs S (tick (·.setHid S) iprop(P_folded ∗ P_rest))) :
    ClG (interpR := interpR) ι F Γ iprop(P_before ∗ P_rest ∗ J) ⊢
      |==> (⌜F.Keeps ι { ι with lft := hideNaming γs.toFinset ι.lft }⌝ ∗
        ClG (interpR := interpR) { ι with lft := hideNaming γs.toFinset ι.lft } F (Γ.kill γs.toFinset)
          iprop(P_folded ∗ P_rest ∗ J)) := by
  have hpack' : ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗ iprop(RdI ∗ P_before) ⊢
      upd (interp := interpR) iprop(RdI ∗ P_folded) := by
    iintro ⟨Hγ, HRd, HPb⟩
    ihave HPf := hpack $$ [Hγ HPb]; · iframe
    iapply (IslandsG.upd_mono (P := iprop(P_folded ∗ RdI)) sep_comm.1)
    iapply (IslandsG.upd_frame_r (P := P_folded) (Q := RdI)); iframe
  have hpre : iprop(RdI ∗ P_before ∗ P_rest ∗ J) ⊢@{tProp GF (LCode Loc K B)}
      iprop((RdI ∗ P_before) ∗ P_rest ∗ J) := by iintro ⟨HRd, HPb, HPr, HJ⟩; iframe
  have hpost : iprop((RdI ∗ P_folded) ∗ P_rest ∗ J) ⊢@{tProp GF (LCode Loc K B)}
      iprop(RdI ∗ P_folded ∗ P_rest ∗ J) := by iintro ⟨⟨HRd, HPf⟩, HPr, HJ⟩; iframe
  unfold ClG
  refine (clGo_mono hpre).trans ?_
  refine (clGo_fold_gen (P_before := iprop(RdI ∗ P_before)) (P_folded := iprop(RdI ∗ P_folded))
    (P_rest := P_rest) hnd hsub hfr hnc hJ hpack' fun S => ?_).trans
    (BIUpdate.mono (sep_mono_right (clGo_mono hpost)))
  iintro ⟨#HN, ⟨HRd, HPf⟩, HPr⟩
  ihave ⟨%Zs, HZ, HPR⟩ := hReady S $$ [HPf HPr]
  · isplitl []; iexact HN; iframe HPf HPr
  iexists Zs
  iframe HZ
  have hRd : (RdI : tProp GF (LCode Loc K B)) ⊢
      IslandsI.readyOrSealed Zs S (tick (·.setHid S) RdI) :=
    (stable_tick (World.le_setHid · ↑S) rdI_stable).trans rdI_readyOrSealedAt
  ihave HRd' := hRd $$ HRd
  have hjoin : iprop(IslandsI.readyOrSealed Zs S (tick (·.setHid S) (RdI (GF := GF) (Loc := Loc) (K := K) (B := B))) ∗
      IslandsI.readyOrSealed Zs S (tick (·.setHid S) iprop(P_folded ∗ P_rest))) ⊢@{tProp GF (LCode Loc K B)}
      IslandsI.readyOrSealed Zs S (tick (·.setHid S) iprop((RdI ∗ P_folded) ∗ P_rest)) :=
    IslandsI.readyOrSealedAt_sep.trans (fun v f => and_intro
      (and_elim_l.trans ((tick_sep.2 v f).trans
        ((sep_assoc (PROP := tProp GF (LCode Loc K B))).2 (v.setHid ↑S) f))) and_elim_r)
  iapply hjoin
  iframe HRd' HPR

/-- `clG_forgetMutBorrow`: `ClG`-level wrapper for `clGo_forgetMutBorrow`. -/
theorem clG_forgetMutBorrow {β : Lifetime} {γs : List Lifetime} {P_before P_final : tProp GF (LCode Loc K B)}
    {P_mid : Slot → LCode Loc K B → LCode Loc K B → tProp GF (LCode Loc K B)}
    (hβ : β ∈ Γ.live) (hnd : γs.Nodup) (hsub : γs.toFinset ⊆ Γ.live)
    (hfr : γs.toFinset ∩ Γ.frozen = ∅) (hβH : β ∉ γs.toFinset)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hpack : ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗ P_before ⊢
      upd (interp := interpR) iprop(∃ (s_b : Slot) (C_packed p_b : LCode Loc K B),
        ⌜s_b.atom = (ι.lft (some β)).atom ∧
          ∀ a ∈ γs.toFinset.image (fun γ => (ι.lft (some γ)).atom), ExCodes.exIn (W := World) C_packed a⌝ ∧
        (IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b)))
    (hmidS : ∀ s_b C_packed p_b, Stable (P_mid s_b C_packed p_b))
    (hinert : ∀ s_b C_packed p_b,
      now (fun u => FromBC.Models ι.lft
          (Γ.extendConstraints (γs.toFinset.image fun γ => (⟨β, γ⟩ : LftConstraint))) u ∧
        (∀ v, u ≤ v → (ι.lft (some β)).atom ∈ v.dead → FromBC.Models ι.lft (Γ.killOpt (some β)) v) ∧
        FrameOf F.base F.level F.unprot u) ∗
      P_mid s_b C_packed p_b ⊢
      iprop(inertX s_b C_packed p_b ∗ P_final)) :
    ClG (interpR := interpR) ι F Γ P_before ⊢
      |==> (⌜F.Keeps ι { ι with lft := hideNaming γs.toFinset ι.lft }⌝ ∗
        ClG (interpR := interpR) { ι with lft := hideNaming γs.toFinset ι.lft } F (Γ.kill γs.toFinset) P_final) := by
  refine clGo_forgetMutBorrow (P_mid := fun s_b C_packed p_b => iprop(RdI ∗ P_mid s_b C_packed p_b))
    hβ hnd hsub hfr hβH hnc ?_ (fun s_b C_packed p_b => stable_sep rdI_stable (hmidS s_b C_packed p_b)) ?_
  · iintro ⟨Hγ, HRd, HPb⟩
    ihave Hpk := hpack $$ [Hγ HPb]; · iframe
    let Q := iprop(∃ (s_b : Slot) (C_packed p_b : LCode Loc K B),
      ⌜s_b.atom = (ι.lft (some β)).atom ∧
        ∀ a ∈ γs.toFinset.image (fun γ => (ι.lft (some γ)).atom), ExCodes.exIn (W := World) C_packed a⌝ ∧
      (IslandsI.Key s_b .edit C_packed p_b ∗ P_mid s_b C_packed p_b))
    have hrot : iprop(Q ∗ RdI) ⊢@{tProp GF (LCode Loc K B)}
        iprop(∃ (s_b : Slot) (C_packed p_b : LCode Loc K B),
          ⌜s_b.atom = (ι.lft (some β)).atom ∧
            ∀ a ∈ γs.toFinset.image (fun γ => (ι.lft (some γ)).atom), ExCodes.exIn (W := World) C_packed a⌝ ∧
          (IslandsI.Key s_b .edit C_packed p_b ∗ RdI ∗ P_mid s_b C_packed p_b)) := by
      iintro ⟨⟨%s_b, %C_packed, %p_b, %hinfo, HK, HM⟩, HRd⟩
      iexists s_b, C_packed, p_b
      isplit; ipureintro; exact hinfo
      iframe
    iapply (IslandsG.upd_mono hrot)
    iapply (IslandsG.upd_frame_r (P := Q) (Q := RdI)); iframe
  · intro s_b C_packed p_b
    iintro ⟨#Hn, HRd, HM⟩
    ihave ⟨Hin, HPf⟩ := hinert s_b C_packed p_b $$ [HM]
    · isplitl []; iexact Hn; iexact HM
    iframe

/-- `clG_unfold_with`: `ClG`-level wrapper for `clGo_unfold_with`. -/
theorem clG_unfold_with {γs : List Lifetime} {ats : List CAtom} {Q_in Q_out : tProp GF (LCode Loc K B)}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hfr : ∀ γ ∈ γs, γ ∉ Γ.live)
    (hQ : Stable Q_in) (hP : Stable P)
    (hunbind : ∀ (H' : Finset Atom), Disjoint (ats.map (·.atom)).toFinset H' →
      ([∗list] a ∈ (ats.map (·.atom)).toFinset.toList, Timed.openable a) ∗
        liftI (HiddenHalf (GF := GF) H') ∗
        ([∗list] a ∈ (ats.map (·.atom)).toFinset.toList, liftI (IslandsExTok.ExAtom a)) ∗
        Q_in ⊢ upd (interp := interpR) iprop(liftI (HiddenHalf (GF := GF) H') ∗
          ([∗list] a ∈ (ats.map (·.atom)).toFinset.toList, liftI (IslandsExTok.ExAtom a)) ∗ Q_out)) :
    ClG (interpR := interpR) ι F Γ iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ Q_in ∗ P) ⊢
      |==> (⌜F.Keeps ι { ι with lft := updateList ι.lft γs ats }⌝ ∗
        ClG (interpR := interpR) { ι with lft := updateList ι.lft γs ats } F (Γ.extend γs []) iprop(Q_out ∗ P)) := by
  have hpre : iprop(RdI ∗ ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ Q_in ∗ P) ⊢@{tProp GF (LCode Loc K B)}
      iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ Q_in ∗ RdI ∗ P) := by
    iintro ⟨HRd, Ha, HQ, HP⟩; iframe
  have hpost : iprop(Q_out ∗ RdI ∗ P) ⊢@{tProp GF (LCode Loc K B)}
      iprop(RdI ∗ Q_out ∗ P) := by iintro ⟨HQ, HRd, HP⟩; iframe
  unfold ClG
  refine (clGo_mono hpre).trans ?_
  exact (clGo_unfold_with (P := iprop(RdI ∗ P)) hlen hγnd hfr hQ (stable_sep rdI_stable hP) hunbind).trans
    (BIUpdate.mono (sep_mono_right (clGo_mono hpost)))

/-- `clG_unfold`: `ClG`-level wrapper for `clGo_unfold`. -/
theorem clG_unfold {γs : List Lifetime} {ats : List CAtom}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hfr : ∀ γ ∈ γs, γ ∉ Γ.live) (hP : Stable P) :
    ClG (interpR := interpR) ι F Γ iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ P) ⊢
      |==> (⌜F.Keeps ι { ι with lft := updateList ι.lft γs ats }⌝ ∗
        ClG (interpR := interpR) { ι with lft := updateList ι.lft γs ats } F (Γ.extend γs []) P) :=
  (clGo_mono sep_left_comm.1).trans (clGo_unfold hlen hγnd hfr (stable_sep rdI_stable hP))

/-- Direct-call bracket entry on `ClG` (`clGo_openBracket_ex` specialized to `L = []` and caller's
    actual lifetimes `act`, taking concrete `H_halves` + `BindsSub H_halves J_rem` with ZERO `ReadyOnLiveX`
    and ZERO `evFin Zs`!). -/
theorem clG_callAtAct {act : Lifetime → Lifetime} {J_rem : tProp GF (LCode Loc K B)}
    {H_halves : Finset Atom}
    (hfr : Γf.frozen = Γf.live) (hact : ∀ α ∈ Γf.live, act α ∈ Γ.live)
    (hc : ∀ c ∈ Γf.constraints, LftLe Γ (some (act c.shorter)) (some (act c.longer)))
    (hι : ι'.lft = atNaming (fun α => ι.lft (some (act α))) (ι.lft none) Γf.live)
    (hP : Stable P) (hPnb : NoBusyT P) (hJrem : Stable J_rem) (hJnb : NoBusyT J_rem)
    (hJbind : IslandsI.BindsSub H_halves J_rem) :
    ClG (interpR := interpR) ι F Γ iprop(
      ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) ⊢
      |==> ∃ (bd : CallBracketData (interp := interpR) ι F Γ) (F' : Iface),
        ⌜ReturnsAt (interp := interpR) ι Γ F Γf ι' F' bd ∧ bd.H_halves = H_halves ∧
          Adm F' (callParked (interp := interpR) bd J_rem)⌝ ∗
        ClG (interpR := interpR) ι' F' Γf
          iprop(P ∗ callParked (interp := interpR) bd J_rem) := by
  have hprep : ClG (interpR := interpR) ι F Γ iprop(
        ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) ⊢
      ClGo (interp := interpR) ι F Γ iprop(
        ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ iprop(RdI ∗ P) ∗ J_rem) :=
    clGo_mono (by iintro ⟨HRd, HHv, HP, HJr⟩; iframe)
  refine hprep.trans ?_
  refine (clGo_openBracket_ex (interp := interpR) (L := fun _ => []) (H_halves := H_halves)
    (bs := fun _ _ α => ι.lft (some (act α))) (mk := fun _ _ => ι')
    (stable_sep rdI_stable hP) (noBusyT_sep rdI_noBusyT hPnb) hJrem hJnb hJbind hfr
    (fun _ _ _ _ _ _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ => hι)
    (fun _ _ _ _ _ _ _ hinv _ α hα => ⟨hinv.view.seen_prot_callUnprot (.inr ⟨act α, hact α hα, rfl⟩),
      hinv.view.alive_name (hact α hα)⟩)
    (fun _ _ _ _ _ _ _ hinv _ c hcm => hinv.view.le_name (hact _ (Γf.liveValid _ hcm).1) (hc c hcm))).trans
    (BIUpdate.mono (exists_mono fun bd => by
      iintro ⟨%⟨hL, hHv'⟩, Hc⟩
      iexists bd.calleeIface Γf
      isplitr
      · ipureintro
        have hv_db := bd.inv.view.raise (bd.hhi_do.trans (Nat.le_of_succ_le bd.hdo_db))
        refine ⟨⟨fun α => ι.lft (some (act α)), rfl, hι,
          fun α hα => hv_db.seen_prot_callUnprot (.inr ⟨act α, hact α hα, rfl⟩),
          fun c hcm => by rw [hL]; exact hv_db.le_name (hact _ (Γf.liveValid _ hcm).1) (hc c hcm)⟩,
          hHv', adm_callParked⟩
      · unfold ClG
        have hpost : iprop((RdI ∗ P) ∗ callParked (interp := interpR) bd J_rem) ⊢@{tProp GF (LCode Loc K B)}
            iprop(RdI ∗ P ∗ callParked (interp := interpR) bd J_rem) := by
          iintro ⟨⟨HRd, HP⟩, Hpk⟩; iframe
        iapply (clGo_mono hpost)
        iexact Hc))

/-- Returning through any call bracket (`ReturnsAt`) on `ClG` (unified for direct and pointer calls). -/
theorem clG_retAt {ι'' : Interp CAtom} {Γ'' : LftCtx}
    {J_rem : tProp GF (LCode Loc K B)} {bd : CallBracketData (interp := interpR) ι F Γ}
    (hr : ReturnsAt (interp := interpR) ι Γ F Γf ι' F' bd)
    (hJrem : Stable J_rem)
    (hle : Γ''.Le Γf) (hρ : ∀ α ∈ Γf.live, ι''.lft (some α) = ι'.lft (some α)) :
    ClG (interpR := interpR) ι'' F' Γ'' iprop(P ∗ callParked (interp := interpR) bd J_rem) ⊢
      |==> ClG (interpR := interpR) ι F Γ iprop(([∗list] a ∈ bd.H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗ P ∗ J_rem) := by
  obtain ⟨bs, rfl, hι', hb, hc⟩ := hr
  have hρ' : ∀ α ∈ Γf.live, ι''.lft (some α) = bs α := fun α hα => by
    rw [hρ α hα, hι', atNaming_of hα]
  refine (clGo_mono sep_assoc.2).trans ?_
  refine (clGo_closeBracket_ex (interp := interpR) (bs := bs) bd hJrem hb hc hle hρ').trans
    (BIUpdate.mono (clGo_mono (by iintro ⟨HHv, ⟨HRd, HP⟩, HJr⟩; iframe)))

end Reading

/-! ## Structural `ReadyOnLiveX` and `readyOrSealedAt` descent for `rawI` / `ownI` -/

section RawReadyOnLive

open RawI

variable {GF : BundledGFunctors.{uG, uG, uG}} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B]
  [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

abbrev readyKillPred (Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B))))
    (A : Finset Atom) : World → Islands2.End (LCode Loc K B) → Prop :=
  fun w e => Islands2.ReadyOnLiveX (finOf Zs) (Islands.IWorld.dead w) (killT A w) (Islands.Newly w (killT A w)) e

private theorem now_only_sep {φ : World → Prop} {ψ : World → Islands2.End (LCode Loc K B) → Prop}
    {P : T} (h : ∀ w, φ w → P w ⊢ Graded.only (ψ w) (P w)) :
    iprop(now φ ∗ P) ⊢@{T} only ψ P :=
  fun w f => by
    refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
    show (iprop(⌜f₁ = ∅ ∧ φ w⌝ ∧ emp) ∗ P w f₂) ⊢ Graded.only (ψ w) (P w) f
    iintro ⟨⟨⟨%hf₁, %hφ⟩, -⟩, HP⟩
    subst hf₁ hf
    rw [Finset.empty_union]
    iapply (h w hφ f₂)
    iexact HP

private theorem only_of_tokT_tick {ψ : World → Islands2.End (LCode Loc K B) → Prop}
    {F : World → World} {e : Islands2.End (LCode Loc K B)} {R : IProp GF} :
    iprop(now (fun w => ψ w e) ∗ tick F (tokT e R)) ⊢@{T} only ψ (tick F (tokT e R)) :=
  now_only_sep fun w hw f => by
    show (tokT e R : T) (F w) f ⊢ Graded.only (ψ w) ((tokT e R : T) (F w)) f
    rw [Graded.only_at]
    unfold tokT lift Graded.tok
    iintro ⟨%hf, HR⟩
    isplit
    · ipureintro; intro e' he'; subst hf; rw [Finset.mem_singleton] at he'; subst he'; exact hw
    · isplit; ipureintro; exact hf; iexact HR

private theorem only_of_keyIn_tick {ψ : World → Islands2.End (LCode Loc K B) → Prop}
    {F : World → World} {B₀ : Finset Atom} {s : Slot} {m : KMode} {c p : LCode Loc K B} :
    iprop(now (fun w => ψ w (keyEnd s m c p)) ∗ tick F (rawKeyIn B₀ s m c p)) ⊢@{T}
      only ψ (tick F (rawKeyIn B₀ s m c p)) := by
  rw [rawKeyIn_eq]; exact only_of_tokT_tick

private theorem only_of_keyOIn_tick {ψ : World → Islands2.End (LCode Loc K B) → Prop}
    {F : World → World} {B₀ : Finset Atom} {s : Slot} {c p : LCode Loc K B} :
    iprop(now (fun w => ψ w (.key s .own c p)) ∗ tick F (rawKeyOIn B₀ s c p)) ⊢@{T}
      only ψ (tick F (rawKeyOIn B₀ s c p)) := by
  rw [rawKeyOIn_eq]; exact only_of_tokT_tick

private theorem only_of_claimIn_tick {ψ : World → Islands2.End (LCode Loc K B) → Prop}
    {F : World → World} {B₀ : Finset Atom} {s : Slot} {p : LCode Loc K B} :
    iprop(now (fun w => ψ w (.claim s p)) ∗ tick F (rawClaimIn B₀ s p)) ⊢@{T}
      only ψ (tick F (rawClaimIn B₀ s p)) := by
  rw [rawClaimIn_eq]; exact only_of_tokT_tick

private theorem only_tick_liftI {ψ : World → Islands2.End (LCode Loc K B) → Prop}
    {F : World → World} {R : IProp GF} :
    tick F (liftI R : T) ⊢@{T} only ψ (tick F (liftI R : T)) := by
  rw [tick_liftI_eq]; exact only_liftI

private theorem only_tick_emp {ψ : World → Islands2.End (LCode Loc K B) → Prop} {F : World → World} :
    tick F (emp : T) ⊢@{T} only ψ (tick F (emp : T)) := by
  rw [tick_emp_eq]; exact only_emp.2

private theorem only_tick_false {ψ : World → Islands2.End (LCode Loc K B) → Prop} {F : World → World} :
    tick F (iprop(False) : T) ⊢@{T} only ψ (tick F (iprop(False) : T)) := by
  rw [tick_pure_eq]; exact false_elim

open Classical in
mutual
/-- Direct structural descent of `ReadyOnLiveX` for `killT A` onto `tick F (rawI_at B₀ σ ℓ)` from
    `Res (finOf Zs) (dead w) (σ, ℓ) R`, `R.SettlesLiveH (killT A w)`, and absence of directly owned
    `.ex` atoms dead at `killT A w`. -/
theorem rawI_at_readyOnLiveX_kill {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))}
    {A : Finset Atom} {F : World → World} :
    ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
      now (fun w => (∀ b ∈ exAtoms σ, b ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σ, ℓ) R ∧
          R.SettlesLiveH (killT A w)) ∗
      tick F (rawI_at (GF := GF) B₀ σ ℓ) ⊢@{T}
        only (readyKillPred Zs A) (tick F (rawI_at (GF := GF) B₀ σ ℓ))
  | _, .val _, _ => sep_elim_right.trans (by rw [rawI_at]; exact only_tick_liftI)
  | _, .empty _, _ => sep_elim_right.trans (by rw [rawI_at]; exact only_tick_liftI)
  | _, .none _, _ => sep_elim_right.trans (by rw [rawI_at]; exact only_tick_emp)
  | _, .fn (.decl _) _ _, _ => sep_elim_right.trans (by rw [rawI_at]; exact only_tick_liftI)
  | _, .fn (.ty _) _ _, _ => sep_elim_right.trans (by rw [rawI_at]; exact only_tick_false)
  | _, .nom _ _ _ _, _ => sep_elim_right.trans (by rw [rawI_at]; exact only_tick_false)
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at_tuple, tick_sep_eq]
    iintro ⟨#HN, Hn, HRs⟩
    ihave Hn' := (only_tick_liftI (ψ := readyKillPred Zs A)) $$ Hn
    have hmon : now (fun w => (∀ b ∈ exAtoms (.tuple σs), b ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.tuple σs, ℓ) R ∧
          R.SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => (∀ b ∈ exAtomsList σs, b ∉ (killT A w).dead) ∧
          ∃ ρs : List (Share CAtom K B), σs.length = ρs.length ∧
            (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
              ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σs[i], Mem.field GF ℓ (0 + i)) ρs[i]) ∧
            ∀ i (hi : i < ρs.length), ρs[i].SettlesLiveH (killT A w)) :=
      now_mono fun w ⟨hnex, R, hR, hs⟩ => by
        obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_tuple hR
        exact ⟨fun b hb => hnex b (by simpa [exAtoms] using hb), ρs, hl.symm,
          fun i hi₁ hi₂ => by rw [Nat.zero_add]; exact hρ i hi₁ hi₂,
          fun i hi π k C' P' hD hEx => hs (.tup i :: π) k C' P' (.tuple (List.getElem?_eq_getElem hi) hD) hEx⟩
    ihave HRs' := (rawsI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σs (Mem.field GF ℓ) 0) $$ [HRs]
    · isplitl []; · iapply hmon; iexact HN
      · iexact HRs
    iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe Hn' HRs'
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at]
    have hmon : now (fun w => (∀ x ∈ exAtoms (.variant b alts), x ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.variant b alts, ℓ) R ∧
          R.SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => (∀ x ∈ exAtomsAlts alts, x ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.variant b alts, ℓ) R ∧
            R.SettlesLiveH (killT A w)) :=
      now_mono fun w ⟨hnex, R, hR, hs⟩ => ⟨fun x hx => hnex x (by simpa [exAtoms] using hx), R, hR, hs⟩
    exact (sep_mono_left hmon).trans (rawAltsI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ alts b ℓ)
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at_ptr, tick_exists_eq]
    iintro ⟨#HN, %ℓ', HR0⟩
    rw [tick_sep_eq, tick_sep_eq, tick_and_eq, tick_pure_eq]
    icases HR0 with ⟨Hp, Htk, %⟨hpin, href⟩, HR⟩
    cases σ with
    | pin x σ₀ =>
      have hx : Mem.addr GF ℓ' = x := (Option.some.inj hpin).symm
      rw [rawI_at, tick_and_eq, tick_pure_eq]
      icases HR with ⟨%haddr, HR₀⟩
      ihave Hp' := (only_tick_liftI (ψ := readyKillPred Zs A)) $$ Hp
      ihave Htk' := (only_affine_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)) $$ Htk
      have hmon : now (fun w => (∀ y ∈ exAtoms (.ptr b (.pin x σ₀)), y ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.ptr b (.pin x σ₀), ℓ) R ∧
            R.SettlesLiveH (killT A w)) ⊢@{T}
          now (fun w => (∀ y ∈ exAtoms σ₀, y ∉ (killT A w).dead) ∧
            ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σ₀, ℓ') R ∧
              R.SettlesLiveH (killT A w)) :=
        now_mono fun w ⟨hnex, R, hR, hs⟩ => by
          obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_ptrAt hx hR
          exact ⟨fun y hy => hnex y (by simpa [exAtoms] using hy), ρ, h',
            fun π k C' P' hD hEx => hs (.ptr :: π) k C' P' (.ptr (.pin hD)) hEx⟩
      ihave HR₀' := (rawI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σ₀ ℓ') $$ [HR₀]
      · isplitl []; · iapply hmon; iexact HN
        · iexact HR₀
      have hwrap : tick F (rawI_at (GF := GF) B₀ σ₀ ℓ') ⊢@{T}
          iprop(⌜(Share.pin x σ₀).pinOf = some (Mem.addr GF ℓ') ∧
            (Leaf.isRef K b = true → (Share.pin x σ₀).RefPointee = true)⌝ ∧
            tick F (rawI_at (GF := GF) B₀ (.pin x σ₀) ℓ')) := by
        rw [rawI_at, tick_and_eq, tick_pure_eq]
        exact and_intro (pure_intro ⟨hpin, href⟩) (and_intro (pure_intro haddr) .rfl)
      iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro ℓ'))
      rw [tick_sep_eq, tick_sep_eq, tick_and_eq, tick_pure_eq]
      iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe Hp'
      iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe Htk'
      iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) hwrap)
      iexact HR₀'
    | _ => cases hpin
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at, tick_and_eq, tick_pure_eq]
    iintro ⟨#HN, %haddr, HR⟩
    have hmon : now (fun w => (∀ b ∈ exAtoms (.pin x σ), b ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.pin x σ, ℓ) R ∧
          R.SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => (∀ b ∈ exAtoms σ, b ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σ, ℓ) R ∧
            R.SettlesLiveH (killT A w)) :=
      now_mono fun w ⟨hnex, R, hR, hs⟩ => by
        obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_pin hR
        exact ⟨fun b hb => hnex b (by simpa [exAtoms] using hb), ρ, h',
          fun π k C' P' hD hEx => hs π k C' P' (.pin hD) hEx⟩
    ihave HR' := (rawI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σ ℓ) $$ [HR]
    · isplitl []; · iapply hmon; iexact HN
      · iexact HR
    iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (and_intro (pure_intro haddr) .rfl))
    iexact HR'
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant, tick_sep_eq]
      iintro ⟨#HN, Hx, HAlts⟩
      ihave Hx' := (only_affine_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)) $$ Hx
      have hmon : now (fun w => (∀ y ∈ exAtoms (.ex xs (.variant b alts)), y ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.ex xs (.variant b alts), ℓ) R ∧
            R.SettlesLiveH (killT A w)) ⊢@{T}
          now (fun w => (∀ y ∈ exAtomsAlts alts, y ∉ (killT A w).dead) ∧
            ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.variant b alts, ℓ) R ∧
              R.SettlesLiveH (killT A w)) :=
        now_mono fun w ⟨hnex, R, hR, hs⟩ => by
          refine ⟨fun y hy => hnex y (by rw [exAtoms, exAtoms]; exact List.mem_append_right _ hy), ?_⟩
          have hall : ∀ s ∈ xs, Worlds.dead (killT A w) s = false := fun s hs' => by
            cases hd : Worlds.dead (killT A w) s
            · rfl
            · exact absurd (IslandsReal.dead_iff.1 hd) (hnex s.atom (by
                rw [exAtoms]; exact List.mem_append_left _ (List.mem_map.2 ⟨s, hs', rfl⟩)))
          cases alts with
          | nil =>
            cases hR with
            | keep => exact ⟨.variant b [], .keep, fun _ _ _ _ hD => by cases hD with | variant ha _ _ => cases ha⟩
          | cons p rest =>
            cases rest with
            | nil =>
              rcases p with ⟨n, σs⟩
              obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_exCon hR
              exact ⟨.variant b [(n, ρs)], .con hl hρ, (Share.settlesLiveH_ex_iff hall).1 hs⟩
            | cons _ _ =>
              cases hR with
              | keep => exact ⟨.variant b _, .keep, (Share.settlesLiveH_ex_iff hall).1 hs⟩
      ihave HAlts' := (rawAltsI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F)
        (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ) $$ [HAlts]
      · isplitl []; · iapply hmon; iexact HN
        · iexact HAlts
      iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe Hx' HAlts'
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e)]
      exact sep_elim_right.trans only_tick_false
  | B₀, .life .none s P, ℓ => by
    rw [rawI_at_loan, tick_sep_eq]
    iintro ⟨-, HL, HC⟩
    ihave HL' := (only_tick_liftI (ψ := readyKillPred Zs A)) $$ HL
    ihave HC' := (only_of_claimIn_tick (ψ := readyKillPred Zs A)) $$ [HC]
    · isplitl []
      · iapply (now_intro_t (GF := GF) (C := LCode Loc K B) (ν := fun w => readyKillPred Zs A w (.claim s (P, ℓ)))
          fun _ => trivial)
        iempintro
      · iexact HC
    iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HL' HC'
  | B₀, .life .show s R₀, ℓ => by
    rw [rawI_at_show, tick_exists_eq]
    iintro ⟨#HN, %p, HK⟩
    have hmon : now (fun w => (∀ b ∈ exAtoms (.life .show s R₀), b ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.life .show s R₀, ℓ) R ∧
          R.SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => readyKillPred Zs A w (keyEnd s KMode.show (R₀, ℓ) p)) :=
      now_mono fun w ⟨_, R, hR, hs⟩ => by
        obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_show hR
        refine ⟨(ρ, ℓ), ⟨rfl, h'⟩, Share.settlesOnLiveH_of_settlesLiveH (fun a ha => ?_) (fun π k C' P' hD hEx => ?_)⟩
        · exact IslandsReal.dead_iff.2 (of_decide_eq_true ha).1
        · exact hs π k C' P' (.cont hD) hEx
    ihave HK' := (only_of_keyIn_tick (ψ := readyKillPred Zs A)) $$ [HK]
    · isplitl []; · iapply hmon; iexact HN
      · iexact HK
    iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro p)); iexact HK'
  | B₀, .life (.read U) a σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at_read]; exact sep_elim_right.trans only_affine
    · have h1 : rawI_at (GF := GF) B₀ (.life (.read U) a σ) ℓ = iprop(False) := by
        cases σ with
        | none L => exact absurd ⟨L, rfl⟩ hn
        | _ => rw [rawI_at]; intro _ e; cases e
      rw [h1]; exact sep_elim_right.trans only_tick_false
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at_edit, tick_sep_eq]
      iintro ⟨#HN, HL, HK⟩
      ihave HL' := (only_tick_liftI (ψ := readyKillPred Zs A)) $$ HL
      have hmon : now (fun w => (∀ b ∈ exAtoms (.life (.edit C P) s (.none L)), b ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.life (.edit C P) s (.none L), ℓ) R ∧
            R.SettlesLiveH (killT A w)) ⊢@{T}
          now (fun w => readyKillPred Zs A w (keyEnd s .edit (C, ℓ) (P, ℓ))) :=
        now_mono fun w ⟨_, R, hR, hs⟩ => by
          obtain ⟨R_C, rfl, hC⟩ : ∃ R_C, R = .life (.edit R_C P) s (.none L) ∧ ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (C, ℓ) R_C := by
            rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
            · exact ⟨C, rfl, .keep⟩
            · exact ⟨R_C, rfl, hC⟩
            · cases hσ; exact ⟨R_C, rfl, hC⟩
          refine ⟨(R_C, ℓ), ⟨rfl, hC⟩,
            Share.settlesOnLiveH_of_settlesLiveH (fun a ha => IslandsReal.dead_iff.2 (of_decide_eq_true ha).1)
              (fun π k C' P' hD hEx => hs (.content :: π) k C' P' (.content hD) hEx), ?_⟩
          intro hsa
          exact ⟨rfl, hs [] .here R_C P (.here (IslandsReal.dead_iff.2 hsa.1)) trivial⟩
      ihave HK' := (only_of_keyIn_tick (ψ := readyKillPred Zs A)) $$ [HK]
      · isplitl []; · iapply hmon; iexact HN
        · iexact HK
      iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HL' HK'
    · have hne : ∀ L, σ ≠ .none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne, tick_sep_eq, tick_sep_eq]
      iintro ⟨#HN, HL, HK, HO⟩
      ihave HL' := (only_tick_liftI (ψ := readyKillPred Zs A)) $$ HL
      have hmonK : now (fun w => (∀ b ∈ exAtoms (.life (.edit C P) s σ), b ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.life (.edit C P) s σ, ℓ) R ∧
            R.SettlesLiveH (killT A w)) ⊢@{T}
          now (fun w => readyKillPred Zs A w (.key s .own (C, ℓ) (P, ℓ))) :=
        now_mono fun w ⟨_, R, hR, hs⟩ => by
          obtain ⟨R_C, κ, rfl, hC, hκ⟩ : ∃ R_C κ, R = .life (.edit R_C P) s κ ∧
              ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (C, ℓ) R_C ∧ κ.isNone = false := by
            have hsn : σ.isNone = false := isNone_eq_false hne
            rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
            · exact ⟨C, σ, rfl, .keep, hsn⟩
            · exact ⟨R_C, σ, rfl, hC, hsn⟩
            · refine ⟨R_C, R_σ, rfl, hC, ?_⟩
              cases hr : R_σ.isNone
              · rfl
              · rw [ResCore.ResF.none_inv hσ hr] at hsn; cases hsn
          refine ⟨(R_C, ℓ), ⟨rfl, hC⟩,
            Share.settlesOnLiveH_of_settlesLiveH (fun a ha => IslandsReal.dead_iff.2 (of_decide_eq_true ha).1)
              (fun π k C' P' hD hEx => hs (.content :: π) k C' P' (.content hD) hEx), ?_⟩
          intro hsa
          exact ⟨⟨rfl, hs [] .here R_C P (.here (IslandsReal.dead_iff.2 hsa.1)) trivial⟩,
            (leHf_none_iff.1 (hs [] .top R_C (.none R_C.layout) (.hereTop (IslandsReal.dead_iff.2 hsa.1) hκ) trivial)).2⟩
      ihave HK' := (only_of_keyOIn_tick (ψ := readyKillPred Zs A)) $$ [HK]
      · isplitl []; · iapply hmonK; iexact HN
        · iexact HK
      unfold ownerK_at
      rw [tick_or_eq, tick_sep_eq, tick_exists_eq]
      icases HO with (⟨Hd, HR⟩ | ⟨%t, HO⟩)
      · have hmonR : now (fun w => (∀ b ∈ exAtoms (.life (.edit C P) s σ), b ∉ (killT A w).dead) ∧
            ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.life (.edit C P) s σ, ℓ) R ∧
              R.SettlesLiveH (killT A w)) ⊢@{T}
            now (fun w => (∀ b ∈ exAtoms σ, b ∉ (killT A w).dead) ∧
              ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σ, ℓ) R ∧
                R.SettlesLiveH (killT A w)) :=
          now_mono fun w ⟨hnex, R, hR, hs⟩ => by
            refine ⟨fun b hb => hnex b (by simpa [exAtoms] using hb), ?_⟩
            rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
            · exact ⟨σ, .keep, fun π k C' P' hD hEx => hs π k C' P' (.cont hD) hEx⟩
            · exact ⟨σ, .keep, fun π k C' P' hD hEx => hs π k C' P' (.cont hD) hEx⟩
            · exact ⟨R_σ, hσ, fun π k C' P' hD hEx => hs π k C' P' (.cont hD) hEx⟩
        ihave HR' := (rawI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σ ℓ) $$ [HR]
        · isplitl []; · iapply hmonR; iexact HN
          · iexact HR
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HL'
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HK'
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) or_intro_l)
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A))
        isplitl [Hd]
        · iapply (only_affine_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iexact Hd
        · iexact HR'
      · rw [tick_exists_eq]; icases HO with ⟨%U, HO⟩
        rw [tick_exists_eq]; icases HO with ⟨%lt, HO⟩
        rw [tick_exists_eq]; icases HO with ⟨%ls, HO⟩
        rw [tick_and_eq, tick_pure_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq]
        icases HO with ⟨%⟨heq, hlt⟩, Hinc, HLu, HC, Hlt, Hls⟩
        ihave HC' := (only_of_claimIn_tick (ψ := readyKillPred Zs A)) $$ [HC]
        · isplitl []
          · iapply (now_intro_t (GF := GF) (C := LCode Loc K B) (ν := fun w => readyKillPred Zs A w (.claim t (U, ℓ)))
              fun _ => trivial)
            iempintro
          · iexact HC
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HL'
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HK'
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) or_intro_r)
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro t))
        rw [tick_exists_eq]
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro U))
        rw [tick_exists_eq]
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro lt))
        rw [tick_exists_eq]
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro ls))
        rw [tick_and_eq, tick_pure_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq]
        iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (and_intro (pure_intro ⟨heq, hlt⟩) .rfl))
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A))
        isplitl [Hinc]
        · iapply (only_affine_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iexact Hinc
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A))
        isplitl [HLu]
        · iapply (only_tick_liftI (ψ := readyKillPred Zs A)); iexact HLu
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe HC'
        iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A))
        isplitl [Hlt]
        · iapply (only_tick_liftI (ψ := readyKillPred Zs A)); iexact Hlt
        · iapply (only_tick_liftI (ψ := readyKillPred Zs A)); iexact Hls
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem rawsI_at_readyOnLiveX_kill {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))}
    {A : Finset Atom} {F : World → World} :
    ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
      now (fun w => (∀ b ∈ exAtomsList σs, b ∉ (killT A w).dead) ∧
        ∃ ρs : List (Share CAtom K B), σs.length = ρs.length ∧
          (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
            ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σs[i], f (k + i)) ρs[i]) ∧
          ∀ i (hi : i < ρs.length), ρs[i].SettlesLiveH (killT A w)) ∗
      tick F (rawsI_at (GF := GF) B₀ σs f k) ⊢@{T}
        only (readyKillPred Zs A) (tick F (rawsI_at (GF := GF) B₀ σs f k))
  | _, [], _, _ => sep_elim_right.trans (by rw [rawsI_at]; exact only_tick_emp)
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at, tick_sep_eq]
    iintro ⟨#HN, H1, H2⟩
    have hmon1 : now (fun w => (∀ b ∈ exAtomsList (σ :: σs), b ∉ (killT A w).dead) ∧
        ∃ ρs : List (Share CAtom K B), (σ :: σs).length = ρs.length ∧
          (∀ i (h₁ : i < (σ :: σs).length) (h₂ : i < ρs.length),
            ResCore.Res (finOf Zs) (Islands.IWorld.dead w) ((σ :: σs)[i], f (k + i)) ρs[i]) ∧
          ∀ i (hi : i < ρs.length), ρs[i].SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => (∀ b ∈ exAtoms σ, b ∉ (killT A w).dead) ∧
          ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σ, f k) R ∧
            R.SettlesLiveH (killT A w)) :=
      now_mono fun w ⟨hnex, ρs, hl, hρ, hs⟩ => by
        cases ρs with
        | nil => simp at hl
        | cons ρ ρs' =>
          refine ⟨fun b hb => hnex b (by rw [exAtomsList]; exact List.mem_append_left _ hb),
            ρ, by simpa using hρ 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hs 0 (Nat.zero_lt_succ _)⟩
    have hmon2 : now (fun w => (∀ b ∈ exAtomsList (σ :: σs), b ∉ (killT A w).dead) ∧
        ∃ ρs : List (Share CAtom K B), (σ :: σs).length = ρs.length ∧
          (∀ i (h₁ : i < (σ :: σs).length) (h₂ : i < ρs.length),
            ResCore.Res (finOf Zs) (Islands.IWorld.dead w) ((σ :: σs)[i], f (k + i)) ρs[i]) ∧
          ∀ i (hi : i < ρs.length), ρs[i].SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => (∀ b ∈ exAtomsList σs, b ∉ (killT A w).dead) ∧
          ∃ ρs : List (Share CAtom K B), σs.length = ρs.length ∧
            (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
              ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σs[i], f (k + 1 + i)) ρs[i]) ∧
            ∀ i (hi : i < ρs.length), ρs[i].SettlesLiveH (killT A w)) :=
      now_mono fun w ⟨hnex, ρs, hl, hρ, hs⟩ => by
        cases ρs with
        | nil => simp at hl
        | cons ρ ρs' =>
          refine ⟨fun b hb => hnex b (by rw [exAtomsList]; exact List.mem_append_right _ hb),
            ρs', Nat.succ.inj hl,
            fun i h₁ h₂ => by
              have := hρ (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
              simpa [show k + (i + 1) = k + 1 + i by omega] using this,
            fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)⟩
    ihave H1' := (rawI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σ (f k)) $$ [H1]
    · isplitl []; · iapply hmon1; iexact HN
      · iexact H1
    ihave H2' := (rawsI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σs f (k + 1)) $$ [H2]
    · isplitl []; · iapply hmon2; iexact HN
      · iexact H2
    iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe H1' H2'
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_readyOnLiveX_kill {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))}
    {A : Finset Atom} {F : World → World} :
    ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
      now (fun w => (∀ x ∈ exAtomsAlts alts, x ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.variant b alts, ℓ) R ∧
          R.SettlesLiveH (killT A w)) ∗
      tick F (rawAltsI_at (GF := GF) B₀ alts b ℓ) ⊢@{T}
        only (readyKillPred Zs A) (tick F (rawAltsI_at (GF := GF) B₀ alts b ℓ))
  | _, [], _, _ => sep_elim_right.trans (by rw [rawAltsI_at]; exact only_tick_false)
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at, tick_sep_eq]
    iintro ⟨#HN, Hn, HRs⟩
    ihave Hn' := (only_tick_liftI (ψ := readyKillPred Zs A)) $$ Hn
    have hmon : now (fun w => (∀ x ∈ exAtomsAlts [(n, σs)], x ∉ (killT A w).dead) ∧
        ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (.variant b [(n, σs)], ℓ) R ∧
          R.SettlesLiveH (killT A w)) ⊢@{T}
        now (fun w => (∀ b ∈ exAtomsList σs, b ∉ (killT A w).dead) ∧
          ∃ ρs : List (Share CAtom K B), σs.length = ρs.length ∧
            (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
              ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σs[i], Mem.cfield GF ℓ n (0 + i)) ρs[i]) ∧
            ∀ i (hi : i < ρs.length), ρs[i].SettlesLiveH (killT A w)) :=
      now_mono fun w ⟨hnex, R, hR, hs⟩ => by
        obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_con hR
        exact ⟨fun x hx => hnex x (by simp [exAtomsAlts, hx]), ρs, hl.symm,
          fun i h₁ h₂ => by rw [Nat.zero_add]; exact hρ i h₁ h₂,
          fun i hi π k C' P' hD hEx =>
            hs (.alt n i :: π) k C' P' (.variant (List.mem_singleton_self _) (List.getElem?_eq_getElem hi) hD) hEx⟩
    ihave HRs' := (rawsI_at_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F) B₀ σs (Mem.cfield GF ℓ n) 0) $$ [HRs]
    · isplitl []; · iapply hmon; iexact HN
      · iexact HRs
    iapply (only_sep_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)); iframe Hn' HRs'
  | _, _ :: _ :: _, _, _ => sep_elim_right.trans (by rw [rawAltsI_at]; exact only_tick_false)
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem rawI_readyOnLiveX_kill {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))}
    {A : Finset Atom} {F : World → World} (σ : Share CAtom K B) (ℓ : Loc) :
    now (fun w => (∀ b ∈ exAtoms σ, b ∉ (killT A w).dead) ∧
      ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead w) (σ, ℓ) R ∧
        R.SettlesLiveH (killT A w)) ∗
    tick F (rawI (GF := GF) σ ℓ) ⊢@{T}
      only (readyKillPred Zs A) (tick F (rawI (GF := GF) σ ℓ)) := by
  rw [← rawI_at_empty]; exact rawI_at_readyOnLiveX_kill ∅ σ ℓ

private theorem dead_list_now : ∀ (Ds : List Atom),
    (([∗list] m ∈ Ds, dead m) : T) ⊢@{T} now (fun w => ∀ m ∈ Ds, m ∈ w.dead)
  | [] => Affine.affine.trans (now_intro fun _ _ h => by cases h)
  | m :: Ds =>
    BigSepL.bigSepL_cons.1.trans <| (sep_mono .rfl (dead_list_now Ds)).trans <|
      log_now_sep_now.trans (now_mono fun _ ⟨hm, hDs⟩ x hx =>
        (List.mem_cons.mp hx).elim (fun e => e ▸ hm) (hDs x))

private theorem rawI_not_in_dead_ex {D_dead A_new : Finset Atom} {σ : Share CAtom K B} {ℓ : Loc} :
    ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
    ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
    rawI (GF := GF) σ ℓ ⊢@{T}
      ⌜∀ b ∈ exAtoms σ, b ∉ D_dead ∪ A_new⌝ ∧
        (([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
         ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
         rawI (GF := GF) σ ℓ) := by
  by_cases h : ∀ b ∈ exAtoms σ, b ∉ D_dead ∪ A_new
  · exact and_intro (pure_intro h) .rfl
  · push Not at h
    obtain ⟨b, hbEx, hbMem⟩ := h
    have hex : rawI (GF := GF) σ ℓ ⊢@{T} liftI (IslandsExTok.ExAtom b) ∗ True :=
      rawI_exInOwn (mem_exAtoms_iff.mp hbEx)
    have hfalse : iprop(([∗list] x ∈ D_dead.toList, (liftI (IslandsExTok.DeadEx x) : T)) ∗
        ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
        rawI (GF := GF) σ ℓ) ⊢@{T} False := by
      rcases Finset.mem_union.mp hbMem with hbD | hbA
      · have hd : ([∗list] x ∈ D_dead.toList, (liftI (IslandsExTok.DeadEx x) : T)) ⊢@{T}
            liftI (IslandsExTok.DeadEx b) :=
          bigSepL_persistent_mem (Finset.mem_toList.mpr hbD)
        refine (sep_mono hd (sep_elim_right.trans hex)).trans ?_
        iintro ⟨Hd, Ha, -⟩
        iapply (liftI_mono (IslandsExTok.deadEx_exAtom_excl b) |>.trans (fun _ _ => and_elim_r))
        iapply (liftI_sep.2 : _ ⊢@{T} _)
        iframe Hd Ha
      · have ha : ([∗list] a ∈ A_new.toList, (liftI (IslandsExTok.ExAtom a) : T)) ⊢@{T}
            liftI (IslandsExTok.ExAtom b) :=
          (bigSepL_finset_erase (fun a => (liftI (IslandsExTok.ExAtom a) : T)) hbA).1.trans sep_elim_left
        refine (sep_elim_right.trans (sep_mono ha hex)).trans ?_
        iintro ⟨H1, H2, -⟩
        iapply (liftI_mono (IslandsExTok.exAtom_excl b) |>.trans (fun _ _ => and_elim_r))
        iapply (liftI_sep.2 : _ ⊢@{T} _)
        iframe H1 H2
    exact hfalse.trans false_elim

private theorem leF_now {r q : LCode Loc K B} :
    leF (GF := GF) r q ⊢@{T} now (fun w => Codes.le (W := World) w r q) :=
  fact_elim

theorem ownI_readyOrSealed_one [∀ t c f, Persistent (IslandsTok.FinR (GF := GF) (C := LCode Loc K B) t c f)]
    {step F_t : World → World} {S : Finset Atom}
    (hstep : ∀ v, v ≤ step v) (hFt : ∀ v, v ≤ F_t v) (τ : Share CAtom K B) (ℓ : Loc) :
    now (fun v => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (step v))) ∗
      RawI.ownI (GF := GF) τ ℓ ⊢@{T}
      ∃ Zs, evFin Zs ∗ IslandsI.readyOrSealedAt step Zs S (tick F_t (RawI.ownI (GF := GF) τ ℓ)) := by
  have : ∀ Zs, Persistent (evFin (GF := GF) (C := LCode Loc K B) Zs) := fun Zs => by
    unfold evFin; infer_instance
  have : ∀ Zs Ds, Persistent (evLog (GF := GF) (C := LCode Loc K B) Zs Ds) := fun Zs Ds => by
    unfold evLog; infer_instance
  have : ∀ c p, Persistent (SatF (GF := GF) (C := LCode Loc K B) c p) := fun c p => by
    unfold SatF; infer_instance
  unfold RawI.ownI
  iintro ⟨#Hset, %σ, #HS, HR⟩
  have hSatU : SatF (GF := GF) (σ, ℓ) (τ, ℓ) ⊢@{T}
      iprop(∃ (R : LCode Loc K B) (Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))) (Ds : List Atom),
        ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) (σ, ℓ) R⌝ ∧ ((evFin Zs ∗ [∗list] m ∈ Ds, dead m) ∗ leF R (τ, ℓ))) := .rfl
  ihave ⟨%R, %Zs, %Ds, %hR, ⟨#HZ, #HDs⟩, #Hle⟩ := hSatU $$ HS
  iexists Zs
  isplitl []
  · iexact HZ
  rw [tick_exists_eq]
  iapply (IslandsI.readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := Share CAtom K B))
  iexists σ
  rw [tick_sep_eq]
  iapply (IslandsI.readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
  isplitl []
  · iapply ((stable_tick hFt satF_stable).trans (only_zero_readyOrSealedAt only_affine))
    iexact HS
  · ihave #HDnow := (dead_list_now (GF := GF) (Loc := Loc) (K := K) (B := B) Ds) $$ HDs
    ihave #Hle_now := (leF_now (GF := GF) (Loc := Loc) (K := K) (B := B) (r := R) (q := (τ, ℓ))) $$ Hle
    have h1 : now (fun v => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (step v))) ∗
        now (fun v => ∀ m ∈ Ds, m ∈ v.dead) ∗
        now (fun v => Codes.le (W := World) v R (τ, ℓ)) ⊢@{T}
        settledOrSealedAt (GF := GF) step Zs S ∅ (σ, ℓ) := by
      refine (sep_mono .rfl log_now_sep_now).trans (log_now_sep_now.trans (now_mono fun v ⟨hset, hds, hle⟩ => ?_))
      refine ⟨R.1, ?_, fun K hK => .inr ?_⟩
      · have hR' : ResCore.Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R.1 := hR.2
        exact ResCore.ResF.mono (fun _ _ h => h) (fun m hm => (hstep v).2 (hds m hm)) hR'
      · have hv_le : v ≤ killT K (step v) := (hstep v).trans (killT_infl K (step v))
        exact Share.settleLive_antitoneH hle.2 hv_le (hset K hK)
    ihave #Hso := h1 $$ []
    · isplitl []; iexact Hset; isplitl []; iexact HDnow; iexact Hle_now
    ihave HR' := (stable_tick hFt (rawI_stable σ ℓ)) $$ HR
    iapply (rawI_readyOrSealedAt (GF := GF) (step := step) (F := F_t) (Zs := Zs) (S := S) σ ℓ)
    isplitl []; iexact Hso; iexact HR'

theorem ownI_readyOrSealed_list [∀ t c f, Persistent (IslandsTok.FinR (GF := GF) (C := LCode Loc K B) t c f)]
    {step F_t : World → World} {S : Finset Atom}
    (hstep : ∀ v, v ≤ step v) (hFt : ∀ v, v ≤ F_t v) :
    ∀ (l : List (Share CAtom K B × Loc)),
      now (fun v => ∀ p ∈ l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (step v))) ∗
        ([∗list] p ∈ l, RawI.ownI (GF := GF) p.1 p.2) ⊢@{T}
        ∃ Zs, evFin Zs ∗ IslandsI.readyOrSealedAt step Zs S (tick F_t ([∗list] p ∈ l, RawI.ownI (GF := GF) p.1 p.2))
  | [] => by
    iintro ⟨-, H⟩
    iexists []
    isplitl []
    · iapply (evFin_nil (GF := GF) (C := LCode Loc K B)); iempintro
    · have hnil : (([∗list] p ∈ ([] : List (Share CAtom K B × Loc)), RawI.ownI (GF := GF) p.1 p.2) : T) ⊢@{T}
          IslandsI.readyOrSealedAt step [] S (tick F_t ([∗list] p ∈ ([] : List (Share CAtom K B × Loc)), RawI.ownI (GF := GF) p.1 p.2)) :=
        (BigSepL.bigSepL_nil (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).1.trans <|
          (IslandsI.readyOrSealedAt_emp (GF := GF) (C := LCode Loc K B)).trans fun w f =>
            and_intro (and_elim_l.trans
              ((BigSepL.bigSepL_nil (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).2 (F_t w) f))
              and_elim_r
      iapply hnil; iexact H
  | (τ, ℓ) :: l => by
    iintro ⟨#HN, H⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).1 $$ H with ⟨H1, H2⟩
    have hm1 : now (fun v => ∀ p ∈ (τ, ℓ) :: l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (step v))) ⊢@{T}
        now (fun v => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (step v))) :=
      now_mono fun _ h => h (τ, ℓ) List.mem_cons_self
    have hm2 : now (fun v => ∀ p ∈ (τ, ℓ) :: l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (step v))) ⊢@{T}
        now (fun v => ∀ p ∈ l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (step v))) :=
      now_mono fun _ h p hp => h p (List.mem_cons_of_mem _ hp)
    ihave ⟨%Zs1, HZ1, HR1⟩ := (ownI_readyOrSealed_one hstep hFt τ ℓ) $$ [H1]
    · isplitl []; · iapply hm1; iexact HN
      · iexact H1
    ihave ⟨%Zs2, HZ2, HR2⟩ := (ownI_readyOrSealed_list hstep hFt l) $$ [H2]
    · isplitl []; · iapply hm2; iexact HN
      · iexact H2
    iexists Zs1 ++ Zs2
    isplitl [HZ1 HZ2]
    · iapply (evFin_app (GF := GF) (C := LCode Loc K B)); iframe HZ1 HZ2
    · ihave HR1' := (readyOrSealedAt_mono_Zs (C := LCode Loc K B) (Zs₁ := Zs1) (Zs₂ := Zs1 ++ Zs2)
        fun _ hz => List.mem_append_left _ hz) $$ HR1
      ihave HR2' := (readyOrSealedAt_mono_Zs (C := LCode Loc K B) (Zs₁ := Zs2) (Zs₂ := Zs1 ++ Zs2)
        fun _ hz => List.mem_append_right _ hz) $$ HR2
      have hjoin : iprop(IslandsI.readyOrSealedAt step (Zs1 ++ Zs2) S (tick F_t (RawI.ownI (GF := GF) τ ℓ)) ∗
          IslandsI.readyOrSealedAt step (Zs1 ++ Zs2) S (tick F_t ([∗list] p ∈ l, RawI.ownI (GF := GF) p.1 p.2))) ⊢@{T}
          IslandsI.readyOrSealedAt step (Zs1 ++ Zs2) S
            (tick F_t ([∗list] p ∈ (τ, ℓ) :: l, RawI.ownI (GF := GF) p.1 p.2)) :=
        IslandsI.readyOrSealedAt_sep.trans (fun v f => and_intro (and_elim_l.trans <|
          (tick_sep.2 v f).trans ((BigSepL.bigSepL_cons (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).2 (F_t v) f))
          and_elim_r)
      iapply hjoin; iframe HR1' HR2'

theorem ownI_endReady_one [∀ t c f, Persistent (IslandsTok.FinR (GF := GF) (C := LCode Loc K B) t c f)]
    {A S D_dead A_new : Finset Atom} (τ : Share CAtom K B) (ℓ : Loc) :
    now (fun v =>
      (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
      ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (killT A v))) ∗
      ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
      ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
      RawI.ownI (GF := GF) τ ℓ ⊢@{T}
      ∃ Zs,
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
        evFin Zs ∗
        only (readyKillPred Zs A)
          (IslandsI.readyOrSealedAt (killT A) Zs S
            (tick (fun v => (killT A v).setHid S) (RawI.ownI (GF := GF) τ ℓ))) := by
  have : ∀ Zs, Persistent (evFin (GF := GF) (C := LCode Loc K B) Zs) := fun Zs => by
    unfold evFin; infer_instance
  have : ∀ Zs Ds, Persistent (evLog (GF := GF) (C := LCode Loc K B) Zs Ds) := fun Zs Ds => by
    unfold evLog; infer_instance
  have : ∀ c p, Persistent (SatF (GF := GF) (C := LCode Loc K B) c p) := fun c p => by
    unfold SatF; infer_instance
  let F_t : World → World := fun v => (killT A v).setHid S
  have hFt : ∀ v, v ≤ F_t v := fun v => (killT_infl A v).trans (World.le_setHid _ _)
  unfold RawI.ownI
  iintro ⟨#HN, HD, HA, %σ, #HS, HR⟩
  icases (rawI_not_in_dead_ex (D_dead := D_dead) (A_new := A_new) (σ := σ) (ℓ := ℓ)) $$ [HD HA HR]
    with ⟨%hnotD, HD, HA, HR⟩
  · iframe HD HA HR
  have hSatU : SatF (GF := GF) (σ, ℓ) (τ, ℓ) ⊢@{T}
      iprop(∃ (R : LCode Loc K B) (Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))) (Ds : List Atom),
        ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) (σ, ℓ) R⌝ ∧ ((evFin Zs ∗ [∗list] m ∈ Ds, dead m) ∗ leF R (τ, ℓ))) := .rfl
  ihave ⟨%R, %Zs, %Ds, %hR, ⟨#HZ, #HDs⟩, #Hle⟩ := hSatU $$ HS
  iexists Zs
  iframe HD HA
  isplitl []
  · iexact HZ
  rw [tick_exists_eq]
  ihave #HDnow := (dead_list_now (GF := GF) (Loc := Loc) (K := K) (B := B) Ds) $$ HDs
  ihave #Hle_now := (leF_now (GF := GF) (Loc := Loc) (K := K) (B := B) (r := R) (q := (τ, ℓ))) $$ Hle
  have h1 : now (fun v => (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
        ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (killT A v))) ∗
      now (fun v => ∀ m ∈ Ds, m ∈ v.dead) ∗
      now (fun v => Codes.le (W := World) v R (τ, ℓ)) ⊢@{T}
      settledOrSealedAt (GF := GF) (killT A) Zs S ∅ (σ, ℓ) := by
    refine (sep_mono .rfl log_now_sep_now).trans (log_now_sep_now.trans (now_mono fun v ⟨⟨_, hset⟩, hds, hle⟩ => ?_))
    refine ⟨R.1, ResCore.ResF.mono (fun _ _ h => h) (fun m hm => (killT_infl A v).2 (hds m hm)) hR.2, fun K hK => .inr ?_⟩
    exact Share.settleLive_antitoneH hle.2 ((killT_infl A v).trans (killT_infl K _)) (hset K hK)
  have h2 : now (fun v => (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
        ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (killT A v))) ∗
      now (fun v => ∀ m ∈ Ds, m ∈ v.dead) ∗
      now (fun v => Codes.le (W := World) v R (τ, ℓ)) ⊢@{T}
      now (fun v => (∀ b ∈ exAtoms σ, b ∉ (killT A v).dead) ∧
        ∃ R', ResCore.Res (finOf Zs) (Islands.IWorld.dead v) (σ, ℓ) R' ∧ R'.SettlesLiveH (killT A v)) := by
    refine (sep_mono .rfl log_now_sep_now).trans (log_now_sep_now.trans (now_mono fun v ⟨⟨hdsub, hset⟩, hds, hle⟩ => ?_))
    refine ⟨fun b hb hdb => hnotD b hb (hdsub b hdb), R.1,
      ResCore.ResF.mono (fun _ _ h => h) hds hR.2, ?_⟩
    have h0 := hset ∅ (.inl rfl)
    have heq : killT ∅ (killT A v) = killT A v := by
      have go : ∀ w : World, killT ∅ w = w := fun w => by
        cases w with
        | mk le dead le_refl le_trans dead_down hid hid_down =>
          change World.kill ⟨le, dead, le_refl, le_trans, dead_down, hid, hid_down⟩ {x | x ∈ (∅ : Finset Atom).toList} = _
          simp only [World.kill, World.mk.injEq, true_and, and_true]
          ext x
          simp only [Set.mem_ofPred_eq, Finset.toList_empty, List.not_mem_nil, or_false]
          exact ⟨fun ⟨a, ha, k⟩ => dead_down k ha, fun hx => ⟨x, hx, le_refl x⟩⟩
      exact go (killT A v)
    rw [heq] at h0
    exact Share.settleLive_antitoneH hle.2 (killT_infl A v) h0
  ihave #Hso := h1 $$ []
  · isplitl []; iexact HN; isplitl []; iexact HDnow; iexact Hle_now
  ihave #Hrl := h2 $$ []
  · isplitl []; iexact HN; isplitl []; iexact HDnow; iexact Hle_now
  ihave HR' := (stable_tick hFt (rawI_stable σ ℓ)) $$ HR
  ihave HS' := (stable_tick hFt (satF_stable (GF := GF) (c := (σ, ℓ)) (p := (τ, ℓ)))) $$ HS
  have hHR_both :
      now (fun v => (∀ b ∈ exAtoms σ, b ∉ (killT A v).dead) ∧
        ∃ R', ResCore.Res (finOf Zs) (Islands.IWorld.dead v) (σ, ℓ) R' ∧ R'.SettlesLiveH (killT A v)) ∗
      settledOrSealedAt (GF := GF) (killT A) Zs S ∅ (σ, ℓ) ∗
      tick F_t (rawI (GF := GF) σ ℓ) ⊢@{T}
      only (readyKillPred Zs A) (IslandsI.readyOrSealedAt (killT A) Zs S (tick F_t (rawI (GF := GF) σ ℓ))) :=
    only_readyOrSealedAt_of_both
      (sep_left_comm.1.trans (sep_elim_right.trans (rawI_readyOnLiveX_kill (Zs := Zs) (A := A) (F := F_t) σ ℓ)))
      (sep_elim_right.trans (rawI_readyOrSealedAt (step := killT A) (F := F_t) (Zs := Zs) (S := S) σ ℓ))
  have hHS_both : tick F_t (SatF (GF := GF) (σ, ℓ) (τ, ℓ)) ⊢@{T}
      only (readyKillPred Zs A) (IslandsI.readyOrSealedAt (killT A) Zs S (tick F_t (SatF (GF := GF) (σ, ℓ) (τ, ℓ)))) :=
    only_readyOrSealedAt_of_both only_affine (only_zero_readyOrSealedAt only_affine)
  ihave HR_done := hHR_both $$ [HR']
  · isplitl []; iexact Hrl; isplitl []; iexact Hso; iexact HR'
  ihave HS_done := hHS_both $$ HS'
  iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A)
    (IslandsI.readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := Share CAtom K B)))
  iapply (only_mono_t (GF := GF) (C := LCode Loc K B) (φ := readyKillPred Zs A) (exists_intro σ))
  rw [tick_sep_eq]
  iapply (only_sep.2.trans (only_mono IslandsI.readyOrSealedAt_sep))
  iframe HS_done HR_done

private theorem readyKillPred_mono {Zs₁ Zs₂ : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))}
    {A : Finset Atom} (hsub : ∀ z ∈ Zs₁, z ∈ Zs₂) {w : World} {e : Islands2.End (LCode Loc K B)}
    (h : readyKillPred Zs₁ A w e) : readyKillPred Zs₂ A w e :=
  h.mono (fun _ _ ⟨f, hf⟩ => ⟨f, hsub _ hf⟩) fun _ hx => hx

theorem ownI_endReady_list [∀ t c f, Persistent (IslandsTok.FinR (GF := GF) (C := LCode Loc K B) t c f)]
    {A S D_dead A_new : Finset Atom} :
    ∀ (l : List (Share CAtom K B × Loc)),
      now (fun v =>
        (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
        ∀ p ∈ l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (killT A v))) ∗
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
        ([∗list] p ∈ l, RawI.ownI (GF := GF) p.1 p.2) ⊢@{T}
        ∃ Zs,
          ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
          ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
          evFin Zs ∗
          only (readyKillPred Zs A)
            (IslandsI.readyOrSealedAt (killT A) Zs S
              (tick (fun v => (killT A v).setHid S) ([∗list] p ∈ l, RawI.ownI (GF := GF) p.1 p.2)))
  | [] => by
    iintro ⟨-, HD, HA, H⟩
    iexists []
    iframe HD HA
    isplitl []
    · iapply (evFin_nil (GF := GF) (C := LCode Loc K B)); iempintro
    · have hnil : (([∗list] p ∈ ([] : List (Share CAtom K B × Loc)), RawI.ownI (GF := GF) p.1 p.2) : T) ⊢@{T}
          only (readyKillPred [] A) (IslandsI.readyOrSealedAt (killT A) [] S
            (tick (fun v => (killT A v).setHid S) ([∗list] p ∈ ([] : List (Share CAtom K B × Loc)), RawI.ownI (GF := GF) p.1 p.2))) :=
        (BigSepL.bigSepL_nil (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).1.trans <|
          (only_readyOrSealedAt_of_both (only_emp.2) (IslandsI.readyOrSealedAt_emp (GF := GF) (C := LCode Loc K B))).trans fun w f =>
            and_intro and_elim_l (and_elim_r.trans (and_intro (and_elim_l.trans
              ((BigSepL.bigSepL_nil (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).2 ((killT A w).setHid ↑S) f))
              and_elim_r))
      iapply hnil; iexact H
  | (τ, ℓ) :: l => by
    iintro ⟨#HN, HD, HA, H⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).1 $$ H with ⟨H1, H2⟩
    have hm1 : now (fun v => (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
        ∀ p ∈ (τ, ℓ) :: l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (killT A v))) ⊢@{T}
        now (fun v => (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
          ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → τ.SettlesLiveH (killT K (killT A v))) :=
      now_mono fun _ ⟨h1, h2⟩ => ⟨h1, h2 (τ, ℓ) List.mem_cons_self⟩
    have hm2 : now (fun v => (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
        ∀ p ∈ (τ, ℓ) :: l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (killT A v))) ⊢@{T}
        now (fun v => (∀ b, b ∈ (killT A v).dead → b ∈ D_dead ∪ A_new) ∧
          ∀ p ∈ l, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (killT A v))) :=
      now_mono fun _ ⟨h1, h2⟩ => ⟨h1, fun p hp => h2 p (List.mem_cons_of_mem _ hp)⟩
    ihave ⟨%Zs1, HD, HA, HZ1, HR1⟩ := (ownI_endReady_one (A := A) (S := S) (D_dead := D_dead) (A_new := A_new) τ ℓ) $$ [HD HA H1]
    · isplitl []; · iapply hm1; iexact HN
      · iframe HD HA H1
    ihave ⟨%Zs2, HD, HA, HZ2, HR2⟩ := (ownI_endReady_list (A := A) (S := S) (D_dead := D_dead) (A_new := A_new) l) $$ [HD HA H2]
    · isplitl []; · iapply hm2; iexact HN
      · iframe HD HA H2
    iexists Zs1 ++ Zs2
    iframe HD HA
    isplitl [HZ1 HZ2]
    · iapply (evFin_app (GF := GF) (C := LCode Loc K B)); iframe HZ1 HZ2
    · ihave HR1' := ((only_imp fun _ _ => readyKillPred_mono fun _ hz => List.mem_append_left _ hz).trans
        (only_mono (readyOrSealedAt_mono_Zs fun _ hz => List.mem_append_left _ hz))) $$ HR1
      ihave HR2' := ((only_imp fun _ _ => readyKillPred_mono fun _ hz => List.mem_append_right _ hz).trans
        (only_mono (readyOrSealedAt_mono_Zs fun _ hz => List.mem_append_right _ hz))) $$ HR2
      have hjoin : iprop(
          only (readyKillPred (Zs1 ++ Zs2) A) (IslandsI.readyOrSealedAt (killT A) (Zs1 ++ Zs2) S
            (tick (fun v => (killT A v).setHid S) (RawI.ownI (GF := GF) τ ℓ))) ∗
          only (readyKillPred (Zs1 ++ Zs2) A) (IslandsI.readyOrSealedAt (killT A) (Zs1 ++ Zs2) S
            (tick (fun v => (killT A v).setHid S) ([∗list] p ∈ l, RawI.ownI (GF := GF) p.1 p.2)))) ⊢@{T}
          only (readyKillPred (Zs1 ++ Zs2) A) (IslandsI.readyOrSealedAt (killT A) (Zs1 ++ Zs2) S
            (tick (fun v => (killT A v).setHid S) ([∗list] p ∈ (τ, ℓ) :: l, RawI.ownI (GF := GF) p.1 p.2))) :=
        only_sep.2.trans (only_mono (IslandsI.readyOrSealedAt_sep.trans (fun v f => and_intro (and_elim_l.trans <|
          ((tick_sep (t := fun v => (killT A v).setHid S)).2 v f).trans
            ((BigSepL.bigSepL_cons (Φ := fun _ (p : Share CAtom K B × Loc) => RawI.ownI (GF := GF) p.1 p.2)).2 ((killT A v).setHid ↑S) f))
          and_elim_r)))
      iapply hjoin; iframe HR1' HR2'

end RawReadyOnLive

/-! ## High-level L6-clean `ClG` laws (`TypesR`) -/

section TypesR

open RawI

variable {GF : BundledGFunctors.{uG, uG, uG}} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val BC.Shape] [DecidableEq Loc]
  {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {s : Subst} {ι : Interp CAtom} {F : Iface}
  {Γ : LftCtx} {Α : Finset Lifetime} {α β : Lifetime}
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK BC.Shape)] [LeafI GF BCK]
  {interpL : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
  [IslandsG GF (LCode Loc BCK BC.Shape) interpL] [IslandsEx GF (LCode Loc BCK BC.Shape) interpL]
  {PL : tProp GF (LCode Loc BCK BC.Shape)}

theorem clG_subtype (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc),
      ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
        leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  (clGo_subtype ts hA).trans (clGo_mono sep_left_comm.1)

theorem clG_endLft (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc),
      ⌜Ty.EndLifetimes D Γ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
        leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  (clGo_endLft ts hA).trans (clGo_mono sep_left_comm.1)

theorem clG_endable (ts : TypeSound D) (hA : AgreeI D Δ ι s F) (hno : NoOutliveFrozen Γ Α) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc),
      ⌜Ty.Endable D Δ (Γ.kill Α) x.1 ∧ x.1.WellFormed D Δ⌝ →
        settledLiveAfter (ended ι Γ Α) (shareIn ι x.1, x.2)) ∗ PL) :=
  (clGo_endable ts hA hno).trans (clGo_mono sep_left_comm.1)

theorem clG_endable_fold (ts : TypeSound D) (hA : AgreeI D Δ ι s F) {H : Finset Lifetime}
    (hH : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc) (a : Atom),
      ⌜a ∈ H.image (fun γ => (ι.lft (some γ)).atom) ∧
        Ty.Endable D Δ Γ x.1 ∧ x.1.ValidLifetimes (Γ.kill H) ∧ x.1.WellFormed D Δ⌝ →
        settledLiveAfter {a} (shareIn ι x.1, x.2)) ∗ PL) :=
  (clGo_endable_fold ts hA hH hfr hnc).trans (clGo_mono sep_left_comm.1)

theorem clG_collapse_le {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α') :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc), leF (shareIn ι x.1, x.2)
      (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2)) ∗ PL) :=
  (clGo_collapse_le hmap heq hfix).trans (clGo_mono sep_left_comm.1)

theorem clG_complete (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {τ : Ty} (hm : Ty.Moveable D Δ τ) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(completeN (GF := GF) (Loc := Loc) (shareIn ι τ) ∗ PL) :=
  (clGo_complete ms hA hm).trans (clGo_mono sep_left_comm.1)

/-- BC's `Forgettable`, read on the clock: the share is below an empty cell of its layout. -/
theorem clG_forget (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc),
      ⌜Forgettable D Δ Γ ∅ false x.1 ∧ x.1.WellFormed D Δ⌝ →
        leF (shareIn ι x.1, x.2) (.empty (shareIn ι x.1).layout, x.2)) ∗ PL) :=
  (clGo_leAll (R := fun x : Ty × Loc => Forgettable D Δ Γ ∅ false x.1 ∧ x.1.WellFormed D Δ)
    (r := fun x => (shareIn ι x.1, x.2)) (q := fun x => (.empty (shareIn ι x.1).layout, x.2))
    fun w _ _ _ _ _ hv _ hx => ⟨rfl, ts.forget hx.1 hx.2 ι w (hA.forgetsHf hv.frameOf) (hA.codes w) hv.models⟩).trans
    (clGo_mono sep_left_comm.1)

/-- Produce `ResCore.OpenableAll lv` on `ClG` whenever every `a` in `lv` names a live lifetime of `Γ`. -/
theorem clG_openableAll {lv : CAtom → Prop} (hlv : ∀ a, lv a → ∃ α ∈ Γ.live, a = ι.lft (some α)) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(ResCore.OpenableAll (GF := GF) (Loc := Loc) lv ∗ PL) := by
  refine clG_openable_all.trans (clG_mono (sep_mono_left ?_))
  unfold ResCore.OpenableAll
  iintro #H
  imodintro
  iintro %a %ha
  iapply H; ipureintro; exact hlv a ha

/-- Helper: killing `{a}` (`a ∈ S`, not above any live `Prot` or `Γ'.live`) preserves `FrameOf`,
    `Models`, and `dead ↔ LftDead`. -/
private theorem kill_sealed_models {ι' : Interp CAtom} {Γ' : LftCtx} {v : World} {S K : Finset Atom}
    (hK : K = ∅ ∨ ∃ a ∈ S, K = {a})
    (hProt : ∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ v.dead → ¬ v.le x a)
    (hLive : ∀ γ ∈ Γ'.live, ∀ a ∈ S, ¬ v.le (ι'.lft (some γ)).atom a)
    (hFr : FrameOf F.base F.level F.unprot v)
    (hMod : FromBC.Models ι'.lft Γ' v)
    (hDead : ∀ b, (ι'.lft b).atom ∈ v.dead ↔ LftDead Γ' b) :
    FrameOf F.base F.level F.unprot (killT K v) ∧
    FromBC.Models ι'.lft Γ' (killT K v) ∧
    (∀ b, (ι'.lft b).atom ∈ (killT K v).dead ↔ LftDead Γ' b) := by
  have hle : v ≤ killT K v := killT_infl K v
  have hdead_no : ∀ x, x ∉ v.dead → (∀ a ∈ S, ¬ v.le x a) → x ∉ (killT K v).dead := by
    intro x hxd hno hmem
    obtain ⟨c, hc | hc, k⟩ := hmem
    · exact hxd (v.dead_down k hc)
    · rcases hK with rfl | ⟨a, haS, rfl⟩
      · simp at hc
      · have ec : c = a := by simpa using hc
        exact hno a haS (ec ▸ k)
  refine ⟨⟨fun x hx => ⟨fun hd => ?_, fun hd => hle.2 ((hFr.1 x hx).2 hd)⟩,
    fun x y hx hy hxd hxy => hle.1 _ _ (hFr.2 x y hx hy hxd hxy)⟩,
    hMod.future hle, fun b => ⟨fun hd => ?_, fun hd => hle.2 ((hDead b).mpr hd)⟩⟩
  · by_contra hxd0
    have hxd : x ∉ v.dead := fun k => hxd0 ((hFr.1 x hx).1 k)
    exact hdead_no x hxd (fun a ha => hProt x hx a ha hxd) hd
  · by_contra hnd
    obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hnd)
    have hγd : (ι'.lft (some γ)).atom ∉ v.dead := fun k => hnd ((hDead (some γ)).mp k)
    exact hdead_no _ hγd (hLive γ hγ) hd

/-- **L6-clean `Reorg.endLifetimes`** on `ClG` (`0 sorries`, zero `World`/`.dead`/`Islands2.` in signature!):
    ends `Α` on a list of owned `(Ty × Loc)` bindings and an admissible frame `J`. -/
theorem clG_endList [RdIEmpty GF (LCode Loc BCK BC.Shape)] (ts : TypeSound D) (hA : AgreeI D Δ ι s F)
    {J : tProp GF (LCode Loc BCK BC.Shape)}
    (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J)
    (l : List (Ty × Loc))
    (hl : ∀ p ∈ l, Ty.Endable D Δ (Γ.kill Α) p.1 ∧ p.1.WellFormed D Δ) :
    ClG (interpR := interpL) ι F Γ iprop(([∗list] p ∈ l, RawI.ownI (GF := GF) (shareIn ι p.1) p.2) ∗ J) ⊢
      |==> ClG (interpR := interpL) ι F (Γ.kill Α)
        iprop(([∗list] p ∈ l, RawI.ownI (GF := GF) (shareIn ι p.1) p.2) ∗ J) := by
  have := IslandsG.fin_persistent (interp := interpL)
  let ls : List (Share CAtom BCK BC.Shape × Loc) := l.map (fun p => (shareIn ι p.1, p.2))
  have heq : ([∗list] p ∈ l, RawI.ownI (GF := GF) (shareIn ι p.1) p.2) ⊣⊢
      ([∗list] p ∈ ls, RawI.ownI (GF := GF) p.1 p.2) :=
    bigSepL_map_eq (fun p : Ty × Loc => (shareIn ι p.1, p.2)) (fun q => RawI.ownI (GF := GF) q.1 q.2) l
  refine (clG_mono (sep_mono_left heq.1)).trans ?_
  refine (clG_endJX_gen (interpR := interpL) hno hJ fun S D_dead A_new => ?_).trans
    (BIUpdate.mono (clG_mono (sep_mono_left heq.2)))
  have hnow_m : now (fun v =>
      (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ (killT (ended ι Γ Α) v).dead →
        ¬ (killT (ended ι Γ Α) v).le x a) ∧
      (∀ γ ∈ (Γ.kill Α).live, ∀ a ∈ S, ¬ (killT (ended ι Γ Α) v).le (ι.lft (some γ)).atom a) ∧
      (∀ a ∈ S, a ∉ (killT (ended ι Γ Α) v).dead) ∧
      (∀ b, b ∈ (killT (ended ι Γ Α) v).dead → b ∈ D_dead ∪ A_new) ∧
      FrameOf F.base F.level F.unprot (killT (ended ι Γ Α) v) ∧
      FromBC.Models ι.lft (Γ.kill Α) (killT (ended ι Γ Α) v) ∧
      (∀ b, (ι.lft b).atom ∈ (killT (ended ι Γ Α) v).dead ↔ LftDead (Γ.kill Α) b)) ⊢@{tProp GF (LCode Loc BCK BC.Shape)}
      now (fun v =>
        (∀ b, b ∈ (killT (ended ι Γ Α) v).dead → b ∈ D_dead ∪ A_new) ∧
        ∀ q ∈ ls,
          ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → q.1.SettlesLiveH (killT K (killT (ended ι Γ Α) v))) :=
    now_mono fun v ⟨hProt, hLive, _, hDsub, hFr, hMod, hDead⟩ => ⟨hDsub, fun q hq K hK => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hFr', hMod', hDead'⟩ := kill_sealed_models hK hProt hLive hFr hMod hDead
      exact ts.endable (hl p hp).1 (hl p hp).2 ι (killT K (killT (ended ι Γ Α) v))
        (hA.forgetsHf hFr') (hA.codes _) (hA.aliveHf hFr') hMod'
        fun b hd => (hDead' b).mp (World.dead_iff.mp hd)⟩
  exact (sep_mono_left hnow_m).trans
    (ownI_endReady_list (GF := GF) (Loc := Loc) (Val := Val) (A := ended ι Γ Α) (S := S) (D_dead := D_dead) (A_new := A_new) ls)

private theorem clG_fold_settle (ts : TypeSound D) (hA : AgreeI D Δ ι s F) {γs : List Lifetime}
    {τ_folded : Ty} {l_rest : List (Ty × Loc)}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hEnd_f : Ty.Endable D Δ (Γ.kill γs.toFinset) τ_folded ∧ τ_folded.WellFormed D Δ)
    (hEnd_r : ∀ p ∈ l_rest, Ty.Endable D Δ Γ p.1 ∧ p.1.ValidLifetimes (Γ.kill γs.toFinset) ∧ p.1.WellFormed D Δ)
    {S : Finset Atom} {v : World}
    (hProt : ∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ v.dead → ¬ v.le x a)
    (hLive : ∀ γ ∈ (Γ.kill γs.toFinset).live, ∀ a ∈ S, ¬ v.le (hideNaming γs.toFinset ι.lft (some γ)).atom a)
    (hFr : FrameOf F.base F.level F.unprot v)
    (hMod : FromBC.Models (hideNaming γs.toFinset ι.lft) (Γ.kill γs.toFinset) v)
    (hDead : ∀ b, (hideNaming γs.toFinset ι.lft b).atom ∈ v.dead ↔ LftDead (Γ.kill γs.toFinset) b) :
    (∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
      (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded).SettlesLiveH (killT K v)) ∧
    (∀ q ∈ l_rest.map (fun p => (shareIn ι p.1, p.2)), ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
      q.1.SettlesLiveH (killT K v)) := by
  let ι' : Interp CAtom := { ι with lft := hideNaming γs.toFinset ι.lft }
  have hnone_eq : ι.lft none = ι'.lft none := (hideNaming_none (H := γs.toFinset) (ρ := ι.lft)).symm
  have hA' : AgreeI D Δ ι' s F := AgreeI.args_congr (ι₁ := ι) (ι₂ := ι') rfl hnone_eq hA
  refine ⟨fun K hK => ?_, fun q hq K hK => ?_⟩
  · obtain ⟨hFr', hMod', hDead'⟩ := kill_sealed_models (ι' := ι') hK hProt hLive hFr hMod hDead
    exact ts.endable hEnd_f.1 hEnd_f.2 ι' (killT K v) (hA'.forgetsHf hFr') (hA'.codes _)
      (hA'.aliveHf hFr') hMod' fun b hd => (hDead' b).mp (World.dead_iff.mp hd)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hFr', hMod', hDead'⟩ := kill_sealed_models (ι' := ι') hK hProt hLive hFr hMod hDead
    have hpeq : shareIn ι p.1 = shareIn ι' p.1 :=
      shareIn_lft_congr_all hnone_eq fun β hβ => by
        have hβlive : β ∈ (Γ.kill γs.toFinset).live :=
          Ty.lifetimes_of_validLifetimes (hEnd_r p hp).2.1 β hβ
        have hβnotH : β ∉ γs.toFinset := (Finset.mem_sdiff.mp (kill_isolated_live hnc ▸ hβlive)).2
        exact (hideNaming_of_not_mem (H := γs.toFinset) (ρ := ι.lft) hβnotH).symm
    rw [hpeq]
    have hend' : Ty.Endable D Δ (Γ.kill γs.toFinset) p.1 :=
      endable_kill_subset_of_valid Finset.Subset.rfl (hEnd_r p hp).1 (hEnd_r p hp).2.1
    exact ts.endable hend' (hEnd_r p hp).2.2 ι' (killT K v) (hA'.forgetsHf hFr') (hA'.codes _)
      (hA'.aliveHf hFr') hMod' fun b hd => (hDead' b).mp (World.dead_iff.mp hd)

/-- **L6-clean `Reorg.fold`** on `ClG` (`0 sorries`, zero `World`/`.dead`/`Islands2.` in signature!):
    packs `P_before` into `ownI (shareIn ι' τ_folded) ℓ_folded` using `ExAtom`s of `γs`, builds
    `readyOrSealed` across `τ_folded` and `l_rest`, and hides `γs`. -/
theorem clG_fold_list [RdIEmpty GF (LCode Loc BCK BC.Shape)] (ts : TypeSound D) (hA : AgreeI D Δ ι s F) {γs : List Lifetime}
    {P_before J : tProp GF (LCode Loc BCK BC.Shape)}
    {τ_folded : Ty} {ℓ_folded : Loc} {l_rest : List (Ty × Loc)}
    (hnd : γs.Nodup) (hsub : γs.toFinset ⊆ Γ.live) (hfr : γs.toFinset ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hJ : Adm F J)
    (hEnd_f : Ty.Endable D Δ (Γ.kill γs.toFinset) τ_folded ∧ τ_folded.WellFormed D Δ)
    (hEnd_r : ∀ p ∈ l_rest, Ty.Endable D Δ Γ p.1 ∧ p.1.ValidLifetimes (Γ.kill γs.toFinset) ∧ p.1.WellFormed D Δ)
    (hpack : ([∗list] γ ∈ γs, liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗ P_before ⊢
      upd (interp := interpL) (RawI.ownI (GF := GF) (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded) ℓ_folded)) :
    ClG (interpR := interpL) ι F Γ
        iprop(P_before ∗ ([∗list] p ∈ l_rest, RawI.ownI (GF := GF) (shareIn ι p.1) p.2) ∗ J) ⊢
      |==> (⌜F.Keeps ι { ι with lft := hideNaming γs.toFinset ι.lft }⌝ ∗
        ClG (interpR := interpL) { ι with lft := hideNaming γs.toFinset ι.lft } F (Γ.kill γs.toFinset)
          iprop(RawI.ownI (GF := GF) (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded) ℓ_folded ∗
            ([∗list] p ∈ l_rest, RawI.ownI (GF := GF) (shareIn ι p.1) p.2) ∗ J)) := by
  have := IslandsG.fin_persistent (interp := interpL)
  have heq : ([∗list] p ∈ l_rest, RawI.ownI (GF := GF) (shareIn ι p.1) p.2) ⊣⊢@{tProp GF (LCode Loc BCK BC.Shape)}
      ([∗list] p ∈ l_rest.map (fun p => (shareIn ι p.1, p.2)), RawI.ownI (GF := GF) p.1 p.2) :=
    bigSepL_map_eq (fun p : Ty × Loc => (shareIn ι p.1, p.2)) (fun q => RawI.ownI (GF := GF) q.1 q.2) l_rest
  refine (clG_mono (sep_mono_right (sep_mono_left heq.1))).trans ?_
  refine (clG_fold_gen (interpR := interpL) hnd hsub hfr hnc hJ hpack fun S => ?_).trans
    (BIUpdate.mono (sep_mono_right (clG_mono (sep_mono_right (sep_mono_left heq.2)))))
  iintro ⟨#HN, HPf, HPr⟩
  have hm1 : now (fun v =>
      (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ v.dead → ¬ v.le x a) ∧
      (∀ γ ∈ (Γ.kill γs.toFinset).live, ∀ a ∈ S, ¬ v.le (hideNaming γs.toFinset ι.lft (some γ)).atom a) ∧
      (∀ a ∈ S, a ∉ v.dead) ∧
      FrameOf F.base F.level F.unprot v ∧
      FromBC.Models (hideNaming γs.toFinset ι.lft) (Γ.kill γs.toFinset) v ∧
      (∀ b, (hideNaming γs.toFinset ι.lft b).atom ∈ v.dead ↔ LftDead (Γ.kill γs.toFinset) b)) ⊢@{tProp GF (LCode Loc BCK BC.Shape)}
      now (fun v => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded).SettlesLiveH (killT K (id v))) :=
    now_mono fun v ⟨hProt, hLive, _, hFr, hMod, hDead⟩ =>
      (clG_fold_settle ts hA hnc hEnd_f hEnd_r hProt hLive hFr hMod hDead).1
  have hm2 : now (fun v =>
      (∀ x, Prot F.level F.unprot x → ∀ a ∈ S, x ∉ v.dead → ¬ v.le x a) ∧
      (∀ γ ∈ (Γ.kill γs.toFinset).live, ∀ a ∈ S, ¬ v.le (hideNaming γs.toFinset ι.lft (some γ)).atom a) ∧
      (∀ a ∈ S, a ∉ v.dead) ∧
      FrameOf F.base F.level F.unprot v ∧
      FromBC.Models (hideNaming γs.toFinset ι.lft) (Γ.kill γs.toFinset) v ∧
      (∀ b, (hideNaming γs.toFinset ι.lft b).atom ∈ v.dead ↔ LftDead (Γ.kill γs.toFinset) b)) ⊢@{tProp GF (LCode Loc BCK BC.Shape)}
      now (fun v => ∀ p ∈ l_rest.map (fun p => (shareIn ι p.1, p.2)),
        ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → p.1.SettlesLiveH (killT K (id v))) :=
    now_mono fun v ⟨hProt, hLive, _, hFr, hMod, hDead⟩ =>
      (clG_fold_settle ts hA hnc hEnd_f hEnd_r hProt hLive hFr hMod hDead).2
  ihave ⟨%Zs1, HZ1, HR1⟩ := (ownI_readyOrSealed_one (GF := GF) (Loc := Loc) (Val := Val) (step := id) (F_t := (·.setHid S)) (S := S)
    (fun _ => le_rfl) (fun v => World.le_setHid v ↑S)
    (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded) ℓ_folded) $$ [HPf]
  · isplitl []; · iapply hm1; iexact HN
    · iexact HPf
  ihave ⟨%Zs2, HZ2, HR2⟩ := (ownI_readyOrSealed_list (GF := GF) (Loc := Loc) (Val := Val) (step := id) (F_t := (·.setHid S)) (S := S)
    (fun _ => le_rfl) (fun v => World.le_setHid v ↑S)
    (l_rest.map fun p => (shareIn ι p.1, p.2))) $$ [HPr]
  · isplitl []; · iapply hm2; iexact HN
    · iexact HPr
  iexists Zs1 ++ Zs2
  isplitl [HZ1 HZ2]
  · iapply (evFin_app (GF := GF) (C := LCode Loc BCK BC.Shape)); iframe HZ1 HZ2
  · ihave HR1' := (readyOrSealedAt_mono_Zs (C := LCode Loc BCK BC.Shape) (Zs₁ := Zs1) (Zs₂ := Zs1 ++ Zs2)
      fun _ hz => List.mem_append_left _ hz) $$ HR1
    ihave HR2' := (readyOrSealedAt_mono_Zs (C := LCode Loc BCK BC.Shape) (Zs₁ := Zs2) (Zs₂ := Zs1 ++ Zs2)
      fun _ hz => List.mem_append_right _ hz) $$ HR2
    have hjoin : iprop(IslandsI.readyOrSealed (Zs1 ++ Zs2) S (tick (·.setHid S)
          (RawI.ownI (GF := GF) (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded) ℓ_folded)) ∗
        IslandsI.readyOrSealed (Zs1 ++ Zs2) S (tick (·.setHid S)
          ([∗list] p ∈ l_rest.map (fun p => (shareIn ι p.1, p.2)), RawI.ownI (GF := GF) p.1 p.2))) ⊢@{tProp GF (LCode Loc BCK BC.Shape)}
        IslandsI.readyOrSealed (Zs1 ++ Zs2) S (tick (·.setHid S)
          iprop(RawI.ownI (GF := GF) (shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τ_folded) ℓ_folded ∗
            ([∗list] p ∈ l_rest.map (fun p => (shareIn ι p.1, p.2)), RawI.ownI (GF := GF) p.1 p.2))) :=
      IslandsI.readyOrSealedAt_sep.trans
        (fun v f => and_intro (and_elim_l.trans ((tick_sep (t := (·.setHid S))).2 v f)) and_elim_r)
    iapply hjoin
    iframe HR1' HR2'

/-- **L6-clean `Reorg.unfold` / `EvalStmt.matchAdt`** on `ClG` (`0 sorries`, zero `HiddenHalf`/`World`/`.dead`
    in signature!): unhides `ats`, unbinds `ats` from `ownCell_at`, and returns `ownO g τ ℓ`. -/
theorem clG_unfold_cell [IslandsG GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsO GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsEx GF (LCode Loc BCK BC.Shape) interpI]
    {γs : List Lifetime} {ats : List CAtom} {g : Option ℚ} {τ : Share CAtom BCK BC.Shape} {ℓ : Loc}
    {P : tProp GF (LCode Loc BCK BC.Shape)}
    (hlen : γs.length = ats.length) (hγnd : γs.Nodup) (hfr : ∀ γ ∈ γs, γ ∉ Γ.live) (hP : Stable P) :
    ClG (interpR := interpI) ι F Γ
        iprop(([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗
          RawI.ownCell_at (GF := GF) (ats.map (·.atom)).toFinset τ ℓ ∗ P) ⊢
      |==> (⌜F.Keeps ι { ι with lft := updateList ι.lft γs ats }⌝ ∗
        ClG (interpR := interpI) { ι with lft := updateList ι.lft γs ats } F (Γ.extend γs [])
          iprop(RawI.ownO (GF := GF) g τ ℓ ∗ P)) :=
  clG_unfold_with (interpR := interpI) hlen hγnd hfr RawI.ownCell_at_stable hP
    fun _ hdis => RawI.ownO_unbind_ex (GF := GF) (g := g) hdis

end TypesR

end BorrowCheck.BL.Clock