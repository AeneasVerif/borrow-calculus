module

public import BorrowCheck.BL.Sem.MatchRefShowLoc
public import BorrowCheck.BL.Sem.MatchOwnMidLoc
public import BorrowCheck.BL.Sem.MatchRefHandLoc
public import BorrowCheck.BL.Sem.PlainCodeLoc

@[expose] public noncomputable section

/-! L4, located: case 4 at the owner's loan `ownO g (shw A T₀) ℓ`: the output `RefOut` of its root, the head of a
    live lender, the write-back below a lender. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Worlds (dead dead_mono)

section Root

open BorrowCheck.BC FromBC

variable [Adts] {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- A vacant head or a lender's. -/
def HdLend (h : Head CAtom BCK Shape) : Prop := (∃ L, h = .none L) ∨ ∃ T L, h = .show T L

theorem hollow_hd_show {d : CAtom → Bool} :
    ∀ {T T' : Share CAtom BCK Shape} {L : Layout Shape}, T.hd d = .show T' L → T.hollow d = true →
      T'.hollow d = true
  | .pin _ σ, _, _, h, hh => hollow_hd_show (T := σ) (by simpa [Share.hd] using h) (by simpa [Share.hollow] using hh)
  | .life π a σ, T', L, h, hh => by
    by_cases ha : d a = true
    · rw [Share.hd_dead ha] at h
      refine hollow_hd_show h ?_
      cases π <;> simp_all [Share.hollow]
    · simp only [Share.hd, ha, ite_false, Bool.false_eq_true] at h
      cases π with
      | «show» => simp only [Access.head, Head.show.injEq] at h; obtain ⟨rfl, -⟩ := h; simpa [Share.hollow] using hh
      | none => simp at h
      | read _ => simp at h
      | edit _ _ => simp only [Access.head] at h; split at h <;> cases h
  | .val _, _, _, h, _ => by simp [Share.hd] at h
  | .empty _, _, _, h, _ => by simp [Share.hd] at h
  | .tuple _, _, _, h, _ => by simp [Share.hd] at h
  | .variant _ alts, _, _, h, _ => by cases alts <;> simp [Share.hd] at h
  | .ptr _ _, _, _, h, _ => by simp [Share.hd] at h
  | .none _, _, _, h, _ => by simp [Share.hd] at h
  | .nom _ _ _ _, _, _, h, _ => by
    unfold Share.hd Head.ofNomAlts at h
    split at h
    · simp at h
    · split at h <;> simp at h
  | .fn _ _ _, _, _, h, _ => by simp [Share.hd] at h
  | .ex _ _, _, _, h, _ => by
    unfold Share.hd Head.ofEx at h
    split at h <;> simp at h

theorem match_layout_lend {le : Rel World CAtom BCK Shape} {v : World} {h h' : Head CAtom BCK Shape}
    (hl : HdLend h') (m : h.Match le v h') : h.layout = h'.layout := by
  rcases hl with ⟨L, rfl⟩ | ⟨T, L, rfl⟩ <;> cases h <;> simp_all [Head.Match, Head.layout]

/-- A shared lender over `R` stays below a vacant or lender's head wherever it lives. -/
theorem leHf_show_of_lend {w : World} {s : CAtom} {R T : Share CAtom BCK Shape} (hR : w ⊩ R ≤ₕ T)
    (hT : ∀ v, w ≤ v → dead v s = false → HdLend (T.hd (dead v))) : w ⊩ .life .show s R ≤ₕ T := by
  have hR' := leHf_iff.1 hR
  refine leHf_iff.2 ⟨fun v hv => ⟨?_, by rw [Share.hdR_show]; exact (hR'.1 v hv).2⟩, hR'.2.show_left⟩
  cases e : dead v s
  · have hl := hT v hv e
    have hlay := match_layout_lend hl (hR'.1 v hv).1
    rw [Share.layout_hd] at hlay
    simp only [Share.hd, e, ite_false, Bool.false_eq_true, Access.head]
    rcases hl with ⟨L, hL⟩ | ⟨T', L, hL⟩ <;> rw [hL] at hlay ⊢ <;> simp only [Head.Match, Head.layout] at hlay ⊢
    · exact hlay
    · refine ⟨hlay, fun hs => hollow_hd_show hL (hollow_of_leHf (leHf_mono hR hv) ?_)⟩
      simpa [Head.silent] using hs
  · rw [Share.hd_dead (show dead v s = true from e)]; exact (hR'.1 v hv).1

theorem setAtG_lend {d : CAtom → Bool} {old new T T' : Share CAtom BCK Shape} {ss : List SStepG}
    (hS : SetAtG old new T ss T') (ho : ¬ HdLend (old.hd d)) (hT : HdLend (T.hd d)) : HdLend (T'.hd d) := by
  induction hS with
  | nil => exact absurd hT ho
  | tup _ _ _ => simp [Share.hd, HdLend] at hT
  | con _ _ _ => simp [Share.hd, HdLend] at hT
  | box _ _ _ _ => simp [Share.hd, HdLend] at hT
  | ref _ _ _ _ => simp [Share.hd, HdLend] at hT
  | @loan m u u' _ _ ih =>
    by_cases hm : d m = true
    · rw [Share.hd_dead hm] at hT ⊢; exact ih hT
    · simp [Share.hd, hm, HdLend]
  | @shr m u u' _ _ ih =>
    by_cases hm : d m = true
    · rw [Share.hd_dead hm] at hT ⊢; exact ih hT
    · simp [Share.hd, hm, HdLend]
  | @key a C C' P₁ L _ _ _ =>
    by_cases ha : d a = true
    · rw [Share.hd_dead ha] at hT ⊢; exact hT
    · simp only [Share.hd, ha, ite_false, Bool.false_eq_true, Access.head, HdLend] at hT
      split at hT <;> simp at hT
  | @own a m C C' P₁ F _ _ _ =>
    by_cases ha : d a = true
    · rw [Share.hd_dead ha] at hT ⊢; exact hT
    · simp only [Share.hd, ha, ite_false, Bool.false_eq_true, Access.head, HdLend] at hT
      split at hT <;> simp at hT

/-- The put-back of a witness lender below the bound after a write below the head. -/
theorem show_putS {w : World} {s A : CAtom} {X R T T' old new : Share CAtom BCK Shape} {ss : List SStepG}
    (hle : w ⊩ .life .show s X ≤ₕ .life .show A T) (hS : SetAtG old new T ss T')
    (ho : ∀ v : World, ¬ HdLend (old.hd (dead v))) (h : w ⊩ R ≤ₕ .life .show A T') :
    w ⊩ .life .show s R ≤ₕ .life .show A T' := by
  obtain ⟨hF, hP, hd⟩ := leHf_show_iff.1 h
  refine leHf_show_iff.2 ⟨leF_show_left.2 hF, hP.show_left, fun v hv hA => leHf_show_of_lend (hd v hv hA) ?_⟩
  intro u hu e
  have h3 := (leHf_show_iff.1 hle).2.2 u (hv.trans hu) (dead_mono hu hA)
  have m := ((leHf_iff.1 h3).1 u le_rfl).1
  simp only [Share.hd, e, ite_false, Bool.false_eq_true, Access.head] at m
  exact setAtG_lend hS (ho u) (Head.match_show_left m)

/-- What case 4 gives at the owner's loan: the reads to the reference and below it, and the owner at every content
    the write of the narrowed reference gives. -/
def RefOut (n : Nat) (S : Mem.St GF) (g : Option ℚ) (A β : CAtom) (T₀ U : Share CAtom BCK Shape) (ℓ : Loc)
    (ss : List SStepG) (b : Shape) (L₁ : Layout Shape) (p : List NStep) : TP :=
  iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
    ∃ (v : Val) (ℓz ℓ_y : Loc) (Ly : Layout Shape) (U' : Share CAtom BCK Shape) (k : Nat) (ℓk : Loc) (vk : Val)
      (bk : Shape) (vs : List Val),
      ⌜ReadsPLG S ℓ T₀ ss v ∧ Mem.reads S ℓz v ∧ Mem.IsPtr (GF := GF) v b ℓ_y Ly ∧
        U.NarrowAt p k U' ∧ RawI.Reach S ℓ_y p ℓk ∧ Mem.reads S ℓk vk ∧
        Mem.IsCon (GF := GF) (Loc := Loc) vk bk k vs⌝ ∧
      ∀ T₀', ⌜SetAtG (.ptr b (.life (.read U) β (.none L₁))) (.ptr b (.life (.read U') β (.none L₁))) T₀ ss T₀'⌝ →
        ownO g (.life .show A T₀') ℓ)

theorem lives_facts {ι : Interp CAtom} {Γ : LftCtx} :
    iprop(□ (∀ b, ⌜liveIn ι Γ b⌝ → Timed.alive b) ∗ □ (∀ b, ⌜∃ β, LftDead Γ β ∧ (ι.lft β).atom = b⌝ → †b)) ⊢@{TP}
    DeadAll (GF := GF) (Loc := Loc) (fun m => ∃ α, LftDead Γ α ∧ m = ι.lft α) ∗
      AliveAll (GF := GF) (Loc := Loc) (fun m => ∃ α, LftLiveOpt Γ α ∧ m = ι.lft α) := by
  unfold DeadAll AliveAll
  iintro ⟨#Hl, #Hd⟩
  isplitl []
  · imodintro; iintro %m %hm
    obtain ⟨α, hα, rfl⟩ := hm
    iapply Hd; ipureintro; exact ⟨α, hα, rfl⟩
  · imodintro; iintro %m %hm
    obtain ⟨α, hα, rfl⟩ := hm
    cases α with
    | none => exact hα.elim
    | some β => iapply Hl; ipureintro; exact ⟨β, hα, rfl⟩

theorem lives_facts_open {ι : Interp CAtom} {Γ : LftCtx} :
    iprop(□ (∀ b, ⌜liveIn ι Γ b⌝ → Timed.openable b) ∗ □ (∀ b, ⌜∃ β, LftDead Γ β ∧ (ι.lft β).atom = b⌝ → †b)) ⊢@{TP}
    DeadAll (GF := GF) (Loc := Loc) (fun m => ∃ α, LftDead Γ α ∧ m = ι.lft α) ∗
      OpenableAll (GF := GF) (Loc := Loc) (fun m => ∃ α, LftLiveOpt Γ α ∧ m = ι.lft α) := by
  unfold DeadAll OpenableAll
  iintro ⟨#Hl, #Hd⟩
  isplitl []
  · imodintro; iintro %m %hm
    obtain ⟨α, hα, rfl⟩ := hm
    iapply Hd; ipureintro; exact ⟨α, hα, rfl⟩
  · imodintro; iintro %m %hm
    obtain ⟨α, hα, rfl⟩ := hm
    cases α with
    | none => exact hα.elim
    | some β => iapply Hl; ipureintro; exact ⟨β, hα, rfl⟩

end Root

end BorrowCheck.BL.ResCore
