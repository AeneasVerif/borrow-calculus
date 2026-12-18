module

public import BorrowCheck.BL.Sem.MatchOwnDSLoc

@[expose] public noncomputable section

/-! L4, located: the middle of case 3 without worlds in its statement. The lifetimes' facts are read at one world;
    the tag is an alternative of the ADT; DEAD-SELF (`AllLiveBelow`) and the walk in hand (`HandBelow`) are named
    hypotheses. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

theorem _root_.BorrowCheck.BL.GetAtG.setAtG {A K B : Type} [Leaf K B] {old U : Share A K B} {P : List SStepG} (h : GetAtG old U P)
    (new : Share A K B) : ∃ U', SetAtG old new U P U' := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | tup hu _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .tup hu h'⟩
  | con hu _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .con hu h'⟩
  | box hk hp _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .box hk hp h'⟩
  | ref hk hp _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .ref hk hp h'⟩
  | loan _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .loan h'⟩
  | shr _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .shr h'⟩
  | key _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .key h'⟩
  | own _ ih => obtain ⟨u', h'⟩ := ih; exact ⟨_, .own h'⟩

section Mid

open BorrowCheck.BC FromBC

variable [Adts] {Δ : DeclCtx} [AdtsDecls Δ] {T₀ : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {τs : List Ty} {ι : Interp CAtom}
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- The atoms `dl` are dead. -/
def DeadAll (dl : CAtom → Prop) : TP := iprop(□ ∀ m, ⌜dl m⌝ → Timed.dead m.atom)

/-- The atoms `lv` are alive. -/
def AliveAll (lv : CAtom → Prop) : TP := iprop(□ ∀ a, ⌜lv a⌝ → alive a.atom)

/-- The atoms `lv` are openable (alive and not hidden). -/
def OpenableAll (lv : CAtom → Prop) : TP := iprop(□ ∀ a, ⌜lv a⌝ → openable a.atom)

theorem now_forall_imp {φ : CAtom → Prop} {ν : CAtom → World → Prop} :
    (□ ∀ m, ⌜φ m⌝ → now (ν m)) ⊢@{TP} now (fun w => ∀ m, φ m → ν m w) := by
  by_cases hn : Nonempty CAtom
  · refine (?_ : _ ⊢@{TP} ∀ m, now (fun w => φ m → ν m w)).trans
      (now_forall (ν := fun m w => φ m → ν m w)).2
    iintro #H %m
    by_cases h : φ m
    · ihave H' := H $$ %m %h
      iapply (now_mono (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) (ν := ν m)
        (μ := fun w => φ m → ν m w) fun _ hw _ => hw)
      iexact H'
    · iapply (now_intro (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF)
        (ν := fun w => φ m → ν m w) fun _ h' => absurd h' h)
      iempintro
  · refine (?_ : _ ⊢@{TP} emp).trans (now_intro fun _ m => (hn ⟨m⟩).elim)
    iintro #H
    iempintro

/-- The lifetimes' facts read at one world. -/
theorem facts_at {dl lv : CAtom → Prop} :
    (□ ∀ m, ⌜dl m⌝ → Timed.dead m.atom) ∗ (□ ∀ a, ⌜lv a⌝ → alive a.atom) ⊢@{TP}
    ∃ w : World, ⌜(∀ m, dl m → dead w m = true) ∧ (∀ a, lv a → dead w a = false)⌝ ∧ now (· = w) := by
  iintro ⟨#Hd, #Hl⟩
  have h1 : (□ ∀ m, ⌜dl m⌝ → Timed.dead m.atom) ⊢@{TP} now (fun w => ∀ m, dl m → m.atom ∈ w.dead) :=
    now_forall_imp (GF := GF) (Loc := Loc) (φ := dl) (ν := fun m w => m.atom ∈ w.dead)
  have h2 : (□ ∀ a, ⌜lv a⌝ → alive a.atom) ⊢@{TP} now (fun w => ∀ m, lv m → m.atom ∉ w.dead) :=
    now_forall_imp (GF := GF) (Loc := Loc) (φ := lv) (ν := fun m w => m.atom ∉ w.dead)
  ihave H1 := h1 $$ Hd
  ihave H2 := h2 $$ Hl
  ihave H := (log_now_sep_now (GF := GF) (C := LCode Loc BCK Shape)) $$ [H1 H2]
  · isplitl [H1]; iexact H1; iexact H2
  ihave ⟨%w, %⟨h1, h2⟩, #Hw⟩ := (nowTagR (GF := GF) (Loc := Loc) (K := BCK) (B := Shape)) $$ H
  iexists w
  isplit
  · ipureintro
    refine ⟨fun m h => World.dead_iff.2 (h1 m h), fun a h => ?_⟩
    cases e : dead w a
    · rfl
    · exact absurd (World.dead_iff.1 e) (h2 a h)
  · iexact Hw

/-- The lifetimes' facts read at one world, with live atoms openable. -/
theorem facts_at_open {dl lv : CAtom → Prop} :
    (□ ∀ m, ⌜dl m⌝ → Timed.dead m.atom) ∗ (□ ∀ a, ⌜lv a⌝ → openable a.atom) ⊢@{TP}
    ∃ w : World, ⌜(∀ m, dl m → dead w m = true) ∧ (∀ a, lv a → dead w a = false ∧ a.atom ∉ w.hid)⌝ ∧ now (· = w) := by
  iintro ⟨#Hd, #Hl⟩
  have h1 : (□ ∀ m, ⌜dl m⌝ → Timed.dead m.atom) ⊢@{TP} now (fun w => ∀ m, dl m → m.atom ∈ w.dead) :=
    now_forall_imp (GF := GF) (Loc := Loc) (φ := dl) (ν := fun m w => m.atom ∈ w.dead)
  have h2 : (□ ∀ a, ⌜lv a⌝ → openable a.atom) ⊢@{TP} now (fun w => ∀ m, lv m → m.atom ∉ w.dead ∧ m.atom ∉ w.hid) :=
    now_forall_imp (GF := GF) (Loc := Loc) (φ := lv) (ν := fun m w => m.atom ∉ w.dead ∧ m.atom ∉ w.hid)
  ihave H1 := h1 $$ Hd
  ihave H2 := h2 $$ Hl
  ihave H := (log_now_sep_now (GF := GF) (C := LCode Loc BCK Shape)) $$ [H1 H2]
  · isplitl [H1]; iexact H1; iexact H2
  ihave ⟨%w, %⟨h1, h2⟩, #Hw⟩ := (nowTagR (GF := GF) (Loc := Loc) (K := BCK) (B := Shape)) $$ H
  iexists w
  isplit
  · ipureintro
    refine ⟨fun m h => World.dead_iff.2 (h1 m h), fun a h => ⟨?_, (h2 a h).2⟩⟩
    cases e : dead w a
    · rfl
    · exact absurd (World.dead_iff.1 e) (h2 a h).1
  · iexact Hw

end Mid

end BorrowCheck.BL.ResCore
