module

public import BorrowCheck.BL.Sem.RawI
public import BorrowCheck.BL.Logic.Islands

@[expose] public noncomputable section

/-! L4: seats of located codes. The seat of `(σ, ℓ)` is `ℓ`; it has a cell there when the head of `σ` is a cell head
    (a value, an empty cell, a tuple or one-alternative variant node, a pointer, a function cell; through pins and
    through an owner node whose continuation has a cell head). The memory reads every such cell. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

theorem ptr_reads_loc {S : Mem.St GF} {ℓ ℓ' : Loc} {b : B} {L : Layout B} :
    Mem.state S ∗ Mem.ptr (GF := GF) ℓ b ℓ' L ⊢
      ⌜∃ v, Mem.reads S ℓ v ∧ Mem.Fits (GF := GF) (Loc := Loc) v (.ptr b L)⌝ := by
  unfold Mem.ptr
  iintro ⟨HS, %v, Hpt, %hp, -⟩
  icases Mem.pt_reads (S := S) (ℓ := ℓ) (v := v) $$ [HS Hpt] with %hr
  · iframe
  ipureintro
  exact ⟨v, hr, Mem.fits_ptr hp⟩

theorem keep_reads {S : Mem.St GF} {A : IProp GF} {φ : Prop} (h : Mem.state S ∗ A ⊢ ⌜φ⌝) :
    liftI (Mem.state S) ∗ liftI A ⊢@{T} iprop(⌜φ⌝ ∗ (liftI (Mem.state S) ∗ liftI A)) :=
  liftI_sep.2.trans ((liftI_mono ((and_intro h .rfl).trans persistent_and_sep_mp)).trans
    (liftI_sep.1.trans (sep_mono ((lift_mono Graded.embed_pure).trans lift_pure.1) liftI_sep.1)))

theorem cell_reads_raw {S : Mem.St GF} : ∀ (σ : Share CAtom K B) (ℓ : Loc),
    liftI (Mem.state S) ∗ rawI σ ℓ ⊢@{T}
      iprop(⌜CellHead σ → ∃ v, Mem.reads S ℓ v⌝ ∗ (liftI (Mem.state S) ∗ rawI σ ℓ))
  | .val k, ℓ => by
    rw [rawI]
    refine (keep_reads (K := K) ?_).trans (sep_mono_left (pure_mono fun h _ => h))
    unfold leafI
    iintro ⟨HS, %v, Hp, -⟩
    iapply (pure_mono (fun h => ⟨v, h⟩) : iprop(⌜Mem.reads S ℓ v⌝) ⊢ _)
    iapply Mem.pt_reads; iframe
  | .empty L, ℓ => by
    rw [rawI]
    refine (keep_reads (K := K) ?_).trans (sep_mono_left (pure_mono fun h _ => h))
    unfold Mem.cell
    iintro ⟨HS, %v, Hp, -⟩
    iapply (pure_mono (fun h => ⟨v, h⟩) : iprop(⌜Mem.reads S ℓ v⌝) ⊢ _)
    iapply Mem.pt_reads; iframe
  | .tuple σs, ℓ => by
    rw [rawI]
    iintro ⟨HS, Hn, HR⟩
    ihave H := keep_reads (K := K) (S := S) (A := Mem.node ℓ σs.length)
      (φ := ∃ v, Mem.reads S ℓ v) (Mem.node_reads.trans (pure_mono fun ⟨vs, _, h⟩ => ⟨_, h⟩)) $$ [HS Hn]
    · iframe
    icases H with ⟨Hp, HS, Hn⟩
    icases Hp with %h
    isplitl []
    · ipureintro; exact fun _ => h
    iframe
  | .variant b alts, ℓ => by
    match alts with
    | [(n, σs)] =>
      rw [rawI, rawAltsI]
      iintro ⟨HS, Hn, HR⟩
      ihave H := keep_reads (K := K) (S := S) (A := Mem.cnode ℓ b n σs.length)
        (φ := ∃ v, Mem.reads S ℓ v) (Mem.cnode_reads.trans (pure_mono fun ⟨v, _, _, _, h⟩ => ⟨v, h⟩)) $$ [HS Hn]
      · iframe
      icases H with ⟨Hp, HS, Hn⟩
      icases Hp with %h
      isplitl []
      · ipureintro; exact fun _ => h
      iframe
    | [] =>
      iintro ⟨HS, HR⟩
      isplitl []
      · ipureintro; intro h; cases h
      iframe
    | _ :: _ :: _ =>
      iintro ⟨HS, HR⟩
      isplitl []
      · ipureintro; intro h; cases h
      iframe
  | .ptr b σ, ℓ => by
    rw [rawI]
    iintro ⟨HS, %ℓ', Hp, HB, HR⟩
    ihave H := keep_reads (K := K) (S := S) (A := Mem.ptr ℓ b ℓ' σ.layout)
      (φ := ∃ v, Mem.reads S ℓ v) (ptr_reads_loc.trans (pure_mono fun ⟨v, h, _⟩ => ⟨v, h⟩)) $$ [HS Hp]
    · iframe
    icases H with ⟨Hq, HS, Hp⟩
    icases Hq with %h
    isplitl []
    · ipureintro; exact fun _ => h
    iframe
  | .fn n ats b, ℓ => by
    match n with
    | .decl k =>
      rw [rawI]
      refine (keep_reads (K := K) ?_).trans (sep_mono_left (pure_mono fun h _ => h))
      unfold fnCellI
      iintro ⟨HS, %v, Hp, -⟩
      iapply (pure_mono (fun h => ⟨v, h⟩) : iprop(⌜Mem.reads S ℓ v⌝) ⊢ _)
      iapply Mem.pt_reads; iframe
    | .ty t =>
      iintro ⟨HS, HR⟩
      isplitl []
      · ipureintro; intro h; cases h
      iframe
  | .pin x σ, ℓ => by
    rw [rawI]
    iintro ⟨HS, %hx, HR⟩
    ihave H := cell_reads_raw σ ℓ $$ [HS HR]
    · iframe
    icases H with ⟨Hq, HS, HR⟩
    icases Hq with %h
    isplitl []
    · ipureintro; intro hc; cases hc with | pin hc => exact h hc
    iframe
    ipureintro; exact ⟨hx, trivial⟩
  | .none L, ℓ => by
    iintro ⟨HS, HR⟩
    isplitl []
    · ipureintro; intro h; cases h
    iframe
  | .nom b kc ats σs, ℓ => by
    iintro ⟨HS, HR⟩
    isplitl []
    · ipureintro; intro h; cases h
    iframe
  | .life π a σ, ℓ => by
    by_cases hc : CellHead (Share.life π a σ)
    · obtain ⟨C, P, hσ, rfl⟩ : ∃ C P, CellHead σ ∧ π = .edit C P := by
        cases hc with | edit h => exact ⟨_, _, h, rfl⟩
      have hn : ∀ L, σ ≠ Share.none L := fun L e => by subst e; cases hσ
      rw [rawI_owner hn]
      iintro ⟨HS, Hl, HK, HO⟩
      ihave ⟨#Hd, HR⟩ := ownerK_notLoan (GF := GF) (a := a.atom) (s := a) (P := P) (σ := σ) (ℓ := ℓ)
        (fun b U e => by subst e; cases hσ) $$ HO
      ihave H := cell_reads_raw σ ℓ $$ [HS HR]
      · iframe
      icases H with ⟨Hq, HS, HR⟩
      icases Hq with %h
      isplitl []
      · ipureintro; intro _; exact h hσ
      ihave HO := ownerK_dead (GF := GF) (a := a.atom) (s := a) (P := P) (σ := σ) (ℓ := ℓ) $$ [HR]
      · isplitl []; iexact Hd; iexact HR
      iframe

    · iintro ⟨HS, HR⟩
      isplitl []
      · ipureintro; intro h; exact absurd h hc
      iframe
termination_by σ => σ.size
decreasing_by all_goals simp only [Share.size]; omega

/-- The memory reads the cell of every content at its seat. -/
instance seatReadsLoc : SeatReads GF (LCode Loc K B) Loc interpI where
  MemS := Mem.St GF
  stateR := Mem.state
  readsAt S ℓ := ∃ v, Mem.reads S ℓ v
  cell_reads {S c} := (cell_reads_raw c.1 c.2).trans
    (sep_mono_left (pure_mono fun h x ⟨hx, hc⟩ => hx ▸ h hc))

end BorrowCheck.BL.RawI
