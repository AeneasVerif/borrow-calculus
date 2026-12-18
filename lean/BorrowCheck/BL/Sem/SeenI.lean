module

public import BorrowCheck.BL.Sem.NarrowLPureLoc
public import BorrowCheck.BL.Sem.SeenIRLoc
public import BorrowCheck.BL.Sem.SeenIRStepLoc
public import BorrowCheck.BL.Sem.SeenIROwnLoc
public import BorrowCheck.BL.Sem.SeenIRValLoc
public import BorrowCheck.BL.Sem.SeenIRValOwnLoc
public import BorrowCheck.BL.Sem.SeenIRXLoc
public import BorrowCheck.BL.Sem.ShareRLoc
public import BorrowCheck.BL.Sem.RevealNestLoc

@[expose] public noncomputable section

/-! L4: READING (BC's capability `immut`). One linear state `seenI B σ ℓ` and a fixed API; `RdI` and `seenI` are
    irreducible, the rule layer uses them only through the lemmas below. A look is the owner's place read below the
    seen type, or a share on certificates with its deadline alive (`seenZ`). The shared reference `shrI` is `shrZ`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ σ' τ C P U : Share CAtom K B} {a b' m : CAtom} {ℓ : Loc} {b : B} {L : Layout B} {Bk : tProp GF (LCode Loc K B)}

/-- Reading: what is seen now is a place of `σ` at `ℓ`; `Bk` comes back at the end. -/
@[irreducible] def seenI (Bk : T) (σ : Share CAtom K B) (ℓ : Loc) : T := ResCore.seenR Bk σ ℓ

theorem seen_start : RdI ∗ ownI σ ℓ ⊢@{T} upd (seenI iprop(RdI ∗ ownI σ ℓ) σ ℓ) := by
  unfold seenI; rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.seen_startR

theorem seen_end : seenI Bk σ ℓ ⊢@{T} upd Bk := by
  unfold seenI; exact ResCore.seen_endR

theorem seen_sub : leF (σ, ℓ) (σ', ℓ) ∗ seenI Bk σ ℓ ⊢@{T} seenI Bk σ' ℓ := by
  unfold seenI; exact ResCore.seen_subR'

theorem seen_field {τs : List (Share CAtom K B)} {i : Nat} (hi : i < τs.length) :
    seenI Bk (.tuple τs) ℓ ⊢@{T} upd iprop(liftI (Mem.node ℓ τs.length) ∗
      (liftI (Mem.node ℓ τs.length) -∗ seenI Bk τs[i] (Mem.field GF ℓ i))) := by
  unfold seenI; exact ResCore.seen_fieldR hi

theorem seen_cfield {σs : List (Share CAtom K B)} {n i : Nat} (hi : i < σs.length) :
    seenI Bk (.con b n σs) ℓ ⊢@{T} upd iprop(liftI (Mem.cnode ℓ b n σs.length) ∗
      (liftI (Mem.cnode ℓ b n σs.length) -∗ seenI Bk σs[i] (Mem.cfield GF ℓ n i))) := by
  unfold seenI; exact ResCore.seen_cfieldR hi

theorem seen_tag {alts : List (Nat × List (Share CAtom K B))} :
    seenI Bk (.variant b alts) ℓ ⊢@{T} upd iprop(∃ n τs, ⌜(n, τs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n τs.length) ∗ (liftI (Mem.cnode ℓ b n τs.length) -∗ seenI Bk (.variant b alts) ℓ))) := by
  unfold seenI; exact ResCore.seen_tagAllR

theorem seen_void : seenI Bk (.variant b []) ℓ ⊢@{T} upd (iprop(False) : T) := by
  unfold seenI; exact ResCore.seen_voidR

theorem seen_loan : †a.atom ∗ seenI Bk (.life .none a P) ℓ ⊢@{T} seenI Bk P ℓ := by
  unfold seenI; exact ResCore.seen_loanR

theorem seen_show : seenI Bk (.life .show a σ) ℓ ⊢@{T} seenI Bk σ ℓ := by
  unfold seenI; exact ResCore.seen_showR

theorem seen_owner [IslandsOpenTriv GF (LCode Loc K B) interpI] : openable a.atom ∗ seenI Bk (.life (.edit C P) a σ) ℓ ⊢@{T} upd (seenI Bk C ℓ) := by
  unfold seenI; exact ResCore.seen_ownerR (Val := Val)

theorem seen_ptr_box (hk : Leaf.isRef (K := K) b = false) : seenI Bk (.ptr b τ) ℓ ⊢@{T}
    upd iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ seenI Bk τ ℓ')) := by
  unfold seenI; exact ResCore.seen_ptr_boxR hk

theorem seen_edit_x [IslandsOpenTriv GF (LCode Loc K B) interpI] : openable a.atom ∗ seenI Bk (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T}
    upd iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (seenI Bk C ℓ'))) := by
  unfold seenI; exact ResCore.seen_edit_xR

theorem seen_shr_x (hk : Leaf.isRef (K := K) b = true) : alive a.atom ∗ seenI Bk (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T}
    upd iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (seenI Bk U ℓ'))) := by
  unfold seenI; exact ResCore.seen_shr_xR hk

/-- The reference a stored shared reference holds, at its own lifetime, and the look's way back. -/
theorem seen_ref (hk : Leaf.isRef (K := K) b = true) : alive a.atom ∗ seenI Bk (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T}
    upd iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd iprop(shrI U a.atom ℓ' ∗ Bk))) := by
  unfold seenI; exact ResCore.seen_refR hk

/-- A value read at a copyable type the seen type is read-below. -/
theorem seen_val [MemSub GF Loc Val B] {σc : Share CAtom K B} {S : Mem.St GF} (hc : σc.Dup) :
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ seenI Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ seenI Bk σ ℓ)) := by
  unfold seenI; exact ResCore.seen_valR hc

/-- A reading started from a shared reference. -/
theorem shrStart : alive a.atom ∗ shrI U a.atom ℓ ∗ RdI ⊢@{T} upd (seenI RdI U ℓ) := by
  unfold seenI; rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shrStartR

/-! ## The shared reference -/

theorem ownP_read_intro : shrI U a.atom ℓ ⊢@{T} ownP true (.life (.read U) a (.none L)) ℓ := ResCore.ownP_read_introR

theorem shrI_shorten : incl b'.atom a.atom ∗ shrI U a.atom ℓ ⊢@{T} shrI U b'.atom ℓ := ResCore.shrI_shortenR

theorem shrI_dead {π : Access CAtom K B} : †m.atom ∗ shrI (.life π m σ) a.atom ℓ ⊢@{T} shrI σ a.atom ℓ := ResCore.shrI_deadR

theorem shrI_show : shrI (.life .show m σ) a.atom ℓ ⊢@{T} shrI σ a.atom ℓ := ResCore.shrI_showR

theorem shrI_field {σs : List (Share CAtom K B)} {i : Nat} (hi : i < σs.length) :
    alive a.atom ∗ RdI ∗ shrI (.tuple σs) a.atom ℓ ⊢@{T} upd iprop(RdI ∗ shrI σs[i] a.atom (Mem.field GF ℓ i)) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shrI_fieldR hi

theorem shrI_cfield {x : Atom} {σs : List (Share CAtom K B)} {n i : Nat} (hi : i < σs.length) :
    alive x ∗ RdI ∗ shrI (.con b n σs) x ℓ ⊢@{T} upd iprop(RdI ∗ shrI σs[i] x (Mem.cfield GF ℓ n i)) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shrI_cfieldR hi

theorem shrI_box {τ : Share CAtom K B} (hk : Leaf.isRef (K := K) b = false) :
    alive a.atom ∗ RdI ∗ shrI (.ptr b τ) a.atom ℓ ⊢@{T} upd iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗
      (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ upd iprop(RdI ∗ shrI τ a.atom ℓ'))) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shrI_boxR hk

/-- Crossing a live edit under a share: an issuance at the live owner, the share kept at `a`. -/
theorem shrI_owner {τ : Share CAtom K B} :
    incl a.atom m.atom ∗ alive a.atom ∗ alive m.atom ∗ RdI ∗ shrI (.life (.edit C P) m τ) a.atom ℓ ⊢@{T} upd iprop(RdI ∗ shrI C a.atom ℓ) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shrI_ownerR

/-- Through a stored `&mut` under a share: the pointer cell, then the share of the content, kept at `a`. -/
theorem shrI_edit :
    incl a.atom m.atom ∗ alive a.atom ∗ alive m.atom ∗ RdI ∗ shrI (.ptr b (.life (.edit C P) m (.none L))) a.atom ℓ ⊢@{T}
      upd iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd iprop(RdI ∗ shrI C a.atom ℓ'))) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shrI_editR

/-- Share a place at any type a seat can hold. -/
theorem share_ownLO {g : Option ℚ} (hs : g = none → τ.silent (fun _ => true) = false) :
    alive a.atom ∗ ownO g τ ℓ ⊢@{T} upd iprop(ownO g (.life .show a τ) ℓ ∗ shrI τ a.atom ℓ) := share_ownLR hs

/-- Re-share a place of a lender type at its atom. -/
theorem reshareO {g : Option ℚ} (hs : g = none → τ.silent (fun _ => true) = false) :
    alive a.atom ∗ ownO g (.life .show a τ) ℓ ⊢@{T} upd iprop(ownO g (.life .show a τ) ℓ ∗ shrI τ a.atom ℓ) := reshareR hs

/-- Narrowing a shared reference by the tag a read observes, at its root. -/
theorem shr_narrowX {S : Mem.St GF} {p : List NStep} (hn : U.NarrowPathL p) :
    liftI (Mem.state S) ∗ alive a.atom ∗ readLiveN U p ∗ shrI U a.atom ℓ ∗ RdI ⊢@{T}
      upd iprop(∃ (k : Nat) (U' : Share CAtom K B) (ℓk : Loc) (v : Val) (vs : List Val) (b' : B),
        ⌜U.NarrowAt p k U' ∧ Reach S ℓ p ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs⌝ ∧
        (liftI (Mem.state S) ∗ shrI U' a.atom ℓ ∗ RdI)) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shr_narrowX_twin hn

end BorrowCheck.BL.RawI
