module

public import BorrowCheck.BL.Logic.RegIFin
public import BorrowCheck.BL.Logic.ModelLdIss

@[expose] public section

/-! The Iris realisation of the lodger's model (`complete-proof-final.md` §1.7 – §1.8): the registry `RegL` over a
    state `LSt` satisfying `LInvV`, whose preservation is THEOREM N. Beside the built cameras (holes, views, the log
    `γF`): the indexed certificates `γI` (ROOT / CHILD) and the epoch with the opened stack `γE`, whose one fragment is
    the writer's token `WrN n S`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

class RegLG (GF : BundledGFunctors) (C : outParam Type) where
  [ctG : GhostMapG GF Nat (Ct C) NMap]
  [epG : GhostMapG GF Nat (Nat × List Slot) NMap]
  γI : GName
  γE : GName

attribute [reducible, instance] RegLG.ctG RegLG.epG

/-- The certificates issued. -/
def IssI {C : Type} (Z : NMap (Ct C)) : Set (Ct C) := {x | ∃ k, get? Z k = some x}

theorem issI_insert {C : Type} {Z : NMap (Ct C)} {k : Nat} (x : Ct C) (hk : get? Z k = none) :
    IssI (insert Z k x) = insert x (IssI Z) := by
  ext y
  simp only [IssI, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨k', hk'⟩
    rw [LawfulPartialMap.get?_insert] at hk'
    split_ifs at hk' with h
    · exact .inl (Option.some.inj hk').symm
    · exact .inr ⟨k', hk'⟩
  · rintro (rfl | ⟨k', hk'⟩)
    · exact ⟨k, by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]⟩
    · refine ⟨k', ?_⟩
      rw [LawfulPartialMap.get?_insert, ite_eq_right (fun e => by subst e; rw [hk] at hk'; cases hk')]
      exact hk'

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C]

/-- The writer's token: the epoch `n` and the shown islands opened, the last first. -/
def WrN (n : Nat) (S : List Slot) : IProp GF := ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) 0 (n, S)

/-- The judgement's token. -/
def RdI (n : Nat) : IProp GF := WrN (GF := GF) (C := C) n []

/-- The certificate `(n, t, d, c, f)` has been issued, ROOT or CHILD. -/
def FzRN (n : Nat) (t : Slot) (d : Finset Atom) (c : C) (f : Finset (End C)) : IProp GF :=
  iprop(∃ (fl : Flag) (k : Nat), ghost_map_elem (RegLG.γI GF) DFrac.discard k (⟨n, t, d, c, f, fl⟩ : Ct C))

/-- The ROOT certificate `(n, r, {r.atom}, q, f)` has been issued. -/
def FzRoot (n : Nat) (r : Slot) (q : C) (f : Finset (End C)) : IProp GF :=
  iprop(∃ k : Nat, ghost_map_elem (RegLG.γI GF) DFrac.discard k (⟨n, r, {r.atom}, q, f, .root⟩ : Ct C))

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
instance FzRN_persistent {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)} :
    Persistent (FzRN (GF := GF) n t d c f) := by
  unfold FzRN; infer_instance

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
instance FzRoot_persistent {n : Nat} {r : Slot} {q : C} {f : Finset (End C)} :
    Persistent (FzRoot (GF := GF) n r q f) := by
  unfold FzRoot; infer_instance

variable (interp : C → W → LPropI GF C)

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
theorem ct_lookup {Z : NMap (Ct C)} {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)} :
    ⊢ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z -∗ FzRN (GF := GF) n t d c f -∗
      ⌜∃ fl, (⟨n, t, d, c, f, fl⟩ : Ct C) ∈ IssI Z⌝ ∗ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z := by
  unfold FzRN
  iintro HZ ⟨%fl, %k, Hk⟩
  icombine HZ Hk gives %hk
  iframe HZ
  ipureintro; exact ⟨fl, k, hk⟩

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
theorem root_lookup {Z : NMap (Ct C)} {m : Nat} {r : Slot} {q : C} {f : Finset (End C)} :
    ⊢ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z -∗ FzRoot (GF := GF) m r q f -∗
      ⌜(⟨m, r, {r.atom}, q, f, .root⟩ : Ct C) ∈ IssI Z⌝ ∗ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z := by
  unfold FzRoot
  iintro HZ ⟨%k, Hk⟩
  icombine HZ Hk gives %hk
  iframe HZ
  ipureintro; exact ⟨k, hk⟩

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
/-- Issue a certificate: a fresh persistent fragment. -/
theorem ct_issue {Z : NMap (Ct C)} (x : Ct C) :
    ⊢ (ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z : IProp GF) ==∗ ∃ Z' : NMap (Ct C),
      ⌜IssI Z' = insert x (IssI Z)⌝ ∗ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z' ∗
        ∃ k : Nat, ghost_map_elem (RegLG.γI GF) DFrac.discard k x := by
  obtain ⟨k, hk⟩ := fresh_key Z
  iintro HZ
  imod ghost_map_insert_persist k x hk $$ HZ with ⟨HZ, Hk⟩
  imodintro
  iexists insert Z k x
  iframe HZ
  isplitl []
  · ipureintro; exact issI_insert x hk
  · iexists k; iexact Hk

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
/-- (CAP): the writer's token with the authority gives the epoch and the opened stack. -/
theorem wr_agree {E : NMap (Nat × List Slot)} {n : Nat} {S : List Slot} :
    ⊢ ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E -∗ WrN (GF := GF) (C := C) n S -∗
      ⌜get? E 0 = some (n, S)⌝ ∗ ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E ∗ WrN (GF := GF) (C := C) n S := by
  unfold WrN
  iintro HE HW
  icombine HE HW gives %h
  iframe HE HW
  ipureintro; exact h

end Lodger

end BorrowCheck.BL.Islands2
