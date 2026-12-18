module

public import BorrowCheck.BL.Logic.RegIFzOpen
public import BorrowCheck.BL.Logic.ModelLdRegFin

@[expose] public section

/-! The lodger's registry with reads (`complete-proof-final.md` §1.8): the epoch map `γE` holds at `0` the writer's
    token `WrN n S` and at `1` the route token `RtE n r` (the epoch, the route of the read in progress); the gate holds
    the route token while no read is in progress, the judgement's token `WrN n []` while one is. A ticket of epoch
    `n`: the holes of the islands read and the route token. A capability is `CapE k n S` at `k = 0` (the writer's or
    the judgement's token) or `k = 1` (a ticket's route token): with the authority it gives the epoch (CAP). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C]

/-- A capability: the element `k` of the epoch map. -/
abbrev CapE (k n : Nat) (S : List Slot) : IProp GF := ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) k (n, S)

/-- The route token: the epoch of the read and its route, read last first. -/
abbrev RtE (n : Nat) (r : List Slot) : IProp GF := CapE (GF := GF) (C := C) 1 n r

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
theorem wrN_capE {n : Nat} {S : List Slot} : WrN (GF := GF) (C := C) n S = CapE (GF := GF) (C := C) 0 n S := rfl

/-- The gate: no read and the route token home, or a read and the judgement's token home. -/
def GateLR (ls : LSt W C) : IProp GF :=
  iprop((⌜ls.st.rt = []⌝ ∗ RtE (GF := GF) (C := C) ls.ep []) ∨ ∃ n : Nat, WrN (GF := GF) (C := C) n [])

variable (interp : C → W → LPropI GF C)

/-- The lodger's registry with reads (and parked ends `P_O` disjoint from the external footprint `O`). -/
def RegLR (w : W) (O : Finset (End C)) : IProp GF :=
  iprop(∃ (ls : LSt W C) (P_O : Finset (End C)) (H : NMap (Pin W C)) (V : NMap C) (Z : NMap (Ct C))
      (J : NMap (Slot × C × Finset (End C))) (E : NMap (Nat × List Slot)),
    ⌜ls.st.w = w ∧ ls.st.O = O ∪ P_O ∧ Disjoint O P_O ∧ LInvV ls ∧ Agree ls.st H V ∧ ls.I = IssI Z ∧ ls.F = IssF J ∧
      get? E 0 = some (ls.ep, ls.opn) ∧ get? E 1 = some (ls.ep, ls.st.rt)⌝ ∗
    ghost_map_auth (RegG.γH GF) (DFrac.own 1) H ∗ ghost_map_auth (RegG.γV GF) (DFrac.own 1) V ∗
    ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗
    ghost_map_auth (RegLG.γE GF) (DFrac.own 1) E ∗ GateLR (GF := GF) ls ∗ contents interp w ls.st ∗ RegX.XP P_O ls.st)

def updLR (w : W) (P : LPropI GF C) : LPropI GF C := UpdG (RegLR interp w) P

/-- A ticket of epoch `n`. -/
def TicketLR (n : Nat) (θ : List (Slot × Pin W C)) : LPropI GF C :=
  iprop(holes θ ∗ embed (RtE (GF := GF) (C := C) n (θ.map (·.1))))

/-- What the extra invariant asks of a read: it is kept by a take and a put at a view port. -/
class RegXRd (GF : BundledGFunctors) (W C : Type) [IWorld W] [Codes W C] [DecidableEq C] [RegX GF W C]
    [Liens W C] : Prop where
  rd_take : ∀ {P_O : Finset (End C)} {ls : LSt W C} {s : Slot} {i : Isl C} {q c : C} {f : Finset (End C)},
    LInvV ls → ls.st.TakePre s i (.view q) c f → P_O ⊆ ls.st.O →
    (RegX.XP P_O ls.st : IProp GF) ⊢ |==> RegX.XP P_O (ls.st.take s i (.view q) c f)
  rd_put : ∀ {P_O : Finset (End C)} {ls : LSt W C} {s : Slot} {i : Isl C} {q c : C} {f : Finset (End C)},
    LInvV ls → ls.st.PutPreX ls.Lg s i (.view q) c f c c f → P_O ⊆ ls.st.O →
    (RegX.XP P_O ls.st : IProp GF) ⊢ |==> RegX.XP P_O (ls.st.put s i (.view q) c c f)

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
theorem capE_agree {E : NMap (Nat × List Slot)} {k n : Nat} {S : List Slot} :
    ⊢ ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E -∗ CapE (GF := GF) (C := C) k n S -∗
      ⌜get? E k = some (n, S)⌝ ∗ ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E ∗ CapE (GF := GF) (C := C) k n S := by
  unfold CapE
  iintro HE HW
  icombine HE HW gives %h
  iframe HE HW
  ipureintro; exact h

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
theorem capE_clash {k n m : Nat} {S T : List Slot} :
    ⊢ CapE (GF := GF) (C := C) k n S -∗ CapE (GF := GF) (C := C) k m T -∗ False := by
  unfold CapE
  iintro H1 H2
  icases ghost_map_elem_ne (RegLG.γE GF (C := C)) k k (DFrac.own 1) (n, S) (m, T) $$ H1 H2 with %h
  exact absurd rfl h

/-- (CAP): a capability at `0` or `1` agrees with the epoch; at `0` also with the opened stack. -/
theorem cap_ep {ls : LSt W C} {E : NMap (Nat × List Slot)} {k n : Nat} {S : List Slot} (hk : k ≤ 1)
    (hE0 : get? E 0 = some (ls.ep, ls.opn)) (hE1 : get? E 1 = some (ls.ep, ls.st.rt))
    (h : get? E k = some (n, S)) : ls.ep = n ∧ (k = 0 → ls.opn = S) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · rw [hE0] at h; obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨h1, fun _ => h2⟩
  · rw [hE1] at h; exact ⟨(Prod.mk.inj (Option.some.inj h)).1, fun h => absurd h (by decide)⟩

/-- The registry opened at its certificates, its log and its epoch map; the table does not move. -/
theorem regLR_ghost {w : W} {O : Finset (End C)} {P Q : IProp GF}
    (h : ∀ (ls : LSt W C) (Z : NMap (Ct C)) (J : NMap (Slot × C × Finset (End C))) (E : NMap (Nat × List Slot)),
      ls.st.w = w → O ⊆ ls.st.O → LInvV ls → ls.I = IssI Z → ls.F = IssF J → get? E 0 = some (ls.ep, ls.opn) →
      get? E 1 = some (ls.ep, ls.st.rt) →
      ⊢ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z -∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗
        ghost_map_auth (RegLG.γE GF) (DFrac.own 1) E -∗ P -∗
        |==> ∃ (I' : Set (Ct C)) (F' : Set (Slot × C × Finset (End C))) (Z' : NMap (Ct C))
          (J' : NMap (Slot × C × Finset (End C))),
          ⌜LInvV { ls with I := I', F := F' } ∧ I' = IssI Z' ∧ F' = IssF J'⌝ ∗
          ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z' ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗
          ghost_map_auth (RegLG.γE GF) (DFrac.own 1) E ∗ Q) :
    ⊢ RegLR interp w O -∗ P -∗ |==> (RegLR interp w O ∗ Q) := by
  unfold RegLR
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩ HP
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1⟩ := hh
  imod (h ls Z J E hw (hO ▸ Finset.subset_union_left) hL hI hF hE hE1) $$ HZ HJ HE HP with
    ⟨%I', %F', %Z', %J', %hh', HZ, HJ, HE, HQ⟩
  obtain ⟨hL', hI', hF'⟩ := hh'
  have hGL : GateLR (GF := GF) ls ⊢ GateLR { ls with I := I', F := F' } := .rfl
  icases hGL $$ HG with HG
  imodintro
  iframe HQ
  iexists { ls with I := I', F := F' }, P_O, H, V, Z', J', E
  iframe HH HV HZ HJ HE HG Hc HX
  ipureintro
  exact ⟨hw, hO, hdP, hL', hA, hI', hF', hE, hE1⟩

theorem updLR_embed {w : W} {P Q : IProp GF} (h : ∀ O, ⊢ RegLR interp w O -∗ P -∗ |==> (RegLR interp w O ∗ Q)) :
    (embed P : LPropI GF C) ⊢ updLR interp w (embed Q) := by
  refine UpdG_of fun o f hd => ?_
  rw [embed_at]
  iintro ⟨HR, %hf, HP⟩
  subst hf
  imod (h (o ∪ ∅)) $$ HR HP with ⟨HR, HQ⟩
  imodintro
  iexists ∅
  isplitl []
  · ipureintro; exact hd
  iframe HR
  rw [embed_at]
  isplit
  · ipureintro; rfl
  · iexact HQ

theorem updLR_tok {w : W} {e : End C} {R0 G : IProp GF}
    (h : ∀ O, e ∈ O → ⊢ RegLR interp w O -∗ R0 -∗ |==> (RegLR interp w O ∗ R0 ∗ G)) :
    (tok e R0 : LPropI GF C) ⊢ updLR interp w (tok e iprop(R0 ∗ G)) := by
  refine UpdG_of fun o g hd => ?_
  rw [tok_at]
  iintro ⟨HR, %hg, HR0⟩
  subst hg
  imod (h (o ∪ {e}) (by simp)) $$ HR HR0 with ⟨HR, HR0, HG⟩
  imodintro
  iexists {e}
  isplitl []
  · ipureintro; exact hd
  iframe HR
  rw [tok_at]
  isplit
  · ipureintro; rfl
  · iframe

variable {interp} [Laws W C]

omit [RegX GF W C] [Liens W C] in
theorem ticketLR_elim {X : IProp GF} {n : Nat} {θ : List (Slot × Pin W C)} {g : Finset (End C)} :
    iprop(TicketLR (GF := GF) n θ ∗ embed X) g ⊢
      iprop(⌜g = bset C (θ.map (·.1))⌝ ∧ (holesI θ ∗ RtE (GF := GF) (C := C) n (θ.map (·.1)) ∗ X)) := by
  simp only [TicketLR, sep_at, embed_at]
  iintro ⟨%g₁, %g₂, %hg, ⟨%b₁, %b₂, %hb, Hc, %he, Ht⟩, %h2, Hx⟩
  icases holes_at θ b₁ $$ Hc with ⟨%hc, Hc⟩
  isplit
  · ipureintro
    rw [hg.1, hb.1, he, hc, h2]
    simp
  · iframe

omit [RegX GF W C] [Liens W C] in
theorem ticketLR_intro {X : IProp GF} {n : Nat} {θ : List (Slot × Pin W C)} (hn : (θ.map (·.1)).Nodup) :
    X ∗ holesI θ ∗ RtE (GF := GF) (C := C) n (θ.map (·.1)) ⊢
      iprop(embed X ∗ TicketLR (GF := GF) n θ) (bset C (θ.map (·.1))) := by
  have hc := holes_intro (GF := GF) θ hn
  simp only [TicketLR, sep_at, embed_at]
  iintro ⟨Hx, HC, Ht⟩
  iexists ∅
  iexists bset C (θ.map (·.1))
  isplit
  · ipureintro; exact ⟨(Finset.empty_union _).symm, Finset.disjoint_empty_left _⟩
  isplitl [Hx]
  · isplit
    · ipureintro; rfl
    · iexact Hx
  iexists bset C (θ.map (·.1))
  iexists ∅
  isplit
  · ipureintro; exact ⟨(Finset.union_empty _).symm, Finset.disjoint_empty_right _⟩
  isplitl [HC]
  · iapply hc; iexact HC
  · isplit
    · ipureintro; rfl
    · iexact Ht

end Lodger

end BorrowCheck.BL.Islands2
