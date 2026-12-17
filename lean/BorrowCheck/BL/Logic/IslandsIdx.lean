module

public import BorrowCheck.BL.Logic.IslandsFin
public import BorrowCheck.BL.Logic.IslandsGS
public import BorrowCheck.BL.Logic.IslandsFz

@[expose] public noncomputable section

/-! L2: the registry's INDEXED reader interface (`complete-proof-final.md` §1.8, `lodger-r12.md` §1): the writer's
    token `WrN n S`, the judgement's `RdI n`, the epoch of a ticket, certificates `FzRN n` of an index, the ROOT token;
    a capability `K` is returned unchanged by every law that takes it. `IslandsIdx`: I-2 … I-10, I-14 … I-17;
    `IslandsIdxW`: I-1, the root of some epoch with no capability, I-12, I-13. I-11 is a law of `rawI` (L4). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C]

/-- The code operations the indexed laws name: `same` (the bracket's premise), the unfolding without read
    nodes that carries the side premise of each claim step (`ResC`), and I-9's equality up to erased lenders. -/
class IdxCodes (C : Type) [Codes World C] where
  same : (Slot → C → Prop) → (Atom → Prop) → C → C → Prop
  unfSC : World → (Slot → C → Prop) → (Atom → Prop) → C → C → Prop
  reqE : C → C → Prop

/-- The tokens whose types do not mention the interpretation (so that a reader below `rawI` can name them). -/
class IslandsIdxTok0 (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C] where
  WrN : Nat → List Slot → tProp GF C
  RdI : Nat → tProp GF C
  FzRN : Nat → Slot → Finset Atom → C → Finset (Islands2.End C) → IProp GF
  FzRoot : Nat → Slot → C → Finset (Islands2.End C) → IProp GF
  fzN_persistent (n : Nat) (t : Slot) (d : Finset Atom) (c : C) (f : Finset (Islands2.End C)) :
    Persistent (FzRN n t d c f)
  root_persistent (n : Nat) (t : Slot) (c : C) (f : Finset (Islands2.End C)) : Persistent (FzRoot n t c f)
  rdI_nobusy (n : Nat) : RdI n ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) (RdI n)
  rdI_wr (n : Nat) : RdI n ⊢ WrN n []
  wr_rdI (n : Nat) : WrN n [] ⊢ RdI n
  rdI_stable (n : Nat) : Stable (RdI n)
  rdI_avoid (n : Nat) {A : Finset Atom} : RdI n ⊢ avoid A (RdI n)

class IslandsIdxTok (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    [IslandsIdxTok0 GF C] (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X]
    [IslandsG GF C interp] where
  tkEp : IslandsG.Tk (interp := interp) → Nat

namespace IslandsIdxTok

variable [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C] {interp : C → tProp GF C} {X : Type}
  [SeatCodes C X] [IslandsG GF C interp] [IslandsIdxTok GF C interp]

abbrev WrN {interp : C → tProp GF C} [IslandsG GF C interp] [IslandsIdxTok GF C interp] (n : Nat) (S : List Slot) :
    tProp GF C := IslandsIdxTok0.WrN n S
abbrev RdI {interp : C → tProp GF C} [IslandsG GF C interp] [IslandsIdxTok GF C interp] (n : Nat) : tProp GF C :=
  IslandsIdxTok0.RdI (GF := GF) (C := C) n
abbrev FzRN {interp : C → tProp GF C} [IslandsG GF C interp] [IslandsIdxTok GF C interp] (n : Nat) (t : Slot)
    (d : Finset Atom) (c : C) (f : Finset (Islands2.End C)) : IProp GF :=
  IslandsIdxTok0.FzRN (GF := GF) n t d c f
abbrev FzRoot {interp : C → tProp GF C} [IslandsG GF C interp] [IslandsIdxTok GF C interp] (n : Nat) (t : Slot)
    (c : C) (f : Finset (Islands2.End C)) : IProp GF := IslandsIdxTok0.FzRoot (GF := GF) n t c f

theorem fzN_persistent (n : Nat) (t : Slot) (d : Finset Atom) (c : C) (f : Finset (Islands2.End C)) :
    Persistent (FzRN (interp := interp) n t d c f) := IslandsIdxTok0.fzN_persistent n t d c f
theorem root_persistent (n : Nat) (t : Slot) (c : C) (f : Finset (Islands2.End C)) :
    Persistent (FzRoot (interp := interp) n t c f) := IslandsIdxTok0.root_persistent n t c f
theorem rdI_nobusy (n : Nat) :
    RdI (interp := interp) n ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) (RdI (interp := interp) n) :=
  IslandsIdxTok0.rdI_nobusy n
theorem rdI_wr (n : Nat) : RdI (interp := interp) n ⊢ WrN (interp := interp) n [] := IslandsIdxTok0.rdI_wr n
theorem wr_rdI (n : Nat) : WrN (interp := interp) n [] ⊢ RdI (interp := interp) n := IslandsIdxTok0.wr_rdI n

end IslandsIdxTok

theorem IslandsIdxTok0.rdI_ready [Codes World C] [IslandsTok GF C] [Islands2.Laws World C] [IslandsIdxTok0 GF C] (n : Nat)
    {A : Finset Atom} : IslandsIdxTok0.RdI (GF := GF) (C := C) n ⊢ ready A (IslandsIdxTok0.RdI n) :=
  (IslandsIdxTok0.rdI_avoid n).trans avoid_ready

/-- A capability: the writer's token, the judgement's, or a ticket. -/
inductive Cap (Tk : Type) where
  | wr (n : Nat) (S : List Slot)
  | rdI (n : Nat)
  | tk (θ : Tk)

section Caps

variable [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C] {interp : C → tProp GF C} {X : Type} [SeatCodes C X]
  [IslandsG GF C interp] [IslandsIdxTok GF C interp]

abbrev Cp (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C]
    (interp : C → tProp GF C) {X : Type} [SeatCodes C X] [IslandsG GF C interp] : Type :=
  Cap (IslandsG.Tk (interp := interp))

def Cap.tok : Cp GF C interp → tProp GF C
  | .wr n S => IslandsIdxTok.WrN n S
  | .rdI n => IslandsIdxTok.RdI (interp := interp) n
  | .tk θ => IslandsG.Ticket θ

def Cap.ep : Cp GF C interp → Nat
  | .wr n _ => n
  | .rdI n => n
  | .tk θ => IslandsIdxTok.tkEp θ

def Cap.stk : Cp GF C interp → List Slot
  | .wr _ S => S
  | _ => []

/-- `K = Wr n S ∨ K = RdI n ∨ (K = Ticket θ ∧ tkEp θ = n)`. -/
def EpCap (n : Nat) (K : Cp GF C interp) : Prop := K.ep = n

def CurCap (n : Nat) (K : Cp GF C interp) : Prop := EpCap n K ∧ K.stk = []

def FzN (n : Nat) (t : Slot) (u : Finset Atom) (c : C) (f : Finset (Islands2.End C)) : tProp GF C :=
  iprop(∃ d : Finset Atom, liftI (IslandsIdxTok.FzRN (interp := interp) n t d c f) ∗ coversF u d)

end Caps

/-- I-2 … I-10, I-14 … I-17. -/
class IslandsIdx (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C] [IslandsIdxTok0 GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] [IslandsG GF C interp]
    [SeatReads GF C X interp] [IslandsIdxTok GF C interp] : Prop where
  fz_show {n : Nat} {K : Cp GF C interp} {s t : Slot} {d : Finset Atom} {c k : C} {f : Finset (Islands2.End C)} :
    Islands2.End.show t k ∈ f → EpCap n K →
    K.tok ∗ aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n s d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗
        ∃ ft : Finset (Islands2.End C), liftI (IslandsIdxTok.FzRN (interp := interp) n t d k ft))
  fz_key {n : Nat} {K : Cp GF C interp} {s t : Slot} {d : Finset Atom} {c k p : C} {f : Finset (Islands2.End C)}
      {m : Islands2.Mode} :
    Islands2.End.key t m k p ∈ f → EpCap n K →
    K.tok ∗ alive t.atom ∗ aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n s d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗
        ∃ ft : Finset (Islands2.End C), liftI (IslandsIdxTok.FzRN (interp := interp) n t (insert t.atom d) k ft))
  fz_claimS {n : Nat} {K : Cp GF C interp} {s t : Slot} {d : Finset Atom} {c p : C} {f : Finset (Islands2.End C)} :
    Islands2.End.claim t p ∈ f → EpCap n K →
    K.tok ∗ dead t.atom ∗ aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n s d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗ ∃ (ct : C) (ft : Finset (Islands2.End C)),
        SatF ct p ∗ liftI (IslandsTok.FinR t ct ft) ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n t d ct ft))
  isl_open {n : Nat} {t : Slot} {u : Finset Atom} {c : C} {f : Finset (Islands2.End C)} :
    IslandsIdxTok.RdI (interp := interp) n ∗ aliveD u ∗ FzN (interp := interp) n t u c f ⊢
      updOf (IslandsG.U (interp := interp)) iprop(stripAt f (interp c) ∗
        (stripAt f (interp c) -∗ updOf (IslandsG.U (interp := interp)) (IslandsIdxTok.RdI (interp := interp) n)))
  fz_cur {n m : Nat} {K : Cp GF C interp} {r : Slot} {q : C} {f : Finset (Islands2.End C)} :
    EpCap n K → r ∉ K.stk →
    K.tok ∗ alive r.atom ∗ liftI (IslandsIdxTok.FzRoot (interp := interp) m r q f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗ ∃ (c : C) (f' : Finset (Islands2.End C))
        (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom) (Q C' : C),
        ⌜IdxCodes.reqE Q C'⌝ ∧
        (liftI (IslandsIdxTok.FzRoot (interp := interp) n r c f') ∗ evLog Zs Ds ∗
        fact (fun w => IdxCodes.unfSC w (finOf Zs) (· ∈ Ds) q Q ∧ IdxCodes.unfSC w (finOf Zs) (· ∈ Ds) c C')))
  fin_fz {n : Nat} {K : Cp GF C interp} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (Islands2.End C)} :
    EpCap n K →
    K.tok ∗ dead t.atom ∗ aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n t d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗ liftI (IslandsTok.FinR t c f))
  root_cert {m : Nat} {r : Slot} {q : C} {f : Finset (Islands2.End C)} :
    IslandsIdxTok.FzRoot (interp := interp) m r q f ⊢ IslandsIdxTok.FzRN (interp := interp) m r {r.atom} q f
  fz_lvl {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (Islands2.End C)} :
    aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n t d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(∃ (l : ℚ) (p' : C), liftI (IslandsTok.LvlR t l p'))
  seat_live_fz {n : Nat} {K : Cp GF C interp} {w : World} {t : Slot} {d : Finset Atom} {c p' : C}
      {f : Finset (Islands2.End C)} {l : ℚ} {P : tProp GF C} {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    EpCap n K →
    IslandsG.Cl (interp := interp) w (quietAbove l (SeatCodes.seat c)
        iprop((K.tok ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n t d c f) ∗ aliveD d) ∗ P)) ∗
      SeatReads.stateR (interp := interp) S ∗ IslandsTok.LvlR t l p' ⊢
      |==> (⌜SeatReads.readsAt (interp := interp) S (SeatCodes.seat c)⌝ ∗
        IslandsG.Cl (interp := interp) w (quietAbove l (SeatCodes.seat c)
          iprop((K.tok ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n t d c f) ∗ aliveD d) ∗ P)) ∗
        SeatReads.stateR (interp := interp) S)

section NormU

variable [Codes World C] [IdxCodes C] [IslandsTok GF C]

/-- `c'` is `same` as `c` through final certificates and deaths held, in every functional log extending them. -/
def SameU (c c' : C) : tProp GF C :=
  iprop(∃ (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    ⌜∀ (L : Slot → C → Prop) (D : Atom → Prop), (∀ t c, finOf Zs t c → L t c) → FunL L → (∀ a, a ∈ Ds → D a) →
      IdxCodes.same L D c c'⌝ ∧ evLog Zs Ds)

variable {X : Type} [SeatCodes C X]

end NormU

/-- I-1, I-12, I-13: no built counterpart at the strength asked (the lodger's model, `Logic/ModelLd*.lean`). -/
class IslandsIdxW (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C] [IslandsIdxTok0 GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] [IslandsG GF C interp]
    [IslandsIdxTok GF C interp] : Prop where
  fz_rootK {n : Nat} {K : Cp GF C interp} {s : Slot} {c p : C} :
    EpCap n K →
    K.tok ∗ alive s.atom ∗ Key s .show c p ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗ Key s .show c p ∗
        ∃ f : Finset (Islands2.End C), liftI (IslandsIdxTok.FzRoot (interp := interp) n s c f))
  fz_root0 {s : Slot} {c p : C} :
    Key s .show c p ⊢ updOf (IslandsG.U (interp := interp)) iprop(Key s .show c p ∗
      ∃ (n : Nat) (f : Finset (Islands2.End C)), liftI (IslandsIdxTok.FzRoot (interp := interp) n s c f))
  show_out {n : Nat} {S : List Slot} {s : Slot} {c p p' : C} {l : ℚ} :
    IslandsIdxTok.WrN (interp := interp) n S ∗ alive s.atom ∗ Key s .show c p ∗ liftI (IslandsTok.LvlR s l p') ⊢
      updOf (IslandsG.U (interp := interp)) iprop(SeatedC l (SeatCodes.seat c) c (interp c) ∗
        Hole s (.key .show c p) ∗ IslandsIdxTok.WrN (interp := interp) (n + 1) (s :: S))
  show_in {n : Nat} {S : List Slot} {s : Slot} {c c' p p' : C} {l : ℚ}
      {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    IdxCodes.same (finOf Zs) (· ∈ Ds) c c' →
    evLog Zs Ds ∗ Hole s (.key .show c p) ∗
      liftI (IslandsTok.LvlR s l p') ∗ GuardC l (SeatCodes.seat c) c' (interp c') ∗
      IslandsIdxTok.WrN (interp := interp) n (s :: S) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(Key s .show c' p ∗ IslandsIdxTok.WrN (interp := interp) n S)

end BorrowCheck.BL.IslandsI
