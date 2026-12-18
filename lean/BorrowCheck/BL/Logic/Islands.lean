module

public import BorrowCheck.BL.Logic.Timed
public import BorrowCheck.BL.Logic.IslandsEnds
public import Mathlib.Data.Rat.Defs

@[expose] public noncomputable section

/-! L2: the registry "islands" as an interface over time-indexed propositions. Every world lambda the
    layers above need is a NAMED notion of this file (`leF`, `lerF`, `settledOnF`, `inert`, `ready`); above L2
    only these names, the tokens and the class are used. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2.Seat

/-- Seats and cells of codes. `cellAt x c`: the content `c` has a cell of its own at the seat `x`. Which ends a content
    holds is NOT read off its code: a code names atoms, not slots, and two islands at one atom with one promise `P`
    give `(.tuple [claim a P, claim a P], ℓ)` a footprint `{claim s₁ P, claim s₂ P}` from which no reading of the code
    can single out the slots (`seat-s1-defs.md` 4); the evidence is the footprint (`IslandsI.holdsE`). -/
class SeatCodes (C : Type) (X : outParam Type) where
  seat : C → X
  celled : C → Prop
  cellAt : X → C → Prop
  /-- `e` may be the end at the structural head of `c` (through addresses and owner edits: the claim of a loan, the
      outer show key of a lender); a relation, since a code names atoms, not slots. -/
  headE : C → End C → Prop

open SeatCodes

variable {C X : Type} [SeatCodes C X]

/-- The ends that may be evidence for a seat: a claim (at its promise's seat) or a show key (at its code's seat). -/
def evSeat : End C → Option X
  | .show _ c => some (seat c)
  | .claim _ p => some (seat p)
  | _ => none

/-- The footprint `f` holds at most one head end of `c`. -/
def HeadUniq (c : C) (f : Finset (End C)) : Prop :=
  ∀ e ∈ f, ∀ e' ∈ f, SeatCodes.headE c e → SeatCodes.headE c e' → e = e'

end BorrowCheck.BL.Islands2.Seat

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew)
open Islands2.Seat (SeatCodes)

/-- Time-indexed propositions graded by the ends of the registry. -/
abbrev tProp (GF : BundledGFunctors) (C : Type) [DecidableEq C] := Timed (Islands2.End C) (IProp GF)

/-- A key edits (with a promise) or shows (narrowing along `ler`; the promise is unused). An inert key is
    not a mode: it is an edit key with an `inert` certificate. -/
inductive KMode where
  | edit
  | show
deriving DecidableEq

/-- What a hole remembers: the key it was taken from. -/
inductive HPort (C : Type) where
  | key (m : KMode) (c p : C)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C]

def keyEnd (s : Slot) : KMode → C → C → Islands2.End C
  | .edit, c, p => .key s .edit c p
  | .show, c, _ => .show s c

def killT (A : Finset Atom) (w : World) : World := IWorld.kill w A.toList

theorem killT_infl (A : Finset Atom) : Infl (killT A) := fun w => IWorld.le_kill w A.toList

/-- The ends that may be held across `kill A`. -/
def readyF (A : Finset Atom) (w : World) (e : Islands2.End C) : Prop :=
  ReadyNew (killT A w) (Newly w (killT A w)) e

/-! ## Named notions -/

/-- `c` is below `c'` from now on. -/
def leF (c c' : C) : tProp GF C := fact fun w => Codes.le w c c'

/-- `c` is below `c'` for readers from now on. -/
def lerF (c c' : C) : tProp GF C := fact fun w => Codes.ler w c c'

/-- `c` settles on the atoms that newly die at `kill A`. -/
def settledOnF (A : Finset Atom) (c : C) : tProp GF C :=
  now fun w => Codes.settlesOn (killT A w) (Newly w (killT A w)) c

/-- `c` settles in every future (BC's `Funded`). -/
def fundedF (c : C) : tProp GF C := fact fun w => Codes.settles w c

/-- The real dues of `c` are met in every future. -/
def fundedOnF (c : C) : tProp GF C := fact fun w => Codes.settlesOn w (IWorld.dead w ·) c

/-- `c` settles once `A` is dead. -/
def settledAfter (A : Finset Atom) (c : C) : tProp GF C := now fun w => Codes.settles (killT A w) c

/-- The certificate that an edit key is ready in every future. -/
def inert (s : Slot) (c p : C) : tProp GF C := fact fun w => Ready w (.key s .edit c p)

/-- Ready for `kill A`: every end held is newly ready. -/
def ready (A : Finset Atom) (P : tProp GF C) : tProp GF C := only (readyF A) P

/-- `P` held at exactly the footprint `f`. -/
def atFp (f : Finset (Islands2.End C)) (P : tProp GF C) : tProp GF C := fun w g => iprop(⌜g = f⌝ ∧ P w g)

/-- A time-independent token holding exactly the end `e`. -/
def tokT (e : Islands2.End C) (R : IProp GF) : tProp GF C := lift (Graded.tok e R)

/-! ## Tokens -/

/-- The ghost part of each token. -/
class IslandsTok (GF : BundledGFunctors) (C : Type) where
  KeyR : Slot → KMode → C → C → IProp GF
  ClaimR : Slot → C → IProp GF
  HoleR : Slot → HPort C → IProp GF
  ViewR : Slot → C → IProp GF
  /-- The level of an island with its promise (the seats; persistent, one per slot). -/
  LvlR : Slot → ℚ → C → IProp GF
  /-- The reader's certificate `(t, d, c, f)` has been issued (independent of the interpretation). -/
  FzR : Slot → Finset Atom → C → Finset (Islands2.End C) → IProp GF
  /-- The final certificate `(t, c, f)`: the island `t` holds exactly `c` with the ends `f` until it is gone. -/
  FinR : Slot → C → Finset (Islands2.End C) → IProp GF

section Tokens

variable [IslandsTok GF C]

def Key (s : Slot) (m : KMode) (c p : C) : tProp GF C := tokT (keyEnd s m c p) (IslandsTok.KeyR s m c p)

def Claim (s : Slot) (p : C) : tProp GF C := tokT (.claim s p) (IslandsTok.ClaimR (C := C) s p)

def Hole (s : Slot) (π : HPort C) : tProp GF C := tokT (.busy s) (IslandsTok.HoleR s π)

def View (s : Slot) (q : C) : tProp GF C := liftI (IslandsTok.ViewR (C := C) s q)

/-- An owner's key: an edit key marked `own` (its atom dies only once the content is funded). -/
def KeyO (s : Slot) (c p : C) : tProp GF C := tokT (.key s .own c p) (IslandsTok.KeyR s .edit c p)

end Tokens

/-- The pointwise lifting of an update at a fixed time. -/
def updOf (U : World → Graded (Islands2.End C) (IProp GF) → Graded (Islands2.End C) (IProp GF))
    (P : tProp GF C) : tProp GF C := fun w => U w (P w)

section Splits

variable [IslandsTok GF C]

/-- `c` is below `p` once the claims of ended islands logged by final certificates held are unfolded
    (`SatF`, written before the log's names). -/
def leU (c p : C) : tProp GF C :=
  iprop(∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    ⌜Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) c R⌝ ∧
      ((([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2)) ∗ [∗list] m ∈ Ds, dead m) ∗ leF R p))

/-- A finite list of certified pulls, then `X`. `Dl t q c₁ f₁` is what the registry delivers for the claim `t` on
    `q`. -/
def Opens (Dl : Slot → C → C → Finset (Islands2.End C) → tProp GF C) (X : tProp GF C) : Nat → tProp GF C
  | 0 => X
  | n + 1 => iprop(X ∨ ∃ (t : Slot) (q c₁ : C) (f₁ : Finset (Islands2.End C)), dead t.atom ∗ Claim t q ∗
      liftI (IslandsTok.FinR t c₁ f₁) ∗ (Dl t q c₁ f₁ -∗ Opens Dl X n))

/-- `c'` is below `c` after every functional unfolding through the certificates and deaths held (`NLe`, written
    before the log's names). -/
def nleU (c' c : C) : tProp GF C :=
  iprop(∃ (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    (([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2)) ∗ [∗list] m ∈ Ds, dead m) ∗
      fact fun w => ∀ (L : Slot → C → Prop) (D : Atom → Prop), (∀ t c, (fun t c => ∃ f, (t, c, f) ∈ Zs) t c → L t c) →
        (∀ t c c', L t c → L t c' → c = c') → (∀ a, (· ∈ Ds) a → D a) → (∀ a, D a → Islands.IWorld.dead w a) →
        ∀ R, Codes.unf (W := World) L D c R → ∃ R', Codes.unf (W := World) L D c' R' ∧ ∀ v, w ≤ v → Codes.le v R' R)

/-- The delivery of a certified pull, below the promise after unfolding. -/
def Dl0X (interp : C → tProp GF C) (_ : Slot) (q c₁ : C) (f₁ : Finset (Islands2.End C)) : tProp GF C :=
  iprop(leU c₁ q ∗ atFp f₁ (interp c₁))

/-- `NormSplitX` with every answer below after unfolding (`nleU`). -/
def NormSplitY (interp : C → tProp GF C) (G : World → C → Prop) : Prop :=
  ∀ c, interp c ⊢ iprop(∃ d, nleU d c ∗ ((now (G · d) ∗ interp d) ∨ ∃ t q, dead t.atom ∗
    ((Claim t q ∗ (∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗ ∃ c', nleU c' d ∗ interp c')) ∨
     (∃ p, Key t .show q p ∗ ∀ f,
        (Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) iprop(∃ c', nleU c' d ∗ interp c') n)))))

/-- `Exh` with the pulled content certified and below the promise after unfolding. -/
def ExhY (interp : C → tProp GF C) (t : Slot) (q : C) (A : tProp GF C) : tProp GF C :=
  iprop((Claim t q ∗ (∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗ A)) ∨
    (∃ p, Key t .show q p ∗ ∀ f, (Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) A n)))

end Splits

section Seats

variable {X : Type} [SeatCodes C X]

/-- `P` is held at a footprint containing the end `e`. -/
def holdsE (e : Islands2.End C) (P : tProp GF C) : tProp GF C := fun w f => iprop(⌜e ∈ f⌝ ∧ P w f)

/-- The content `P` of code `c` is seated at `x` above the level `l`: a cell of its own at `x`, or it holds the end at
    the head of `c`, a claim or a show key at `x` of an island of higher level. -/
def SeatedC [IslandsTok GF C] (l : ℚ) (x : X) (c : C) (P : tProp GF C) : tProp GF C :=
  iprop((⌜SeatCodes.cellAt x c⌝ ∧ P) ∨ ∃ (e : Islands2.End C) (l' : ℚ) (p' : C),
    ⌜SeatCodes.headE c e ∧ Islands2.Seat.evSeat e = some x ∧ l < l'⌝ ∧
      (holdsE e P ∗ liftI (IslandsTok.LvlR e.slot l' p')))

/-- The guard of `lend` / `put`: the code is celled, at the seat `x`, and its content seated there above `l`. -/
def GuardC [IslandsTok GF C] (l : ℚ) (x : X) (c : C) (P : tProp GF C) : tProp GF C :=
  iprop(⌜SeatCodes.celled c ∧ SeatCodes.seat c = x⌝ ∧ SeatedC l x c P)

/-- The memory read at a seat: a cell of a content is readable in the memory state. -/
class SeatReads (GF : BundledGFunctors) (C : Type) [DecidableEq C] (X : outParam Type) [SeatCodes C X]
    (interp : outParam (C → tProp GF C)) where
  MemS : Type
  stateR : MemS → IProp GF
  readsAt : MemS → X → Prop
  cell_reads {S : MemS} {c : C} :
    liftI (stateR S) ∗ interp c ⊢ iprop(⌜∀ x, SeatCodes.cellAt x c → readsAt S x⌝ ∗ (liftI (stateR S) ∗ interp c))

/-- `DlS` below the promise after unfolding. -/
def DlSX [IslandsTok GF C] (interp : C → tProp GF C) (t : Slot) (q c₁ : C) (f₁ : Finset (Islands2.End C)) :
    tProp GF C :=
  iprop(∃ (l₀ : ℚ) (p₀ : C), leU c₁ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
    SeatedC l₀ (SeatCodes.seat q) c₁ (atFp f₁ (interp c₁)))

/-- A seated answer below `d` after unfolding. -/
def AnsSY [IslandsTok GF C] (interp : C → tProp GF C) (l : ℚ) (d : C) : tProp GF C :=
  iprop(∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interp c'))

/-- `NormSplitSX` with every answer below after unfolding (`nleU`). -/
def NormSplitSY [IslandsTok GF C] (interp : C → tProp GF C) (G : World → C → Prop) (l : ℚ) : Prop :=
  ∀ c, SeatedC l (SeatCodes.seat c) c (interp c) ⊢ iprop(∃ d, nleU d c ∗
    ((now (G · d) ∗ SeatedC l (SeatCodes.seat d) d (interp d)) ∨
    ∃ t q, dead t.atom ∗
      ((Claim t q ∗ (∀ (c₀ : C) (l₀ : ℚ) (p₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (SeatCodes.seat q) c₀ (interp c₀) -∗ AnsSY interp l d)) ∨
      (∃ p, Key t .show q p ∗ ∀ f,
        (DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) (AnsSY interp l d) n)))))

end Seats

/-! ## The registry over a reading of codes

`interp c` is the content a code bounds; it may be defined from the tokens (no circularity: the tokens
are a class of their own). -/

/-- The data and laws of the registry, for the reading `interp` of codes, with seats: the laws that store a content
    (`lend`, `put`, `lendShow`) take a guard (`GuardC`: a cell at the seat, or an evidence end
    of higher level in the footprint); `take`, `pull`, `cut`, `done` give the content back seated at the island's
    level; the levels are read off the registry (`claim_lvl`, `key_lvl`, `show_lvl`, `hole_lvl`, `view_lvl`). -/
class IslandsG (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] where
  /-- The update `⇛` at a fixed time. -/
  U : World → Graded (Islands2.End C) (IProp GF) → Graded (Islands2.End C) (IProp GF)
  /-- The sealed state: the clock reads `w` and the proposition is the whole registry. -/
  Cl : World → tProp GF C → IProp GF
  /-- What a reader owes back: the islands of its read (a tree), whose contents it holds read-only. -/
  Tk : Type
  Ticket : Tk → tProp GF C
  upd_intro {P : tProp GF C} : P ⊢ updOf U P
  upd_mono {P Q : tProp GF C} : (P ⊢ Q) → updOf U P ⊢ updOf U Q
  upd_trans {P : tProp GF C} : updOf U (updOf U P) ⊢ updOf U P
  upd_frame_r {P Q : tProp GF C} : updOf U P ∗ Q ⊢ updOf U iprop(P ∗ Q)
  lvl_persistent (s : Slot) (l : ℚ) (p : C) : Persistent (IslandsTok.LvlR (GF := GF) s l p)
  fin_persistent (t : Slot) (c : C) (f : Finset (Islands2.End C)) : Persistent (IslandsTok.FinR (GF := GF) t c f)
  lvl_agree {s : Slot} {l l' : ℚ} {p p' : C} :
    IslandsTok.LvlR (GF := GF) s l p ∗ IslandsTok.LvlR s l' p' ⊢ ⌜l = l' ∧ p = p'⌝
  /-- Capability permitting edit-island operations (`lend`, `take`, `own_mark`) on non-hidden atoms.
      Default: `Unit` / `emp` / `True` (base model without hidden existentials). -/
  OpenCap : Type := Unit
  OpenR : OpenCap → IProp GF := fun _ => emp
  OpenOk : OpenCap → Atom → Prop := fun _ _ => True
  /-- Lend at a live non-sealed atom a content at its own code, at any promise. -/
  lend {a : Atom} {c : C} (p : C) {l : ℚ} {κ : OpenCap} :
    OpenOk κ a →
    liftI (OpenR κ) ∗ openable a ∗ GuardC l (SeatCodes.seat p) c (interp c) ⊢
      updOf U iprop(liftI (OpenR κ) ∗ ∃ s, ⌜s.atom = a⌝ ∧ (Key s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p)))
  /-- Open a live non-sealed edit island: its content comes out at its code. -/
  take {s : Slot} {c p : C} {l : ℚ} {κ : OpenCap} :
    OpenOk κ s.atom →
    liftI (OpenR κ) ∗ openable s.atom ∗ Key s .edit c p ∗ liftI (IslandsTok.LvlR s l p) ⊢
      updOf U iprop(liftI (OpenR κ) ∗ SeatedC l (SeatCodes.seat p) c (interp c) ∗ Hole s (.key .edit c p))
  /-- Close an edit key with a new content, registered at its own code. -/
  put {s : Slot} {c p c' : C} {l : ℚ} :
    Hole s (.key .edit c p) ∗ liftI (IslandsTok.LvlR s l p) ∗ GuardC l (SeatCodes.seat p) c' (interp c') ⊢
      updOf U (Key s .edit c' p)
  /-- Lend and share at once at a live atom: a shown island is exact, its content is of its code. -/
  lendShow {a : Atom} {c : C} {l : ℚ} :
    alive a ∗ GuardC l (SeatCodes.seat c) c (interp c) ⊢
      updOf U iprop(∃ s, ⌜s.atom = a⌝ ∧ (Key s .show c c ∗ View s c ∗ liftI (IslandsTok.LvlR s l c)))
  /-- The level of a claim's island, with its promise. -/
  claim_lvl {s : Slot} {p : C} : Claim s p ⊢ updOf U iprop(Claim s p ∗ ∃ (l : ℚ), liftI (IslandsTok.LvlR s l p))
  /-- The level of an edit key's island, with its promise. -/
  key_lvl {s : Slot} {c p : C} :
    Key s .edit c p ⊢ updOf U iprop(Key s .edit c p ∗ ∃ (l : ℚ), liftI (IslandsTok.LvlR s l p))
  /-- The level of a shown island (its promise is the code it was shown at). -/
  show_lvl {s : Slot} {c p : C} :
    Key s .show c p ⊢ updOf U iprop(Key s .show c p ∗ ∃ (l : ℚ) (p' : C), liftI (IslandsTok.LvlR s l p'))
  /-- `normX` with the answers below after unfolding. -/
  normY (G : World → C → Prop) (hG : NormSplitY interp G) {c : C} :
    interp c ⊢ updOf U iprop(∃ c', nleU c' c ∗ now (G · c') ∗ interp c')
  /-- `normSX` with the answers below after unfolding. -/
  normSY (G : World → C → Prop) {l : ℚ} (hG : NormSplitSY interp G l) {c : C} :
    SeatedC l (SeatCodes.seat c) c (interp c) ⊢
      updOf U iprop(∃ c', nleU c' c ∗ now (G · c') ∗ SeatedC l (SeatCodes.seat c') c' (interp c'))
  /-- Drop an edit key whose code, unfolded through final certificates held and deaths, is ready in every
      future (`inertX`). -/
  dropX {s : Slot} {c p : C} :
    iprop((∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) c R⌝ ∧
        ((([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2)) ∗ [∗list] m ∈ Ds, dead m) ∗
          fact fun w => Codes.settles w R ∧ (Islands.IWorld.dead w s.atom → Codes.le w R p))) ∗
      Key s .edit c p) ⊢ updOf U emp
  /-- Drop a claim: the island's content stays in the registry as garbage. -/
  drop_claim {s : Slot} {p : C} : Claim s p ⊢ updOf U emp
  /-- Drop a show key whose code, unfolded through final certificates held and deaths, has its real dues met for
      ever (`fundedOnX`). -/
  drop_showX {s : Slot} {c p : C} :
    iprop((∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) c R⌝ ∧
        ((([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2)) ∗ [∗list] m ∈ Ds, dead m) ∗
          fact fun w => Codes.settlesOn w (IWorld.dead w ·) R)) ∗
      Key s .show c p) ⊢ updOf U emp
  /-- The ends of a content settled on the dying atoms through the log `Zs` are ready for the kill through `Zs`
      (`readyX`). Model: `Laws.fits_readyOnX`. -/
  interp_readyX (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C))) (c : C) :
    iprop((∃ R : C, now fun w => Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Zs) (IWorld.dead w ·) c R ∧
      Codes.settlesOn (killT A w) (Newly w (killT A w)) R) ∗ interp c) ⊢
      only (fun w e => Islands2.ReadyNewX (fun t c => ∃ f, (t, c, f) ∈ Zs) (IWorld.dead w ·) (killT A w)
        (Newly w (killT A w)) e) (interp c)
  cl_mono {w : World} {P Q : tProp GF C} : (P ⊢ Q) → Cl w P ⊢ Cl w Q
  /-- The sealed state commutes with an existential (over the propositions themselves: no universe of its own;
      `cl_exists` is the form over any type). -/
  cl_existsP {w : World} {Φ : tProp GF C → Prop} : Cl w iprop(∃ Q, ⌜Φ Q⌝ ∧ Q) ⊢ ∃ Q, ⌜Φ Q⌝ ∧ Cl w Q
  run {w : World} {P : tProp GF C} : Cl w (updOf U P) ⊢ |==> Cl w P
  get {w : World} {P : tProp GF C} : Cl w P ⊢ Cl w iprop(now (· = w) ∗ P)
  cl_embed {w : World} {R : IProp GF} {P : tProp GF C} : Cl w iprop(liftI R ∗ P) ⊣⊢ R ∗ Cl w P
  /-- Capability permitting `tick_killX` across parked caller frames.
      Default: `Unit` / `emp` / `True` (base model without parked frames). -/
  KillCap : Type := Unit
  KillR : KillCap → IProp GF := fun _ => emp
  KillOk : KillCap → World → Finset Atom → Prop := fun _ _ _ => True
  tick_killX {w : World} {P : tProp GF C} (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C)))
      {κ : KillCap} :
      KillOk κ w A →
      Cl w iprop(liftI (KillR κ) ∗ ([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2)) ∗
        only (fun w e => Islands2.ReadyNewX (fun t c => ∃ f, (t, c, f) ∈ Zs) (IWorld.dead w ·) (killT A w)
          (Newly w (killT A w)) e) (tick (killT A) P)) ⊢
        |==> Cl (killT A w) iprop(liftI (KillR κ) ∗ P)
  tick_constrain {w : World} {P : tProp GF C} (a b : Atom) : b ∉ w.dead → b ∉ w.hid →
    Cl w (tick (IWorld.constrain · a b) P) ⊢ |==> Cl (IWorld.constrain w a b) P
  /-- A fresh atom that no end held mentions. -/
  fresh {w : World} {P : tProp GF C} (X : Finset Atom) :
    Cl w P ⊢ |==> ∃ a, ⌜a ∉ X ∧ w.Fresh a⌝ ∗ Cl w (only (fun _ e => ¬ e.supp (W := World) a) P)
  /-- The ends held mention finitely many atoms. -/
  cl_bound {w : World} {P : tProp GF C} :
    Cl w P ⊢ ∃ L : Nat, Cl w (only (fun _ e => ∀ a, e.supp (W := World) a → a < L) P)

export IslandsG (Cl)

/-- The owner's mark: an edit key held on a live atom becomes an owner's key and back; on a dead atom an owner's key
    is an inert key through an unfolding (`inertX`). Model: `retag` between `edit` and `own`, `PartLog.ownDead`. -/
class IslandsO (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] [IslandsG GF C interp] where
  own_mark {s : Slot} {c p : C} {κ : IslandsG.OpenCap (interp := interp)} :
    IslandsG.OpenOk (interp := interp) κ s.atom →
    liftI (IslandsG.OpenR (interp := interp) κ) ∗ openable s.atom ∗ Key s .edit c p ⊢
      updOf (IslandsG.U (interp := interp)) iprop(liftI (IslandsG.OpenR (interp := interp) κ) ∗ KeyO s c p)
  own_unmark {s : Slot} {c p : C} : alive s.atom ∗ KeyO s c p ⊢ updOf (IslandsG.U (interp := interp)) (Key s .edit c p)
  own_inertX {s : Slot} {c p : C} :
    dead s.atom ∗ KeyO s c p ⊢ updOf (IslandsG.U (interp := interp))
      iprop((∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
        ⌜Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) c R⌝ ∧
          ((([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2)) ∗ [∗list] m ∈ Ds, dead m) ∗
            fact fun w => Codes.settles w R ∧ (Islands.IWorld.dead w s.atom → Codes.le w R p))) ∗
        Key s .edit c p)

variable [IslandsTok GF C] {interp : C → tProp GF C} {X : Type} [SeatCodes C X] [IslandsG GF C interp]

/-- `⇛`: the update, pointwise in time. -/
abbrev upd (P : tProp GF C) : tProp GF C := updOf (IslandsG.U (interp := interp)) P

theorem cl_exists {w : World} {X : Sort _} {P : X → tProp GF C} :
    Cl (interp := interp) w iprop(∃ x, P x) ⊢ ∃ x, Cl (interp := interp) w (P x) :=
  (IslandsG.cl_mono (exists_elim fun x => (and_intro (pure_intro ⟨x, rfl⟩) .rfl).trans
      (exists_intro (Ψ := fun Q => iprop(⌜∃ x, Q = P x⌝ ∧ Q)) (P x)))).trans <|
    IslandsG.cl_existsP.trans <| exists_elim fun _ => pure_elim_left fun ⟨x, h⟩ =>
      h ▸ exists_intro (Ψ := fun x => Cl (interp := interp) w (P x)) x

/-! ## Mentioning no dying atom -/

/-- The end `e` mentions no atom that newly dies at `kill A`. -/
def avoidsE (A : Finset Atom) (w : World) (e : Islands2.End C) : Prop :=
  ∀ a, Newly w (killT A w) a → ¬ e.supp (W := World) a

/-- Every end held mentions no atom that newly dies at `kill A`. -/
def avoid (A : Finset Atom) (P : tProp GF C) : tProp GF C := only (avoidsE A) P

theorem avoid_ready {A : Finset Atom} {P : tProp GF C} [Laws World C] : avoid A P ⊢ ready A P :=
  only_imp fun _ _ h => Islands2.readyNew_of_supp h

/-- An end that mentions no atom of `N` is ready for a kill whose newly dying atoms are in `N`. -/
theorem avoidN_ready [Laws World C] {A N : Finset Atom} {P : tProp GF C} :
    only (fun _ e => ∀ a ∈ N, ¬ e.supp (W := World) a) P ∗ now (fun w => ∀ a, Newly w (killT A w) a → a ∈ N) ⊢
      ready A P :=
  sep_comm.1.trans <| now_sep.1.trans fun _ _ => pure_elim_left fun hN =>
    and_mono_left (pure_mono fun h e he => Islands2.readyNew_of_supp fun a ha hs => h e he a (hN a ha) hs)

/-! ## Leaves of `avoid`: a ticket mentions its islands, the gate and the views nothing -/

/-! ## Laws of the named notions (from the laws of codes) -/

section Named

variable [Laws World C] {c c' c'' : C} {A : Finset Atom}

instance leF_persistent : Persistent (leF (GF := GF) c c') := fact_persistent
instance leF_affine : Affine (leF (GF := GF) c c') := fact_affine
instance fundedF_persistent : Persistent (fundedF (GF := GF) c) := fact_persistent
instance fundedF_affine : Affine (fundedF (GF := GF) c) := fact_affine
instance lerF_persistent : Persistent (lerF (GF := GF) c c') := fact_persistent
instance settledAfter_persistent : Persistent (settledAfter (GF := GF) A c) := now_persistent
instance settledAfter_affine : Affine (settledAfter (GF := GF) A c) := now_affine

theorem leF_refl : emp ⊢ leF (GF := GF) c c :=
  (now_intro fun w => Laws.le_refl w c).trans (fact_of_stable fun _ _ hv h => Laws.le_mono hv h)

theorem leF_trans : leF c c' ∗ leF c' c'' ⊢ leF (GF := GF) c c'' :=
  (sep_mono fact_elim fact_elim).trans <| now_sep.mp.trans <|
    (fun w f => pure_elim_left fun h₁ => pure_elim_left fun ⟨hf, h₂⟩ =>
      and_intro (pure_intro ⟨hf, Laws.le_trans h₁ h₂⟩) .rfl : _ ⊢ now fun w => Codes.le w c c'').trans
    (fact_of_stable fun _ _ hv h => Laws.le_mono hv h)

theorem settledAfter_antitone : leF c c' ∗ settledAfter A c' ⊢ settledAfter (GF := GF) A c :=
  (sep_mono_left fact_elim).trans <| now_sep.mp.trans fun w _ => pure_elim_left fun h₁ =>
    pure_elim_left fun ⟨hf, h₂⟩ =>
      and_intro (pure_intro ⟨hf, Laws.settle_antitone h₁ (killT_infl A w) h₂⟩) .rfl

theorem settledAfter_on : settledAfter A c ⊢ settledOnF (GF := GF) A c :=
  now_mono fun _ h => Laws.settlesOn_of_settles (fun _ hN => hN.1) h

theorem fundedF_on : fundedF c ⊢ fundedOnF (GF := GF) c :=
  fact_mono fun _ h => Laws.settlesOn_of_settles (fun _ h => h) h

theorem leF_lerF : leF c c' ⊢ lerF (GF := GF) c c' := fact_mono fun _ => Laws.ler_of_le

end Named

/-! ## The protocol of certified pulls -/

section Opens

variable {Dl : Slot → C → C → Finset (Islands2.End C) → tProp GF C} {P Q R : tProp GF C}

theorem opens_mono (h : P ⊢ Q) : ∀ {n : Nat}, Opens Dl P n ⊢ Opens Dl Q n
  | 0 => h
  | n + 1 => by
    show iprop(P ∨ _) ⊢ iprop(Q ∨ _)
    iintro (HX | ⟨%t, %q, %c₁, %f₁, Hd, HC, HF, HW⟩)
    · ileft; iapply h; iexact HX
    · iright; iexists t, q, c₁, f₁
      iframe Hd HC HF
      iintro HD
      iapply (opens_mono h (n := n))
      iapply HW; iexact HD

theorem opens_intro : ∀ {n : Nat}, P ⊢ Opens Dl P n
  | 0 => .rfl
  | _ + 1 => or_intro_l

theorem opens_frame : ∀ {n : Nat}, Opens Dl P n ∗ R ⊢ Opens Dl iprop(P ∗ R) n
  | 0 => .rfl
  | n + 1 => by
    show iprop((P ∨ _) ∗ R) ⊢ iprop((P ∗ R) ∨ _)
    iintro ⟨(HX | ⟨%t, %q, %c₁, %f₁, Hd, HC, HF, HW⟩), HG⟩
    · ileft; iframe
    · iright; iexists t, q, c₁, f₁
      iframe Hd HC HF
      iintro HD
      iapply (opens_frame (n := n))
      iframe HG
      iapply HW; iexact HD

theorem opens_wand {F : tProp GF C} {n : Nat} (h : iprop(P ∗ F) ⊢ Q) : Opens Dl P n ∗ F ⊢ Opens Dl Q n :=
  opens_frame.trans (opens_mono h)

theorem opens_dl {Dl' : Slot → C → C → Finset (Islands2.End C) → tProp GF C}
    (h : ∀ t q c f, Dl' t q c f ⊢ Dl t q c f) : ∀ {n : Nat}, Opens Dl P n ⊢ Opens Dl' P n
  | 0 => .rfl
  | n + 1 => by
    show iprop(P ∨ _) ⊢ iprop(P ∨ _)
    iintro (HX | ⟨%t, %q, %c₁, %f₁, Hd, HC, HF, HW⟩)
    · ileft; iexact HX
    · iright; iexists t, q, c₁, f₁
      iframe Hd HC HF
      iintro HD
      iapply (opens_dl h (n := n))
      iapply HW; iapply h; iexact HD

end Opens

section ExhL

variable {t : Slot} {q : C} {A B : tProp GF C}

theorem exhY_mono {interp : C → tProp GF C} : ExhY interp t q A ∗ (A -∗ B) ⊢ ExhY interp t q B := by
  unfold ExhY
  iintro ⟨(⟨HC, HW⟩ | ⟨%p, HK, HW⟩), HAB⟩
  · ileft; iframe HC
    iintro %c₀ %f₀ H0; iapply HAB; iapply HW; iexact H0
  · iright; iexists p; iframe HK
    iintro %f HA
    ihave ⟨%n, HO⟩ := HW $$ %f HA
    iexists n
    iapply (opens_wand (Dl := Dl0X interp) (P := A) (Q := B) (F := iprop(A -∗ B)) (by iintro ⟨HX, HW⟩; iapply HW; iexact HX))
    iframe HO HAB

theorem normSplitY_exh {interp : C → tProp GF C} {G : World → C → Prop}
    (h : ∀ c, interp c ⊢ iprop(∃ d, nleU d c ∗ ((now (G · d) ∗ interp d) ∨
      ∃ t q, dead t.atom ∗ ExhY interp t q iprop(∃ c', nleU c' d ∗ interp c')))) : NormSplitY interp G := by
  intro c
  iintro H
  ihave ⟨%d, Hd, H⟩ := h c $$ H
  iexists d
  iframe Hd
  unfold ExhY
  icases H with (HN | ⟨%t, %q, #Ht, (HC | HK)⟩)
  · ileft; iexact HN
  · iright; iexists t, q; iframe Ht; ileft; iexact HC
  · iright; iexists t, q; iframe Ht; iright; iexact HK

end ExhL

/-! ## One step of the normalisation through certified ends (read by the model's loop) -/

end BorrowCheck.BL.IslandsI
