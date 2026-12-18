module

public import BorrowCheck.BL.Logic.IslandsEnds

@[expose] public section

/-! Islands, final presentation: nesting (keys) and linking (claims) over time; one bracket `take` / `put`
    over a port. -/

namespace BorrowCheck.BL.Islands2

open Islands (IWorld)
open Islands.IWorld (dead)

variable {W C : Type} [IWorld W] [Codes W C]

open Codes (le ler settles settlesOn fits)

inductive Stage (C : Type) where
  | stored (c : C) (f : Finset (End C))
  | opened
  | reading (c : C) (f : Finset (End C))
  | gone
deriving DecidableEq

def Stage.fp {C : Type} : Stage C → Finset (End C)
  | .stored _ f | .reading _ f => f
  | _ => ∅

def Stage.isOut {C : Type} : Stage C → Bool
  | .opened | .reading .. => true
  | _ => false

/-- What the island of a slot is: a key at a mode, or shown. -/
inductive Kind where
  | key (m : Mode)
  | show
deriving DecidableEq

structure Isl (C : Type) where
  kind : Kind
  code : C
  prom : C
  stage : Stage C
  keyed : Bool
deriving DecidableEq

/-- The content's ends recorded in the registry (a read keeps them). -/
def Isl.fp (i : Isl C) : Finset (End C) := i.stage.fp

/-- In place: neither checked out by a key nor gone. -/
def Isl.InPlace (i : Isl C) : Prop := i.stage ≠ .opened ∧ i.stage ≠ .gone

/-- The end by which the island's key is held. -/
def Isl.keyEnd (s : Slot) (i : Isl C) : End C :=
  match i.kind with
  | .key m => .key s m i.code i.prom
  | .show => .show s i.code

/-- An authority over the cell of `s`. -/
inductive Port (C : Type) where
  | key
  | view (q : C)
  | claim
  | both
  | shown
deriving DecidableEq

namespace Port

variable [DecidableEq C] (w : W) (s : Slot) (i : Isl C)

def «when» : Port C → Prop
  | .view _ => True
  | .key => ¬ dead w s.atom
  | .claim | .shown => dead w s.atom
  | .both => True

def keeps : Port C → Bool
  | .key | .view _ => true
  | _ => false

/-- The stage of the island after a take. -/
def after (c₀ : C) (f : Finset (End C)) : Port C → Stage C
  | .key => .opened
  | .view _ => .reading c₀ f
  | _ => .gone

/-- The content's ends that come out: none at a view. -/
def release (f : Finset (End C)) : Port C → Finset (End C)
  | .view _ => ∅
  | _ => f

def keyedAfter (k : Bool) : Port C → Bool
  | .both | .shown => false
  | _ => k

/-- The route after a take: a read pushes the island. -/
def pushRt (rt : List Slot) : Port C → List Slot
  | .view _ => s :: rt
  | _ => rt

/-- The route after a put: an unread pops it. -/
def popRt (rt : List Slot) : Port C → List Slot
  | .view _ => rt.tail
  | _ => rt

/-- The code after a put: a key may change it, a view returns it. -/
def newCode (c' c : C) : Port C → C
  | .key => c'
  | _ => c

/-- What a put gives back outside. -/
def back (k : End C) : Port C → Finset (End C)
  | .key => {k}
  | _ => ∅

/-- The ends that present the port. -/
def toks : Port C → Finset (End C)
  | .key | .shown => {i.keyEnd s}
  | .view _ => ∅
  | .claim => {.claim s i.prom}
  | .both => {i.keyEnd s, .claim s i.prom}

/-- What closing asks: at a key, a content `c₁` below the new code `c'`; at a view, the content read. -/
def ok (c₀ : C) (f : Finset (End C)) (c₁ c' : C) (f' : Finset (End C)) : Port C → Prop
  | .key => le w c₁ c' ∧ match i.kind with
    | .key .edit => True
    | .key .inert => ∀ v, IWorld.le w v → Ready v (.key s .edit c' i.prom)
    | .key .own => False
    | .show => False
  | .view _ => c₁ = c₀ ∧ f' = f
  | _ => False

/-- `ok` with an inert key read through an unfolding over the log `L`. -/
def okX (L : Slot → C → Prop) (c₀ : C) (f : Finset (End C)) (c₁ c' : C) (f' : Finset (End C)) : Port C → Prop
  | .key => le w c₁ c' ∧ match i.kind with
    | .key .edit => True
    | .key .inert => InertX L (dead w) w s c' i.prom
    | .key .own => False
    | .show => False
  | .view _ => c₁ = c₀ ∧ f' = f
  | _ => False

end Port

structure St (W C : Type) where
  w : W
  O : Finset (End C)
  tab : List (Slot × Isl C)
  views : List (Slot × C)
  next : Nat
  /-- The route of the read in progress, the island read last first. -/
  rt : List Slot

namespace St

variable [DecidableEq C] (st : St W C)

def get (s : Slot) : Option (Isl C) := st.tab.lookup s

def set (s : Slot) (i : Isl C) : St W C := { st with tab := st.tab.map fun x => if x.1 = s then (s, i) else x }

def InFp (e : End C) (s : Slot) : Prop := ∃ i, st.get s = some i ∧ e ∈ i.fp

def Loc (e : End C) : Prop := e ∈ st.O ∨ ∃ s, st.InFp e s

/-- Nesting: the key of `s` is in the content of `t`. -/
def KeyIn (s t : Slot) : Prop := ∃ i, st.get s = some i ∧ st.InFp (i.keyEnd s) t

/-- A read may go from the island `x`, being read, into `y`: through `y`'s key (any mode) frozen in `x`'s
    content, `y` alive or shown, or through `y`'s claim there, `y` dead. -/
def Hop (x y : Slot) : Prop :=
  ∃ i j c f, st.get x = some i ∧ i.stage = .reading c f ∧ st.get y = some j ∧
    (j.keyEnd y ∈ f ∧ (¬ dead st.w y.atom ∨ j.kind = .show) ∨ End.claim y j.prom ∈ f ∧ dead st.w y.atom)

/-- Where a read starts: a shown island on a live atom. -/
def Root (y : Slot) : Prop := ∃ i, st.get y = some i ∧ i.kind = .show ∧ ¬ dead st.w y.atom

/-- A route, the island read last first: each island is a root or is entered from an island read before it
    (the route is a tree). -/
inductive Linked : List Slot → Prop
  | nil : Linked []
  | root {y π} : Linked π → st.Root y → Linked (y :: π)
  | hop {x y π} : Linked π → x ∈ π → st.Hop x y → Linked (y :: π)

/-- The next island of a read: a root, or a hop from an island on the route. -/
def PushOK (s : Slot) : Prop := st.Root s ∨ ∃ x ∈ st.rt, st.Hop x s

end St

open St

/-- The full log. -/
def LTop {C : Type} : Slot → C → Prop := fun _ _ => True

/-- (1) Exact partition, and agreement of every end, outside or inside a content, with the registry; an inert or
    dropped island is read through the log `L`. -/
structure PartLog [DecidableEq C] (st : St W C) (L : Slot → C → Prop) : Prop where
  nodup : (st.tab.map (·.1)).Nodup
  ids : 0 < st.next ∧ ∀ s, st.get s ≠ none → 0 < s.id ∧ s.id < st.next
  disjO : ∀ e s, st.InFp e s → e ∉ st.O
  disjF : ∀ e s t, st.InFp e s → st.InFp e t → s = t
  key_agree : ∀ s m c p, st.Loc (.key s m c p) →
    ∃ i, st.get s = some i ∧ i.keyed ∧ i.keyEnd s = .key s m c p ∧ i.stage ≠ .opened
  show_agree : ∀ s c, st.Loc (.show s c) →
    ∃ i, st.get s = some i ∧ i.keyed ∧ i.keyEnd s = .show s c ∧ i.stage ≠ .opened
  key_here : ∀ s i, st.get s = some i → i.keyed → i.stage ≠ .opened → st.Loc (i.keyEnd s)
  claim_agree : ∀ s p, st.Loc (.claim s p) → ∃ i, st.get s = some i ∧ i.prom = p ∧ i.stage ≠ .gone ∧ i.kind ≠ .show
  busy_out : ∀ s, (End.busy s ∈ st.O ↔ ∃ i, st.get s = some i ∧ i.stage.isOut) ∧ ∀ t, ¬ st.InFp (.busy s) t
  unkeyed : ∀ s i, st.get s = some i → i.keyed = false → i.kind = .key .inert ∧ i.stage ≠ .opened ∨ i.stage = .gone ∨
    i.kind = .show ∧ i.stage ≠ .opened ∧ FundedOnX L (dead st.w) st.w i.code
  inert : ∀ s i, st.get s = some i → i.kind = .key .inert → InertX L (dead st.w) st.w s i.code i.prom
  views : ∀ s q, (s, q) ∈ st.views →
    ∃ i, st.get s = some i ∧ i.kind = .show ∧ Codes.req (W := W) q i.code
  out_alive : ∀ s i, st.get s = some i → i.stage = .opened → ¬ dead st.w s.atom
  ownDead : ∀ s i, st.get s = some i → i.kind = .key .own → i.keyed → dead st.w s.atom →
    ∃ R, Codes.unf (W := W) L (dead st.w ·) i.code R ∧ ∀ v, IWorld.le st.w v → settles v R ∧ le v R i.prom

abbrev Part [DecidableEq C] (st : St W C) : Prop := PartLog st LTop

theorem PartLog.ids_lt [DecidableEq C] {st : St W C} {L : Slot → C → Prop} (h : PartLog st L) (s : Slot)
    (hs : st.get s ≠ none) : s.id < st.next :=
  (h.ids.2 s hs).2

/-- The read in progress: its route is linked, without repetition, every island on it is read; a shown island
    is gone only once dead. -/
structure RdInv [DecidableEq C] (st : St W C) : Prop where
  linked : st.Linked st.rt
  nodup : st.rt.Nodup
  reading : ∀ y ∈ st.rt, ∃ i c f, st.get y = some i ∧ i.stage = .reading c f
  shown : ∀ s i, st.get s = some i → i.kind = .show → i.stage = .gone → dead st.w s.atom ∧ i.keyed = false

/-- The invariant over the log `L`: (1) partition and agreement, (2) content below code, (3) nesting
    well-founded, and what the guard of `kill` needs: a code in place, once dead, is below its promise after
    unfolding through `L`; so is the code of a gone island still keyed. -/
structure InvLog [DecidableEq C] (st : St W C) (L : Slot → C → Prop) : Prop where
  part : PartLog st L
  bound : ∀ s i c f, st.get s = some i → (i.stage = .stored c f ∨ i.stage = .reading c f) →
    le st.w c i.code ∧ fits (W := W) c f
  wf : WellFounded fun t s => st.KeyIn s t
  deadCode : ∀ s i, st.get s = some i → i.InPlace → dead st.w s.atom → i.kind ≠ .show →
    Sat L (dead st.w) st.w i.code i.prom
  live : ∀ s i, st.get s = some i → (i.stage = .gone → (i.keyed ∨ i.kind = .key .inert) → dead st.w s.atom) ∧
    ∀ c f, i.stage = .reading c f → s ∈ st.rt
  rd : RdInv st
  gone : ∀ s i, st.get s = some i → i.stage = .gone → i.keyed → Sat L (dead st.w) st.w i.code i.prom
  /-- A shown island is exact: its content, stored or being read, is of its code. -/
  exact : ∀ s i c f, st.get s = some i → i.kind = .show → (i.stage = .stored c f ∨ i.stage = .reading c f) →
    c = i.code

abbrev Inv [DecidableEq C] (st : St W C) : Prop := InvLog st LTop

/-- Exactness: every stored or read content is of its registered code. -/
def St.ExactAll [DecidableEq C] (st : St W C) : Prop :=
  ∀ s i c f, st.get s = some i → (i.stage = .stored c f ∨ i.stage = .reading c f) → c = i.code

/-- The number of islands not gone: a measure for iterated pulls. -/
def St.live [DecidableEq C] (st : St W C) : Nat := (st.tab.filter fun x => x.2.stage ≠ .gone).length

/-! The transitions. -/

namespace St

variable [DecidableEq C] (st : St W C)

/-- A new island at code `c` holding the content `c₁ ≤ c`. -/
def lend (a : Atom) (c₁ c p : C) (f : Finset (End C)) : St W C :=
  let s : Slot := ⟨a, st.next⟩
  ⟨st.w, st.O \ f ∪ {.key s .edit c p, .claim s p}, (s, ⟨.key .edit, c, p, .stored c₁ f, true⟩) :: st.tab, st.views,
    st.next + 1, st.rt⟩

abbrev LendPre (a : Atom) (c₁ c : C) (f : Finset (End C)) : Prop :=
  ¬ dead st.w a ∧ f ⊆ st.O ∧ fits (W := W) c₁ f ∧ le st.w c₁ c

/-- The token of a port is in hand (a view is persistent). -/
def Holds (s : Slot) (i : Isl C) : Port C → Prop
  | .view _ => st.PushOK s
  | .key => i.kind ≠ .show ∧ Port.toks s i .key ⊆ st.O
  | .both => i.kind = .key .edit ∧ Port.toks s i .both ⊆ st.O
  | .shown => i.kind = .show ∧ Port.toks s i .shown ⊆ st.O
  | .claim => i.kind ≠ .show ∧ Port.toks s i .claim ⊆ st.O

def take (s : Slot) (i : Isl C) (P : Port C) (c₀ : C) (f : Finset (End C)) : St W C :=
  { (st.set s { i with stage := P.after c₀ f, keyed := P.keyedAfter i.keyed }) with
    O := (st.O \ Port.toks s i P) ∪ P.release f ∪ (if P.keeps then {.busy s} else ∅), rt := P.pushRt s st.rt }

abbrev TakePre (s : Slot) (i : Isl C) (P : Port C) (c₀ : C) (f : Finset (End C)) : Prop :=
  Port.when st.w s P ∧ st.get s = some i ∧ i.stage = .stored c₀ f ∧ st.Holds s i P

def put (s : Slot) (i : Isl C) (P : Port C) (c₁ c' : C) (f' : Finset (End C)) : St W C :=
  let i' : Isl C := { i with code := P.newCode c' i.code, stage := .stored c₁ f' }
  { (st.set s i') with O := (st.O.erase (.busy s)) \ P.release f' ∪ P.back (i'.keyEnd s), rt := P.popRt st.rt }

abbrev PutPre (s : Slot) (i : Isl C) (P : Port C) (c₀ : C) (f : Finset (End C)) (c₁ c' : C) (f' : Finset (End C)) :
    Prop :=
  st.get s = some i ∧ (i.stage = .opened ∧ P = .key ∨ i.stage = .reading c₀ f ∧ (∃ q, P = .view q) ∧ st.rt.head? = some s) ∧
    P.release f' ⊆ st.O.erase (.busy s) ∧ fits (W := W) c₁ f' ∧ Port.ok st.w s i c₀ f c₁ c' f' P

abbrev PutPreX (L : Slot → C → Prop) (s : Slot) (i : Isl C) (P : Port C) (c₀ : C) (f : Finset (End C)) (c₁ c' : C)
    (f' : Finset (End C)) : Prop :=
  st.get s = some i ∧ (i.stage = .opened ∧ P = .key ∨ i.stage = .reading c₀ f ∧ (∃ q, P = .view q) ∧ st.rt.head? = some s) ∧
    P.release f' ⊆ st.O.erase (.busy s) ∧ fits (W := W) c₁ f' ∧ Port.okX st.w s i L c₀ f c₁ c' f' P

def retag (s : Slot) (i : Isl C) (m : Mode) : St W C :=
  { (st.set s { i with kind := .key m }) with
    O := (st.O.erase (i.keyEnd s)) ∪ {.key s m i.code i.prom} }

/-- `edit → inert` given readiness in every future; `inert → edit`; `edit → own` while alive; `own → edit`. -/
abbrev RetagPre (s : Slot) (i : Isl C) (m : Mode) : Prop :=
  st.get s = some i ∧ i.keyEnd s ∈ st.O ∧
    match i.kind, m with
    | .key .edit, .inert => ∀ v, IWorld.le st.w v → Ready v (.key s .edit i.code i.prom)
    | .key .inert, .edit => True
    | .key .edit, .own => ¬ dead st.w s.atom
    | .key .own, .edit => True
    | _, _ => False

/-- `RetagPre` with `edit → inert` read through the log `L`. -/
abbrev RetagPreX (L : Slot → C → Prop) (s : Slot) (i : Isl C) (m : Mode) : Prop :=
  st.get s = some i ∧ i.keyEnd s ∈ st.O ∧
    match i.kind, m with
    | .key .edit, .inert => InertX L (dead st.w) st.w s i.code i.prom
    | .key .inert, .edit => True
    | .key .edit, .own => ¬ dead st.w s.atom
    | .key .own, .edit => True
    | _, _ => False

def share (s : Slot) (i : Isl C) : St W C :=
  { (st.set s { i with kind := .show }) with
    O := (st.O.erase (.key s .edit i.code i.prom)).erase (.claim s i.prom) ∪ {.show s i.code},
    views := (s, i.code) :: st.views }

abbrev SharePre (s : Slot) (i : Isl C) : Prop :=
  st.get s = some i ∧ i.kind = .key .edit ∧ End.key s .edit i.code i.prom ∈ st.O ∧ End.claim s i.prom ∈ st.O ∧
    i.stage = .stored i.code i.fp

def drop (s : Slot) (i : Isl C) : St W C :=
  { (st.set s { i with keyed := false }) with O := st.O.erase (.key s .inert i.code i.prom) }

abbrev DropPre (s : Slot) (i : Isl C) : Prop :=
  st.get s = some i ∧ i.kind = .key .inert ∧ End.key s .inert i.code i.prom ∈ st.O

/-- A claim given up: the island stays, its content is garbage. -/
def dropClaim (s : Slot) (p : C) : St W C := { st with O := st.O.erase (.claim s p) }

abbrev DropClaimPre (s : Slot) (p : C) : Prop := End.claim s p ∈ st.O

/-- A show key given up: the island stays with its views, its code's real dues are met for ever. -/
def dropShow (s : Slot) (i : Isl C) : St W C :=
  { (st.set s { i with keyed := false }) with O := st.O.erase (.show s i.code) }

abbrev DropShowPre (s : Slot) (i : Isl C) : Prop :=
  st.get s = some i ∧ i.kind = .show ∧ End.show s i.code ∈ st.O ∧
    ∀ v, IWorld.le st.w v → settlesOn v (dead v ·) i.code

abbrev DropShowPreX (L : Slot → C → Prop) (s : Slot) (i : Isl C) : Prop :=
  st.get s = some i ∧ i.kind = .show ∧ End.show s i.code ∈ st.O ∧ FundedOnX L (dead st.w) st.w i.code

/-- A view recorded from a held show key. -/
def addView (s : Slot) (c : C) : St W C := { st with views := (s, c) :: st.views }

abbrev AddViewPre (s : Slot) (c : C) : Prop := End.show s c ∈ st.O

noncomputable def kill (A : Finset Atom) : St W C := { st with w := IWorld.kill st.w A.toList }

abbrev KillPre (A : Finset Atom) : Prop :=
  ∀ e ∈ st.O, ReadyNew (IWorld.kill st.w A.toList) (Islands.Newly st.w (IWorld.kill st.w A.toList)) e

/-- The guard of `kill` read through the log `L` and the deaths before the kill. -/
abbrev KillPreX (L : Slot → C → Prop) (A : Finset Atom) : Prop :=
  ∀ e ∈ st.O, ReadyNewX L (dead st.w) (IWorld.kill st.w A.toList) (Islands.Newly st.w (IWorld.kill st.w A.toList)) e

def constrain (a b : Atom) : St W C := { st with w := IWorld.constrain st.w a b }

abbrev ConstrainPre (b : Atom) : Prop := ¬ dead st.w b

end St

/-! Theorems. -/

section Theorems

variable [Laws W C] [DecidableEq C]

omit [DecidableEq C] in
theorem InertX.of_ready {L : Slot → C → Prop} {D : Atom → Prop} {w : W} {s : Slot} {c p : C}
    (h : ∀ v, IWorld.le w v → Ready v (.key s .edit c p)) : InertX L D w s c p :=
  fun v hv => (h v hv).toX

omit [DecidableEq C] in
theorem FundedOnX.of_funded {L : Slot → C → Prop} {D : Atom → Prop} {w : W} {c : C}
    (h : ∀ v, IWorld.le w v → settlesOn v (dead v ·) c) : FundedOnX L D w c :=
  fun v hv => ⟨c, Laws.unf_refl L D c, h v hv⟩

omit [DecidableEq C] in
theorem St.KillPre.toX {st : St W C} {A : Finset Atom} (h : st.KillPre A) (L : Slot → C → Prop) : st.KillPreX L A :=
  fun e he => (h e he).toX

omit [DecidableEq C] in
theorem St.RetagPre.toX {st : St W C} {s : Slot} {i : Isl C} {m : Mode} (h : st.RetagPre s i m)
    (L : Slot → C → Prop) : st.RetagPreX L s i m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  revert h3
  rcases hk : i.kind with (_ | _ | _) | _ <;> cases m <;> simp only [] <;>
    first | exact fun h => h | exact fun h => InertX.of_ready h

omit [DecidableEq C] in
theorem St.RetagPreX.mono {st : St W C} {L L' : Slot → C → Prop} {s : Slot} {i : Isl C} {m : Mode}
    (h : st.RetagPreX L s i m) (hL : ∀ t c, L t c → L' t c) : st.RetagPreX L' s i m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  revert h3
  rcases hk : i.kind with (_ | _ | _) | _ <;> cases m <;> simp only [] <;>
    first | exact fun h => h | exact fun h => h.mono hL (fun _ h => h) (IWorld.le_refl _)

omit [DecidableEq C] in
theorem St.DropShowPre.toX {st : St W C} {s : Slot} {i : Isl C} (h : st.DropShowPre s i) (L : Slot → C → Prop) :
    st.DropShowPreX L s i :=
  ⟨h.1, h.2.1, h.2.2.1, FundedOnX.of_funded h.2.2.2⟩

omit [DecidableEq C] in
theorem St.DropShowPreX.mono {st : St W C} {L L' : Slot → C → Prop} {s : Slot} {i : Isl C}
    (h : st.DropShowPreX L s i) (hL : ∀ t c, L t c → L' t c) : st.DropShowPreX L' s i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hL (fun _ h => h) (IWorld.le_refl _)⟩

omit [DecidableEq C] in
theorem St.KillPreX.mono {st : St W C} {L L' : Slot → C → Prop} {A : Finset Atom} (h : st.KillPreX L A)
    (hL : ∀ t c, L t c → L' t c) : st.KillPreX L' A :=
  fun e he => (h e he).mono hL (fun _ h => h)

theorem St.PutPre.toX {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)} {c₁ c' : C}
    {f' : Finset (End C)} (h : st.PutPre s i P c₀ f c₁ c' f') (L : Slot → C → Prop) :
    st.PutPreX L s i P c₀ f c₁ c' f' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  revert h5
  cases P with
  | key =>
    simp only [Port.ok, Port.okX]
    rcases hk : i.kind with (_ | _ | _) | _ <;> simp only [] <;>
      first | exact fun h => h | exact fun h => ⟨h.1, InertX.of_ready h.2⟩
  | _ => exact fun h => h

theorem St.PutPreX.mono {st : St W C} {L L' : Slot → C → Prop} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C}
    {f : Finset (End C)} {c₁ c' : C} {f' : Finset (End C)} (h : st.PutPreX L s i P c₀ f c₁ c' f')
    (hL : ∀ t c, L t c → L' t c) : st.PutPreX L' s i P c₀ f c₁ c' f' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  revert h5
  cases P with
  | key =>
    simp only [Port.okX]
    rcases hk : i.kind with (_ | _ | _) | _ <;> simp only [] <;>
      first | exact fun h => h | exact fun h => ⟨h.1, h.2.mono hL (fun _ h => h) (IWorld.le_refl _)⟩
  | _ => exact fun h => h

omit [IWorld W] [Codes W C] [Laws W C] [DecidableEq C] in
theorem Isl.inPlace_of_fp {i : Isl C} {e : End C} (h : e ∈ i.fp) : i.InPlace := by
  unfold Isl.fp Stage.fp at h
  unfold Isl.InPlace
  split at h <;> simp_all

omit [Laws W C] in
theorem InvLog.inert_gone_dead {st : St W C} {L : Slot → C → Prop} (hI : InvLog st L)
    {s : Slot} {i : Isl C} (hi : st.get s = some i) (hg : i.stage = .gone) (hk : i.kind = .key .inert) :
    dead st.w s.atom :=
  (hI.live s i hi).1 hg (.inr hk)

end Theorems

end BorrowCheck.BL.Islands2
