module

public import BorrowCheck.BL.Logic.ModelLdState

@[expose] public section

/-! The invariants of the lodger's model (`lodger-r12.md` §4.2 with the corrections of the final gate):
    (INV), (Z1) with `Locked`, (ISS-TAB), (LOG) at `Finable := dead`, (FIN-SAT) with `kind ≠ .show`, (CL-PROM),
    (RES-C), (CAP); and the index bound (IDX) that (Z1) needs across (G-out). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

/-- (INV): a ROOT certificate of a live atom names a shown island, not gone, whose code is `same` as the root's. -/
def InvRoot (ls : LSt W C) : Prop :=
  ∀ z ∈ ls.I, z.fl = .root → ¬ dead ls.st.w z.t.atom →
    ∃ i, ls.st.get z.t = some i ∧ i.kind = .show ∧ i.stage ≠ .gone ∧
      Liens.same (W := W) ls.Lg (dead ls.st.w) i.code z.c

/-- (Z1): a current certificate whose deadline lives is exact and locked. -/
def Z1 (ls : LSt W C) : Prop :=
  ∀ z ∈ ls.I, z.n = ls.ep → LiveD z.d ls.st.w →
    ∃ i, ls.st.get z.t = some i ∧ HS i z.c z.f ∧ Locked ls.st z.t z.d

/-- (IDX): no certificate is younger than the epoch. -/
def Idx (ls : LSt W C) : Prop := ∀ z ∈ ls.I, z.n ≤ ls.ep

/-- (ISS-TAB). -/
def IssTab (ls : LSt W C) : Prop := ∀ z ∈ ls.I, ls.st.get z.t ≠ none

/-- (LOG): `InvFin` at `Finable := dead`. -/
def InvFinD (st : St W C) (F : Set (Slot × C × Finset (End C))) : Prop :=
  (∀ t c f c' f', (t, c, f) ∈ F → (t, c', f') ∈ F → c' = c ∧ f' = f) ∧
  ∀ t c f, (t, c, f) ∈ F → ∃ i, st.get t = some i ∧ (i.stage = .gone ∨ (dead st.w t.atom ∧ HS i c f))

/-- (FIN-SAT). -/
def FinSat (st : St W C) (F : Set (Slot × C × Finset (End C))) : Prop :=
  ∀ t c f, (t, c, f) ∈ F → ∀ i, st.get t = some i → i.kind ≠ .show → Sat (LJ F) (dead st.w) st.w c i.prom

/-- The codes (CL-PROM) speaks of: (i) the code or the content of a table island, (ii) a log entry, (iii) the code of
    a ROOT. -/
def KindCode (ls : LSt W C) (c : C) : Prop :=
  (∃ s i, ls.st.get s = some i ∧ (c = i.code ∨ ∃ f, HS i c f)) ∨ (∃ t f, (t, c, f) ∈ ls.F) ∨
    ∃ z ∈ ls.I, z.fl = .root ∧ z.c = c

/-- Every claim of `c` at a position `Res⁻` enters names an island with that promise, not shown. -/
def ClOK (st : St W C) (c : C) : Prop :=
  ∀ t P, Liens.claimsS (W := W) c t P → ∃ i, st.get t = some i ∧ i.prom = P ∧ i.kind ≠ .show

/-- (CL-PROM). -/
def ClProm (ls : LSt W C) : Prop := ∀ c, KindCode ls c → ClOK ls.st c

/-- (RES-C), at the dead set of the world. -/
def ResCI (ls : LSt W C) : Prop :=
  ∀ c R, KindCode ls c → Liens.unfS (W := W) ls.Lg (dead ls.st.w) c R →
    Liens.unfSC ls.st.w ls.Lg (dead ls.st.w) c R

/-- (CAP), the model side: the opened set is the shown islands checked out, each once. -/
def Cap (ls : LSt W C) : Prop :=
  ls.opn.Nodup ∧ ∀ s, s ∈ ls.opn ↔ ∃ i, ls.st.get s = some i ∧ i.kind = .show ∧ i.stage = .opened

/-- All the invariants: the table's at the registry's log, exactness, and the lodger's. -/
structure LInv (ls : LSt W C) : Prop where
  inv : InvLog ls.st ls.Lg
  exactAll : ls.st.ExactAll
  log : InvFinD ls.st ls.F
  finSat : FinSat ls.st ls.F
  clProm : ClProm ls
  root : InvRoot ls
  z1 : Z1 ls
  idx : Idx ls
  issTab : IssTab ls
  cap : Cap ls

end Lodger

end BorrowCheck.BL.Islands2
