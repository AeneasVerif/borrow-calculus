module

public import BorrowCheck.BL.Logic.ModelLdBaseFin

@[expose] public section

/-! The lodger's model (`complete-proof-final.md` §1.7, `lodger-r12.md` §4), beside the built one: the state with
    the epoch, the issued certificates (ROOT / CHILD, indexed), the registry's own log and the opened set; the
    transitions: the built steps guarded at the log, (lendShow), (G-out), (G-in), the issues and the log steps. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (fits)

namespace Lodger

/-- What liens need of codes: `same` (the bracket's premise), the claims at the positions `Res⁻` enters, the
    unfolding without read nodes and its form that carries the side premise of every claim step, and the equality up
    to erased lenders that `same` asks of the unfoldings. -/
class Liens (W C : Type) [IWorld W] [Codes W C] where
  same : (Slot → C → Prop) → (Atom → Prop) → C → C → Prop
  claimsS : C → Slot → C → Prop
  unfS : (Slot → C → Prop) → (Atom → Prop) → C → C → Prop
  unfSC : W → (Slot → C → Prop) → (Atom → Prop) → C → C → Prop
  reqE : C → C → Prop

/-- The code an end carries. -/
def endCode {C : Type} : End C → Option C
  | .key _ _ c _ => some c
  | .show _ c => some c
  | _ => none

/-- (S1), (S2), the claims of a fitted code (at the top, or inside a node whose end carries the code), and the induction of (RES-C): a `Res⁻` derivation is `ResC` once every claim it may cross, in a
    set of codes closed under the logged contents, has its logged content below its promise. -/
class LienLaws (W C : Type) [IWorld W] [Codes W C] [Liens W C] : Prop where
  same_refl : ∀ (L : Slot → C → Prop) (D : Atom → Prop) (c : C), Liens.same (W := W) L D c c
  same_symm : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {c c' : C}, Liens.same (W := W) L D c c' →
    Liens.same (W := W) L D c' c
  same_trans : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {a b c : C}, (∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) →
    Liens.same (W := W) L D a b → Liens.same (W := W) L D b c → Liens.same (W := W) L D a c
  same_mono : ∀ {L L' : Slot → C → Prop} {D D' : Atom → Prop} {c c' : C}, (∀ t c, L t c → L' t c) →
    (∀ a, D a → D' a) → Liens.same (W := W) L D c c' → Liens.same (W := W) L' D' c c'
  claims_fits : ∀ {c : C} {f : Finset (End C)} {t : Slot} {P : C}, fits (W := W) c f →
    Liens.claimsS (W := W) c t P → End.claim t P ∈ f ∨ ∃ e ∈ f, ∃ ce, endCode e = some ce ∧ Liens.claimsS (W := W) ce t P
  resC : ∀ {S : C → Prop} {w : W} {L : Slot → C → Prop} {D : Atom → Prop} {c R : C},
    (∀ c, S c → ∀ t P, Liens.claimsS (W := W) c t P → ∀ c', L t c' → D t.atom → S c' ∧ Sat L D w c' P) →
    S c → Liens.unfS (W := W) L D c R → Liens.unfSC w L D c R

inductive Flag where
  | root
  | child
deriving DecidableEq

/-- An issued certificate: its index (the epoch at the issue), island, deadline, content, ends, flag. -/
structure Ct (C : Type) where
  n : Nat
  t : Slot
  d : Finset Atom
  c : C
  f : Finset (End C)
  fl : Flag

/-- The state: the table, the epoch, the issued certificates, the log (the issued final certificates, `IssF J`),
    and the opened set (the shown islands checked out by (G-out), the last first). -/
structure LSt (W C : Type) where
  st : St W C
  ep : Nat
  I : Set (Ct C)
  F : Set (Slot × C × Finset (End C))
  opn : List Slot

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

/-- The registry's own log. -/
abbrev LSt.Lg (ls : LSt W C) : Slot → C → Prop := LJ ls.F

def LSt.withSt (ls : LSt W C) (st : St W C) : LSt W C := { ls with st := st }

end Lodger

namespace St

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] (st : St W C)
/-- `TakePre` at the key port of a shown island: `Holds .key` without `kind ≠ .show`. -/
abbrev GOutPre (s : Slot) (i : Isl C) (c : C) (f : Finset (End C)) : Prop :=
  Port.when st.w s (Port.key : Port C) ∧ st.get s = some i ∧ i.stage = .stored c f ∧
    Port.toks s i (Port.key : Port C) ⊆ st.O ∧ i.kind = .show ∧ st.rt = []

/-- `PutPreX` at the key port of a shown island, its row `same` at the log `L`. -/
abbrev GInPre [Lodger.Liens W C] (L : Slot → C → Prop) (s : Slot) (i : Isl C) (c' : C) (f' : Finset (End C)) : Prop :=
  st.get s = some i ∧ i.stage = .opened ∧ (Port.key : Port C).release f' ⊆ st.O.erase (.busy s) ∧
    fits (W := W) c' f' ∧ i.kind = .show ∧ Lodger.Liens.same (W := W) L (dead st.w) i.code c'

/-- The island a (lendShow) creates. -/
def shownIsl (c : C) (f : Finset (End C)) : Isl C := ⟨.key .edit, c, c, .stored c f, true⟩

/-- (lendShow), ONE step: lend, then share the new island. -/
def lendShow (a : Atom) (c : C) (f : Finset (End C)) : St W C :=
  (st.lend a c c c f).share ⟨a, st.next⟩ (shownIsl c f)

end St

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

/-- The island and the deadline of a child certificate issued across the end `e` of its parent. -/
def ChildAt (w : W) (d : Finset Atom) : End C → Slot → Finset Atom → Prop
  | .key t' _ _ _, t, d' => t = t' ∧ d' = insert t.atom d ∧ ¬ dead w t.atom
  | .show t' _, t, d' => t = t' ∧ d' = d
  | .claim t' _, t, d' => t = t' ∧ d' = d ∧ dead w t.atom
  | .busy _, _, _ => False

/-- A current certificate whose deadline lives. -/
def LSt.Cur (ls : LSt W C) (z : Ct C) : Prop := z ∈ ls.I ∧ z.n = ls.ep ∧ LiveD z.d ls.st.w

/-- The steps of the lodger's model. -/
inductive LStep [Liens W C] : LSt W C → LSt W C → Prop
  | lend {ls} a c p f : ls.st.LendPre a c c p f → LStep ls (ls.withSt (ls.st.lend a c c p f))
  | lendShow {ls} a c f : ls.st.LendPre a c c c f → LStep ls (ls.withSt (ls.st.lendShow a c f))
  | take {ls} s i P c₀ f : ls.st.TakePre s i P c₀ f → LStep ls (ls.withSt (ls.st.take s i P c₀ f))
  | put {ls} s i P c₀ f c' f' : ls.st.PutPreX ls.Lg s i P c₀ f c' c' f' →
      LStep ls (ls.withSt (ls.st.put s i P c' c' f'))
  | retag {ls} s i m : ls.st.RetagPreX ls.Lg s i m → LStep ls (ls.withSt (ls.st.retag s i m))
  | drop {ls} s i : ls.st.DropPre s i → LStep ls (ls.withSt (ls.st.drop s i))
  | dropClaim {ls} s p : ls.st.DropClaimPre s p → LStep ls (ls.withSt (ls.st.dropClaim s p))
  | dropShow {ls} s i : ls.st.DropShowPreX ls.Lg s i → LStep ls (ls.withSt (ls.st.dropShow s i))
  | addView {ls} s c : ls.st.AddViewPre s c → LStep ls (ls.withSt (ls.st.addView s c))
  | kill {ls} A : ls.st.KillPreX ls.Lg A → LStep ls (ls.withSt (ls.st.kill A))
  | constrain {ls} a b : ls.st.ConstrainPre b → LStep ls (ls.withSt (ls.st.constrain a b))
  | gout {ls} s i c f : ls.st.GOutPre s i c f →
      LStep ls { ls with st := ls.st.take s i .key c f, ep := ls.ep + 1, opn := s :: ls.opn }
  | gin {ls} s i c' f' : ls.st.GInPre ls.Lg s i c' f' →
      LStep ls { ls with st := ls.st.put s i .key c' c' f', opn := ls.opn.erase s }
  | issueRoot {ls} t i c f : ls.st.get t = some i → i.kind = .show → HS i c f →
      LStep ls { ls with I := insert ⟨ls.ep, t, {t.atom}, c, f, .root⟩ ls.I }
  | issueChild {ls} z e t d j c f : ls.Cur z → e ∈ z.f → ChildAt ls.st.w z.d e t d → ls.st.get t = some j →
      HS j c f → LStep ls { ls with I := insert ⟨ls.ep, t, d, c, f, .child⟩ ls.I }
  | finFz {ls} z : ls.Cur z → dead ls.st.w z.t.atom → LStep ls { ls with F := insert (z.t, z.c, z.f) ls.F }
  | finIn {ls} z t k j c₁ f : ls.Cur z → End.show t k ∈ z.f → dead ls.st.w t.atom → ls.st.get t = some j →
      HS j c₁ f → LStep ls { ls with F := insert (t, k, f) ls.F }
  | finCl {ls} t p j c f : ls.st.Loc (.claim t p) → dead ls.st.w t.atom → ls.st.get t = some j → HS j c f →
      LStep ls { ls with F := insert (t, c, f) ls.F }

end Lodger

end BorrowCheck.BL.Islands2
