module

public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Sem.SatLawsLoc
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CertSwitchLoc
public import BorrowCheck.BL.Sem.ShowEvLoc
public import BorrowCheck.BL.Spec.PlainCode
public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Spec.Syntax

@[expose] public noncomputable section

/-! L4: what a share is made of, over the registry interface. A borrow holds a KEY to the island of its
    place; the content lives in the island, not here. A loan holds the CLAIM. The heap predicates (`Mem`)
    are below every layer. A shared reference is a share on certificates (`shrZ`): a reader bound on a description
    certified at its place. The lender of a shared loan holds the show key of its island with a view of it beside.
    A claim and a key carry the persistent layout of their place. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

/-- What the value types mean: a predicate on values that holds no end. -/
class LeafI (GF : BundledGFunctors) (K : Type) {Loc Val B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] where
  interp : K → Val → IProp GF
  interp_fits : ∀ {k v}, interp k v ⊢ ⌜Mem.Fits (GF := GF) (Loc := Loc) v (Leaf.lay k)⌝
  /-- A value of a value type may be copied. -/
  interp_persistent : ∀ k v, Iris.BI.Persistent (interp k v)
  /-- The function pointer that the witness code `k` denotes, in a cell of the shape `b`. -/
  fnInterp : K → B → Val → IProp GF := fun _ _ _ => iprop(False)
  fnInterp_fits : ∀ {k b v}, fnInterp k b v ⊢ ⌜Mem.Fits (GF := GF) (Loc := Loc) v (.base b)⌝ := by
    intros; exact false_elim
  fnInterp_persistent : ∀ k b v, Iris.BI.Persistent (fnInterp k b v) := by intros; infer_instance

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- The reader's token of the judgement: the indexed reader's token of some epoch. -/
@[irreducible] def RdI : T := iprop(∃ n, IslandsIdxTok0.RdI n)

/-- The place at `ℓ` holds a value of the value type `k`. -/
def leafI (ℓ : Loc) (k : K) : IProp GF := iprop(∃ v, Mem.pt ℓ v ∗ LeafI.interp Loc B k v)

/-- The place at `ℓ` holds the function pointer of the witness code `k`, of shape `b`. -/
def fnCellI (ℓ : Loc) (k : K) (b : B) : IProp GF := iprop(∃ v, Mem.pt ℓ v ∗ LeafI.fnInterp Loc k b v)

instance viewI_affine {s} {q : LCode Loc K B} : Affine (IslandsI.View (GF := GF) s q) := by
  unfold IslandsI.View; infer_instance

/-- What a borrower over a continuation knows of time: its atom is dead, or the continuation is a loan that
    outlives it (a two-phase owner). -/
def ownerGuard (a : Atom) (σ : Share CAtom K B) : T :=
  iprop(†a ∨ ∃ b U, ⌜σ = .life .none b U⌝ ∧ Timed.incl a b.atom)

instance ownerGuard_persistent {a : Atom} {σ : Share CAtom K B} : Persistent (ownerGuard (GF := GF) (Loc := Loc) a σ) := by
  unfold ownerGuard; infer_instance

instance ownerGuard_affine {a : Atom} {σ : Share CAtom K B} : Affine (ownerGuard (GF := GF) (Loc := Loc) a σ) := by
  unfold ownerGuard; infer_instance

/-- What a pointer node of tag `b` to `ℓ'` holds besides its cell: at a box (not a reference kind) the token of
    the pointee's block. -/
def boxTok (b : B) (ℓ' : Loc) : T := if Leaf.isRef (K := K) b then iprop(emp) else liftI (Mem.blk ℓ')

instance boxTok_affine {b : B} {ℓ' : Loc} : Affine (boxTok (GF := GF) (K := K) b ℓ') := by
  unfold boxTok; split <;> infer_instance

theorem boxTok_ref {b : B} {ℓ' : Loc} (h : Leaf.isRef (K := K) b = true) :
    emp ⊢@{T} boxTok (GF := GF) (K := K) b ℓ' := by
  unfold boxTok; rw [if_pos h]

mutual
/-- The place at `ℓ` is made as the share `σ`. -/
def rawI : Share CAtom K B → Loc → T
  | .val k, ℓ => liftI (leafI ℓ k)
  | .empty L, ℓ => liftI (Mem.cell ℓ L)
  | .tuple σs, ℓ => iprop(liftI (Mem.node ℓ σs.length) ∗ rawsI σs (Mem.field GF ℓ) 0)
  | .variant b alts, ℓ => rawAltsI alts b ℓ
  | .ptr b σ, ℓ => iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' σ.layout) ∗ boxTok b ℓ' ∗
      (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI σ ℓ'))
  | .none _, _ => iprop(emp)
  | .life .none s P, ℓ => iprop(liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim s (P, ℓ))
  | .life (.edit C P) s (.none L), ℓ => iprop(liftI (Mem.laid ℓ L) ∗ IslandsI.Key s KMode.edit (C, ℓ) (P, ℓ))
  | .life (.read ρ) a (.none _), ℓ => iprop(†a.atom ∨ CertAt {a.atom} ℓ ρ)
  | .life .show s R, ℓ => iprop(∃ p, IslandsI.Key s KMode.show (R, ℓ) p)
  | .pin x σ, ℓ => iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ ℓ)
  | .life (.edit C P) s σ, ℓ =>
    iprop(liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO s (C, ℓ) (P, ℓ) ∗
      ((†s.atom ∗ rawI σ ℓ) ∨ ∃ (t : SlotL) (U : Share CAtom K B) (lt ls : ℚ),
        ⌜σ = .life .none t U ∧ lt < ls⌝ ∧ (Timed.incl s.atom t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
          IslandsI.Claim t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ)))))
  -- not interpreted yet: declared types
  | .life (.read _) _ _, _ => iprop(False)
  | .fn (.decl k) _ b, ℓ => liftI (fnCellI ℓ k b)
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => iprop(False)
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

def rawsI : List (Share CAtom K B) → (Nat → Loc) → Nat → T
  | [], _, _ => iprop(emp)
  | σ :: σs, f, k => iprop(rawI σ (f k) ∗ rawsI σs f (k + 1))
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

/-- A variant is made only as exactly one alternative: the witness is exact. -/
def rawAltsI : List (Nat × List (Share CAtom K B)) → B → Loc → T
  | [], _, _ => iprop(False)
  | [(n, σs)], b, ℓ => iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI σs (Mem.cfield GF ℓ n) 0)
  | _ :: _ :: _, _, _ => iprop(False)
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

/-- What a borrower at `a` (slot `s`, promise `P`) over the continuation `σ` holds of it: `a` is dead and the
    continuation is made, or `σ` is a loan at `b` outliving `a` whose claim's island is below the borrower's. -/
def ownerK (a : Atom) (s : SlotL) (P σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop((†a ∗ rawI σ ℓ) ∨ ∃ (t : SlotL) (U : Share CAtom K B) (lt ls : ℚ),
    ⌜σ = .life .none t U ∧ lt < ls⌝ ∧ (Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
      IslandsI.Claim t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ))))

/-- The reading of codes the registry is instantiated with. -/
abbrev interpI (c : LCode Loc K B) : T := rawI c.1 c.2

/-- The shared reference at `a` to the place `ℓ` read at `U`. -/
abbrev shrI (U : Share CAtom K B) (a : Atom) (ℓ : Loc) : T := shrZ U a ℓ

/-- A place of type `τ`: made as some share whose unfolding is below `τ`. Subtyping moves nothing. -/
def ownI (τ : Share CAtom K B) (ℓ : Loc) : T := iprop(∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ)

/-- A place of type `τ`, made as a reference pointee when `r`. -/
def ownP (r : Bool) (τ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ σ, ⌜r = true → σ.RefPointee = true⌝ ∧ (SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ))

variable {σ τ C P U : Share CAtom K B} {σs : List (Share CAtom K B)} {a : Atom} {c : CAtom} {ℓ : Loc} {b : B} {L : Layout B}

instance ownI_intoExists : Iris.ProofMode.IntoExists (ownI (GF := GF) τ ℓ)
    fun σ => iprop(SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ) := ⟨.rfl⟩

instance ownP_fromExists {r : Bool} : Iris.ProofMode.FromExists (ownP (GF := GF) r τ ℓ)
    fun σ => iprop(⌜r = true → σ.RefPointee = true⌝ ∧ (leF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ)) :=
  ⟨exists_mono fun _ => and_mono_right (sep_mono_left leF_satF)⟩

section OwnP
variable {r : Bool} {τ' : Share CAtom K B}

theorem ownP_of_rawI (h : r = true → σ.RefPointee = true) : rawI σ ℓ ⊢@{T} ownP r σ ℓ := by
  unfold ownP
  iintro HR
  iexists σ
  isplit; ipureintro; exact h
  isplitl []
  · iapply (leF_satF (GF := GF) (c := (σ, ℓ)) (p := (σ, ℓ)))
    iapply (leF_refl (GF := GF) (c := (σ, ℓ))); iempintro
  · iexact HR

theorem ownP_unfold : ownP r τ ℓ ⊢@{T}
    iprop(∃ σ, ⌜r = true → σ.RefPointee = true⌝ ∧ (SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ)) := by unfold ownP; exact .rfl

theorem ownP_false : ownI τ ℓ ⊢@{T} ownP false τ ℓ := by
  unfold ownP ownI
  iintro ⟨%σ, H⟩
  iexists σ
  isplit; ipureintro; intro h; cases h
  iexact H

theorem ownP_weaken : ownP true τ ℓ ⊢@{T} ownP r τ ℓ := by
  unfold ownP
  iintro ⟨%σ, %h, H⟩
  iexists σ
  isplit; ipureintro; exact fun _ => h rfl
  iexact H

theorem ownP_sub : leF (τ, ℓ) (τ', ℓ) ∗ ownP r τ ℓ ⊢@{T} ownP r τ' ℓ := by
  unfold ownP
  iintro ⟨#Hτ, %σ, %h, Hσ, HR⟩
  iexists σ
  isplit; ipureintro; exact h
  isplitl [Hσ]
  · iapply (satF_mono (GF := GF) (c := (σ, ℓ)) (p := (τ, ℓ)) (q := (τ', ℓ))); isplitl [Hσ] <;> iassumption
  · iexact HR

end OwnP

theorem rawI_tuple : rawI (GF := GF) (.tuple σs) ℓ = iprop(liftI (Mem.node ℓ σs.length) ∗ rawsI σs (Mem.field GF ℓ) 0) := by
  rw [rawI]
theorem rawI_ptr : rawI (GF := GF) (.ptr b σ) ℓ = iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' σ.layout) ∗ boxTok b ℓ' ∗
    (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI σ ℓ')) := by
  rw [rawI]

theorem rawI_ptr_refPointee :
    rawI (GF := GF) (.ptr b σ) ℓ ⊢ ⌜Leaf.isRef (K := K) b = true → σ.RefPointee = true⌝ := by
  rw [rawI_ptr]
  iintro ⟨%ℓ', -, -, %h, -⟩
  ipureintro; exact h.2
theorem rawI_none : rawI (GF := GF) (K := K) (.none L) ℓ = iprop(emp) := by rw [rawI]
theorem rawI_loan : rawI (GF := GF) (.life .none c P) ℓ =
    iprop(liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim c (P, ℓ)) := by rw [rawI]
theorem rawI_show {R : Share CAtom K B} : rawI (GF := GF) (.life .show c R) ℓ =
    iprop(∃ p, IslandsI.Key c KMode.show (R, ℓ) p) := by rw [rawI]
theorem rawI_read : rawI (GF := GF) (.life (.read U) c (.none L)) ℓ = iprop(†c.atom ∨ CertAt {c.atom} ℓ U) := by rw [rawI]
theorem rawI_edit :
    rawI (GF := GF) (.life (.edit C P) c (.none L)) ℓ =
      iprop(liftI (Mem.laid ℓ L) ∗ IslandsI.Key c KMode.edit (C, ℓ) (P, ℓ)) := by
  rw [rawI]

theorem rawI_owner (h : ∀ L, σ ≠ .none L) : rawI (GF := GF) (.life (.edit C P) c σ) ℓ =
    iprop(liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO c (C, ℓ) (P, ℓ) ∗ ownerK c.atom c P σ ℓ) := by
  cases σ with
  | none L => exact absurd rfl (h L)
  | _ => (conv_lhs => rw [rawI]; all_goals first | rfl | exact h); rfl

theorem ownerK_dead {s : SlotL} : †a ∗ rawI σ ℓ ⊢@{T} ownerK a s P σ ℓ := by
  unfold ownerK; exact or_intro_l

theorem ownerK_live {s t : SlotL} {U : Share CAtom K B} {lt ls : ℚ} (hl : lt < ls) :
    Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗ IslandsI.Claim t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗
      liftI (IslandsTok.LvlR s ls (P, ℓ)) ⊢@{T} ownerK a s P (.life .none t U) ℓ := by
  unfold ownerK
  iintro H
  iright; iexists t, U, lt, ls
  isplit; ipureintro; exact ⟨rfl, hl⟩
  iexact H

/-- What a borrower holds of its continuation: the guard and the continuation. -/
theorem ownerK_split {s : SlotL} : ownerK a s P σ ℓ ⊢@{T} ownerGuard a σ ∗ rawI σ ℓ := by
  unfold ownerK ownerGuard
  iintro (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %⟨e, -⟩, #Hab, #HL, HC, -, -⟩)
  · isplitl []; ileft; iexact Hd; iexact HR
  · subst e
    isplitl []
    · iright; iexists t, U; isplit; ipureintro; rfl; iexact Hab
    rw [rawI_loan]
    isplitl []; iexact HL; iexact HC

theorem ownerK_notLoan {s : SlotL} (h : ∀ b U, σ ≠ .life .none b U) : ownerK a s P σ ℓ ⊢@{T} †a ∗ rawI σ ℓ := by
  unfold ownerK
  iintro (H | ⟨%t, %U, %lt, %ls, %⟨e, -⟩, HX⟩)
  · iexact H
  · exact absurd e (h t U)

theorem ownerK_guard {s : SlotL} : ownerK a s P σ ℓ ⊢@{T} ownerGuard a σ ∗ ownerK a s P σ ℓ := by
  unfold ownerK ownerGuard
  iintro (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %⟨e, hl⟩, #Hab, HX⟩)
  · isplitl []; ileft; iexact Hd; ileft; isplitl []; iexact Hd; iexact HR
  · isplitl []
    · iright; iexists t, U; isplit; ipureintro; exact e; iexact Hab
    iright; iexists t, U, lt, ls; isplit; ipureintro; exact ⟨e, hl⟩
    isplitl []; iexact Hab; iexact HX

theorem ownerK_rawI {s : SlotL} : ownerK a s P σ ℓ ⊢@{T} rawI σ ℓ :=
  ownerK_split.trans sep_elim_right

/-- A borrower over a continuation, from its parts. -/
theorem rawI_owner_intro {s} (hs : s = c) (h : ∀ L, σ ≠ .none L) :
    liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO s (C, ℓ) (P, ℓ) ∗ ownerK c.atom s P σ ℓ ⊢@{T}
      rawI (.life (.edit C P) c σ) ℓ := by
  subst hs; rw [rawI_owner h]

/-- A dead borrower over a continuation, from its parts. -/
theorem rawI_owner_introD {s} (hs : s = c) (h : ∀ L, σ ≠ .none L) :
    †c.atom ∗ liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO s (C, ℓ) (P, ℓ) ∗ rawI σ ℓ ⊢@{T}
      rawI (.life (.edit C P) c σ) ℓ := by
  iintro ⟨#Hd, HL, HK, HR⟩
  iapply (rawI_owner_intro (GF := GF) (σ := σ) (C := C) (P := P) (ℓ := ℓ) hs h)
  iframe HL HK
  iapply (ownerK_dead (GF := GF) (a := c.atom) (s := s) (P := P) (σ := σ) (ℓ := ℓ)); isplitl []; iexact Hd; iexact HR

/-- Nobody is made as a void share. -/
theorem rawI_void (h : σ.Void) : rawI (GF := GF) σ ℓ ⊢ False := by
  cases σ with
  | variant b alts => cases alts with
    | nil => rw [rawI, rawAltsI]
    | cons => exact h.elim
  | nom => rw [rawI]
  | life π a σ' => cases π with
    | none => exact h.elim
    | «show» => exact h.elim
    | read => cases σ' <;> first | exact h.elim | (rw [rawI]; intro _ e; cases e)
    | edit C P => cases σ' <;> first | exact h.elim | (rw [rawI]; intro _ e; cases e)
  | _ => exact h.elim

theorem rawI_fnTy {k : K} {ats : List CAtom} {b : B} : rawI (GF := GF) (.fn (.ty k) ats b) ℓ ⊢ False := by rw [rawI]

theorem fnCellI_cell {k : K} {b : B} : fnCellI (GF := GF) ℓ k b ⊢ Mem.cell ℓ (.base b) := by
  unfold fnCellI Mem.cell
  iintro ⟨%v, Hp, Hi⟩
  ihave %h := LeafI.fnInterp_fits (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hi
  iexists v
  isplitl [Hp]; iexact Hp; ipureintro; exact h

/-- The pins on top only record addresses. -/
theorem rawI_unpin : ∀ {σ : Share CAtom K B}, rawI (GF := GF) σ ℓ ⊢ rawI σ.unpin ℓ
  | .pin x σ => by rw [rawI]; exact and_elim_r.trans rawI_unpin
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ => .rfl

theorem rawsI_cons {f : Nat → Loc} {k : Nat} :
    rawsI (GF := GF) (σ :: σs) f k = iprop(rawI σ (f k) ∗ rawsI σs f (k + 1)) := by rw [rawsI]

theorem rawI_tuple_intro {n : Nat} (h : σs.length = n) :
    iprop(liftI (Mem.node ℓ n) ∗ rawsI σs (Mem.field GF ℓ) 0) ⊢@{T} rawI (.tuple σs) ℓ := by
  rw [rawI_tuple, h]

theorem rawI_ptr_intro {ℓ' : Loc} (h : σ.layout = L) (hx : σ.pinOf = some (Mem.addr GF ℓ'))
    (hr : Leaf.isRef (K := K) b = true → σ.RefPointee = true) :
    iprop(liftI (Mem.ptr ℓ b ℓ' L) ∗ boxTok b ℓ' ∗ rawI σ ℓ') ⊢@{T} rawI (.ptr b σ) ℓ := by
  rw [rawI_ptr, h]
  iintro ⟨Hp, Ht, HR⟩
  iexists ℓ'; iframe Hp Ht; isplit; ipureintro; exact ⟨hx, hr⟩; iexact HR

/-- A pointer to a pointee made at `ℓ'`, the pointee pinned at its address. -/
theorem rawI_ptr_pin {ℓ' : Loc} (h : σ.layout = L) (hr : Leaf.isRef (K := K) b = true → σ.RefPointee = true) :
    iprop(liftI (Mem.ptr ℓ b ℓ' L) ∗ boxTok b ℓ' ∗ rawI σ ℓ') ⊢@{T} rawI (.ptr b (.pin (Mem.addr GF ℓ') σ)) ℓ := by
  iintro ⟨Hp, Ht, HR⟩
  iapply (rawI_ptr_intro (σ := .pin (Mem.addr GF ℓ') σ) (by simpa using h) rfl hr)
  iframe Hp Ht; rw [rawI]; isplit; ipureintro; rfl; iexact HR

/-- A variant is made as one of its alternatives. -/
theorem rawAltsI_elim : ∀ {alts : List (Nat × List (Share CAtom K B))},
    rawAltsI alts b ℓ ⊢@{T} ∃ n σs, ⌜(n, σs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI σs (Mem.cfield GF ℓ n) 0)
  | [] => by rw [rawAltsI]; exact false_elim
  | [(n, σs)] => by
    rw [rawAltsI]
    exact (and_intro (pure_intro List.mem_cons_self) .rfl).trans
      ((exists_intro (Ψ := fun σs' => iprop(⌜(n, σs') ∈ [(n, σs)]⌝ ∧ (liftI (Mem.cnode ℓ b n σs'.length) ∗
        rawsI σs' (Mem.cfield GF ℓ n) 0))) σs).trans (exists_intro (Ψ := fun n' => iprop(∃ σs', ⌜(n', σs') ∈ [(n, σs)]⌝ ∧
          (liftI (Mem.cnode ℓ b n' σs'.length) ∗ rawsI σs' (Mem.cfield GF ℓ n') 0))) n))
  | _ :: _ :: _ => by rw [rawAltsI]; exact false_elim

theorem rawI_con_intro {n : Nat} :
    liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI σs (Mem.cfield GF ℓ n) 0 ⊢@{T} rawI (.variant b [(n, σs)]) ℓ := by
  rw [rawI, rawAltsI]

/-- A field of a list of places, with the way back for any share. -/
theorem rawsI_set : ∀ {σs : List (Share CAtom K B)} {f : Nat → Loc} {k i : Nat} (h : i < σs.length),
    rawsI σs f k ⊢@{T} rawI σs[i] (f (k + i)) ∗ ∀ σ', rawI σ' (f (k + i)) -∗ rawsI (σs.set i σ') f k
  | x :: xs, f, k, 0, _ => by
    simp only [rawsI_cons, Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨HX, HXs⟩
    isplitl [HX]
    · iexact HX
    · iintro %σ' HS
      isplitl [HS] <;> iassumption
  | x :: xs, f, k, i + 1, h => by
    have ih := rawsI_set (σs := xs) (f := f) (k := k + 1) (i := i) (by simp at h; omega)
    rw [show k + 1 + i = k + (i + 1) by omega] at ih
    simp only [rawsI_cons, List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨HX, HXs⟩
    ihave ⟨HY, HW⟩ := ih $$ HXs
    isplitl [HY]
    · iexact HY
    · iintro %σ' HS
      isplitl [HX]
      · iexact HX
      · iapply HW; iexact HS

end BorrowCheck.BL.RawI
