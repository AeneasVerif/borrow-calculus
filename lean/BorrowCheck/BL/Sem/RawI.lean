module

public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Sem.SatLawsLoc
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CertSwitchLoc
public import BorrowCheck.BL.Sem.ShowEvLoc
public import BorrowCheck.BL.Logic.IslandsEx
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
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]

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
  unfold boxTok; rw [ite_eq_left h]

/-- Key token at enclosing existential-atom set `B₀`: definitionally `Key` at `B₀ = ∅`,
    and equal to `KeyIn B₀` for all `B₀` under `IslandsTokBind`. -/
def rawKeyIn (B₀ : Finset Atom) (s : SlotL) (m : KMode) (c p : LCode Loc K B) : T :=
  if B₀ = ∅ then IslandsI.Key s m c p else IslandsI.KeyIn B₀ s m c p

/-- Owner key token at enclosing existential-atom set `B₀`: definitionally `KeyO` at `B₀ = ∅`,
    and equal to `KeyOIn B₀` for all `B₀` under `IslandsTokBind`. -/
def rawKeyOIn (B₀ : Finset Atom) (s : SlotL) (c p : LCode Loc K B) : T :=
  if B₀ = ∅ then IslandsI.KeyO s c p else IslandsI.KeyOIn B₀ s c p

/-- Claim token at enclosing existential-atom set `B₀`: definitionally `Claim` at `B₀ = ∅`,
    and equal to `ClaimIn B₀` for all `B₀` under `IslandsTokBind`. -/
def rawClaimIn (B₀ : Finset Atom) (s : SlotL) (p : LCode Loc K B) : T :=
  if B₀ = ∅ then IslandsI.Claim s p else IslandsI.ClaimIn B₀ s p

theorem rawKeyIn_empty {s : SlotL} {m : KMode} {c p : LCode Loc K B} :
    rawKeyIn (GF := GF) ∅ s m c p = IslandsI.Key s m c p := ite_eq_left rfl

theorem rawKeyOIn_empty {s : SlotL} {c p : LCode Loc K B} :
    rawKeyOIn (GF := GF) ∅ s c p = IslandsI.KeyO s c p := ite_eq_left rfl

theorem rawClaimIn_empty {s : SlotL} {p : LCode Loc K B} :
    rawClaimIn (GF := GF) ∅ s p = IslandsI.Claim s p := ite_eq_left rfl

theorem rawKeyIn_eq [IslandsTokBind GF (LCode Loc K B)] {B₀ : Finset Atom} {s : SlotL} {m : KMode}
    {c p : LCode Loc K B} :
    rawKeyIn (GF := GF) B₀ s m c p = IslandsI.KeyIn B₀ s m c p := by
  unfold rawKeyIn
  split_ifs with h
  · subst h; exact keyIn_empty.symm
  · rfl

theorem rawKeyOIn_eq [IslandsTokBind GF (LCode Loc K B)] {B₀ : Finset Atom} {s : SlotL}
    {c p : LCode Loc K B} :
    rawKeyOIn (GF := GF) B₀ s c p = IslandsI.KeyOIn B₀ s c p := by
  unfold rawKeyOIn
  split_ifs with h
  · subst h; exact keyOIn_empty.symm
  · rfl

theorem rawClaimIn_eq [IslandsTokBind GF (LCode Loc K B)] {B₀ : Finset Atom} {s : SlotL}
    {p : LCode Loc K B} :
    rawClaimIn (GF := GF) B₀ s p = IslandsI.ClaimIn B₀ s p := by
  unfold rawClaimIn
  split_ifs with h
  · subst h; exact claimIn_empty.symm
  · rfl

mutual
/-- The place at `ℓ` is made as the share `σ`, under enclosing existential-atom set `B₀`. -/
def rawI_at (B₀ : Finset Atom) : Share CAtom K B → Loc → T
  | .val k, ℓ => liftI (leafI ℓ k)
  | .empty L, ℓ => liftI (Mem.cell ℓ L)
  | .tuple σs, ℓ => iprop(liftI (Mem.node ℓ σs.length) ∗ rawsI_at B₀ σs (Mem.field GF ℓ) 0)
  | .variant b alts, ℓ => rawAltsI_at B₀ alts b ℓ
  | .ptr b σ, ℓ => iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' σ.layout) ∗ boxTok b ℓ' ∗
      (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI_at B₀ σ ℓ'))
  | .none _, _ => iprop(emp)
  | .life .none s P, ℓ => iprop(liftI (Mem.laid ℓ P.layout) ∗ rawClaimIn B₀ s (P, ℓ))
  | .life (.edit C P) s (.none L), ℓ => iprop(liftI (Mem.laid ℓ L) ∗ rawKeyIn B₀ s KMode.edit (C, ℓ) (P, ℓ))
  | .life (.read ρ) a (.none _), ℓ => iprop(†a.atom ∨ CertAt {a.atom} ℓ ρ)
  | .life .show s R, ℓ => iprop(∃ p, rawKeyIn B₀ s KMode.show (R, ℓ) p)
  | .pin x σ, ℓ => iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI_at B₀ σ ℓ)
  | .ex xs (.variant b alts), ℓ =>
      iprop(([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) ∗
        rawAltsI_at (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)
  | .ex _ _, _ => iprop(False)
  | .life (.edit C P) s σ, ℓ =>
    iprop(liftI (Mem.laid ℓ σ.layout) ∗ rawKeyOIn B₀ s (C, ℓ) (P, ℓ) ∗
      ((†s.atom ∗ rawI_at B₀ σ ℓ) ∨ ∃ (t : SlotL) (U : Share CAtom K B) (lt ls : ℚ),
        ⌜σ = .life .none t U ∧ lt < ls⌝ ∧ (Timed.incl s.atom t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
          rawClaimIn B₀ t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ)))))
  | .life (.read _) _ _, _ => iprop(False)
  | .fn (.decl k) _ b, ℓ => liftI (fnCellI ℓ k b)
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => iprop(False)
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

def rawsI_at (B₀ : Finset Atom) : List (Share CAtom K B) → (Nat → Loc) → Nat → T
  | [], _, _ => iprop(emp)
  | σ :: σs, f, k => iprop(rawI_at B₀ σ (f k) ∗ rawsI_at B₀ σs f (k + 1))
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

def rawAltsI_at (B₀ : Finset Atom) : List (Nat × List (Share CAtom K B)) → B → Loc → T
  | [], _, _ => iprop(False)
  | [(n, σs)], b, ℓ => iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI_at B₀ σs (Mem.cfield GF ℓ n) 0)
  | _ :: _ :: _, _, _ => iprop(False)
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- Owner continuation at enclosing existential-atom set `B₀`. -/
def ownerK_at (B₀ : Finset Atom) (a : Atom) (s : SlotL) (P σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop((†a ∗ rawI_at B₀ σ ℓ) ∨ ∃ (t : SlotL) (U : Share CAtom K B) (lt ls : ℚ),
    ⌜σ = .life .none t U ∧ lt < ls⌝ ∧ (Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
      rawClaimIn B₀ t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ))))

mutual
/-- The place at `ℓ` is made as the share `σ` (top-level `B₀ = ∅`, keeping `rw [rawI]` definitional). -/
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
  | .ex xs (.variant b alts), ℓ =>
      iprop(([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) ∗
        rawAltsI_at (xs.map (·.atom)).toFinset alts b ℓ)
  | .ex _ _, _ => iprop(False)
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
decreasing_by simp only [Share.altsSize]; omega
end

mutual
theorem rawI_at_empty : ∀ (σ : Share CAtom K B) (ℓ : Loc), rawI_at (GF := GF) ∅ σ ℓ = rawI σ ℓ
  | .val _, _ => by rw [rawI_at, rawI]
  | .empty _, _ => by rw [rawI_at, rawI]
  | .tuple σs, ℓ => by rw [rawI_at, rawI, rawsI_at_empty]
  | .variant b alts, ℓ => by rw [rawI_at, rawI, rawAltsI_at_empty]
  | .ptr b σ, ℓ => by
    rw [rawI_at, rawI]
    congr 1; funext ℓ'; rw [rawI_at_empty σ ℓ']
  | .none _, _ => by rw [rawI_at, rawI]
  | .life .none s P, ℓ => by rw [rawI_at, rawI, rawClaimIn_empty]
  | .life (.edit C P) s (.none L), ℓ => by rw [rawI_at, rawI, rawKeyIn_empty]
  | .life (.read ρ) a (.none L), ℓ => by rw [rawI_at, rawI]
  | .life .show s R, ℓ => by
    rw [rawI_at, rawI]
    simp only [rawKeyIn_empty]
  | .pin x σ, ℓ => by rw [rawI_at, rawI, rawI_at_empty σ ℓ]
  | .ex xs σ, ℓ => by
    by_cases h : ∃ b alts, σ = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := h; rw [rawI_at, rawI, Finset.empty_union]
    · have hne : ∀ b alts, σ ≠ Share.variant b alts := fun b alts e => h ⟨b, alts, e⟩
      cases σ with
      | variant b alts => exact absurd rfl (hne b alts)
      | _ => rw [rawI_at, rawI] <;> exact hne
  | .life (.edit C P) s σ, ℓ => by
    by_cases h : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := h; rw [rawI_at, rawI, rawKeyIn_empty]
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => h ⟨L, e⟩
      cases σ with
      | none L => exact absurd rfl (hne L)
      | _ =>
        rw [rawI_at, rawI, rawKeyOIn_empty, rawI_at_empty _ ℓ]
        · simp only [rawClaimIn_empty]
        · exact hne
        · exact hne
  | .life (.read _) _ σ, ℓ => by
    by_cases h : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := h; rw [rawI_at, rawI]
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => h ⟨L, e⟩
      cases σ with
      | none L => exact absurd rfl (hne L)
      | _ => rw [rawI_at, rawI] <;> exact hne
  | .fn (.decl _) _ _, _ => by rw [rawI_at, rawI]
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => by rw [rawI_at, rawI]
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem rawsI_at_empty : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    rawsI_at (GF := GF) ∅ σs f k = rawsI σs f k
  | [], _, _ => by rw [rawsI_at, rawsI]
  | σ :: σs, f, k => by rw [rawsI_at, rawsI, rawI_at_empty σ (f k), rawsI_at_empty σs f (k + 1)]
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_empty : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    rawAltsI_at (GF := GF) ∅ alts b ℓ = rawAltsI alts b ℓ
  | [], _, _ => by rw [rawAltsI_at, rawAltsI]
  | [(n, σs)], b, ℓ => by rw [rawAltsI_at, rawAltsI, rawsI_at_empty]
  | _ :: _ :: _, _, _ => by rw [rawAltsI_at, rawAltsI]
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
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

/-- Nobody is made as a void share (at any enclosing binding `B₀`). -/
theorem rawI_at_void {B₀ : Finset Atom} (h : σ.Void) : rawI_at (GF := GF) B₀ σ ℓ ⊢ False := by
  cases σ with
  | variant b alts => cases alts with
    | nil => rw [rawI_at, rawAltsI_at]
    | cons => exact h.elim
  | nom => rw [rawI_at]
  | ex xs σ' => cases σ' with
    | variant b alts => cases alts with
      | nil => rw [rawI_at, rawAltsI_at]; exact sep_elim_right
      | cons => exact h.elim
    | _ => rw [rawI_at]; intro _ _ e; cases e
  | life π a σ' => cases π with
    | none => exact h.elim
    | «show» => exact h.elim
    | read => cases σ' <;> first | exact h.elim | (rw [rawI_at]; intro _ e; cases e)
    | edit C P => exact h.elim
  | _ => exact h.elim

/-- Nobody is made as a void share. -/
theorem rawI_void (h : σ.Void) : rawI (GF := GF) σ ℓ ⊢ False := by
  rw [← rawI_at_empty]; exact rawI_at_void h

theorem rawI_at_fnTy {B₀ : Finset Atom} {k : K} {ats : List CAtom} {b : B} :
    rawI_at (GF := GF) B₀ (.fn (.ty k) ats b) ℓ ⊢ False := by rw [rawI_at]

theorem rawI_fnTy {k : K} {ats : List CAtom} {b : B} : rawI (GF := GF) (.fn (.ty k) ats b) ℓ ⊢ False := by rw [rawI]

theorem rawI_at_tuple {B₀ : Finset Atom} :
    rawI_at (GF := GF) B₀ (.tuple σs) ℓ = iprop(liftI (Mem.node ℓ σs.length) ∗ rawsI_at B₀ σs (Mem.field GF ℓ) 0) := by
  rw [rawI_at]

theorem rawI_at_ptr {B₀ : Finset Atom} :
    rawI_at (GF := GF) B₀ (.ptr b σ) ℓ = iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' σ.layout) ∗ boxTok b ℓ' ∗
      (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI_at B₀ σ ℓ')) := by
  rw [rawI_at]

theorem rawI_at_none {B₀ : Finset Atom} : rawI_at (GF := GF) (K := K) B₀ (.none L) ℓ = iprop(emp) := by rw [rawI_at]

theorem rawI_at_loan {B₀ : Finset Atom} :
    rawI_at (GF := GF) B₀ (.life .none c P) ℓ = iprop(liftI (Mem.laid ℓ P.layout) ∗ rawClaimIn B₀ c (P, ℓ)) := by
  rw [rawI_at]

theorem rawI_at_show {B₀ : Finset Atom} {R : Share CAtom K B} :
    rawI_at (GF := GF) B₀ (.life .show c R) ℓ = iprop(∃ p, rawKeyIn B₀ c KMode.show (R, ℓ) p) := by
  rw [rawI_at]

theorem rawI_at_read {B₀ : Finset Atom} :
    rawI_at (GF := GF) B₀ (.life (.read U) c (.none L)) ℓ = iprop(†c.atom ∨ CertAt {c.atom} ℓ U) := by
  rw [rawI_at]

theorem rawI_at_edit {B₀ : Finset Atom} :
    rawI_at (GF := GF) B₀ (.life (.edit C P) c (.none L)) ℓ =
      iprop(liftI (Mem.laid ℓ L) ∗ rawKeyIn B₀ c KMode.edit (C, ℓ) (P, ℓ)) := by
  rw [rawI_at]

theorem rawI_at_owner {B₀ : Finset Atom} (h : ∀ L, σ ≠ .none L) :
    rawI_at (GF := GF) B₀ (.life (.edit C P) c σ) ℓ =
      iprop(liftI (Mem.laid ℓ σ.layout) ∗ rawKeyOIn B₀ c (C, ℓ) (P, ℓ) ∗ ownerK_at B₀ c.atom c P σ ℓ) := by
  cases σ with
  | none L => exact absurd rfl (h L)
  | _ => (conv_lhs => rw [rawI_at]; all_goals first | rfl | exact h); rfl

theorem ownerK_at_dead {B₀ : Finset Atom} {s : SlotL} : †a ∗ rawI_at B₀ σ ℓ ⊢@{T} ownerK_at B₀ a s P σ ℓ := by
  unfold ownerK_at; exact or_intro_l

theorem ownerK_at_split {B₀ : Finset Atom} {s : SlotL} :
    ownerK_at B₀ a s P σ ℓ ⊢@{T} ownerGuard a σ ∗ rawI_at B₀ σ ℓ := by
  unfold ownerK_at ownerGuard
  iintro (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %⟨e, -⟩, #Hab, #HL, HC, -, -⟩)
  · isplitl []; ileft; iexact Hd; iexact HR
  · subst e
    isplitl []
    · iright; iexists t, U; isplit; ipureintro; rfl; iexact Hab
    rw [rawI_at_loan]
    isplitl []; iexact HL; iexact HC

theorem ownerK_at_guard {B₀ : Finset Atom} {s : SlotL} :
    ownerK_at B₀ a s P σ ℓ ⊢@{T} ownerGuard a σ ∗ ownerK_at B₀ a s P σ ℓ := by
  unfold ownerK_at ownerGuard
  iintro (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %⟨e, hl⟩, #Hab, HX⟩)
  · isplitl []; ileft; iexact Hd; ileft; isplitl []; iexact Hd; iexact HR
  · isplitl []
    · iright; iexists t, U; isplit; ipureintro; exact e; iexact Hab
    iright; iexists t, U, lt, ls; isplit; ipureintro; exact ⟨e, hl⟩
    isplitl []; iexact Hab; iexact HX

theorem ownerK_at_rawI {B₀ : Finset Atom} {s : SlotL} : ownerK_at B₀ a s P σ ℓ ⊢@{T} rawI_at B₀ σ ℓ :=
  ownerK_at_split.trans sep_elim_right

theorem rawI_at_owner_intro {B₀ : Finset Atom} {s} (hs : s = c) (h : ∀ L, σ ≠ .none L) :
    liftI (Mem.laid ℓ σ.layout) ∗ rawKeyOIn B₀ s (C, ℓ) (P, ℓ) ∗ ownerK_at B₀ c.atom s P σ ℓ ⊢@{T}
      rawI_at B₀ (.life (.edit C P) c σ) ℓ := by
  subst hs; rw [rawI_at_owner h]

theorem rawI_at_owner_introD {B₀ : Finset Atom} {s} (hs : s = c) (h : ∀ L, σ ≠ .none L) :
    †c.atom ∗ liftI (Mem.laid ℓ σ.layout) ∗ rawKeyOIn B₀ s (C, ℓ) (P, ℓ) ∗ rawI_at B₀ σ ℓ ⊢@{T}
      rawI_at B₀ (.life (.edit C P) c σ) ℓ := by
  iintro ⟨#Hd, HL, HK, HR⟩
  iapply (rawI_at_owner_intro (GF := GF) (B₀ := B₀) (σ := σ) (C := C) (P := P) (ℓ := ℓ) hs h)
  iframe HL HK
  iapply (ownerK_at_dead (GF := GF) (B₀ := B₀) (a := c.atom) (s := s) (P := P) (σ := σ) (ℓ := ℓ))
  isplitl []; iexact Hd; iexact HR

theorem rawsI_at_cons {B₀ : Finset Atom} {f : Nat → Loc} {k : Nat} :
    rawsI_at (GF := GF) B₀ (σ :: σs) f k = iprop(rawI_at B₀ σ (f k) ∗ rawsI_at B₀ σs f (k + 1)) := by
  rw [rawsI_at]

theorem rawI_at_tuple_intro {B₀ : Finset Atom} {n : Nat} (h : σs.length = n) :
    iprop(liftI (Mem.node ℓ n) ∗ rawsI_at B₀ σs (Mem.field GF ℓ) 0) ⊢@{T} rawI_at B₀ (.tuple σs) ℓ := by
  rw [rawI_at_tuple, h]

theorem rawI_at_ptr_intro {B₀ : Finset Atom} {ℓ' : Loc} (h : σ.layout = L) (hx : σ.pinOf = some (Mem.addr GF ℓ'))
    (hr : Leaf.isRef (K := K) b = true → σ.RefPointee = true) :
    iprop(liftI (Mem.ptr ℓ b ℓ' L) ∗ boxTok b ℓ' ∗ rawI_at B₀ σ ℓ') ⊢@{T} rawI_at B₀ (.ptr b σ) ℓ := by
  rw [rawI_at_ptr, h]
  iintro ⟨Hp, Ht, HR⟩
  iexists ℓ'; iframe Hp Ht; isplit; ipureintro; exact ⟨hx, hr⟩; iexact HR

theorem rawI_at_con_intro {B₀ : Finset Atom} {n : Nat} :
    liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI_at B₀ σs (Mem.cfield GF ℓ n) 0 ⊢@{T}
      rawI_at B₀ (.variant b [(n, σs)]) ℓ := by
  rw [rawI_at, rawAltsI_at]

theorem rawsI_at_set {B₀ : Finset Atom} : ∀ {σs : List (Share CAtom K B)} {f : Nat → Loc} {k i : Nat} (h : i < σs.length),
    rawsI_at B₀ σs f k ⊢@{T} rawI_at B₀ σs[i] (f (k + i)) ∗ ∀ σ', rawI_at B₀ σ' (f (k + i)) -∗ rawsI_at B₀ (σs.set i σ') f k
  | _ :: _, _, _, 0, _ => by
    simp only [rawsI_at_cons, Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨HX, HXs⟩
    isplitl [HX]; iexact HX
    iintro %σ' HS; isplitl [HS] <;> iassumption
  | _ :: xs, f, k, i + 1, h => by
    have ih := rawsI_at_set (B₀ := B₀) (σs := xs) (f := f) (k := k + 1) (i := i) (by simp at h; omega)
    rw [show k + 1 + i = k + (i + 1) by omega] at ih
    simp only [rawsI_at_cons, List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨HX, HXs⟩
    ihave ⟨HY, HW⟩ := ih $$ HXs
    isplitl [HY]; iexact HY
    iintro %σ' HS
    isplitl [HX]; iexact HX
    iapply HW; iexact HS

theorem rawI_at_ex_variant {B₀ : Finset Atom} {xs : List CAtom} {alts : List (Nat × List (Share CAtom K B))} :
    rawI_at (GF := GF) B₀ (.ex xs (.variant b alts)) ℓ =
      iprop(([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x.atom)) ∗
        rawAltsI_at (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ) := by
  rw [rawI_at]

theorem rawI_at_ex_con {B₀ : Finset Atom} {xs : List CAtom} {n : Nat} :
    rawI_at (GF := GF) B₀ (.ex xs (.variant b [(n, σs)])) ℓ =
      iprop(([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x.atom)) ∗
        rawI_at (B₀ ∪ (xs.map (·.atom)).toFinset) (.variant b [(n, σs)]) ℓ) := by
  rw [rawI_at, rawI_at]

theorem rawI_at_ex_other {B₀ : Finset Atom} {xs : List CAtom} (h : ∀ b alts, σ ≠ .variant b alts) :
    rawI_at (GF := GF) B₀ (.ex xs σ) ℓ = iprop(False) := by
  cases σ with
  | variant b alts => exact absurd rfl (h b alts)
  | _ => rw [rawI_at]; intro _ _ e; cases e

theorem fnCellI_cell {k : K} {b : B} : fnCellI (GF := GF) ℓ k b ⊢ Mem.cell ℓ (.base b) := by
  unfold fnCellI Mem.cell
  iintro ⟨%v, Hp, Hi⟩
  ihave %h := LeafI.fnInterp_fits (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hi
  iexists v
  isplitl [Hp]; iexact Hp; ipureintro; exact h

/-- The pins on top only record addresses. -/
theorem rawI_unpin : ∀ {σ : Share CAtom K B}, rawI (GF := GF) σ ℓ ⊢ rawI σ.unpin ℓ
  | .pin x σ => by rw [rawI]; exact and_elim_r.trans rawI_unpin
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => .rfl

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

/-! ## Existential packing in `rawI` and direct `ExAtom` ownership (`ExInOwn`) -/

theorem rawI_ex_variant {xs : List CAtom} {alts : List (Nat × List (Share CAtom K B))} :
    rawI (GF := GF) (.ex xs (.variant b alts)) ℓ =
      iprop(([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x.atom)) ∗
        rawAltsI_at (xs.map (·.atom)).toFinset alts b ℓ) := by
  rw [rawI]

theorem rawI_ex_con {xs : List CAtom} {n : Nat} :
    rawI (GF := GF) (.ex xs (.variant b [(n, σs)])) ℓ =
      iprop(([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x.atom)) ∗
        rawI_at (xs.map (·.atom)).toFinset (.variant b [(n, σs)]) ℓ) := by
  rw [rawI, rawI_at]

theorem rawI_ex_other {xs : List CAtom} (h : ∀ b alts, σ ≠ .variant b alts) :
    rawI (GF := GF) (.ex xs σ) ℓ = iprop(False) := by
  cases σ with
  | variant b alts => exact absurd rfl (h b alts)
  | _ => rw [rawI]; intro _ _ e; cases e

private theorem bigSepL_extract_true {α : Type _} {Φ : α → T} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ([∗list] y ∈ xs, Φ y) ⊢@{T} iprop(Φ x ∗ True)
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact BigSepL.bigSepL_cons.1.trans (sep_mono_right true_intro)
    · exact BigSepL.bigSepL_cons.1.trans <| (sep_mono true_intro (bigSepL_extract_true h)).trans <|
        sep_comm.1.trans (sep_assoc.1.trans (sep_mono_right true_intro))

private theorem sep_true_right {P Q R : T} (h : P ⊢@{T} iprop(R ∗ True)) : iprop(Q ∗ P) ⊢@{T} iprop(R ∗ True) :=
  (sep_mono true_intro h).trans (sep_comm.1.trans (sep_assoc.1.trans (sep_mono_right true_intro)))

private theorem sep_true_left {P Q R : T} (h : P ⊢@{T} iprop(R ∗ True)) : iprop(P ∗ Q) ⊢@{T} iprop(R ∗ True) :=
  sep_comm.1.trans (sep_true_right h)

/-- Every directly owned existential atom of `σ` (`ExInOwn`) is backed by `ExAtom a` in `rawI_at B₀ σ ℓ`. -/
theorem rawI_at_exInOwn {B₀ : Finset Atom} {a : Atom} {σ : Share CAtom K B} {ℓ : Loc}
    (h : ExInOwn (fun s => s.atom = a) σ) :
    rawI_at (GF := GF) B₀ σ ℓ ⊢@{T} iprop(liftI (IslandsExTok.ExAtom a) ∗ True) := by
  induction h generalizing B₀ ℓ with
  | @here xs σ' hex =>
    obtain ⟨x, hx, rfl⟩ := hex
    cases σ' with
    | variant b alts =>
      rw [rawI_at_ex_variant]
      exact sep_true_left (bigSepL_extract_true hx)
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e)]
      exact false_elim
  | @ex xs σ' _ ih =>
    cases σ' with
    | variant b alts =>
      rw [rawI_at_ex_variant]
      have h' : rawAltsI_at (GF := GF) (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ ⊢@{T}
          iprop(liftI (IslandsExTok.ExAtom a) ∗ True) := by
        simpa [rawI_at] using ih (B₀ := B₀ ∪ (xs.map (·.atom)).toFinset) (ℓ := ℓ)
      exact sep_true_right h'
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e)]
      exact false_elim
  | @tuple σs σ' hm _ ih =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    rw [rawI_at_tuple]
    exact sep_true_right ((rawsI_at_set (k := 0) hi).trans
      (sep_true_left (ih (B₀ := B₀) (ℓ := Mem.field GF ℓ (0 + i)))))
  | @variant b alts p σ' hp hm _ ih =>
    rw [rawI_at]
    cases alts with
    | nil => rw [rawAltsI_at]; exact false_elim
    | cons p₀ rest =>
      cases rest with
      | nil =>
        rcases p₀ with ⟨n, σs⟩
        rw [List.mem_singleton] at hp; subst hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        rw [rawAltsI_at]
        exact sep_true_right ((rawsI_at_set (k := 0) hi).trans
          (sep_true_left (ih (B₀ := B₀) (ℓ := Mem.cfield GF ℓ n (0 + i)))))
      | cons _ _ => rw [rawAltsI_at]; exact false_elim
  | ptr _ ih =>
    rw [rawI_at_ptr]
    exact exists_elim fun ℓ' => sep_true_right (sep_true_right (and_elim_r.trans (ih (B₀ := B₀) (ℓ := ℓ'))))
  | pin _ ih =>
    rw [rawI_at]
    exact and_elim_r.trans (ih (B₀ := B₀) (ℓ := ℓ))
  | @cont π x σ' hne hns hσ ih =>
    have hnn : ∀ L, σ' ≠ .none L := fun L e => by subst e; cases hσ
    cases π with
    | none => exact absurd rfl hne
    | «show» => exact absurd rfl hns
    | edit C P =>
      rw [rawI_at_owner hnn]
      exact sep_true_right (sep_true_right (ownerK_at_rawI.trans (ih (B₀ := B₀) (ℓ := ℓ))))
    | read U =>
      cases σ' with
      | none L => exact absurd rfl (hnn L)
      | _ =>
        rw [rawI_at]
        · exact false_elim
        · intro _ e; cases e

/-- Every directly owned existential atom of `σ` (`ExInOwn`) is backed by `ExAtom a` in `rawI σ ℓ`. -/
theorem rawI_exInOwn {a : Atom} {σ : Share CAtom K B} {ℓ : Loc} (h : ExInOwn (fun s => s.atom = a) σ) :
    rawI (GF := GF) σ ℓ ⊢@{T} iprop(liftI (IslandsExTok.ExAtom a) ∗ True) := by
  rw [← rawI_at_empty]; exact rawI_at_exInOwn h

/-- Soundness of `ExCodes.exIn` for `interpI = rawI`. -/
theorem exInterp_rawI :
    IslandsI.ExInterp (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) :=
  fun _ _ h => rawI_exInOwn h

/-! ## Lending `ExHalf` tokens off `rawI_at` / `rawI` / `ownI` across a call frame -/

mutual
/-- `rawI_at B₀` with half of every directly owned `ExAtom` lent out (`ExHalf` retained inside `.ex`). -/
def rawI_half_at (B₀ : Finset Atom) : Share CAtom K B → Loc → T
  | .val k, ℓ => liftI (leafI ℓ k)
  | .empty L, ℓ => liftI (Mem.cell ℓ L)
  | .tuple σs, ℓ => iprop(liftI (Mem.node ℓ σs.length) ∗ rawsI_half_at B₀ σs (Mem.field GF ℓ) 0)
  | .variant b alts, ℓ => rawAltsI_half_at B₀ alts b ℓ
  | .ptr b σ, ℓ => iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' σ.layout) ∗ boxTok b ℓ' ∗
      (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI_half_at B₀ σ ℓ'))
  | .none _, _ => iprop(emp)
  | .life .none s P, ℓ => iprop(liftI (Mem.laid ℓ P.layout) ∗ rawClaimIn B₀ s (P, ℓ))
  | .life (.edit C P) s (.none L), ℓ => iprop(liftI (Mem.laid ℓ L) ∗ rawKeyIn B₀ s KMode.edit (C, ℓ) (P, ℓ))
  | .life (.read ρ) a (.none _), ℓ => iprop(†a.atom ∨ CertAt {a.atom} ℓ ρ)
  | .life .show s R, ℓ => iprop(∃ p, rawKeyIn B₀ s KMode.show (R, ℓ) p)
  | .pin x σ, ℓ => iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI_half_at B₀ σ ℓ)
  | .ex xs (.variant b alts), ℓ =>
      iprop(([∗list] a ∈ xs, liftI (IslandsExTok.ExHalf a.atom)) ∗
        rawAltsI_half_at (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)
  | .ex _ _, _ => iprop(False)
  | .life (.edit C P) s σ, ℓ =>
    iprop(liftI (Mem.laid ℓ σ.layout) ∗ rawKeyOIn B₀ s (C, ℓ) (P, ℓ) ∗
      ((†s.atom ∗ rawI_half_at B₀ σ ℓ) ∨ ∃ (t : SlotL) (U : Share CAtom K B) (lt ls : ℚ),
        ⌜σ = .life .none t U ∧ lt < ls⌝ ∧ (Timed.incl s.atom t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
          rawClaimIn B₀ t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ)))))
  | .life (.read _) _ _, _ => iprop(False)
  | .fn (.decl k) _ b, ℓ => liftI (fnCellI ℓ k b)
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => iprop(False)
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

def rawsI_half_at (B₀ : Finset Atom) : List (Share CAtom K B) → (Nat → Loc) → Nat → T
  | [], _, _ => iprop(emp)
  | σ :: σs, f, k => iprop(rawI_half_at B₀ σ (f k) ∗ rawsI_half_at B₀ σs f (k + 1))
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

def rawAltsI_half_at (B₀ : Finset Atom) : List (Nat × List (Share CAtom K B)) → B → Loc → T
  | [], _, _ => iprop(False)
  | [(n, σs)], b, ℓ => iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI_half_at B₀ σs (Mem.cfield GF ℓ n) 0)
  | _ :: _ :: _, _, _ => iprop(False)
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- `rawI` with half of every directly owned `ExAtom` lent out (`rawI_half_at ∅`). -/
abbrev rawI_half : Share CAtom K B → Loc → T := rawI_half_at ∅
abbrev rawsI_half : List (Share CAtom K B) → (Nat → Loc) → Nat → T := rawsI_half_at ∅
abbrev rawAltsI_half : List (Nat × List (Share CAtom K B)) → B → Loc → T := rawAltsI_half_at ∅

theorem rawI_half_at_ex_other {B₀ : Finset Atom} {xs : List CAtom} (h : ∀ b alts, σ ≠ .variant b alts) :
    rawI_half_at (GF := GF) B₀ (.ex xs σ) ℓ = iprop(False) := by
  cases σ with
  | variant b alts => exact absurd rfl (h b alts)
  | _ => rw [rawI_half_at]; intro _ _ e; cases e

/-- `ownerK_at` with half of every directly owned `ExAtom` lent out. -/
def ownerK_half_at (B₀ : Finset Atom) (a : Atom) (s : SlotL) (P σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop((†a ∗ rawI_half_at B₀ σ ℓ) ∨ ∃ (t : SlotL) (U : Share CAtom K B) (lt ls : ℚ),
    ⌜σ = .life .none t U ∧ lt < ls⌝ ∧ (Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
      rawClaimIn B₀ t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ))))

abbrev ownerK_half := ownerK_half_at (GF := GF) (Loc := Loc) (K := K) (B := B) ∅

theorem rawI_half_at_owner {B₀ : Finset Atom} (h : ∀ L, σ ≠ .none L) :
    rawI_half_at (GF := GF) B₀ (.life (.edit C P) c σ) ℓ =
      iprop(liftI (Mem.laid ℓ σ.layout) ∗ rawKeyOIn B₀ c (C, ℓ) (P, ℓ) ∗ ownerK_half_at B₀ c.atom c P σ ℓ) := by
  cases σ with
  | none L => exact absurd rfl (h L)
  | _ => (conv_lhs => rw [rawI_half_at]; all_goals first | rfl | exact h); rfl

private theorem emp_sep_exHalf_nil {P : T} :
    P ⊣⊢@{T} ([∗list] a ∈ ([] : List Atom), liftI (IslandsExTok.ExHalf a)) ∗ P :=
  emp_sep.symm.trans (sep_congr (BigSepL.bigSepL_nil (Φ := fun _ a => (liftI (IslandsExTok.ExHalf a) : T))).symm .rfl)

private theorem sep_exHalf_append {l₁ l₂ : List Atom} {P₁ P₂ : T} :
    (([∗list] a ∈ l₁, (liftI (IslandsExTok.ExHalf a) : T)) ∗ P₁) ∗
      (([∗list] a ∈ l₂, (liftI (IslandsExTok.ExHalf a) : T)) ∗ P₂) ⊣⊢@{T}
      ([∗list] a ∈ (l₁ ++ l₂), (liftI (IslandsExTok.ExHalf a) : T)) ∗ (P₁ ∗ P₂) :=
  sep_sep_sep_comm.trans (sep_congr
    (BigSepL.bigSepL_append (Φ := fun _ a => (liftI (IslandsExTok.ExHalf a) : T))).symm .rfl)

private theorem bigSepL_exAtom_split : ∀ (xs : List CAtom),
    ([∗list] x ∈ xs, (liftI (IslandsExTok.ExAtom x.atom) : T)) ⊣⊢@{T}
      ([∗list] a ∈ xs.map (fun s => s.atom), (liftI (IslandsExTok.ExHalf a) : T)) ∗
        ([∗list] x ∈ xs, (liftI (IslandsExTok.ExHalf x.atom) : T))
  | [] => by
    simp only [List.map_nil]
    exact (BigSepL.bigSepL_nil (Φ := fun _ (x : CAtom) => (liftI (IslandsExTok.ExAtom x.atom) : T))).trans
      (emp_sep_exHalf_nil.trans (sep_congr .rfl
        (BigSepL.bigSepL_nil (Φ := fun _ (x : CAtom) => (liftI (IslandsExTok.ExHalf x.atom) : T))).symm))
  | x :: xs => by
    simp only [List.map_cons]
    have h1 : (liftI (IslandsExTok.ExAtom x.atom) : T) ⊣⊢@{T}
        liftI (IslandsExTok.ExHalf x.atom) ∗ liftI (IslandsExTok.ExHalf x.atom) :=
      ⟨(liftI_mono (IslandsExTok.exAtom_split x.atom).1).trans liftI_sep.1,
        liftI_sep.2.trans (liftI_mono (IslandsExTok.exAtom_split x.atom).2)⟩
    exact (BigSepL.bigSepL_cons (Φ := fun _ (y : CAtom) => (liftI (IslandsExTok.ExAtom y.atom) : T))).trans <|
      (sep_congr h1 (bigSepL_exAtom_split xs)).trans <|
      sep_sep_sep_comm.trans <| sep_congr
        (BigSepL.bigSepL_cons (Φ := fun _ a => (liftI (IslandsExTok.ExHalf a) : T))).symm
        (BigSepL.bigSepL_cons (Φ := fun _ (y : CAtom) => (liftI (IslandsExTok.ExHalf y.atom) : T))).symm

mutual
/-- Split all directly owned `ExHalf` tokens (`exAtoms σ`) off `rawI_at B₀ σ ℓ`, leaving `rawI_half_at B₀ σ ℓ`. -/
theorem rawI_at_lend_exHalf : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    rawI_at (GF := GF) B₀ σ ℓ ⊣⊢@{T}
      ([∗list] a ∈ exAtoms σ, liftI (IslandsExTok.ExHalf a)) ∗ rawI_half_at (GF := GF) B₀ σ ℓ
  | _, .val _, _ => by rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
  | _, .empty _, _ => by rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
  | _, .none _, _ => by rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
  | _, .fn n _ _, _ => by cases n <;> (rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil)
  | _, .nom _ _ _ _, _ => by rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at, rawI_half_at, exAtoms]
    exact (sep_congr .rfl (rawsI_at_lend_exHalf B₀ σs _ 0)).trans sep_left_comm
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at, rawI_half_at, exAtoms]
    exact rawAltsI_at_lend_exHalf B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at, rawI_half_at, exAtoms]
    constructor
    · iintro ⟨%ℓ', Hp, Htk, %h, HR⟩
      icases (rawI_at_lend_exHalf B₀ σ ℓ').1 $$ HR with ⟨HH, HR'⟩
      iframe HH; iexists ℓ'; iframe Hp Htk
      isplit; ipureintro; exact h; iexact HR'
    · iintro ⟨HH, %ℓ', Hp, Htk, %h, HR'⟩
      iexists ℓ'; iframe Hp Htk
      isplit; ipureintro; exact h
      iapply (rawI_at_lend_exHalf B₀ σ ℓ').2; iframe HH HR'
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at, rawI_half_at, exAtoms]
    constructor
    · iintro ⟨%h, HR⟩
      icases (rawI_at_lend_exHalf B₀ σ ℓ).1 $$ HR with ⟨HH, HR'⟩
      iframe HH; isplit; ipureintro; exact h; iexact HR'
    · iintro ⟨HH, %h, HR'⟩
      isplit; ipureintro; exact h
      iapply (rawI_at_lend_exHalf B₀ σ ℓ).2; iframe HH HR'
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at, rawI_half_at, exAtoms, exAtoms]
      exact (sep_congr (bigSepL_exAtom_split xs)
        (rawAltsI_at_lend_exHalf (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)).trans sep_exHalf_append
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e), rawI_half_at_ex_other (by intro _ _ e; cases e)]
      exact ⟨false_elim, sep_elim_right⟩
  | _, .life .none _ _, _ => by rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
  | _, .life .show _ _, _ => by rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
  | B₀, .life (.read U) a σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      have h1 : rawI_at (GF := GF) B₀ (.life (.read U) a σ) ℓ = iprop(False) := by
        cases σ with
        | none L => exact absurd rfl (hne L)
        | _ => rw [rawI_at]; intro _ e; cases e
      have h2 : rawI_half_at (GF := GF) B₀ (.life (.read U) a σ) ℓ = iprop(False) := by
        cases σ with
        | none L => exact absurd rfl (hne L)
        | _ => rw [rawI_half_at]; intro _ e; cases e
      rw [h1, h2]
      exact ⟨false_elim, sep_elim_right⟩
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at, rawI_half_at]; simp only [exAtoms]; exact emp_sep_exHalf_nil
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne, rawI_half_at_owner hne, exAtoms]
      unfold ownerK_at ownerK_half_at
      constructor
      · iintro ⟨#HL, HK, (⟨#Hd, HR⟩ | ⟨%t, %U', %lt, %ls, %⟨heq, hlt⟩, Hrest⟩)⟩
        · icases (rawI_at_lend_exHalf B₀ σ ℓ).1 $$ HR with ⟨HH, HR'⟩
          iframe HH HL HK
          ileft; isplitl []; iexact Hd; iexact HR'
        · have hex0 : exAtoms σ = [] := by rw [heq]; simp [exAtoms]
          rw [hex0]
          isplitl []
          · iapply (BigSepL.bigSepL_nil (Φ := fun _ a => (liftI (IslandsExTok.ExHalf a) : T))).2
            iempintro
          · isplitl []; iexact HL
            isplitl [HK]; iexact HK
            iright; iexists t, U', lt, ls
            isplit; ipureintro; exact ⟨heq, hlt⟩; iexact Hrest
      · iintro ⟨HH, #HL, HK, (⟨#Hd, HR'⟩ | ⟨%t, %U', %lt, %ls, %⟨heq, hlt⟩, Hrest⟩)⟩
        · iframe HL HK
          ileft; isplitl []; iexact Hd
          iapply (rawI_at_lend_exHalf B₀ σ ℓ).2; iframe HH HR'
        · have hex0 : exAtoms σ = [] := by rw [heq]; simp [exAtoms]
          have hnil : ([∗list] a ∈ exAtoms σ, (liftI (IslandsExTok.ExHalf a) : T)) ⊢@{T} emp := by
            rw [hex0]; exact (BigSepL.bigSepL_nil (Φ := fun _ a => (liftI (IslandsExTok.ExHalf a) : T))).1
          ihave Hemp := hnil $$ HH
          isplitl []; iexact HL
          isplitl [HK]; iexact HK
          iright; iexists t, U', lt, ls
          isplit; ipureintro; exact ⟨heq, hlt⟩; iexact Hrest
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem rawsI_at_lend_exHalf : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    rawsI_at (GF := GF) B₀ σs f k ⊣⊢@{T}
      ([∗list] a ∈ exAtomsList σs, liftI (IslandsExTok.ExHalf a)) ∗ rawsI_half_at (GF := GF) B₀ σs f k
  | _, [], _, _ => by rw [rawsI_at, rawsI_half_at, exAtomsList]; exact emp_sep_exHalf_nil
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at, rawsI_half_at, exAtomsList]
    exact (sep_congr (rawI_at_lend_exHalf B₀ σ (f k)) (rawsI_at_lend_exHalf B₀ σs f (k + 1))).trans sep_exHalf_append
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_lend_exHalf : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    rawAltsI_at (GF := GF) B₀ alts b ℓ ⊣⊢@{T}
      ([∗list] a ∈ exAtomsAlts alts, liftI (IslandsExTok.ExHalf a)) ∗ rawAltsI_half_at (GF := GF) B₀ alts b ℓ
  | _, [], _, _ => by rw [rawAltsI_at, rawAltsI_half_at]; exact ⟨false_elim, sep_elim_right⟩
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at, rawAltsI_half_at, exAtomsAlts, exAtomsAlts, List.append_nil]
    exact (sep_congr .rfl (rawsI_at_lend_exHalf B₀ σs _ 0)).trans sep_left_comm
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at, rawAltsI_half_at]; exact ⟨false_elim, sep_elim_right⟩
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- Split all directly owned `ExHalf` tokens (`exAtoms σ`) off `rawI σ ℓ`, leaving `rawI_half σ ℓ`. -/
theorem rawI_lend_exHalf (σ : Share CAtom K B) (ℓ : Loc) :
    rawI (GF := GF) σ ℓ ⊣⊢@{T}
      ([∗list] a ∈ exAtoms σ, liftI (IslandsExTok.ExHalf a)) ∗ rawI_half (GF := GF) σ ℓ := by
  rw [← rawI_at_empty]; exact rawI_at_lend_exHalf ∅ σ ℓ

theorem stable_rawKeyIn {B₀ : Finset Atom} {s : SlotL} {m : KMode} {c p : LCode Loc K B} :
    Stable (rawKeyIn (GF := GF) B₀ s m c p) := by
  unfold rawKeyIn; split_ifs <;> exact stable_lift

theorem stable_rawKeyOIn {B₀ : Finset Atom} {s : SlotL} {c p : LCode Loc K B} :
    Stable (rawKeyOIn (GF := GF) B₀ s c p) := by
  unfold rawKeyOIn; split_ifs <;> exact stable_lift

theorem stable_rawClaimIn {B₀ : Finset Atom} {s : SlotL} {p : LCode Loc K B} :
    Stable (rawClaimIn (GF := GF) B₀ s p) := by
  unfold rawClaimIn; split_ifs <;> exact stable_lift

mutual
theorem rawI_half_at_stable : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    Stable (rawI_half_at (GF := GF) B₀ σ ℓ)
  | _, .val _, _ => by rw [rawI_half_at]; exact stable_liftI
  | _, .empty _, _ => by rw [rawI_half_at]; exact stable_liftI
  | B₀, .tuple σs, ℓ => by rw [rawI_half_at]; exact stable_sep stable_liftI (rawsI_half_at_stable B₀ σs _ 0)
  | B₀, .variant b alts, ℓ => by rw [rawI_half_at]; exact rawAltsI_half_at_stable B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_half_at]
    exact stable_exists fun ℓ' => stable_sep stable_liftI
      (stable_sep (by unfold boxTok; split; exact stable_emp; exact stable_liftI)
        (stable_and stable_pure (rawI_half_at_stable B₀ σ ℓ')))
  | _, .none _, _ => by rw [rawI_half_at]; exact stable_emp
  | _, .life .none _ _, _ => by rw [rawI_half_at]; exact stable_sep stable_liftI stable_rawClaimIn
  | B₀, .life (.edit _ _) _ σ, ℓ => by
    cases σ with
    | none => rw [rawI_half_at]; exact stable_sep stable_liftI stable_rawKeyIn
    | _ =>
      rw [rawI_half_at]
      exact stable_sep stable_liftI
        (stable_sep stable_rawKeyOIn (stable_or
          (stable_sep stable_dead (rawI_half_at_stable B₀ _ ℓ)) (stable_exists fun _ => stable_exists fun _ =>
            stable_exists fun _ => stable_exists fun _ => stable_and stable_pure
              (stable_sep stable_incl (stable_sep stable_liftI (stable_sep stable_rawClaimIn
                (stable_sep stable_liftI stable_liftI)))))))
      intro _ e; cases e
  | B₀, .pin _ σ, ℓ => by rw [rawI_half_at]; exact stable_and stable_pure (rawI_half_at_stable B₀ σ ℓ)
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_half_at]
      exact stable_sep (stable_bigSepL (fun _ => stable_liftI) xs)
        (rawAltsI_half_at_stable (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)
    | _ => rw [rawI_half_at_ex_other (by intro _ _ e; cases e)]; exact stable_pure
  | _, .life .show _ _, _ => by rw [rawI_half_at]; exact stable_exists fun _ => stable_rawKeyIn
  | _, .life (.read _) _ σ, ℓ => by
    cases σ with
    | none => rw [rawI_half_at]; exact stable_or stable_dead stable_certAt
    | _ => rw [rawI_half_at]; exact stable_pure; intro _ e; cases e
  | _, .fn (.decl _) _ _, _ => by rw [rawI_half_at]; exact stable_liftI
  | _, .nom _ _ _ _, _ | _, .fn (.ty _) _ _, _ => by rw [rawI_half_at]; exact stable_pure
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_half_at_stable : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    Stable (rawsI_half_at (GF := GF) B₀ σs f k)
  | _, [], _, _ => by rw [rawsI_half_at]; exact stable_emp
  | B₀, σ :: σs, f, k => by
    rw [rawsI_half_at]; exact stable_sep (rawI_half_at_stable B₀ σ (f k)) (rawsI_half_at_stable B₀ σs f (k + 1))
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_half_at_stable : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    Stable (rawAltsI_half_at (GF := GF) B₀ alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_half_at]; exact stable_pure
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_half_at]
    exact stable_sep stable_liftI (rawsI_half_at_stable B₀ σs _ 0)
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_half_at]; exact stable_pure
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem rawI_half_stable (σ : Share CAtom K B) (ℓ : Loc) : Stable (rawI_half (GF := GF) σ ℓ) :=
  rawI_half_at_stable ∅ σ ℓ

/-- `rawI_lend_exHalf` in wand form, matching call-frame parking/restoration. -/
theorem rawI_lend_exHalf_wand (σ : Share CAtom K B) (ℓ : Loc) :
    rawI (GF := GF) σ ℓ ⊢@{T}
      ([∗list] a ∈ exAtoms σ, liftI (IslandsExTok.ExHalf a)) ∗
        rawI_half (GF := GF) σ ℓ ∗
        (([∗list] a ∈ exAtoms σ, liftI (IslandsExTok.ExHalf a)) -∗
          rawI_half (GF := GF) σ ℓ -∗ rawI (GF := GF) σ ℓ) := by
  iintro HR
  icases (rawI_lend_exHalf σ ℓ).1 $$ HR with ⟨HH, HR'⟩
  iframe HH HR'
  iintro HH HR'
  iapply (rawI_lend_exHalf σ ℓ).2
  iframe HH HR'

/-- Lending `ExHalf` tokens off `ownI τ ℓ` with a `Stable` remainder and restoring wand. -/
theorem ownI_lend_exHalf (τ : Share CAtom K B) (ℓ : Loc) :
    ownI (GF := GF) τ ℓ ⊢@{T}
      ∃ σ, ([∗list] a ∈ exAtoms σ, liftI (IslandsExTok.ExHalf a)) ∗
        (SatF (GF := GF) (σ, ℓ) (τ, ℓ) ∗ rawI_half (GF := GF) σ ℓ) ∗
        (([∗list] a ∈ exAtoms σ, liftI (IslandsExTok.ExHalf a)) -∗
          (SatF (GF := GF) (σ, ℓ) (τ, ℓ) ∗ rawI_half (GF := GF) σ ℓ) -∗ ownI (GF := GF) τ ℓ) := by
  unfold ownI
  iintro ⟨%σ, HS, HR⟩
  icases (rawI_lend_exHalf σ ℓ).1 $$ HR with ⟨HH, HR'⟩
  iexists σ
  iframe HH HS HR'
  iintro HH ⟨HS, HR'⟩
  iexists σ
  iframe HS
  iapply (rawI_lend_exHalf σ ℓ).2
  iframe HH HR'

/-! ## `ExBindInterp`, `BindsSub`, `Rebindable`, binding updates, and `readyOrSealedAt` -/

section ExBind

variable [IslandsTokBind GF (LCode Loc K B)]

private theorem exBindPred_rawKeyIn {P_atom : Atom → Prop} {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {B₀ : Finset Atom} {s : SlotL} {m : KMode} {c p : LCode Loc K B}
    (hB : ∀ b ∈ B₀, P_atom b) (hS : ∀ D, (∀ b ∈ B₀, ¬ D b) → P_safe D (keyEnd s m c p)) :
    ExBindPred (GF := GF) B₀ P_atom P_safe (rawKeyIn B₀ s m c p) := by
  rw [rawKeyIn_eq]; exact ExBindPred.keyIn hB hS

private theorem exBindPred_rawKeyOIn {P_atom : Atom → Prop} {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {B₀ : Finset Atom} {s : SlotL} {c p : LCode Loc K B}
    (hB : ∀ b ∈ B₀, P_atom b) (hS : ∀ D, (∀ b ∈ B₀, ¬ D b) → P_safe D (.key s .own c p)) :
    ExBindPred (GF := GF) B₀ P_atom P_safe (rawKeyOIn B₀ s c p) := by
  rw [rawKeyOIn_eq]; exact ExBindPred.keyOIn hB hS

private theorem exBindPred_rawClaimIn {P_atom : Atom → Prop} {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {B₀ : Finset Atom} {s : SlotL} {p : LCode Loc K B}
    (hB : ∀ b ∈ B₀, P_atom b) (hS : ∀ D, (∀ b ∈ B₀, ¬ D b) → P_safe D (.claim s p)) :
    ExBindPred (GF := GF) B₀ P_atom P_safe (rawClaimIn B₀ s p) := by
  rw [rawClaimIn_eq]; exact ExBindPred.claimIn hB hS

mutual
/-- Every top-level key, show, and claim end in `rawI_at B₀ σ ℓ` carries `SlotBind` / `ClaimBind`
    whose atoms lie in `B₀ ∪ exAtoms σ` and protect all `.ex` crossings (`ResCore.TopXSafe`). -/
theorem rawI_at_exBind : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    ExBindPred (GF := GF) B₀
      (fun a => a ∈ B₀ ∨ ExInOwn (fun s => s.atom = a) σ)
      (fun D e => ResCore.TopXSafe D σ ℓ e)
      (rawI_at (GF := GF) B₀ σ ℓ)
  | _, .val _, _ => by rw [rawI_at]; exact ExBindPred.of_affine
  | _, .empty _, _ => by rw [rawI_at]; exact ExBindPred.of_affine
  | _, .none _, _ => by rw [rawI_at]; exact ExBindPred.of_affine
  | _, .fn (.decl _) _ _, _ => by rw [rawI_at]; exact ExBindPred.of_affine
  | _, .fn (.ty _) _ _, _ => by rw [rawI_at]; exact ExBindPred.of_false
  | _, .nom _ _ _ _, _ => by rw [rawI_at]; exact ExBindPred.of_false
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at]
    refine ExBindPred.sep ExBindPred.of_affine ?_
    refine (rawsI_at_exBind B₀ σs (Mem.field GF ℓ) 0).mono Finset.Subset.rfl ?_ ?_
    · rintro a (ha | ⟨σ, hσ, hex⟩)
      · exact .inl ha
      · exact .inr (.tuple hσ hex)
    · rintro D e _ ⟨i, hi, ht⟩
      rw [Nat.zero_add] at ht
      exact .tuple i hi ht
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at]
    exact rawAltsI_at_exBind B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at]
    refine ExBindPred.exists fun ℓ' => ExBindPred.sep ExBindPred.of_affine (ExBindPred.sep ExBindPred.of_affine ?_)
    refine ExBindPred.pure_and fun ⟨hpin, _⟩ => ?_
    cases σ with
    | pin y σ₀ =>
      have hy : Mem.addr GF ℓ' = y := (Option.some.inj hpin).symm
      exact (rawI_at_exBind B₀ (.pin y σ₀) ℓ').mono Finset.Subset.rfl
        (fun a ha => ha.imp id .ptr)
        (fun D e _ ht => by cases ht with | pin ht' => exact .ptr hy ht')
    | _ => simp [Share.pinOf] at hpin
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at]
    exact ExBindPred.pure_and fun _ => (rawI_at_exBind B₀ σ ℓ).mono Finset.Subset.rfl
      (fun a ha => ha.imp id .pin) (fun D e _ ht => .pin ht)
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant]
      refine ExBindPred.sep ExBindPred.of_affine ?_
      refine (rawAltsI_at_exBind (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ).mono
        Finset.subset_union_left ?_ ?_
      · rintro a (ha | hex)
        · rcases Finset.mem_union.1 ha with ha | ha
          · exact .inl ha
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
            exact .inr (.here ⟨x, hx, rfl⟩)
        · exact .inr (.ex hex)
      · intro D e hD ht
        cases ht with
        | con i hi ht' =>
          refine .ex (fun x hx => hD x.atom (Finset.mem_union_right _
            (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)))) i hi ht'
    | _ => rw [rawI_at_ex_other (by intro _ _ e; cases e)]; exact ExBindPred.of_false
  | B₀, .life .none s P, ℓ => by
    rw [rawI_at]
    exact ExBindPred.sep ExBindPred.of_affine (exBindPred_rawClaimIn (fun _ ha => .inl ha) fun _ _ => .claim)
  | B₀, .life .show s R, ℓ => by
    rw [rawI_at]
    exact ExBindPred.exists fun _ => exBindPred_rawKeyIn (fun _ ha => .inl ha) fun _ _ => .show
  | B₀, .life (.read ρ) a σ, ℓ => by
    cases σ with
    | none L => rw [rawI_at]; exact ExBindPred.of_affine
    | _ => rw [rawI_at]; exact ExBindPred.of_false; intro _ e; cases e
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at]
      exact ExBindPred.sep ExBindPred.of_affine
        (exBindPred_rawKeyIn (fun _ ha => .inl ha) fun _ _ => .key .edit (fun h => nomatch h))
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne]
      refine ExBindPred.sep ExBindPred.of_affine (ExBindPred.sep ?_ ?_)
      · exact exBindPred_rawKeyOIn (fun _ ha => .inl ha)
          fun _ _ => .key .own (fun _ => isNone_eq_false hne)
      · unfold ownerK_at
        refine ExBindPred.or (ExBindPred.sep ExBindPred.of_affine ?_) ?_
        · exact (rawI_at_exBind B₀ σ ℓ).mono Finset.Subset.rfl
            (fun _ ha => ha.imp id (.cont (by simp) (by simp))) (fun _ _ _ ht => .cont ht)
        · refine ExBindPred.exists fun t => ExBindPred.exists fun U => ExBindPred.exists fun _ =>
            ExBindPred.exists fun _ => ExBindPred.pure_and fun ⟨hσ, _⟩ => ?_
          subst hσ
          refine ExBindPred.sep ExBindPred.of_affine (ExBindPred.sep ExBindPred.of_affine
            (ExBindPred.sep ?_ (ExBindPred.sep ExBindPred.of_affine ExBindPred.of_affine)))
          exact exBindPred_rawClaimIn (fun _ ha => .inl ha) fun _ _ => .cont .claim
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_at_exBind : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    ExBindPred (GF := GF) B₀
      (fun a => a ∈ B₀ ∨ ∃ σ ∈ σs, ExInOwn (fun s => s.atom = a) σ)
      (fun D e => ∃ (i : Nat) (hi : i < σs.length), ResCore.TopXSafe D σs[i] (f (k + i)) e)
      (rawsI_at (GF := GF) B₀ σs f k)
  | _, [], _, _ => by rw [rawsI_at]; exact ExBindPred.of_affine
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at]
    refine ExBindPred.sep ?_ ?_
    · refine (rawI_at_exBind B₀ σ (f k)).mono Finset.Subset.rfl ?_ ?_
      · exact fun _ ha => ha.imp id fun h => ⟨σ, List.mem_cons_self, h⟩
      · exact fun _ _ _ ht => ⟨0, Nat.zero_lt_succ _, by simpa using ht⟩
    · refine (rawsI_at_exBind B₀ σs f (k + 1)).mono Finset.Subset.rfl ?_ ?_
      · exact fun _ ha => ha.imp id fun ⟨τ, hτ, h⟩ => ⟨τ, List.mem_cons_of_mem _ hτ, h⟩
      · rintro D e _ ⟨i, hi, ht⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using ht⟩
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_exBind : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    ExBindPred (GF := GF) B₀
      (fun a => a ∈ B₀ ∨ ExInOwn (fun s => s.atom = a) (.variant b alts))
      (fun D e => ResCore.TopXSafe D (.variant b alts) ℓ e)
      (rawAltsI_at (GF := GF) B₀ alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_at]; exact ExBindPred.of_false
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at]
    refine ExBindPred.sep ExBindPred.of_affine ?_
    refine (rawsI_at_exBind B₀ σs (Mem.cfield GF ℓ n) 0).mono Finset.Subset.rfl ?_ ?_
    · rintro a (ha | ⟨σ, hσ, hex⟩)
      · exact .inl ha
      · exact .inr (.variant (List.mem_singleton_self _) hσ hex)
    · rintro D e _ ⟨i, hi, ht⟩
      rw [Nat.zero_add] at ht
      exact .con i hi ht
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact ExBindPred.of_false
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- `ExBindInterp` for `interpI = rawI`. -/
theorem exBindInterp_rawI :
    IslandsI.ExBindInterp (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) :=
  ExBindPred.toExBindInterp fun c => by
    refine ExBindPred.congr (by show rawI c.1 c.2 ⊢ rawI_at ∅ c.1 c.2; rw [rawI_at_empty]) ?_
    exact (rawI_at_exBind ∅ c.1 c.2).mono Finset.Subset.rfl
      (fun _ ha => ha.elim (fun h => (Finset.notMem_empty _ h).elim) id)
      (fun _ _ _ h => h)

mutual
/-- `ExBindPred` for `rawI_half_at B₀ σ ℓ`, specializing to `rawI_half_bindsSub` at `B₀ = ∅`. -/
theorem rawI_half_at_exBind : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    ExBindPred (GF := GF) B₀
      (fun a => a ∈ B₀ ∨ ExInOwn (fun s => s.atom = a) σ)
      (fun _ _ => True)
      (rawI_half_at (GF := GF) B₀ σ ℓ)
  | _, .val _, _ => by rw [rawI_half_at]; exact ExBindPred.of_affine
  | _, .empty _, _ => by rw [rawI_half_at]; exact ExBindPred.of_affine
  | _, .none _, _ => by rw [rawI_half_at]; exact ExBindPred.of_affine
  | _, .fn (.decl _) _ _, _ => by rw [rawI_half_at]; exact ExBindPred.of_affine
  | _, .fn (.ty _) _ _, _ => by rw [rawI_half_at]; exact ExBindPred.of_false
  | _, .nom _ _ _ _, _ => by rw [rawI_half_at]; exact ExBindPred.of_false
  | B₀, .tuple σs, ℓ => by
    rw [rawI_half_at]
    refine ExBindPred.sep ExBindPred.of_affine ?_
    exact (rawsI_half_at_exBind B₀ σs (Mem.field GF ℓ) 0).mono Finset.Subset.rfl
      (fun _ ha => ha.imp id fun ⟨_, hσ, hex⟩ => .tuple hσ hex) (fun _ _ _ _ => trivial)
  | B₀, .variant b alts, ℓ => by
    rw [rawI_half_at]
    exact rawAltsI_half_at_exBind B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_half_at]
    refine ExBindPred.exists fun ℓ' => ExBindPred.sep ExBindPred.of_affine (ExBindPred.sep ExBindPred.of_affine ?_)
    exact ExBindPred.pure_and fun _ => (rawI_half_at_exBind B₀ σ ℓ').mono Finset.Subset.rfl
      (fun _ ha => ha.imp id .ptr) (fun _ _ _ _ => trivial)
  | B₀, .pin x σ, ℓ => by
    rw [rawI_half_at]
    exact ExBindPred.pure_and fun _ => (rawI_half_at_exBind B₀ σ ℓ).mono Finset.Subset.rfl
      (fun _ ha => ha.imp id .pin) (fun _ _ _ _ => trivial)
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_half_at]
      refine ExBindPred.sep ExBindPred.of_affine ?_
      refine (rawAltsI_half_at_exBind (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ).mono
        Finset.subset_union_left ?_ (fun _ _ _ _ => trivial)
      rintro a (ha | hex)
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact .inl ha
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
          exact .inr (.here ⟨x, hx, rfl⟩)
      · exact .inr (.ex hex)
    | _ => rw [rawI_half_at_ex_other (by intro _ _ e; cases e)]; exact ExBindPred.of_false
  | B₀, .life .none s P, ℓ => by
    rw [rawI_half_at]
    exact ExBindPred.sep ExBindPred.of_affine (exBindPred_rawClaimIn (fun _ ha => .inl ha) fun _ _ => trivial)
  | B₀, .life .show s R, ℓ => by
    rw [rawI_half_at]
    exact ExBindPred.exists fun _ => exBindPred_rawKeyIn (fun _ ha => .inl ha) fun _ _ => trivial
  | B₀, .life (.read ρ) a σ, ℓ => by
    cases σ with
    | none L => rw [rawI_half_at]; exact ExBindPred.of_affine
    | _ => rw [rawI_half_at]; exact ExBindPred.of_false; intro _ e; cases e
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_half_at]
      exact ExBindPred.sep ExBindPred.of_affine (exBindPred_rawKeyIn (fun _ ha => .inl ha) fun _ _ => trivial)
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_half_at_owner hne]
      refine ExBindPred.sep ExBindPred.of_affine (ExBindPred.sep ?_ ?_)
      · exact exBindPred_rawKeyOIn (fun _ ha => .inl ha) fun _ _ => trivial
      · unfold ownerK_half_at
        refine ExBindPred.or (ExBindPred.sep ExBindPred.of_affine ?_) ?_
        · exact (rawI_half_at_exBind B₀ σ ℓ).mono Finset.Subset.rfl
            (fun _ ha => ha.imp id (.cont (by simp) (by simp))) (fun _ _ _ _ => trivial)
        · refine ExBindPred.exists fun _ => ExBindPred.exists fun _ => ExBindPred.exists fun _ =>
            ExBindPred.exists fun _ => ExBindPred.pure_and fun _ =>
              ExBindPred.sep ExBindPred.of_affine (ExBindPred.sep ExBindPred.of_affine
                (ExBindPred.sep (exBindPred_rawClaimIn (fun _ ha => .inl ha) fun _ _ => trivial)
                  (ExBindPred.sep ExBindPred.of_affine ExBindPred.of_affine)))
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_half_at_exBind : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    ExBindPred (GF := GF) B₀
      (fun a => a ∈ B₀ ∨ ∃ σ ∈ σs, ExInOwn (fun s => s.atom = a) σ)
      (fun _ _ => True)
      (rawsI_half_at (GF := GF) B₀ σs f k)
  | _, [], _, _ => by rw [rawsI_half_at]; exact ExBindPred.of_affine
  | B₀, σ :: σs, f, k => by
    rw [rawsI_half_at]
    refine ExBindPred.sep ?_ ?_
    · exact (rawI_half_at_exBind B₀ σ (f k)).mono Finset.Subset.rfl
        (fun _ ha => ha.imp id fun h => ⟨σ, List.mem_cons_self, h⟩) (fun _ _ _ _ => trivial)
    · exact (rawsI_half_at_exBind B₀ σs f (k + 1)).mono Finset.Subset.rfl
        (fun _ ha => ha.imp id fun ⟨τ, hτ, h⟩ => ⟨τ, List.mem_cons_of_mem _ hτ, h⟩) (fun _ _ _ _ => trivial)
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_half_at_exBind : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    ExBindPred (GF := GF) B₀
      (fun a => a ∈ B₀ ∨ ExInOwn (fun s => s.atom = a) (.variant b alts))
      (fun _ _ => True)
      (rawAltsI_half_at (GF := GF) B₀ alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_half_at]; exact ExBindPred.of_false
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_half_at]
    refine ExBindPred.sep ExBindPred.of_affine ?_
    exact (rawsI_half_at_exBind B₀ σs (Mem.cfield GF ℓ n) 0).mono Finset.Subset.rfl
      (fun _ ha => ha.imp id fun ⟨_, hσ, hex⟩ => .variant (List.mem_singleton_self _) hσ hex) (fun _ _ _ _ => trivial)
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_half_at]; exact ExBindPred.of_false
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- Caller-frame binding witness for `rawI_half σ ℓ`: every top-level key, show, and claim end
    carries `SlotBind` / `ClaimBind` contained in `(exAtoms σ).toFinset`. -/
theorem rawI_half_bindsSub (σ : Share CAtom K B) (ℓ : Loc) :
    IslandsI.BindsSub (exAtoms σ).toFinset (rawI_half (GF := GF) σ ℓ) :=
  (rawI_half_at_exBind ∅ σ ℓ).toBindsSub fun _ ha =>
    ha.elim (fun h => (Finset.notMem_empty _ h).elim) fun h => List.mem_toFinset.2 (mem_exAtoms_iff.2 h)

/-! ### Atomic rebindability (`Rebindable`) for `IslandsEx.normY_ex` / `normSY_ex` -/

private theorem rebindStep_rawKeyIn {s : SlotL} {m : KMode} {c p : LCode Loc K B} :
    RebindStep (GF := GF) (fun B₀ => rawKeyIn B₀ s m c p) :=
  RebindStep.congr (fun _ => by rw [rawKeyIn_eq]) (fun _ => by rw [rawKeyIn_eq]) RebindStep.keyIn

private theorem rebindStep_rawKeyOIn {s : SlotL} {c p : LCode Loc K B} :
    RebindStep (GF := GF) (fun B₀ => rawKeyOIn B₀ s c p) :=
  RebindStep.congr (fun _ => by rw [rawKeyOIn_eq]) (fun _ => by rw [rawKeyOIn_eq]) RebindStep.keyOIn

private theorem rebindStep_rawClaimIn {s : SlotL} {p : LCode Loc K B} :
    RebindStep (GF := GF) (fun B₀ => rawClaimIn B₀ s p) :=
  RebindStep.congr (fun _ => by rw [rawClaimIn_eq]) (fun _ => by rw [rawClaimIn_eq]) RebindStep.claimIn

private theorem rebindStep_const_affine {P : T} [Affine P] :
    RebindStep (GF := GF) (fun _ => P) :=
  RebindStep.const_empty only_affine

mutual
theorem rawI_at_rebindStep : ∀ (σ : Share CAtom K B) (ℓ : Loc),
    RebindStep (GF := GF) (fun B₀ => rawI_at B₀ σ ℓ)
  | .val _, _ => RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) (RebindStep.const_liftI _)
  | .empty _, _ => RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) (RebindStep.const_liftI _)
  | .none _, _ => RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) RebindStep.const_emp
  | .fn (.decl _) _ _, _ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) (RebindStep.const_liftI _)
  | .fn (.ty _) _ _, _ => RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) RebindStep.const_false
  | .nom _ _ _ _, _ => RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) RebindStep.const_false
  | .tuple σs, ℓ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at])
        (RebindStep.sep (RebindStep.const_liftI _) (rawsI_at_rebindStep σs (Mem.field GF ℓ) 0))
  | .variant b alts, ℓ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) (rawAltsI_at_rebindStep alts b ℓ)
  | .ptr b σ, ℓ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at])
        (RebindStep.exists fun ℓ' => RebindStep.sep (RebindStep.const_liftI _)
          (RebindStep.sep rebindStep_const_affine (RebindStep.pure_and fun _ => rawI_at_rebindStep σ ℓ')))
  | .pin x σ, ℓ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at])
        (RebindStep.pure_and fun _ => rawI_at_rebindStep σ ℓ)
  | .ex xs σ, ℓ => by
      cases σ with
      | variant b alts =>
        exact RebindStep.congr (fun _ => by rw [rawI_at_ex_variant]) (fun _ => by rw [rawI_at_ex_variant])
          (RebindStep.sep rebindStep_const_affine
            (RebindStep.shift (xs.map (·.atom)).toFinset (rawAltsI_at_rebindStep alts b ℓ)))
      | _ =>
        exact RebindStep.congr (fun _ => by rw [rawI_at_ex_other (by intro _ _ e; cases e)])
          (fun _ => by rw [rawI_at_ex_other (by intro _ _ e; cases e)]) RebindStep.const_false
  | .life .none s P, ℓ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at])
        (RebindStep.sep (RebindStep.const_liftI _) rebindStep_rawClaimIn)
  | .life .show s R, ℓ =>
      RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at])
        (RebindStep.exists fun _ => rebindStep_rawKeyIn)
  | .life (.read ρ) a σ, ℓ => by
      by_cases hn : ∃ L, σ = .none L
      · obtain ⟨L, rfl⟩ := hn
        exact RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at]) rebindStep_const_affine
      · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
        have hfalse : ∀ B₀, rawI_at (GF := GF) B₀ (.life (.read ρ) a σ) ℓ = iprop(False) := fun B₀ => by
          cases σ with
          | none L => exact absurd rfl (hne L)
          | _ => rw [rawI_at]; intro _ e; cases e
        exact RebindStep.congr (fun B₀ => by rw [hfalse B₀]) (fun B₀ => by rw [hfalse B₀]) RebindStep.const_false
  | .life (.edit C P) s σ, ℓ => by
      by_cases hn : ∃ L, σ = .none L
      · obtain ⟨L, rfl⟩ := hn
        exact RebindStep.congr (fun _ => by rw [rawI_at]) (fun _ => by rw [rawI_at])
          (RebindStep.sep (RebindStep.const_liftI _) rebindStep_rawKeyIn)
      · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
        refine RebindStep.congr (fun _ => by rw [rawI_at_owner hne]) (fun _ => by rw [rawI_at_owner hne])
          (RebindStep.sep (RebindStep.const_liftI _) (RebindStep.sep rebindStep_rawKeyOIn ?_))
        unfold ownerK_at
        exact RebindStep.or (RebindStep.sep (RebindStep.const_dead _) (rawI_at_rebindStep σ ℓ))
          (RebindStep.exists fun _ => RebindStep.exists fun _ => RebindStep.exists fun _ =>
            RebindStep.exists fun _ => RebindStep.pure_and fun _ =>
              RebindStep.sep (RebindStep.const_incl _ _) (RebindStep.sep (RebindStep.const_liftI _)
                (RebindStep.sep rebindStep_rawClaimIn
                  (RebindStep.sep (RebindStep.const_liftI _) (RebindStep.const_liftI _)))))
termination_by σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_at_rebindStep : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    RebindStep (GF := GF) (fun B₀ => rawsI_at B₀ σs f k)
  | [], _, _ => RebindStep.congr (fun _ => by rw [rawsI_at]) (fun _ => by rw [rawsI_at]) RebindStep.const_emp
  | σ :: σs, f, k =>
      RebindStep.congr (fun _ => by rw [rawsI_at]) (fun _ => by rw [rawsI_at])
        (RebindStep.sep (rawI_at_rebindStep σ (f k)) (rawsI_at_rebindStep σs f (k + 1)))
termination_by σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_rebindStep : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    RebindStep (GF := GF) (fun B₀ => rawAltsI_at B₀ alts b ℓ)
  | [], _, _ => RebindStep.congr (fun _ => by rw [rawAltsI_at]) (fun _ => by rw [rawAltsI_at]) RebindStep.const_false
  | [(n, σs)], b, ℓ =>
      RebindStep.congr (fun _ => by rw [rawAltsI_at]) (fun _ => by rw [rawAltsI_at])
        (RebindStep.sep (RebindStep.const_liftI _) (rawsI_at_rebindStep σs (Mem.cfield GF ℓ n) 0))
  | _ :: _ :: _, _, _ =>
      RebindStep.congr (fun _ => by rw [rawAltsI_at]) (fun _ => by rw [rawAltsI_at]) RebindStep.const_false
termination_by alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- `Rebindable` witness for `interpI` and `fun B₀ c => rawI_at B₀ c.1 c.2`. -/
theorem rebindable_rawI :
    IslandsI.Rebindable (interpI (GF := GF) (Loc := Loc) (K := K) (B := B))
      (fun B₀ c => rawI_at B₀ c.1 c.2) :=
  Rebindable.of_step (fun c => rawI_at_empty c.1 c.2) (fun c => rawI_at_rebindStep c.1 c.2)

/-! ### `rawI_at_readyOrSealedAt` (connects `settledOrSealedAt` to `IslandsI.readyOrSealedAt`) -/

private theorem tick_rawI_at_ex_other {F} {B₀ : Finset Atom} {xs : List CAtom}
    (h : ∀ b alts, σ ≠ .variant b alts) :
    tick F (rawI_at (GF := GF) B₀ (.ex xs σ) ℓ) = iprop(False) := by
  rw [rawI_at_ex_other h]; rfl

private theorem bigSepL_settledOrSealed_of {step} {Zs} {S B₀ : Finset Atom} {P : T} [Persistent P] [Affine P]
    {f : Nat → Loc} :
    ∀ (σs : List (Share CAtom K B)) (k : Nat),
      (∀ (i : Nat) (hi : i < σs.length), P ⊢@{T} settledOrSealedAt (GF := GF) step Zs S B₀ (σs[i], f (k + i))) →
      P ⊢@{T} [∗list] i ↦ σ ∈ σs, settledOrSealedAt (GF := GF) step Zs S B₀ (σ, f (k + i))
  | [], _, _ => Affine.affine
  | σ :: σs, k, h => by
    iintro #HP
    iapply (BigSepL.bigSepL_cons (Φ := fun i τ => settledOrSealedAt (GF := GF) step Zs S B₀ (τ, f (k + i)))).2
    isplitl []
    · have h0 := h 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      iapply h0; iexact HP
    · iapply (BigSepL.bigSepL_mono fun {i τ} _ => by rw [show k + (i + 1) = k + 1 + i by omega])
      iapply (bigSepL_settledOrSealed_of σs (k + 1) fun i hi => by
        have h' := h (i + 1) (Nat.succ_lt_succ hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h')
      iexact HP

mutual
/-- Every end in `tick F (rawI_at B₀ σ ℓ)` is ready-or-sealed for `S` at `step` once `settledOrSealedAt` holds. -/
theorem rawI_at_readyOrSealedAt {step F} {Zs} {S : Finset Atom} :
    ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
      settledOrSealedAt (GF := GF) step Zs S B₀ (σ, ℓ) ∗ tick F (rawI_at B₀ σ ℓ) ⊢@{T}
        readyOrSealedAt step Zs S (tick F (rawI_at B₀ σ ℓ))
  | _, .val _, _ => by rw [rawI_at, tick_liftI_eq]; exact sep_elim_right.trans readyOrSealedAt_liftI
  | _, .empty _, _ => by rw [rawI_at, tick_liftI_eq]; exact sep_elim_right.trans readyOrSealedAt_liftI
  | _, .none _, _ => by rw [rawI_at, tick_emp_eq]; exact sep_elim_right.trans readyOrSealedAt_emp
  | _, .fn (.decl _) _ _, _ => by rw [rawI_at, tick_liftI_eq]; exact sep_elim_right.trans readyOrSealedAt_liftI
  | _, .fn (.ty _) _ _, _ => by rw [rawI_at, tick_pure_eq]; exact sep_elim_right.trans readyOrSealedAt_false
  | _, .nom _ _ _ _, _ => by rw [rawI_at, tick_pure_eq]; exact sep_elim_right.trans readyOrSealedAt_false
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at_tuple, tick_sep_eq, tick_liftI_eq]
    iintro ⟨#HS, Hn, HRs⟩
    iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
    isplitl [Hn]
    · iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact Hn
    · iapply (rawsI_at_readyOrSealedAt B₀ σs (Mem.field GF ℓ) 0)
      isplitl []
      · iapply (bigSepL_settledOrSealed_of (P := settledOrSealedAt step Zs S B₀ (.tuple σs, ℓ)) σs 0 fun i hi => by
          rw [Nat.zero_add]; exact settledOrSealedAt_tuple hi)
        iexact HS
      · iexact HRs
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at]
    exact rawAltsI_at_readyOrSealedAt B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at_ptr, tick_exists_eq]
    iintro ⟨#HS, %ℓ', HR0⟩
    rw [tick_sep_eq, tick_liftI_eq, tick_sep_eq, tick_and_eq, tick_pure_eq]
    icases HR0 with ⟨Hp, Htk, %⟨hpin, href⟩, HR⟩
    iapply (readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := Loc))
    iexists ℓ'
    rw [tick_sep_eq, tick_liftI_eq, tick_sep_eq, tick_and_eq, tick_pure_eq]
    iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
    isplitl [Hp]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact Hp
    iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
    isplitl [Htk]
    · iapply (readyOrSealedAt_affine (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact Htk
    · iapply (readyOrSealedAt_pure_and (GF := GF) (Loc := Loc) (K := K) (B := B))
      isplit; ipureintro; exact ⟨hpin, href⟩
      iapply (rawI_at_readyOrSealedAt B₀ σ ℓ')
      isplitl []
      · iapply (settledOrSealedAt_ptr (GF := GF) (Loc := Loc) (K := K) (B := B) hpin); iexact HS
      · iexact HR
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at, tick_and_eq, tick_pure_eq]
    iintro ⟨#HS, %hx, HR⟩
    iapply (readyOrSealedAt_pure_and (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplit; ipureintro; exact hx
    iapply (rawI_at_readyOrSealedAt B₀ σ ℓ)
    isplitl []
    · iapply (settledOrSealedAt_pin (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HS
    · iexact HR
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil =>
        rw [rawI_at_ex_variant, rawAltsI_at, tick_sep_eq, tick_pure_eq]
        exact sep_elim_right.trans (sep_elim_right.trans false_elim)
      | cons p rest =>
        cases rest with
        | nil =>
          rcases p with ⟨n, σs⟩
          rw [rawI_at_ex_variant, tick_sep_eq]
          iintro ⟨#HS, Hx, HA⟩
          iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
          isplitl [Hx]
          · iapply (readyOrSealedAt_affine (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact Hx
          · iapply (rawAltsI_at_readyOrSealedAt (B₀ ∪ (xs.map (·.atom)).toFinset) [(n, σs)] b ℓ)
            isplitl []
            · iapply (settledOrSealedAt_ex (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HS
            · iexact HA
        | cons _ _ =>
          rw [rawI_at_ex_variant, rawAltsI_at, tick_sep_eq, tick_pure_eq]
          exact sep_elim_right.trans (sep_elim_right.trans false_elim)
    | _ =>
      rw [tick_rawI_at_ex_other (by intro _ _ e; cases e)]
      exact sep_elim_right.trans false_elim
  | B₀, .life .none s P, ℓ => by
    rw [rawI_at_loan, rawClaimIn_eq, tick_sep_eq, tick_liftI_eq]
    iintro ⟨#HS, HL, HC⟩
    iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
    isplitl [HL]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact HL
    iapply (settledOrSealedAt_claimIn (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact HS; iexact HC
  | B₀, .life .show s R, ℓ => by
    rw [rawI_at_show, tick_exists_eq]
    iintro ⟨#HS, %p, HK⟩
    iapply (readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := LCode Loc K B))
    iexists p
    rw [rawKeyIn_eq]
    iapply (settledOrSealedAt_keyIn_show (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact HS; iexact HK
  | B₀, .life (.read ρ) a σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at_read]
      exact sep_elim_right.trans readyOrSealedAt_affine
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      have hfalse : rawI_at (GF := GF) B₀ (.life (.read ρ) a σ) ℓ = iprop(False) := by
        cases σ with
        | none L => exact absurd rfl (hne L)
        | _ => rw [rawI_at]; exact hne
      rw [hfalse, tick_pure_eq]
      exact sep_elim_right.trans false_elim
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at_edit, rawKeyIn_eq, tick_sep_eq, tick_liftI_eq]
      iintro ⟨#HS, HL, HK⟩
      iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
      isplitl [HL]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact HL
      iapply (settledOrSealedAt_keyIn_edit (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact HS; iexact HK
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne, rawKeyOIn_eq, tick_sep_eq, tick_liftI_eq, tick_sep_eq]
      iintro ⟨#HS, HL, HK, HO⟩
      iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
      isplitl [HL]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact HL
      iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
      isplitl [HK]
      · iapply (settledOrSealedAt_keyOIn (GF := GF) (Loc := Loc) (K := K) (B := B) hne); isplitl []; iexact HS; iexact HK
      · unfold ownerK_at
        rw [tick_or_eq, tick_sep_eq, tick_exists_eq]
        icases HO with (⟨Hd, HR⟩ | ⟨%t, HO⟩)
        · iapply (readyOrSealedAt_or (GF := GF) (Loc := Loc) (K := K) (B := B)); ileft
          iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
          isplitl [Hd]; iapply (readyOrSealedAt_affine (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact Hd
          iapply (rawI_at_readyOrSealedAt B₀ σ ℓ)
          isplitl []
          · iapply (settledOrSealedAt_owner_cont (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HS
          · iexact HR
        · rw [tick_exists_eq]
          icases HO with ⟨%U, HO⟩
          rw [tick_exists_eq]
          icases HO with ⟨%lt, HO⟩
          rw [tick_exists_eq]
          icases HO with ⟨%ls, HO⟩
          rw [tick_and_eq, tick_pure_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq,
              tick_liftI_eq, tick_liftI_eq, tick_liftI_eq]
          icases HO with ⟨%⟨hσ, hlt⟩, Hincl, HLU, HC, Hlt, Hls⟩
          iapply (readyOrSealedAt_or (GF := GF) (Loc := Loc) (K := K) (B := B)); iright
          iapply (readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := SlotL)); iexists t
          rw [tick_exists_eq]
          iapply (readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := Share CAtom K B)); iexists U
          rw [tick_exists_eq]
          iapply (readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := ℚ)); iexists lt
          rw [tick_exists_eq]
          iapply (readyOrSealedAt_exists (GF := GF) (C := LCode Loc K B) (α := ℚ)); iexists ls
          rw [tick_and_eq, tick_pure_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq, tick_sep_eq,
              tick_liftI_eq, tick_liftI_eq, tick_liftI_eq]
          iapply (readyOrSealedAt_pure_and (GF := GF) (Loc := Loc) (K := K) (B := B))
          isplit; ipureintro; exact ⟨hσ, hlt⟩
          iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
          isplitl [Hincl]; iapply (readyOrSealedAt_affine (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact Hincl
          iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
          isplitl [HLU]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact HLU
          iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
          isplitl [HC]
          · rw [rawClaimIn_eq]
            iapply (settledOrSealedAt_claimIn (GF := GF) (Loc := Loc) (K := K) (B := B))
            isplitl []
            · rw [← hσ]; iapply (settledOrSealedAt_owner_cont (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HS
            · iexact HC
          · iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
            isplitl [Hlt]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact Hlt
            iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact Hls
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem rawsI_at_readyOrSealedAt {step F} {Zs} {S : Finset Atom} :
    ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
      ([∗list] i ↦ σ ∈ σs, settledOrSealedAt (GF := GF) step Zs S B₀ (σ, f (k + i))) ∗
        tick F (rawsI_at B₀ σs f k) ⊢@{T}
        readyOrSealedAt step Zs S (tick F (rawsI_at B₀ σs f k))
  | _, [], _, _ => by rw [rawsI_at, tick_emp_eq]; exact sep_elim_right.trans readyOrSealedAt_emp
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at, tick_sep_eq]
    iintro ⟨HS, HR, HRs⟩
    icases (BigSepL.bigSepL_cons (Φ := fun i τ => settledOrSealedAt (GF := GF) step Zs S B₀ (τ, f (k + i)))).1 $$ HS
      with ⟨H0, Hrest⟩
    iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
    isplitl [H0 HR]
    · iapply (rawI_at_readyOrSealedAt B₀ σ (f k))
      isplitl [H0]; rw [Nat.add_zero]; iexact H0
      iexact HR
    · iapply (rawsI_at_readyOrSealedAt B₀ σs f (k + 1))
      isplitl [Hrest]
      · iapply (BigSepL.bigSepL_mono fun {i τ} _ => by rw [show k + 1 + i = k + (i + 1) by omega]); iexact Hrest
      · iexact HRs
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_readyOrSealedAt {step F} {Zs} {S : Finset Atom} :
    ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
      settledOrSealedAt (GF := GF) step Zs S B₀ (.variant b alts, ℓ) ∗
        tick F (rawAltsI_at B₀ alts b ℓ) ⊢@{T}
        readyOrSealedAt step Zs S (tick F (rawAltsI_at B₀ alts b ℓ))
  | _, [], _, _ => by rw [rawAltsI_at, tick_pure_eq]; exact sep_elim_right.trans readyOrSealedAt_false
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at, tick_sep_eq, tick_liftI_eq]
    iintro ⟨#HS, Hn, HRs⟩
    iapply (readyOrSealedAt_sep (GF := GF) (C := LCode Loc K B))
    isplitl [Hn]; iapply (readyOrSealedAt_liftI (GF := GF) (C := LCode Loc K B)); iexact Hn
    iapply (rawsI_at_readyOrSealedAt B₀ σs (Mem.cfield GF ℓ n) 0)
    isplitl []
    · iapply (bigSepL_settledOrSealed_of (P := settledOrSealedAt step Zs S B₀ (.variant b [(n, σs)], ℓ)) σs 0 fun i hi => by
        rw [Nat.zero_add]; exact settledOrSealedAt_con hi)
      iexact HS
    · iexact HRs
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at, tick_pure_eq]; exact sep_elim_right.trans readyOrSealedAt_false
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem rawI_readyOrSealedAt {step F} {Zs} {S : Finset Atom} (σ : Share CAtom K B) (ℓ : Loc) :
    settledOrSealedAt (GF := GF) step Zs S ∅ (σ, ℓ) ∗ tick F (rawI σ ℓ) ⊢@{T}
      readyOrSealedAt step Zs S (tick F (rawI σ ℓ)) := by
  rw [← rawI_at_empty]; exact rawI_at_readyOrSealedAt ∅ σ ℓ

/-! ### Binding-set updates (`rawI_at_bind_add` and `rawI_at_bind_sub`) -/

section BindUpd

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsEx GF (LCode Loc K B) interpI]

mutual
/-- Unconditionally add existential-enclosure atoms `A` to all top-level ends of `rawI_at B₀ σ ℓ`. -/
theorem rawI_at_bind_add (A : Finset Atom) : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    rawI_at (GF := GF) B₀ σ ℓ ⊢@{T} upd (rawI_at (B₀ ∪ A) σ ℓ)
  | _, .val _, _ => by rw [rawI_at, rawI_at]; exact IslandsG.upd_intro
  | _, .empty _, _ => by rw [rawI_at, rawI_at]; exact IslandsG.upd_intro
  | _, .none _, _ => by rw [rawI_at, rawI_at]; exact IslandsG.upd_intro
  | _, .fn (.decl _) _ _, _ => by rw [rawI_at, rawI_at]; exact IslandsG.upd_intro
  | _, .fn (.ty _) _ _, _ => by rw [rawI_at, rawI_at]; exact IslandsG.upd_intro
  | _, .nom _ _ _ _, _ => by rw [rawI_at, rawI_at]; exact IslandsG.upd_intro
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at_tuple, rawI_at_tuple]
    iintro ⟨Hn, HRs⟩
    imod rawI_at_bind_add_list A B₀ σs (Mem.field GF ℓ) 0 $$ HRs with HRs
    imodintro; iframe Hn HRs
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at, rawI_at]
    exact rawAltsI_at_bind_add A B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at_ptr, rawI_at_ptr]
    iintro ⟨%ℓ', Hp, Htk, %h, HR⟩
    imod rawI_at_bind_add A B₀ σ ℓ' $$ HR with HR
    imodintro; iexists ℓ'; iframe Hp Htk; isplit; ipureintro; exact h; iexact HR
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at, rawI_at]
    iintro ⟨%hx, HR⟩
    imod rawI_at_bind_add A B₀ σ ℓ $$ HR with HR
    imodintro; isplit; ipureintro; exact hx; iexact HR
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant, rawI_at_ex_variant, ← Finset.union_right_comm B₀ (xs.map (·.atom)).toFinset A]
      iintro ⟨Hx, HA⟩
      imod rawAltsI_at_bind_add A (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ $$ HA with HA
      imodintro; iframe Hx HA
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e), rawI_at_ex_other (by intro _ _ e; cases e)]
      exact IslandsG.upd_intro
  | B₀, .life .none s P, ℓ => by
    rw [rawI_at_loan, rawI_at_loan, rawClaimIn_eq, rawClaimIn_eq]
    iintro ⟨HL, HC⟩
    ihave HC := (IslandsEx.claimIn_bind_add (interp := interpI) (B := B₀) (A := A) (s := s) (p := (P, ℓ)) :
      _ ⊢@{T} upd _) $$ HC
    imod HC
    imodintro; iframe HL HC
  | B₀, .life .show s R, ℓ => by
    rw [rawI_at_show, rawI_at_show]
    iintro ⟨%p, HK⟩
    rw [rawKeyIn_eq]
    ihave HK := (IslandsEx.keyIn_bind_add (interp := interpI) (B := B₀) (A := A) (s := s) (m := .show) (c := (R, ℓ))
      (p := p) : _ ⊢@{T} upd _) $$ HK
    imod HK
    imodintro; iexists p; rw [rawKeyIn_eq]; iexact HK
  | B₀, .life (.read ρ) a σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn; rw [rawI_at_read, rawI_at_read]; exact IslandsG.upd_intro
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      cases σ with
      | none L => exact absurd rfl (hne L)
      | _ =>
        rw [rawI_at, rawI_at]
        · exact IslandsG.upd_intro
        · exact hne
        · exact hne
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at_edit, rawI_at_edit, rawKeyIn_eq, rawKeyIn_eq]
      iintro ⟨HL, HK⟩
      ihave HK := (IslandsEx.keyIn_bind_add (interp := interpI) (B := B₀) (A := A) (s := s) (m := .edit)
        (c := (C, ℓ)) (p := (P, ℓ)) : _ ⊢@{T} upd _) $$ HK
      imod HK
      imodintro; iframe HL HK
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne, rawI_at_owner hne, rawKeyOIn_eq, rawKeyOIn_eq]
      iintro ⟨HL, HK, HO⟩
      ihave HK := (IslandsEx.keyOIn_bind_add (interp := interpI) (B := B₀) (A := A) (s := s) (c := (C, ℓ))
        (p := (P, ℓ)) : _ ⊢@{T} upd _) $$ HK
      imod HK
      unfold ownerK_at
      icases HO with (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %h, #Hincl, #HLU, HC, #Hlt, #Hls⟩)
      · imod rawI_at_bind_add A B₀ σ ℓ $$ HR with HR
        imodintro; iframe HL HK; ileft; iframe Hd HR
      · rw [rawClaimIn_eq]
        ihave HC := (IslandsEx.claimIn_bind_add (interp := interpI) (B := B₀) (A := A) (s := t) (p := (U, ℓ)) :
          _ ⊢@{T} upd _) $$ HC
        imod HC
        imodintro; iframe HL HK; iright; iexists t, U, lt, ls
        isplit; ipureintro; exact h
        iframe Hincl HLU
        isplitl [HC]; rw [rawClaimIn_eq]; iexact HC
        iframe Hlt Hls
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem rawI_at_bind_add_list (A : Finset Atom) :
    ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
      rawsI_at (GF := GF) B₀ σs f k ⊢@{T} upd (rawsI_at (B₀ ∪ A) σs f k)
  | _, [], _, _ => by rw [rawsI_at, rawsI_at]; exact IslandsG.upd_intro
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at, rawsI_at]
    iintro ⟨HR, HRs⟩
    imod rawI_at_bind_add A B₀ σ (f k) $$ HR with HR
    imod rawI_at_bind_add_list A B₀ σs f (k + 1) $$ HRs with HRs
    imodintro; iframe HR HRs
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_bind_add (A : Finset Atom) :
    ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
      rawAltsI_at (GF := GF) B₀ alts b ℓ ⊢@{T} upd (rawAltsI_at (B₀ ∪ A) alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_at, rawAltsI_at]; exact IslandsG.upd_intro
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at, rawAltsI_at]
    iintro ⟨Hn, HRs⟩
    imod rawI_at_bind_add_list A B₀ σs (Mem.cfield GF ℓ n) 0 $$ HRs with HRs
    imodintro; iframe Hn HRs
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at, rawAltsI_at]; exact IslandsG.upd_intro
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

private theorem bigSepL_exAtom_disjoint {A : Finset Atom} {xs : List CAtom} :
    ([∗list] a ∈ A.toList, (liftI (IslandsExTok.ExAtom a) : T)) ∗
      ([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x.atom)) ⊢@{T}
      ⌜Disjoint (xs.map (·.atom)).toFinset A⌝ ∧
        (([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
          ([∗list] x ∈ xs, liftI (IslandsExTok.ExAtom x.atom))) := by
  by_cases h : Disjoint (xs.map (·.atom)).toFinset A
  · exact and_intro (pure_intro h) .rfl
  · obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.1 h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha1)
    have h1 : ([∗list] b ∈ A.toList, (liftI (IslandsExTok.ExAtom b) : T)) ⊢@{T}
        iprop(liftI (IslandsExTok.ExAtom x.atom) ∗ True) :=
      bigSepL_extract_true (Finset.mem_toList.2 ha2)
    have h2 : ([∗list] y ∈ xs, (liftI (IslandsExTok.ExAtom y.atom) : T)) ⊢@{T}
        iprop(liftI (IslandsExTok.ExAtom x.atom) ∗ True) :=
      bigSepL_extract_true hx
    have hfalse : iprop(([∗list] b ∈ A.toList, (liftI (IslandsExTok.ExAtom b) : T)) ∗
        ([∗list] y ∈ xs, liftI (IslandsExTok.ExAtom y.atom))) ⊢@{T} False := by
      refine (sep_mono h1 h2).trans ?_
      iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
      iapply (liftI_mono (IslandsExTok.exAtom_excl x.atom) |>.trans ((lift_mono Graded.embed_pure).trans lift_pure.1))
      iapply (liftI_sep.2 : _ ⊢@{T} _)
      iframe H1 H2
    exact hfalse.trans false_elim

mutual
/-- Unbind unhidden, openable atoms `A` (whose `ExAtom`s are held alongside, automatically proving
    disjointness from nested `.ex` witnesses) from all top-level ends of `rawI_at B₀ σ ℓ`. -/
theorem rawI_at_bind_sub {A H : Finset Atom} (hdis : Disjoint A H) :
    ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
      ([∗list] a ∈ A.toList, Timed.openable a) ∗ liftI (HiddenHalf H) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ rawI_at (GF := GF) B₀ σ ℓ ⊢@{T}
        upd iprop(liftI (HiddenHalf H) ∗ ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
          rawI_at (B₀ \ A) σ ℓ)
  | _, .val _, _ => by rw [rawI_at, rawI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | _, .empty _, _ => by rw [rawI_at, rawI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | _, .none _, _ => by rw [rawI_at, rawI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | _, .fn (.decl _) _ _, _ => by rw [rawI_at, rawI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | _, .fn (.ty _) _ _, _ => by rw [rawI_at, rawI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | _, .nom _ _ _ _, _ => by rw [rawI_at, rawI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at_tuple, rawI_at_tuple]
    iintro ⟨#HOp, HH, Hx, Hn, HRs⟩
    imod rawI_at_bind_sub_list hdis B₀ σs (Mem.field GF ℓ) 0 $$ [HH Hx HRs] with ⟨HH, Hx, HRs⟩
    · iframe HOp HH Hx HRs
    imodintro; iframe HH Hx Hn HRs
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at, rawI_at]
    exact rawAltsI_at_bind_sub hdis B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at_ptr, rawI_at_ptr]
    iintro ⟨#HOp, HH, Hx, %ℓ', Hp, Htk, %h, HR⟩
    imod rawI_at_bind_sub hdis B₀ σ ℓ' $$ [HH Hx HR] with ⟨HH, Hx, HR⟩
    · iframe HOp HH Hx HR
    imodintro; iframe HH Hx; iexists ℓ'; iframe Hp Htk; isplit; ipureintro; exact h; iexact HR
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at, rawI_at]
    iintro ⟨#HOp, HH, Hx, %hx, HR⟩
    imod rawI_at_bind_sub hdis B₀ σ ℓ $$ [HH Hx HR] with ⟨HH, Hx, HR⟩
    · iframe HOp HH Hx HR
    imodintro; iframe HH Hx; isplit; ipureintro; exact hx; iexact HR
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant, rawI_at_ex_variant]
      iintro ⟨#HOp, HH, HxA, Hxs, HA⟩
      ihave ⟨%hdis_xs, HxA, Hxs⟩ := (bigSepL_exAtom_disjoint (GF := GF) (A := A) (xs := xs) : _ ⊢@{T} _) $$ [HxA Hxs]
      · iframe HxA Hxs
      have hset : (B₀ ∪ (xs.map (·.atom)).toFinset) \ A = (B₀ \ A) ∪ (xs.map (·.atom)).toFinset := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdis_xs]
      rw [← hset]
      imod rawAltsI_at_bind_sub hdis (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ $$ [HH HxA HA] with ⟨HH, HxA, HA⟩
      · iframe HOp HH HxA HA
      imodintro; iframe HH HxA Hxs HA
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e), rawI_at_ex_other (by intro _ _ e; cases e)]
      iintro ⟨-, HH, Hx, HF⟩; imodintro; iframe HH Hx HF
  | B₀, .life .none s P, ℓ => by
    rw [rawI_at_loan, rawI_at_loan, rawClaimIn_eq, rawClaimIn_eq]
    iintro ⟨#HOp, HH, Hx, HL, HC⟩
    ihave #Hnow := openables_now (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HOp
    ihave Hres := (IslandsEx.claimIn_bind_sub (interp := interpI) (B := B₀) (A := A) (H := H) (s := s) (p := (P, ℓ))
      hdis : _ ⊢@{T} upd _) $$ [HH HC]
    · iframe Hnow HH HC
    imod Hres with ⟨HH, HC⟩
    imodintro; iframe HH Hx HL HC
  | B₀, .life .show s R, ℓ => by
    rw [rawI_at_show, rawI_at_show]
    iintro ⟨#HOp, HH, Hx, %p, HK⟩
    ihave #Hnow := openables_now (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HOp
    rw [rawKeyIn_eq]
    ihave Hres := (IslandsEx.keyIn_bind_sub (interp := interpI) (B := B₀) (A := A) (H := H) (s := s) (m := .show)
      (c := (R, ℓ)) (p := p) hdis : _ ⊢@{T} upd _) $$ [HH HK]
    · iframe Hnow HH HK
    imod Hres with ⟨HH, HK⟩
    imodintro; iframe HH Hx; iexists p; rw [rawKeyIn_eq]; iexact HK
  | B₀, .life (.read ρ) a σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn; rw [rawI_at_read, rawI_at_read]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      cases σ with
      | none L => exact absurd rfl (hne L)
      | _ =>
        rw [rawI_at, rawI_at]
        · iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
        · exact hne
        · exact hne
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at_edit, rawI_at_edit, rawKeyIn_eq, rawKeyIn_eq]
      iintro ⟨#HOp, HH, Hx, HL, HK⟩
      ihave #Hnow := openables_now (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HOp
      ihave Hres := (IslandsEx.keyIn_bind_sub (interp := interpI) (B := B₀) (A := A) (H := H) (s := s) (m := .edit)
        (c := (C, ℓ)) (p := (P, ℓ)) hdis : _ ⊢@{T} upd _) $$ [HH HK]
      · iframe Hnow HH HK
      imod Hres with ⟨HH, HK⟩
      imodintro; iframe HH Hx HL HK
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne, rawI_at_owner hne, rawKeyOIn_eq, rawKeyOIn_eq]
      iintro ⟨#HOp, HH, Hx, HL, HK, HO⟩
      ihave #Hnow := openables_now (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HOp
      ihave Hres := (IslandsEx.keyOIn_bind_sub (interp := interpI) (B := B₀) (A := A) (H := H) (s := s)
        (c := (C, ℓ)) (p := (P, ℓ)) hdis : _ ⊢@{T} upd _) $$ [HH HK]
      · iframe Hnow HH HK
      imod Hres with ⟨HH, HK⟩
      unfold ownerK_at
      icases HO with (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %h, #Hincl, #HLU, HC, #Hlt, #Hls⟩)
      · imod rawI_at_bind_sub hdis B₀ σ ℓ $$ [HH Hx HR] with ⟨HH, Hx, HR⟩
        · iframe HOp HH Hx HR
        imodintro; iframe HH Hx HL HK; ileft; iframe Hd HR
      · rw [rawClaimIn_eq]
        ihave Hres := (IslandsEx.claimIn_bind_sub (interp := interpI) (B := B₀) (A := A) (H := H) (s := t)
          (p := (U, ℓ)) hdis : _ ⊢@{T} upd _) $$ [HH HC]
        · iframe Hnow HH HC
        imod Hres with ⟨HH, HC⟩
        imodintro; iframe HH Hx HL HK; iright; iexists t, U, lt, ls
        isplit; ipureintro; exact h
        iframe Hincl HLU
        isplitl [HC]; rw [rawClaimIn_eq]; iexact HC
        iframe Hlt Hls
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem rawI_at_bind_sub_list {A H : Finset Atom} (hdis : Disjoint A H) :
    ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
      ([∗list] a ∈ A.toList, Timed.openable a) ∗ liftI (HiddenHalf H) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ rawsI_at (GF := GF) B₀ σs f k ⊢@{T}
        upd iprop(liftI (HiddenHalf H) ∗ ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
          rawsI_at (B₀ \ A) σs f k)
  | _, [], _, _ => by rw [rawsI_at, rawsI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at, rawsI_at]
    iintro ⟨#HOp, HH, Hx, HR, HRs⟩
    imod rawI_at_bind_sub hdis B₀ σ (f k) $$ [HH Hx HR] with ⟨HH, Hx, HR⟩
    · iframe HOp HH Hx HR
    imod rawI_at_bind_sub_list hdis B₀ σs f (k + 1) $$ [HH Hx HRs] with ⟨HH, Hx, HRs⟩
    · iframe HOp HH Hx HRs
    imodintro; iframe HH Hx HR HRs
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_bind_sub {A H : Finset Atom} (hdis : Disjoint A H) :
    ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
      ([∗list] a ∈ A.toList, Timed.openable a) ∗ liftI (HiddenHalf H) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ rawAltsI_at (GF := GF) B₀ alts b ℓ ⊢@{T}
        upd iprop(liftI (HiddenHalf H) ∗ ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
          rawAltsI_at (B₀ \ A) alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_at, rawAltsI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at, rawAltsI_at]
    iintro ⟨#HOp, HH, Hx, Hn, HRs⟩
    imod rawI_at_bind_sub_list hdis B₀ σs (Mem.cfield GF ℓ n) 0 $$ [HH Hx HRs] with ⟨HH, Hx, HRs⟩
    · iframe HOp HH Hx HRs
    imodintro; iframe HH Hx Hn HRs
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at, rawAltsI_at]; iintro ⟨-, HH, Hx, HR⟩; imodintro; iframe HH Hx HR
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

end BindUpd

end ExBind

end BorrowCheck.BL.RawI
