module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.DocGen.Attr

/-!
# Anchors, reachability, protection and the hidden extension `Γ^Ω`

Definitions (`doc/Proofs/llbca.typ`, § Self-referential values, *Anchors and protection*;
`reports/bc3-hcs-design-v16.md` §3.1–§3.2, LLBCα change L1).

* `Value.folds` lists the hidden list and the fold anchor of every ADT value of a value (including
  those below borrows, loans and bottoms), as `Value.hidden` lists the hidden lifetimes;
  `Env.anchors` collects the anchor pairs `ζ ≤ η` of `anchors(Ω)`.
* `Env.reach Ω Z`, `Env.prot`, `Env.frz` and `Env.chain` are the least sets of the reference,
  stated through the transitive closure of the anchor step.
* `Env.hctx Γ Ω` is the hidden extension `Γ^Ω`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- The hidden list and the fold anchor of every ADT value of `v`, in the order of
    `Value.hidden`. -/
def Value.folds : Value → List (List Lifetime × Option Lifetime)
  | .lit _ _ => []
  | .var _ v => v.folds
  | .tuple vs => Values.folds vs
  | .mutLoan .. => []
  | .mutBorrow _ _ _ _ _ v_cur => v_cur.folds
  | .deadMutBorrow _ _ _ _ _ none => []
  | .deadMutBorrow _ _ _ _ _ (some v) => v.folds
  | .cyclicMutLoan .. => []
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_cur => v_cur.folds
  | .pinnedMutBorrow _ _ _ _ _ _ v_cur => v_cur.folds
  | .virtualMutLoan _ _ v _ _ => v.folds
  | .fakeMutLoan _ v => v.folds
  | .shrLoan _ _ _ v => v.folds
  | .shrBorrow .. => []
  | .deadShrBorrow _ _ _ none => []
  | .deadShrBorrow _ _ _ (some v) => v.folds
  | .resBorrow .. => []
  | .activatedResBorrow _ _ _ _ v => v.folds
  | .cyclicResBorrow .. => []
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.folds
  | .activatedResLoan _ _ _ _ _ v => v.folds
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.folds
  | .box v => v.folds
  | .adt _ _ _ _ _ vs ηs ζ _ => (ηs, ζ) :: Values.folds vs
  -- a set of variants is an unfolded ADT value: no hidden list and no fold anchor
  | .variants _ _ _ vs _ => ([], none) :: Values.folds vs
  | .bot none _ => []
  | .bot (some v) _ => v.folds
  | .fnPtr .. => []
  | .ifThenElse _ _ v _ _ => v.folds

def Values.folds : List Value → List (List Lifetime × Option Lifetime)
  | [] => []
  | v :: vs => v.folds ++ Values.folds vs
end

/-- The anchor pairs `ζ ≤ η` of a fold with anchor `ζ` and hidden list `η⃗`. -/
def foldAnchors (f : List Lifetime × Option Lifetime) : List (Lifetime × Lifetime) :=
  f.2.toList.flatMap fun ζ => f.1.map fun η => (ζ, η)

/-- The folds of every binding of `Ω`, in every frame. -/
def Env.folds (Ω : Env) : List (List Lifetime × Option Lifetime) :=
  Ω.bindings.flatMap fun (_, v) => v.folds

/-- `anchors(Ω)` (§3.1): the pairs `ζ ≤ η` for every folded value of `Ω` with fold anchor `ζ` and
    `η` in its hidden list. -/
@[typst "panchors" [true] false]
def Env.anchors (Ω : Env) : List (Lifetime × Lifetime) :=
  Ω.folds.flatMap foldAnchors

/-- `anchors(Ω)` as optional-lifetime constraints `some ζ ≤ some η`. -/
def Env.anchorPairs (Ω : Env) : List BC.LftOptConstraint :=
  Ω.anchors.map fun p => ⟨some p.1, some p.2⟩

/-- One step of reachability: an anchor pair `ζ ≤ η` of `Ω` with `η` hidden. -/
def Env.AnchorStep (Ω : Env) (ζ η : Lifetime) : Prop :=
  (ζ, η) ∈ Ω.anchors ∧ η ∈ Ω.hidden

/-- `η` is a hidden lifetime reached along anchor pairs from a lifetime satisfying `P`. -/
def Env.Reaches (Ω : Env) (P : Lifetime → Prop) (η : Lifetime) : Prop :=
  ∃ ζ, P ζ ∧ Relation.TransGen (Env.AnchorStep Ω) ζ η

open Classical in
/-- `reach_Ω(Z)` (§3.1): the least set of hidden lifetimes closed under the anchor pairs of `Ω`
    from `Z`. -/
@[typst "preach" [true, true] false]
noncomputable def Env.reach (Ω : Env) (Z : Finset Lifetime) : Finset Lifetime :=
  Ω.hidden.toFinset.filter (Env.Reaches Ω (· ∈ Z))

/-- `prot(Γ, Ω) = reach_Ω(Γ.live)`: the hidden lifetimes that cannot be revealed before a live
    lifetime ends. -/
@[typst "pprot" [true, true] false]
noncomputable def Env.prot (Γ : BC.LftCtx) (Ω : Env) : Finset Lifetime := Ω.reach Γ.live

/-- `frz(Γ, Ω) = reach_Ω(Γ.frozen)`: the hidden lifetimes that cannot be revealed in the current
    frame. -/
@[typst "pfrz" [true, true] false]
noncomputable def Env.frz (Γ : BC.LftCtx) (Ω : Env) : Finset Lifetime := Ω.reach Γ.frozen

/-- One backward step of a hidden anchor chain: an anchor pair `ζ ≤ η` of `Ω` with `ζ` hidden. -/
def Env.ChainStep (Ω : Env) (ζ η : Lifetime) : Prop :=
  (ζ, η) ∈ Ω.anchors ∧ ζ ∈ Ω.hidden

open Classical in
/-- `chain_Ω(α₀)` (§3.1): the least set of hidden lifetimes containing every hidden `ζ` with an
    anchor pair `ζ ≤ η` for `η = α₀` or `η` in the set. -/
@[typst "pchain" [true, true] false]
noncomputable def Env.chain (Ω : Env) (α₀ : Lifetime) : Finset Lifetime :=
  Ω.hidden.toFinset.filter fun ζ => Relation.TransGen (Env.ChainStep Ω) ζ α₀

open Classical in
/-- The anchor constraints of `Γ^Ω`: the pairs of `anchors(Ω)` whose anchor is live in `Γ` or
    hidden (the pairs with a dead anchor are dropped). Lean-only: the filter `η ∈ hidden(Ω)` always
    holds (`Env.mem_hidden_of_mem_anchors`); it is stated here for `Env.hctx`'s `liveValid`. -/
noncomputable def Env.hctxAnchors (Γ : BC.LftCtx) (Ω : Env) : Finset BC.LftConstraint :=
  ((Ω.anchors.filter fun p => p.2 ∈ Ω.hidden).map fun p => (⟨p.1, p.2⟩ : BC.LftConstraint)).toFinset
    |>.filter fun c => c.shorter ∈ Γ.live ∨ c.shorter ∈ Ω.hidden

/-- The upward hidden constraints of `Γ^Ω`: the constraints of `Ω.upConstraints` whose
    shorter lifetime is hidden in `Ω` and whose longer lifetime is live in `Γ` and not hidden. -/
noncomputable def Env.hctxUp (Γ : BC.LftCtx) (Ω : Env) : Finset BC.LftConstraint :=
  Ω.upConstraints.filter fun c => c.shorter ∈ Ω.hidden ∧ c.longer ∈ Γ.live ∧ c.longer ∉ Ω.hidden

open Classical in
/-- `Γ^Ω` (§3.2), the hidden extension: the hidden lifetimes of `Ω` become live, the anchor pairs
    with a live or hidden anchor and the upward hidden constraints with hidden shorter endpoint and
    live non-hidden longer endpoint become constraints, and the hidden lifetimes reached from a
    frozen lifetime become frozen. -/
@[typst "lhext" [true, true] false]
noncomputable def Env.hctx (Γ : BC.LftCtx) (Ω : Env) : BC.LftCtx where
  live := Γ.live ∪ Ω.hidden.toFinset
  frozen := Γ.frozen ∪ Env.frz Γ Ω
  constraints := Γ.constraints ∪ Env.hctxAnchors Γ Ω ∪ Env.hctxUp Γ Ω
  frozenLive := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Γ.frozenLive hx)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hx).1
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases Finset.mem_union.mp hc with hc | hc
      · exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
          Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
      · obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hc
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
        obtain ⟨-, hη⟩ := List.mem_filter.mp hp
        refine ⟨?_, Finset.mem_union_right _ (List.mem_toFinset.mpr (of_decide_eq_true hη))⟩
        rcases hs with hs | hs
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hs)
    · obtain ⟨-, hs, hl, -⟩ := Finset.mem_filter.mp hc
      exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hs), Finset.mem_union_left _ hl⟩

/-- `anchors_acyclic(Ω)` (§5.7, LLBCα change L10): the relation `{(ζ, η) | (ζ ≤ η) ∈ anchors(Ω)}`
    has no cycle. -/
@[typst "panchorsacyclic" [true] false]
def Env.AnchorsAcyclic (Ω : Env) : Prop :=
  ∀ ζ, ¬ Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ ζ

/-- The header of an ADT value that the anchors read: whether it is a constructor application,
    its hidden list and its fold anchor; `none` for other values. -/
def Value.foldInfo : Value → Option (Bool × List Lifetime × Option Lifetime)
  | .adt _ _ cons _ _ _ ηs ζ _ => some (cons, ηs, ζ)
  | _ => none

/-- The hidden list of a fold itself (not of the folds below it); `[]` for other values. -/
def Value.ownHidden (v : Value) : List Lifetime :=
  match v.foldInfo with
  | some (_, ηs, _) => ηs
  | none => []

end BorrowCheck.LLBCA

end
