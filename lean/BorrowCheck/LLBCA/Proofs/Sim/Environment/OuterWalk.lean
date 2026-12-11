module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCover
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.CyclicRevealed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts

/-!
# The outer-frame P7d′ walk (`reports/bc3-hcs-design-v16.md` §6.7)

Proof-only infrastructure for an outer-frame Reorg-Subtype: the walk `BC.Subtype.retargetValue`
of the content of a container `K` to its bound rewrites `K`'s value only along paths ending at
*endpoints*: positions where it writes a bottom, wraps a virtual mutable loan or buries a
reserved loan.

* `Value.WalkTree v v'` records such a rewrite of `v` into `v'`, and `Value.WalkTree.Crossed`
  the (pre-state) positions it crosses. `Value.WalkTree.Unchanged` maps a post-state path that
  reaches an unchanged subtree back to its pre-state path.
* `Value.forgettable_child_any` (**per-node descent**): a node whose BC view is forgettable has
  a forgettable child at every position that is not a forgettability source, for every node kind
  the walk crosses, activated reserved borrows and loans included (R15d-2).
* `Value.eq_resLoan_of_hard_child` (**the reserved loan on the path**, R15b-2 / R15d-3): the only
  hard node with a child outside a forgettability source is a reserved loan with `res = true`,
  so it is the only hard node a walk can cross by descending.
* `Value.WalkTree.cover` (**the walk lemma**): a forgettable ancestor-or-self of a node reached
  through an unchanged subtree stays a cover across the walk; crossed covers descend to the first
  unchanged node (P37 (b) is what the environment-level lemma will need to show that obligated
  nodes are reached through unchanged subtrees; it is a hypothesis there, not proved here).

The walk is `Value.WalkTreeF F`, whose extra endpoint `stopFresh` (`reports/bc3-atk-walkspine.md`
§4) is a fresh forgettability-source node satisfying `F`; `Value.WalkTreeF.classifyF` gives a
reached node a third case, a fresh endpoint. `Value.WalkTree` is `Value.WalkTreeF` with no fresh
endpoint (`F = False`), with the original API (`Value.WalkTree.classify`, `Value.WalkTree.cover`).

`Value.WalkTree` departs from the sketch of §6.7 in one point: a rewritten node quantifies over
its children through `Value.childAt` instead of aligned child lists, so that no `Value.children`
and no constructor-by-constructor `SameCtor` are needed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {F : Value → Prop}

/-- Proof-only: a node whose children are all forgettability sources (or which has none): a
    bottom, a virtual mutable loan, a reserved loan that is no longer reserved, or a cyclic
    reserved loan. -/
def Value.IsForgetSourceNode (v : Value) : Prop :=
  (∃ τ, v = .bot none τ) ∨ ∃ e c, v.forgetSourceAt e = some c

/-- Proof-only: the content an activated reserved borrow or loan is opened into by
    Subtype-ActivatedReservedBorrow-Left / Subtype-ActivatedReservedLoan-Left. -/
def Value.activatedContent : Value → Option Value
  | .activatedResBorrow _ _ _ _ v => some v
  | .activatedResLoan _ _ _ _ _ v => some v
  | _ => none

/-- Proof-only: the content a fake mutable loan or a shared loan wraps, at `loan`, outside any
    forgettability source: the content FML-Dead-Left / SL-Dead-Left unwrap. -/
def Value.plainWrapped : Value → Option Value
  | .fakeMutLoan _ v => some v
  | .shrLoan _ _ _ v => some v
  | _ => none

/-- Proof-only: `v'` has the children positions and the forgettability sources of `v`, the
    children at forgettability sources are kept, and no hard initial lifetime is added. It also
    keeps the constructor, the fold header and the node's own initial lifetimes
    (`reports/bc3-g3-refute.md`, w1 Round 26, (H1)): a retargeting step creates no typed
    container, moves no folded value's hidden lifetimes and keeps a borrow's `α₀`. -/
structure Value.WalkShape (v v' : Value) : Prop where
  child : ∀ e, (v.childAt e).isSome = (v'.childAt e).isSome
  source : ∀ e, v.forgetSourceAt e = none ↔ v'.forgetSourceAt e = none
  keep : ∀ e c, v.forgetSourceAt e ≠ none → v.childAt e = some c → v'.childAt e = some c
  hard : v'.hardInitLfts ⊆ v.hardInitLfts
  ctor : v'.ctorIdx = v.ctorIdx
  fold : v'.foldInfo.map (fun i => (i.1, i.2.1)) = v.foldInfo.map (fun i => (i.1, i.2.1))
  init : v'.ownInitLfts = v.ownInitLfts

/-- Proof-only: `v'` is `v` rewritten along paths ending at forgettability sources (§6.7): every
    node is unchanged (`same`), or is a new forgettability-source node with no hard initial
    lifetime that the node it replaces did not have (`stop`), or keeps its
    shape and has its children outside forgettability sources rewritten in turn (`node`), or is
    a fresh visible shared loan wrapping a rewritten node (`wrapSL`, Subtype-SharedLoan-Right
    materialization), or is an activated reserved borrow or loan opened into its rewritten
    content (`open`). The wrappers and unwrappers of an inner subtyping (w1 Round 33) are
    `wrapBot` (Subtype-Bot), `wrapFML` (FML-Right), `wrapARL` (ARL-Right, w3 round 46), and
    `unwrap` (FML-Dead-Left / SL-Dead-Left), each
    carrying the inner walk, so that walks compose along `transRule`. `Type`-valued, so that a
    walk is a witness to recurse on. -/
inductive Value.WalkTreeF (F : Value → Prop) : Value → Value → Type
  | same (v : Value) : Value.WalkTreeF F v v
  | stop {v v' : Value} : v'.IsForgetSourceNode → v'.hardInitLfts ⊆ v.hardInitLfts →
      Value.WalkTreeF F v v'
  | node {v v' : Value} : v.WalkShape v' →
      (∀ e c c', v.forgetSourceAt e = none → v.childAt e = some c → v'.childAt e = some c' →
        Value.WalkTreeF F c c') →
      Value.WalkTreeF F v v'
  | wrapSL {v w' : Value} (ℓ : LoanId) (α : Option Lifetime) : Value.WalkTreeF F v w' →
      Value.WalkTreeF F v (.shrLoan true ℓ α w')
  | «open» {v c c' : Value} : v.activatedContent = some c → Value.WalkTreeF F c c' →
      Value.WalkTreeF F v c'
  | wrapBot {v w' : Value} (τ : BC.Ty) : Value.WalkTreeF F v w' →
      Value.WalkTreeF F v (.bot (some w') τ)
  | wrapFML {v w' : Value} (α : Option Lifetime) : Value.WalkTreeF F v w' →
      Value.WalkTreeF F v (.fakeMutLoan α w')
  | unwrap {v c c' : Value} : v.plainWrapped = some c → Value.WalkTreeF F c c' →
      Value.WalkTreeF F v c'
  /-- An activated reserved loan wrapping a rewritten node (Subtype-ActivatedReservedLoan-Right,
      F6″ ARL-WRAP; w3 round 46, the `leafArl` leaf of the post-phase walk). -/
  | wrapARL {v w' : Value} (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) : Value.WalkTreeF F v w' →
      Value.WalkTreeF F v (.activatedResLoan α τ_p τ_c β τ_f w')
  /-- A fresh forgettability-source endpoint (`reports/bc3-atk-walkspine.md` §4, the VML leaf of the
      outer landing wrap): its hard initial lifetimes may be new; the endpoint predicate `F` records
      what the consumer knows of it (`Value.WalkTreeF.classifyF`). -/
  | stopFresh {v v' : Value} : v'.IsForgetSourceNode → F v' → Value.WalkTreeF F v v'

/-- The pre-state positions a walk crosses or reaches: the nodes at which it uses `node`,
    `wrapSL`, `open` or `stop` (P37's *crossed* nodes and *endpoint nodes*). -/
inductive Value.WalkTreeF.Crossed : {v v' : Value} → Value.WalkTreeF F v v' → PathElems → Prop
  | stop {v v' : Value} {h : v'.IsForgetSourceNode} {hh : v'.hardInitLfts ⊆ v.hardInitLfts} :
      Crossed (.stop h hh) []
  | node {v v' : Value} {h : v.WalkShape v'} {f} : Crossed (.node h f) []
  | child {v v' : Value} {h : v.WalkShape v'} {f} {e : PathElem} {c c' : Value}
      {hs : v.forgetSourceAt e = none} {hc : v.childAt e = some c}
      {hc' : v'.childAt e = some c'} {P : PathElems} :
      Crossed (f e c c' hs hc hc') P → Crossed (.node h f) (e :: P)
  | wrapSL {v w' : Value} {ℓ : LoanId} {α : Option Lifetime} {t : Value.WalkTreeF F v w'}
      {P : PathElems} : Crossed t P → Crossed (.wrapSL ℓ α t) P
  | wrapSLSelf {v w' : Value} {ℓ : LoanId} {α : Option Lifetime} {t : Value.WalkTreeF F v w'} :
      Crossed (.wrapSL ℓ α t) []
  | openSelf {v c c' : Value} {h : v.activatedContent = some c} {t : Value.WalkTreeF F c c'} :
      Crossed (.open h t) []
  | «open» {v c c' : Value} {h : v.activatedContent = some c} {t : Value.WalkTreeF F c c'}
      {P : PathElems} : Crossed t P → Crossed (.open h t) (.loan :: P)
  | wrapBot {v w' : Value} {τ : BC.Ty} {t : Value.WalkTreeF F v w'} {P : PathElems} :
      Crossed t P → Crossed (.wrapBot τ t) P
  | wrapBotSelf {v w' : Value} {τ : BC.Ty} {t : Value.WalkTreeF F v w'} :
      Crossed (.wrapBot τ t) []
  | wrapFML {v w' : Value} {α : Option Lifetime} {t : Value.WalkTreeF F v w'} {P : PathElems} :
      Crossed t P → Crossed (.wrapFML α t) P
  | wrapFMLSelf {v w' : Value} {α : Option Lifetime} {t : Value.WalkTreeF F v w'} :
      Crossed (.wrapFML α t) []
  | unwrapSelf {v c c' : Value} {h : v.plainWrapped = some c} {t : Value.WalkTreeF F c c'} :
      Crossed (.unwrap h t) []
  | wrapARL {v w' : Value} {α : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime}
      {τ_f : BC.Ty} {t : Value.WalkTreeF F v w'} {P : PathElems} :
      Crossed t P → Crossed (.wrapARL α τ_p τ_c β τ_f t) P
  | wrapARLSelf {v w' : Value} {α : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime}
      {τ_f : BC.Ty} {t : Value.WalkTreeF F v w'} : Crossed (.wrapARL α τ_p τ_c β τ_f t) []
  | unwrap {v c c' : Value} {h : v.plainWrapped = some c} {t : Value.WalkTreeF F c c'}
      {P : PathElems} : Crossed t P → Crossed (.unwrap h t) (.loan :: P)

/-- A post-state path `P'` that reaches, through the walk, an unchanged subtree, and the
    pre-state path `P` it comes from. -/
inductive Value.WalkTreeF.Unchanged : {v v' : Value} → Value.WalkTreeF F v v' → PathElems →
    PathElems → Prop
  | same {v : Value} {P : PathElems} : Unchanged (.same v) P P
  | child {v v' : Value} {h : v.WalkShape v'} {f} {e : PathElem} {c c' : Value}
      {hs : v.forgetSourceAt e = none} {hc : v.childAt e = some c}
      {hc' : v'.childAt e = some c'} {P' P : PathElems} :
      Unchanged (f e c c' hs hc hc') P' P → Unchanged (.node h f) (e :: P') (e :: P)
  | wrapSL {v w' : Value} {ℓ : LoanId} {α : Option Lifetime} {t : Value.WalkTreeF F v w'}
      {P' P : PathElems} : Unchanged t P' P → Unchanged (.wrapSL ℓ α t) (.loan :: P') P
  | «open» {v c c' : Value} {h : v.activatedContent = some c} {t : Value.WalkTreeF F c c'}
      {P' P : PathElems} : Unchanged t P' P → Unchanged (.open h t) P' (.loan :: P)
  | wrapBot {v w' : Value} {τ : BC.Ty} {t : Value.WalkTreeF F v w'} {P' P : PathElems} :
      Unchanged t P' P → Unchanged (.wrapBot τ t) (.bot :: P') P
  | wrapFML {v w' : Value} {α : Option Lifetime} {t : Value.WalkTreeF F v w'} {P' P : PathElems} :
      Unchanged t P' P → Unchanged (.wrapFML α t) (.loan :: P') P
  | unwrap {v c c' : Value} {h : v.plainWrapped = some c} {t : Value.WalkTreeF F c c'}
      {P' P : PathElems} : Unchanged t P' P → Unchanged (.unwrap h t) P' (.loan :: P)
  | wrapARL {v w' : Value} {α : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime}
      {τ_f : BC.Ty} {t : Value.WalkTreeF F v w'} {P' P : PathElems} :
      Unchanged t P' P → Unchanged (.wrapARL α τ_p τ_c β τ_f t) (.loan :: P') P

theorem Value.activatedContent_childAt {v c : Value} (h : v.activatedContent = some c) :
    v.childAt .loan = some c ∧ v.forgetSourceAt .loan = none := by
  cases v with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
    simp_all [Value.activatedContent, Value.childAt, Value.forgetSourceAt]

theorem Value.plainWrapped_childAt {v c : Value} (h : v.plainWrapped = some c) :
    v.childAt .loan = some c ∧ v.forgetSourceAt .loan = none := by
  cases v with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
    simp_all [Value.plainWrapped, Value.childAt, Value.forgetSourceAt]

/-- An unchanged post-state node is read, in the pre-state, at the pre-state path. -/
theorem Value.WalkTreeF.Unchanged.read {v v' : Value} {t : Value.WalkTreeF F v v'}
    {P' P : PathElems} (hU : t.Unchanged P' P) {u : Value} (hr : Read v' P' u) :
    Read v P u := by
  induction hU with
  | same => exact hr
  | @child _ _ _ _ e c c' _ hc hc' _ _ _ ih =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : d = c' := Option.some.inj (hd.symm.trans hc')
      exact Read.cons_iff.mpr ⟨c, hc, ih hr'⟩
  | wrapSL _ ih =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      exact ih hr'
  | @«open» _ c _ h _ _ _ _ ih =>
      exact Read.cons_iff.mpr ⟨c, (Value.activatedContent_childAt h).1, ih hr⟩
  | wrapBot _ ih | wrapFML _ ih | wrapARL _ ih =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      exact ih hr'
  | @unwrap _ c _ h _ _ _ _ ih =>
      exact Read.cons_iff.mpr ⟨c, (Value.plainWrapped_childAt h).1, ih hr⟩

/-- An unchanged post-state path crosses no more forgettability sources than its pre-state
    path. -/
theorem Value.WalkTreeF.Unchanged.forgetFree {v v' : Value} {t : Value.WalkTreeF F v v'}
    {P' P : PathElems} (hU : t.Unchanged P' P) (hff : v'.ForgetFreeAlong P') :
    v.ForgetFreeAlong P := by
  induction hU with
  | same => exact hff
  | @child v v' h _ e c c' hs hc hc' _ _ _ ih =>
      refine ⟨hs, fun d hd => ?_⟩
      obtain rfl : d = c := Option.some.inj (hd.symm.trans hc)
      exact ih (hff.2 c' hc')
  | wrapSL _ ih => exact ih (hff.2 _ rfl)
  | @«open» _ c _ h _ _ _ _ ih =>
      obtain ⟨hc, hs⟩ := Value.activatedContent_childAt h
      refine ⟨hs, fun d hd => ?_⟩
      obtain rfl : d = c := Option.some.inj (hd.symm.trans hc)
      exact ih hff
  | wrapBot _ _ => exact absurd hff.1 (by simp [Value.forgetSourceAt])
  | wrapFML _ ih | wrapARL _ ih => exact ih (hff.2 _ rfl)
  | @unwrap _ c _ h _ _ _ _ ih =>
      obtain ⟨hc, hs⟩ := Value.plainWrapped_childAt h
      refine ⟨hs, fun d hd => ?_⟩
      obtain rfl : d = c := Option.some.inj (hd.symm.trans hc)
      exact ih hff

theorem _root_.BorrowCheck.BC.Forgettable.to_true {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : BC.Ty} (h : BC.Forgettable D Δ Γ Α inside v) :
    BC.Forgettable D Δ Γ Α' true v := by
  cases inside with
  | false => exact h.inside_true.change_alpha_inside
  | true => exact h.change_alpha_inside

/-- **Per-node descent** (§6.7; generalises `Value.IsContentContainer.forgettable_child` to every
    node kind a walk crosses): a node whose BC view is forgettable has a forgettable child at
    every position that is not a forgettability source, unless the node is an opaque payload.
    Activated reserved borrows and loans (R15d-2): Forgettable-ReservedBorrow /
    Forgettable-ReservedLoan give a forgettable mutable borrow / loan type, which bounds the
    content by local well-formedness; Forgettable-Subtype carries it down. -/
theorem Value.forgettable_child_any {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {x c : Value} {e : PathElem} {Α Αw : BC.LftSet} {ad inside : Bool}
    (hwf : x.WellFormed D Δ Ξ Αw ad) (hah : x.AnchorsHidden) (hfs : x.forgetSourceAt e = none)
    (hc : x.childAt e = some c) (hf : BC.Forgettable D Δ.toBC Ξ Α inside x.toBC) :
    (∃ Α₁ inside₁, BC.Forgettable D Δ.toBC Ξ Α₁ inside₁ c.toBC) ∨ ∃ n, x = .var n c := by
  have hh := hf.forgetHead hD (hwf.weak hD).toBCWF
  cases x with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
  | deadMutBorrow _ _ _ _ _ v? | deadShrBorrow _ _ _ v? =>
      cases e with
      | deref | loan | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | bot =>
          cases v? with
          | none => simp only [Value.childAt, reduceCtorEq] at hc
          | some => simp only [Value.forgetSourceAt, reduceCtorEq] at hfs
  | var =>
      cases e with
      | deref | loan | bot | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i n v
          subst hc
          exact .inr ⟨n, rfl⟩
  | tuple =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          rename_i vs i
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact .inl ⟨_, _, hh _ (List.mem_map_of_mem (List.mem_of_getElem? hc))⟩
  | mutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact .inl ⟨_, _, hh.2⟩
  | cyclicMutBorrow =>
      cases e with
      | deref | loan | bot | var | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl (Value.IsContentContainer.forgettable_child hD
            (by simp [Value.IsContentContainer]) hwf hah (e := .cycle) rfl hf)
  | pinnedMutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl (Value.IsContentContainer.forgettable_child hD
            (by simp [Value.IsContentContainer]) hwf hah (e := .deref) rfl hf)
  | virtualMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          simp [Value.forgetSourceAt] at hfs
  | fakeMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact .inl ⟨_, _, hh.2.1⟩
  | shrLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i vis _ _ _
          subst hc
          cases vis
          · simp only [Value.toBC] at hf
            exact .inl ⟨_, _, hf⟩
          · simp only [Value.toBC, BC.ForgetHead] at hh
            exact .inl ⟨_, _, hh.2.1⟩
  | activatedResBorrow =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i α τ_p β τ_f v
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          obtain ⟨-, -, hty⟩ := hwf
          have hmb : BC.Forgettable D Δ.toBC Ξ Αw true (.mutBorrow β τ_f τ_p) := by
            rw [BC.LftVar.toFree?_bind_free] at hh
            exact .mutBorrow rfl hh.1 hh.2.change_alpha_inside
          exact .inl ⟨_, _, BC.Forgettable.of_subtypeRecCS hty hmb⟩
  | resLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i res _ _ _ _ _ _ _ _ _ _
          subst hc
          cases res
          · simp [Value.forgetSourceAt] at hfs
          · simp only [Value.toBC, BC.ForgetHead] at hh
            exact .inl ⟨_, _, hh.1.2⟩
  | activatedResLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i α τ_p τ_c β τ_f v
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          obtain ⟨-, -, -, hty⟩ := hwf
          have hml : BC.Forgettable D Δ.toBC Ξ Αw true (.mutLoan β τ_f) :=
            .mutLoan rfl hh.2.2.1.to_true (.inl rfl)
          exact .inl ⟨_, _, BC.Forgettable.of_subtypeRecCS hty hml⟩
  | cyclicResLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          simp [Value.forgetSourceAt] at hfs
  | box =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact .inl ⟨_, _, hh⟩
  | adt =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          rename_i T n cons αs τs vs ηs ζ φ f
          cases cons with
          | true =>
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact .inl ⟨_, _, hh _ (List.mem_map_of_mem (List.mem_of_getElem? hc))⟩
          | false =>
              exact .inl (Value.IsContentContainer.forgettable_child hD
                (by simp [Value.IsContentContainer]) hwf hah (e := .field f)
                (by simpa [Value.childAt] using hc) hf)
  | variants =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          have hn := hwf.variants_lt_length_ksb
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact .inl ⟨_, _, hh _ (List.mem_of_getElem? (List.getElem?_set_self hn)) _
            (List.mem_map_of_mem (List.mem_of_getElem? hc))⟩
  | bot =>
      cases e with
      | deref | loan | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | bot =>
          simp only [Value.childAt] at hc
          rename_i o _
          cases o
          · simp at hc
          · simp [Value.forgetSourceAt] at hfs
  | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field => simp only [Value.childAt, reduceCtorEq] at hc
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i b _ _ _
          subst hc
          cases b
          · simp only [Value.toBC, Bool.false_eq_true, if_false, BC.ForgetHead] at hh
            exact .inl ⟨_, _, hh.2⟩
          · simp only [Value.toBC, if_true, BC.ForgetHead] at hh
            exact .inl ⟨_, _, hh.1⟩

/-- **The reserved loan on the path** (§6.7, P37 (b); R15b-2 / R15d-3): a node with a hard
    initial lifetime and a child outside a forgettability source is a reserved loan with
    `res = true` (a mutable loan, a reserved borrow and a cyclic reserved borrow have no child;
    the contents of a virtual mutable loan, of a cyclic reserved loan and of a reserved loan with
    `res = false` are forgettability sources). It is the only hard node a walk descends through. -/
theorem Value.eq_resLoan_of_hard_child {x c : Value} {e : PathElem} {a : Lifetime}
    (ha : a ∈ x.hardInitLfts) (hfs : x.forgetSourceAt e = none) (hc : x.childAt e = some c) :
    e = .loan ∧ ∃ ℓ α₀ α τ_p vis β₀ β τ_f τs,
      x = .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  cases x with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
    | adt | variants | bot | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.childAt, Value.hardInitLfts, Value.forgetSourceAt]
  | resLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.childAt, Value.hardInitLfts, Value.forgetSourceAt]
      | loan =>
          simp_all [Value.childAt, Value.hardInitLfts, Value.forgetSourceAt]
          rename_i res _ _ _ _ _ _ _ _ _ _
          cases res with | false | true => simp_all

/-- A walk crosses a hard node by descending only through a reserved loan with `res = true`: the
    pre-state node at a position from which the walk continues to a crossed child. -/
theorem Value.WalkTreeF.Crossed.eq_resLoan_of_hard {v v' : Value} {t : Value.WalkTreeF F v v'}
    {e : PathElem} {P : PathElems} (hcr : t.Crossed (e :: P)) {a : Lifetime}
    (ha : a ∈ v.hardInitLfts) :
    e = .loan ∧ ∃ ℓ α₀ α τ_p c vis β₀ β τ_f τs,
      v = .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  generalize hQ : e :: P = Q at hcr
  induction hcr with
  | stop | node | wrapSLSelf | openSelf | wrapBotSelf | wrapFMLSelf | unwrapSelf | wrapARLSelf =>
      cases hQ
  | @child _ _ _ _ _ c _ hs hc _ _ _ =>
      cases hQ
      obtain ⟨he, ℓ, α₀, α, τ_p, vis, β₀, β, τ_f, τs, hx⟩ :=
        Value.eq_resLoan_of_hard_child ha hs hc
      exact ⟨he, ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, hx⟩
  | wrapSL _ ih => exact ih ha hQ
  | @«open» v _ _ h _ _ _ _ =>
      cases v with
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
        simp_all [Value.activatedContent, Value.hardInitLfts]
  | wrapBot _ ih | wrapFML _ ih | wrapARL _ ih => exact ih ha hQ
  | @unwrap v _ _ h _ _ _ _ =>
      cases v with
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
        simp_all [Value.plainWrapped, Value.hardInitLfts]

/-- A cover of a node on a forget-free path that is not frozen descends one step: either it lies
    strictly below the node `x` at the head of the path, or `x` itself is the cover and its child
    on the path is forgettable. -/
theorem Value.cover_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} (hD : D.WellFormed)
    {x c u : Value} {e : PathElem} {P : PathElems} {Αw : BC.LftSet} {ad : Bool}
    (hwf : x.WellFormed D Δ Ξ Αw ad) (hah : x.AnchorsHidden) (hfs : x.forgetSourceAt e = none)
    (hc : x.childAt e = some c) (hr : Read c P u) (hnf : ¬ u.Frozen Ξ)
    (hcov : ∃ P₁ P₂ w, e :: P = P₁ ++ P₂ ∧ Read x P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC) :
    ∃ P₁ P₂ w, P = P₁ ++ P₂ ∧ Read c P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC := by
  obtain ⟨P₁, P₂, w, hP, hw, Α, inside, hf⟩ := hcov
  cases P₁ with
  | nil =>
      obtain rfl : w = x := Read.det hw (.base rfl rfl)
      rcases Value.forgettable_child_any hD hwf hah hfs hc hf with hf' | ⟨n, rfl⟩
      · exact ⟨[], P, c, rfl, .base rfl rfl, hf'⟩
      · obtain ⟨τ, -, -, -, hfz, -⟩ := hwf
        exact absurd (Value.Frozen.read hfz hr) hnf
  | cons e' P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      obtain ⟨d, hd, hw'⟩ := Read.cons_iff.mp hw
      obtain rfl : d = c := Option.some.inj (hd.symm.trans hc)
      exact ⟨P₁, P₂, w, rfl, hw', Α, inside, hf⟩

/-- **The walk lemma** (§6.7, value level): a node reached through an unchanged subtree of a
    walk, whose pre-state ancestor-or-self is forgettable, has a forgettable ancestor-or-self in
    the post-state. A cover that the walk rewrote (a crossed ancestor, whose header or stored type
    was raised, or an opened activated reserved borrow or loan) descends along the path, before
    the walk, to the first node of an unchanged subtree (`Value.forgettable_child_any`); the
    descent crosses no opaque payload, whose content is frozen while the node is not. -/
theorem Value.WalkTreeF.cover {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {v v' : Value} {t : Value.WalkTreeF F v v'} {P' P : PathElems}
    (hU : t.Unchanged P' P) {u : Value} {Αw : BC.LftSet} {ad : Bool}
    (hwf : v.WellFormed D Δ Ξ Αw ad) (hah : v.AnchorsHidden) (hff : v.ForgetFreeAlong P)
    (hr : Read v P u) (hnf : ¬ u.Frozen Ξ)
    (hcov : ∃ P₁ P₂ w, P = P₁ ++ P₂ ∧ Read v P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC) :
    ∃ P₁ P₂ w, P' = P₁ ++ P₂ ∧ Read v' P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC := by
  induction hU generalizing Αw ad with
  | same => exact hcov
  | @child x x' _ _ e c c' hs hc hc' _ _ _ ih =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
      obtain ⟨Α', hwf'⟩ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      obtain ⟨Q₁, Q₂, w, hQ, hw, hf⟩ := ih hwf' (hah.child hs hc) (hff.2 c hc) hr'
        (Value.cover_step hD hwf hah hs hc hr' hnf hcov)
      exact ⟨e :: Q₁, Q₂, w, by rw [hQ]; rfl, Read.cons_iff.mpr ⟨c', hc', hw⟩, hf⟩
  | wrapSL _ ih =>
      obtain ⟨Q₁, Q₂, w, hQ, hw, hf⟩ := ih hwf hah hff hr hcov
      exact ⟨.loan :: Q₁, Q₂, w, by rw [hQ]; rfl, Read.cons_iff.mpr ⟨_, rfl, hw⟩, hf⟩
  | @«open» x c _ h _ _ _ _ ih =>
      obtain ⟨hc, hs⟩ := Value.activatedContent_childAt h
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
      obtain ⟨Α', hwf'⟩ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      exact ih hwf' (hah.child hs hc) (hff.2 c hc) hr'
        (Value.cover_step hD hwf hah hs hc hr' hnf hcov)
  | wrapBot _ ih =>
      obtain ⟨Q₁, Q₂, w, hQ, hw, hf⟩ := ih hwf hah hff hr hcov
      exact ⟨.bot :: Q₁, Q₂, w, by rw [hQ]; rfl, Read.cons_iff.mpr ⟨_, rfl, hw⟩, hf⟩
  | wrapFML _ ih | wrapARL _ ih =>
      obtain ⟨Q₁, Q₂, w, hQ, hw, hf⟩ := ih hwf hah hff hr hcov
      exact ⟨.loan :: Q₁, Q₂, w, by rw [hQ]; rfl, Read.cons_iff.mpr ⟨_, rfl, hw⟩, hf⟩
  | @unwrap x c _ h _ _ _ _ ih =>
      obtain ⟨hc, hs⟩ := Value.plainWrapped_childAt h
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
      obtain ⟨Α', hwf'⟩ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      exact ih hwf' (hah.child hs hc) (hff.2 c hc) hr'
        (Value.cover_step hD hwf hah hs hc hr' hnf hcov)

/-- The children of a forgettability-source node are forgettability sources. -/
theorem Value.IsForgetSourceNode.forgetSourceAt_ne {v c : Value} {e : PathElem}
    (h : v.IsForgetSourceNode) (hc : v.childAt e = some c) : v.forgetSourceAt e ≠ none := by
  rcases h with ⟨τ, rfl⟩ | ⟨e₀, c₀, h₀⟩
  · simp [Value.childAt] at hc
  · cases v with
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        cases e₀ with
        | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.childAt, Value.forgetSourceAt]

/-- **Where a forget-free post-state path ends**: in an unchanged subtree, at a node the walk
    crossed or reached, whose pre-state node (on a forget-free pre-state path) has every hard
    initial lifetime of the post-state node, or at a fresh endpoint, which satisfies `F`. -/
theorem Value.WalkTreeF.classifyF {v v' : Value} (t : Value.WalkTreeF F v v') :
    ∀ {P' : PathElems} {u' : Value}, Read v' P' u' → v'.ForgetFreeAlong P' →
      (∃ P, t.Unchanged P' P) ∨
        (∃ Q x, t.Crossed Q ∧ Read v Q x ∧ v.ForgetFreeAlong Q ∧
          u'.hardInitLfts ⊆ x.hardInitLfts) ∨ F u' := by
  induction t with
  | same v => exact fun {P'} _ _ _ => .inl ⟨P', .same⟩
  | @stop v v' h hh =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = v' := Read.det hr (.base rfl rfl)
          exact .inr (.inl ⟨[], v, .stop, .base rfl rfl, trivial, hh⟩)
      | cons e Q' =>
          obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
          exact absurd hff.1 (h.forgetSourceAt_ne hc')
  | @stopFresh v v' h hF =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = v' := Read.det hr (.base rfl rfl)
          exact .inr (.inr hF)
      | cons e Q' =>
          obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
          exact absurd hff.1 (h.forgetSourceAt_ne hc')
  | @node v v' h f ih =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = v' := Read.det hr (.base rfl rfl)
          exact .inr (.inl ⟨[], v, .node, .base rfl rfl, trivial, h.hard⟩)
      | cons e Q' =>
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          have hs : v.forgetSourceAt e = none := (h.source e).mpr hff.1
          obtain ⟨c, hc⟩ : ∃ c, v.childAt e = some c := by
            have hsome := h.child e
            rw [hc'] at hsome
            exact Option.isSome_iff_exists.mp (by simpa using hsome)
          rcases ih e c c' hs hc hc' hr' (hff.2 c' hc') with
            ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
          · exact .inl ⟨e :: P, .child hU⟩
          · refine .inr (.inl ⟨e :: Q, x, .child hcr, Read.cons_iff.mpr ⟨c, hc, hx⟩,
              ⟨hs, fun d hd => ?_⟩, hsub⟩)
            obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
            exact hffQ
          · exact .inr (.inr hF)
  | @wrapSL v w' ℓ α t ih =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = .shrLoan true ℓ α w' := Read.det hr (.base rfl rfl)
          exact .inr (.inl ⟨[], v, .wrapSLSelf, .base rfl rfl, trivial,
            by simp [Value.hardInitLfts]⟩)
      | cons e Q' =>
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | deref | bot | var | cycle | field | ifThenElse =>
              simp only [Value.childAt, reduceCtorEq] at hc'
          | loan => ?_
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          rcases ih hr' (hff.2 _ rfl) with ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
          · exact .inl ⟨P, .wrapSL hU⟩
          · exact .inr (.inl ⟨Q, x, .wrapSL hcr, hx, hffQ, hsub⟩)
          · exact .inr (.inr hF)
  | @«open» v c c' h t ih =>
      intro P' u' hr hff
      obtain ⟨hc, hs⟩ := Value.activatedContent_childAt h
      rcases ih hr hff with ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
      · exact .inl ⟨.loan :: P, .open hU⟩
      · refine .inr (.inl ⟨.loan :: Q, x, .open hcr, Read.cons_iff.mpr ⟨c, hc, hx⟩,
          ⟨hs, fun d hd => ?_⟩, hsub⟩)
        obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
        exact hffQ
      · exact .inr (.inr hF)
  | @wrapBot v w' τ t ih =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = .bot (some w') τ := Read.det hr (.base rfl rfl)
          exact .inr (.inl ⟨[], v, .wrapBotSelf, .base rfl rfl, trivial,
            by simp [Value.hardInitLfts]⟩)
      | cons e Q' =>
          obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
          cases e with
          | deref | loan | var | cycle | field | ifThenElse =>
              simp only [Value.childAt, reduceCtorEq] at hc'
          | bot => ?_
          simp only [Value.childAt] at hc'
          exact absurd hff.1 (by simp [Value.forgetSourceAt])
  | @wrapFML v w' α t ih =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = .fakeMutLoan α w' := Read.det hr (.base rfl rfl)
          exact .inr (.inl ⟨[], v, .wrapFMLSelf, .base rfl rfl, trivial,
            by simp [Value.hardInitLfts]⟩)
      | cons e Q' =>
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | deref | bot | var | cycle | field | ifThenElse =>
              simp only [Value.childAt, reduceCtorEq] at hc'
          | loan => ?_
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          rcases ih hr' (hff.2 _ rfl) with ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
          · exact .inl ⟨P, .wrapFML hU⟩
          · exact .inr (.inl ⟨Q, x, .wrapFML hcr, hx, hffQ, hsub⟩)
          · exact .inr (.inr hF)
  | @wrapARL v w' α τ_p τ_c β τ_f t ih =>
      intro P' u' hr hff
      cases P' with
      | nil =>
          obtain rfl : u' = .activatedResLoan α τ_p τ_c β τ_f w' := Read.det hr (.base rfl rfl)
          exact .inr (.inl ⟨[], v, .wrapARLSelf, .base rfl rfl, trivial,
            by simp [Value.hardInitLfts]⟩)
      | cons e Q' =>
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | deref | bot | var | cycle | field | ifThenElse =>
              simp only [Value.childAt, reduceCtorEq] at hc'
          | loan => ?_
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          rcases ih hr' (hff.2 _ rfl) with ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
          · exact .inl ⟨P, .wrapARL hU⟩
          · exact .inr (.inl ⟨Q, x, .wrapARL hcr, hx, hffQ, hsub⟩)
          · exact .inr (.inr hF)
  | @unwrap v c c' h t ih =>
      intro P' u' hr hff
      obtain ⟨hc, hs⟩ := Value.plainWrapped_childAt h
      rcases ih hr hff with ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
      · exact .inl ⟨.loan :: P, .unwrap hU⟩
      · refine .inr (.inl ⟨.loan :: Q, x, .unwrap hcr, Read.cons_iff.mpr ⟨c, hc, hx⟩,
          ⟨hs, fun d hd => ?_⟩, hsub⟩)
        obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
        exact hffQ
      · exact .inr (.inr hF)

/-- **Covers across a walk, given P37 (b)** (§6.7): inside the walked value, a node of the
    post-state that is not a mutable borrow and has a hard initial lifetime neither frozen nor in
    `H`, read along a forget-free path, has a forgettable ancestor-or-self, provided every such
    node of the pre-state has one (`hpre`) and the walk crosses and reaches no such node
    (`hP37b`, P37 (b), a hypothesis: its proof rests on NCD-pos, `reports/bc3-hcs-design-v16.md`
    §6.5). -/
theorem Value.WalkTreeF.cover_of_crossedFreeF {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {v v' : Value} (t : Value.WalkTreeF F v v') {H : List Lifetime}
    {Αw : BC.LftSet} {ad : Bool} (hwf : v.WellFormed D Δ Ξ Αw ad) (hah : v.AnchorsHidden)
    (hpre : ∀ P u, Read v P u → v.ForgetFreeAlong P →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ H) →
      ∃ P₁ P₂ w, P = P₁ ++ P₂ ∧ Read v P₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC)
    (hP37b : ∀ Q x, t.Crossed Q → Read v Q x → v.ForgetFreeAlong Q →
      ∀ a ∈ x.hardInitLfts, a ∈ Ξ.frozen ∨ a ∈ H)
    (hfresh : ∀ u, F u → ∀ a ∈ u.hardInitLfts, a ∈ Ξ.frozen ∨ a ∈ H)
    {P' : PathElems} {u : Value} (hr : Read v' P' u) (hff : v'.ForgetFreeAlong P')
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (ha : ∃ a ∈ u.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ H) :
    ∃ P₁ P₂ w, P' = P₁ ++ P₂ ∧ Read v' P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC := by
  obtain ⟨a, ha, hfz, hH⟩ := ha
  rcases t.classifyF hr hff with ⟨P, hU⟩ | ⟨Q, x, hcr, hx, hffQ, hsub⟩ | hF
  · have hr₀ := hU.read hr
    have hff₀ := hU.forgetFree hff
    exact Value.WalkTreeF.cover hD hU hwf hah hff₀ hr₀
      (fun hf => hfz (Value.hardInitLfts_frozen hf a ha))
      (hpre P u hr₀ hff₀ hmb ⟨a, ha, hfz, hH⟩)
  · rcases hP37b Q x hcr hx hffQ a (hsub ha) with h | h
    · exact absurd h hfz
    · exact absurd h hH
  · rcases hfresh u hF a ha with h | h
    · exact absurd h hfz
    · exact absurd h hH

/-! ### The walk without fresh endpoints

`Value.WalkTree` is the walk whose endpoint predicate is `False` (no fresh endpoint): the form
every producer and consumer used before the fresh endpoints (`reports/bc3-atk-walkspine.md` §4). -/

/-- The walk with no fresh endpoint. -/
abbrev Value.WalkTree : Value → Value → Type := Value.WalkTreeF (fun _ => False)

/-- The unchanged walk (no fresh endpoint). -/
abbrev Value.WalkTree.same (v : Value) : Value.WalkTree v v := Value.WalkTreeF.same v

/-- **Where a forget-free post-state path ends** (no fresh endpoint). -/
theorem Value.WalkTree.classify {v v' : Value} (t : Value.WalkTree v v') :
    ∀ {P' : PathElems} {u' : Value}, Read v' P' u' → v'.ForgetFreeAlong P' →
      (∃ P, t.Unchanged P' P) ∨
        ∃ Q x, t.Crossed Q ∧ Read v Q x ∧ v.ForgetFreeAlong Q ∧
          u'.hardInitLfts ⊆ x.hardInitLfts := fun hr hff =>
  (Value.WalkTreeF.classifyF t hr hff).imp_right fun h => h.resolve_right id

/-- The walk lemma (no fresh endpoint), `Value.WalkTreeF.cover`. -/
theorem Value.WalkTree.cover {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {v v' : Value} {t : Value.WalkTree v v'} {P' P : PathElems}
    (hU : t.Unchanged P' P) {u : Value} {Αw : BC.LftSet} {ad : Bool}
    (hwf : v.WellFormed D Δ Ξ Αw ad) (hah : v.AnchorsHidden) (hff : v.ForgetFreeAlong P)
    (hr : Read v P u) (hnf : ¬ u.Frozen Ξ)
    (hcov : ∃ P₁ P₂ w, P = P₁ ++ P₂ ∧ Read v P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC) :
    ∃ P₁ P₂ w, P' = P₁ ++ P₂ ∧ Read v' P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC :=
  Value.WalkTreeF.cover hD hU hwf hah hff hr hnf hcov

/-- **Covers across a walk, given P37 (b)** (no fresh endpoint). -/
theorem Value.WalkTree.cover_of_crossedFree {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {v v' : Value} (t : Value.WalkTree v v') {H : List Lifetime}
    {Αw : BC.LftSet} {ad : Bool} (hwf : v.WellFormed D Δ Ξ Αw ad) (hah : v.AnchorsHidden)
    (hpre : ∀ P u, Read v P u → v.ForgetFreeAlong P →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ H) →
      ∃ P₁ P₂ w, P = P₁ ++ P₂ ∧ Read v P₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC)
    (hP37b : ∀ Q x, t.Crossed Q → Read v Q x → v.ForgetFreeAlong Q →
      ∀ a ∈ x.hardInitLfts, a ∈ Ξ.frozen ∨ a ∈ H)
    {P' : PathElems} {u : Value} (hr : Read v' P' u) (hff : v'.ForgetFreeAlong P')
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (ha : ∃ a ∈ u.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ H) :
    ∃ P₁ P₂ w, P' = P₁ ++ P₂ ∧ Read v' P₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC :=
  Value.WalkTreeF.cover_of_crossedFreeF hD t hwf hah hpre hP37b (fun _ h => h.elim) hr hff hmb ha

end BorrowCheck.LLBCA

end
