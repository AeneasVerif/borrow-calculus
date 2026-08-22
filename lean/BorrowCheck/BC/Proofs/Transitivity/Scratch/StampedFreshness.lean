/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.StampedFreshness —
  **a scratch experiment, not part of the construction.**

  This module tests, on a deliberately small *mock*, the design
  `reports/report-birth-stamp.md` §1.4 / §10 recommends and
  `reports/report-main-subtype-trans-height-bound.md` §102 records:

  > a `Nat` **carried** on the ADT-unfolding constructors, assigned once by a
  > range-disjoint stamping at the entry, copied by every extraction and by
  > `mono`, and never recomputed.

  §102.3 flags that separation is *necessary but not sufficient*: a **freshness
  invariant** must be threaded like `GenChain.Reachable` and preserved across the
  descents.  That invariant is what this module states and tests.

  Nothing here is imported by `BorrowCheck.BC`.  It imports
  `Scratch.FieldCounterexample` so the mock can be **tied to the real node
  computations** of the machine-checked counterexample (`FieldCE.nodes_c`,
  `FieldCE.nodes_child`, `FieldCE.nodes_blk`) rather than to hand-written lists.

  **There is no `sorry` in this module** — see the `#print axioms` block at the
  end.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldCounterexample

namespace BorrowCheck.BC
namespace StampFresh

open FieldCE

/-! ## 0 — A local counter theory

`List.range'` would do, but its library lemma names move; these three facts are
15 lines and remove the dependency. -/

/-- `rng n k = [n, n+1, …, n+k-1]`. -/
def rng : Nat → Nat → List Nat
  | _, 0 => []
  | n, k + 1 => n :: rng (n + 1) k

theorem mem_rng {n k s : Nat} (h : s ∈ rng n k) : n ≤ s ∧ s < n + k := by
  induction k generalizing n with
  | zero => simp [rng] at h
  | succ k ih =>
      rw [rng, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := ih h; omega

theorem nodup_rng (n k : Nat) : (rng n k).Nodup := by
  induction k generalizing n with
  | zero => simp [rng]
  | succ k ih =>
      rw [rng]
      refine List.nodup_cons.mpr ⟨?_, ih (n + 1)⟩
      intro hm
      have := mem_rng hm
      omega

theorem rng_add (n a b : Nat) : rng n (a + b) = rng n a ++ rng (n + a) b := by
  induction a generalizing n with
  | zero => simp [rng]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, rng, ih (n + 1),
        show n + 1 + a = n + (a + 1) from by omega]
      rfl

/-! ## 1 — The mock

A **stamped node** is a birth stamp together with the context-free skeleton the
real construction already uses.  Reusing the real `DerivSkel` is what lets §4
below compare the mock against `FieldCE`'s theorems. -/

/-- A stamped ADT-unfolding node.  `DerivSkel` is the real one. -/
abbrev SNode := Nat × DerivSkel

/-- **The mock stamped derivation.**  Only the distinction the measure sees is
    kept: a node either *is* an ADT unfolding (`.consAdt` / `.adtStruct`, and
    then it carries a stamp and a skeleton) or is an ordinary rule that simply
    holds premises.  Contexts, values, `Prop` premises and the 18 non-unfolding
    tags are all erased — none of them is visible to `GenChain.comp₁`. -/
inductive MD where
  /-- an ADT-unfolding node: its carried stamp, its skeleton, its premises -/
  | unfold (s : Nat) (k : DerivSkel) (kids : List MD)
  /-- any other rule: just its premises -/
  | other (kids : List MD)
  deriving Inhabited

/-! `MD.snodes`: the stamped nodes a mock derivation holds, in the order
    `DerivSkel.nodes` collects them — the node itself first, then its premises
    left to right. -/
mutual
def MD.snodes : MD → List SNode
  | .unfold s k kids => (s, k) :: MDs.snodes kids
  | .other kids => MDs.snodes kids
def MDs.snodes : List MD → List SNode
  | [] => []
  | d :: ds => MD.snodes d ++ MDs.snodes ds
end

/-- The premises of a mock derivation. -/
def MD.kids : MD → List MD
  | .unfold _ _ ks => ks
  | .other ks => ks

/-! `MD.size`: the number of ADT-unfolding nodes a mock derivation holds. -/
mutual
def MD.size : MD → Nat
  | .unfold _ _ kids => MDs.size kids + 1
  | .other kids => MDs.size kids
def MDs.size : List MD → Nat
  | [] => 0
  | d :: ds => MD.size d + MDs.size ds
end

def MD.stamps (d : MD) : List Nat := d.snodes.map Prod.fst
def MDs.stamps (ds : List MD) : List Nat := (MDs.snodes ds).map Prod.fst

/-- The **unstamped** node list — exactly what `SubtypeT.nodes` returns today.
    Used in §4 to check the mock against `FieldCE`. -/
def MD.nodes (d : MD) : List DerivSkel := d.snodes.map Prod.snd
def MDs.nodes (ds : List MD) : List DerivSkel := (MDs.snodes ds).map Prod.snd

/-- A **mock chain**: a list of chain elements.  A real `Gen` element holds a
    *family* of premises; for node purposes that is a list, so an element is
    modelled by one `MD` whose premises are the family. -/
abbrev MChain := List MD

/-- `DerivSkel.card`, lifted to stamped nodes.  `noncomputable` for the same
    reason `DerivSkel.card` is: `DecidableEq DerivSkel` is `Classical.decEq`. -/
noncomputable def SNode.card (l : List SNode) : Nat := l.dedup.length

/-- **The stamped `comp₁`.**  The number of *distinct stamped* unfolding nodes
    a chain holds — the S-Deriv measure. -/
noncomputable def MDs.comp₁ (c : MChain) : Nat := SNode.card (MDs.snodes c)

/-- **The unstamped `comp₁`** — today's `GenChain.comp₁`, for comparison. -/
noncomputable def MDs.comp₁₀ (c : MChain) : Nat := DerivSkel.card (MDs.nodes c)

@[simp] theorem MDs.snodes_nil : MDs.snodes [] = [] := rfl
@[simp] theorem MDs.snodes_cons (d : MD) (ds : List MD) :
    MDs.snodes (d :: ds) = d.snodes ++ MDs.snodes ds := rfl
@[simp] theorem MDs.stamps_nil : MDs.stamps [] = [] := rfl
@[simp] theorem MDs.stamps_cons (d : MD) (ds : List MD) :
    MDs.stamps (d :: ds) = d.stamps ++ MDs.stamps ds := by
  simp [MDs.stamps, MD.stamps]

/-! ## 2 — THE FRESHNESS INVARIANT

The field descent needs a **strict** `comp₁` drop.  It has, from the existing
`…_nodes_subset` machinery, `child.snodes ⊆ c.snodes`; what it lacks is a
witness present in the parent and absent from the child.  The witness is the
ADT header the descent **consumes**, and "absent from the child" is exactly a
statement about stamps.  So: -/

/-- **INV-F — freshness.**  *No stamp occurs twice among the chain's node
    occurrences.*

    This is the invariant.  It is the labelling-level analogue of
    `GenChain.Reachable`: established at the entry, and required to be preserved
    by every descent. -/
def MChain.Fresh (c : MChain) : Prop := (MDs.stamps c).Nodup

/-- **The general preservation principle.**  Any descent that only *copies* and
    *erases* node occurrences — never invents one and never duplicates one —
    presents its child's stamped nodes as a `Sublist` of the parent's, and every
    such descent preserves INV-F.  This is §4.6's "copy, never invent" rule,
    turned into a lemma. -/
theorem fresh_of_sublist {c c' : MChain}
    (h : (MDs.snodes c').Sublist (MDs.snodes c)) (hf : c.Fresh) : c'.Fresh :=
  List.Nodup.sublist (h.map Prod.fst) hf

/-- **INV-F is exactly what the drop needs.**  A stamped node present in the
    parent whose *stamp* is absent from the child is absent from the child, so
    the deduplicated count drops strictly.  (Mirrors
    `DerivSkel.card_lt_card_of_subset`, `SubtypeTNodes.lean:788`.) -/
theorem card_lt_of_missing_stamp {l l' : List SNode} (hsub : l ⊆ l')
    {x : SNode} (hx : x ∈ l') (hns : x.1 ∉ l.map Prod.fst) :
    SNode.card l < SNode.card l' := by
  have hxn : x ∉ l := fun h => hns (List.mem_map.mpr ⟨x, h, rfl⟩)
  rw [SNode.card, SNode.card, ← List.card_toFinset, ← List.card_toFinset]
  have hsub' : l.toFinset ⊆ l'.toFinset := fun y hy =>
    List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hy))
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub').mpr ⟨x, ?_, ?_⟩)
  · exact List.mem_toFinset.mpr hx
  · exact fun hmem => hxn (List.mem_toFinset.mp hmem)

/-- Monotonicity, for completeness: the stamped `card` never rises on a subset. -/
theorem card_le_of_subset {l l' : List SNode} (hsub : l ⊆ l') :
    SNode.card l ≤ SNode.card l' := by
  rw [SNode.card, SNode.card, ← List.card_toFinset, ← List.card_toFinset]
  exact Finset.card_le_card fun y hy =>
    List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hy))

/-! ## 3 — QUESTION 2: does freshness hold at the entry?

The real entry is `Subtype.trans_of_compose`, which builds
`.cons (.base h₀) (.single (.base h₁))` from two *independent* derivations
(`GenChain.Reachable.entry`, `SubtypeTReachable.lean:42–47`).

§5 of `report-birth-stamp.md` proposed rewriting `Subtype.nonemptyT` as a ranged
*stamping* statement.  The mock shows that is **not necessary**: because
`SubtypeT` is already `Type`-valued data, the stamping can be a plain
**re-stamping function** applied *after* `nonemptyT`, so `nonemptyT`'s 20-clause
induction does not change at all.  `MD.stampAt` is that function. -/

/-! **The entry stamping.**  Walk the derivation in `snodes` order handing out
    consecutive numbers from `n`.  Nothing is recomputed later: this runs once. -/
mutual
def MD.stampAt : MD → Nat → MD
  | .unfold _ k kids, n => .unfold n k (MDs.stampAt kids (n + 1))
  | .other kids, n => .other (MDs.stampAt kids n)
def MDs.stampAt : List MD → Nat → List MD
  | [], _ => []
  | d :: ds, n => MD.stampAt d n :: MDs.stampAt ds (n + MD.size d)
end

/-! Re-stamping does not touch the **skeletons**: the unstamped node list, and
    therefore today's `comp₁`, is unchanged.  (This is the mock's version of
    "`DerivSkel`, `skel` and `skel_mono` survive verbatim".) -/
mutual
theorem MD.nodes_stampAt : ∀ (d : MD) (n : Nat), (MD.stampAt d n).nodes = d.nodes
  | .unfold _ k kids, n => by
      simp only [MD.stampAt, MD.nodes, MD.snodes, List.map_cons]
      rw [show (MDs.snodes (MDs.stampAt kids (n + 1))).map Prod.snd
            = (MDs.snodes kids).map Prod.snd from MDs.nodes_stampAt kids (n + 1)]
  | .other kids, n => by
      simp only [MD.stampAt, MD.nodes, MD.snodes]
      exact MDs.nodes_stampAt kids n
theorem MDs.nodes_stampAt : ∀ (ds : List MD) (n : Nat),
    MDs.nodes (MDs.stampAt ds n) = MDs.nodes ds
  | [], _ => rfl
  | d :: ds, n => by
      simp only [MDs.stampAt, MDs.nodes, MDs.snodes_cons, List.map_append]
      rw [show (MD.snodes (MD.stampAt d n)).map Prod.snd
            = (MD.snodes d).map Prod.snd from MD.nodes_stampAt d n,
        show (MDs.snodes (MDs.stampAt ds (n + MD.size d))).map Prod.snd
            = (MDs.snodes ds).map Prod.snd from MDs.nodes_stampAt ds _]
end

/-! **The stamps handed out are exactly the consecutive block `[n, n + size)`.**
    Everything the entry needs follows from this one equation. -/
mutual
theorem MD.stamps_stampAt : ∀ (d : MD) (n : Nat),
    (MD.stampAt d n).stamps = rng n (MD.size d)
  | .unfold _ k kids, n => by
      simp only [MD.stampAt, MD.stamps, MD.snodes, List.map_cons, MD.size]
      rw [show (MDs.snodes (MDs.stampAt kids (n + 1))).map Prod.fst
            = rng (n + 1) (MDs.size kids) from MDs.stamps_stampAt kids (n + 1)]
      rfl
  | .other kids, n => by
      simp only [MD.stampAt, MD.stamps, MD.snodes, MD.size]
      exact MDs.stamps_stampAt kids n
theorem MDs.stamps_stampAt : ∀ (ds : List MD) (n : Nat),
    MDs.stamps (MDs.stampAt ds n) = rng n (MDs.size ds)
  | [], _ => rfl
  | d :: ds, n => by
      simp only [MDs.stampAt, MDs.stamps_cons, MDs.size]
      rw [show (MD.stampAt d n).stamps = rng n (MD.size d) from
            MD.stamps_stampAt d n,
        show MDs.stamps (MDs.stampAt ds (n + MD.size d))
            = rng (n + MD.size d) (MDs.size ds) from MDs.stamps_stampAt ds _,
        rng_add n (MD.size d) (MDs.size ds)]
end

/-- **A single re-stamped derivation is internally fresh.** -/
theorem MD.nodup_stamps_stampAt (d : MD) (n : Nat) :
    ((MD.stampAt d n).stamps).Nodup := by
  rw [MD.stamps_stampAt]; exact nodup_rng _ _

/-- **The entry chain**, stamped range-disjointly: `h₀` from `0`, then `h₁` from
    wherever `h₀` stopped.  This is `Reachable.entry`'s
    `.cons (.base h₀) (.single (.base h₁))`. -/
def entry (d₀ d₁ : MD) : MChain :=
  [MD.stampAt d₀ 0, MD.stampAt d₁ (MD.size d₀)]

/-- **ANSWER TO QUESTION 2 — freshness holds at the entry, and it is PROVED,
    not merely arranged.**  The two ranges are `[0, |d₀|)` and
    `[|d₀|, |d₀| + |d₁|)`; they are disjoint because the second counter starts
    where the first stopped, and each block is internally `Nodup`. -/
theorem entry_fresh (d₀ d₁ : MD) : (entry d₀ d₁).Fresh := by
  have h : MDs.stamps (entry d₀ d₁) = rng 0 (MD.size d₀ + MD.size d₁) := by
    simp only [entry, MDs.stamps_cons, MDs.stamps_nil, List.append_nil,
      MD.stamps_stampAt]
    rw [rng_add 0 (MD.size d₀) (MD.size d₁), Nat.zero_add]
  rw [MChain.Fresh, h]
  exact nodup_rng _ _

/-- The entry stamping leaves today's measure alone — the mock's check that a
    stamp is *added* information, not a change of the skeleton identity. -/
theorem entry_nodes (d₀ d₁ : MD) :
    MDs.nodes (entry d₀ d₁) = MDs.nodes [d₀, d₁] := by
  simp only [entry, MDs.nodes, MDs.snodes_cons, MDs.snodes_nil, List.map_append]
  rw [show (MD.snodes (MD.stampAt d₀ 0)).map Prod.snd = (MD.snodes d₀).map Prod.snd
        from MD.nodes_stampAt d₀ 0,
    show (MD.snodes (MD.stampAt d₁ (MD.size d₀))).map Prod.snd
        = (MD.snodes d₁).map Prod.snd from MD.nodes_stampAt d₁ _]

/-! ## 4 — QUESTION 3: is freshness preserved by the ADT field descent?

The descent modelled is `GenChain.asAdtField?` on a two-element chain, exactly
as `FieldCE` builds it (`FieldCounterexample.lean:491–513`):

* the **right** element's root is the ADT header the descent consumes; the child
  keeps that header's `k`-th *field* premise;
* the **left** element is replaced by `Gen.fieldBlock`, which carries that
  element's *type-argument* premise family — i.e. its root is stripped and its
  premises are kept.

Both moves *delete* occurrences and *copy* the rest; neither invents a stamp.
That is §4.6's "copy, never invent" rule, and it is what makes preservation a
`Sublist` argument. -/

/-- The parent: a left element `d₀` and a right element whose root is the ADT
    header `(t, u)` about to be consumed. -/
def parent (d₀ : MD) (t : Nat) (u : DerivSkel) (kids : List MD) : MChain :=
  [d₀, .unfold t u kids]

/-- **The child of the ADT field descent** at the field premise `e`: the left
    element's premises (this is `Gen.fieldBlock`), then the consumed header's
    field premise. -/
def fieldChild (d₀ : MD) (e : MD) : MChain := [.other d₀.kids, e]

theorem MD.kids_snodes_sublist (d : MD) : (MDs.snodes d.kids).Sublist d.snodes := by
  cases d with
  | unfold s k ks => exact (MDs.snodes ks).sublist_cons_self (s, k)
  | other ks => exact List.Sublist.refl _

theorem MDs.mem_snodes_sublist {e : MD} : ∀ {ds : List MD}, e ∈ ds →
    (MD.snodes e).Sublist (MDs.snodes ds)
  | d :: ds, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact (List.sublist_append_left _ _)
      · exact (MDs.mem_snodes_sublist h).trans (List.sublist_append_right _ _)

/-- **The child's stamped nodes are a sublist of the parent's.**  No occurrence
    is invented and none is duplicated — this is the whole content of "copy,
    never invent". -/
theorem fieldChild_snodes_sublist (d₀ : MD) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids) :
    (MDs.snodes (fieldChild d₀ e)).Sublist (MDs.snodes (parent d₀ t u kids)) := by
  simp only [fieldChild, parent, MDs.snodes_cons, MDs.snodes_nil,
    List.append_nil, MD.snodes]
  exact (MD.kids_snodes_sublist d₀).append
    ((MDs.mem_snodes_sublist he).trans ((MDs.snodes kids).sublist_cons_self (t, u)))

/-- **ANSWER TO QUESTION 3(a) — the field descent PRESERVES freshness.** -/
theorem fieldChild_fresh (d₀ : MD) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids)
    (hf : (parent d₀ t u kids).Fresh) : (fieldChild d₀ e).Fresh :=
  List.Nodup.sublist
    ((fieldChild_snodes_sublist d₀ t u he).map Prod.fst) hf

/-- The consumed header is a node of the parent. -/
theorem mem_parent_head (d₀ : MD) (t : Nat) (u : DerivSkel) (kids : List MD) :
    (t, u) ∈ MDs.snodes (parent d₀ t u kids) := by
  simp only [parent, MDs.snodes_cons, MDs.snodes_nil, List.append_nil, MD.snodes]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- **The consumed header's stamp is absent from the child.**  This is where
    INV-F does its work, and it is the exact statement §102.3 says the design
    still owes.  Under INV-F the parent's stamp list is
    `d₀.stamps ++ t :: kids.stamps` and is `Nodup`, so `t` occurs in neither
    part — and the child is built entirely out of those two parts. -/
theorem fieldChild_stamp_missing (d₀ : MD) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids)
    (hf : (parent d₀ t u kids).Fresh) :
    t ∉ (MDs.snodes (fieldChild d₀ e)).map Prod.fst := by
  have hp : MDs.stamps (parent d₀ t u kids)
      = d₀.stamps ++ (t :: MDs.stamps kids) := by
    simp only [parent, MDs.stamps, MDs.snodes, MD.snodes, MD.stamps,
      List.map_append, List.map_cons, List.append_nil]
  rw [MChain.Fresh, hp] at hf
  have hmid : (t :: (d₀.stamps ++ MDs.stamps kids)).Nodup :=
    List.nodup_middle.mp hf
  have ht : t ∉ d₀.stamps ++ MDs.stamps kids := (List.nodup_cons.mp hmid).1
  intro hmem
  refine ht ?_
  simp only [fieldChild, MDs.snodes_cons, MDs.snodes_nil, List.append_nil,
    MD.snodes, List.map_append, List.mem_append] at hmem ⊢
  rcases hmem with hmem | hmem
  · exact Or.inl ((MD.kids_snodes_sublist d₀).map Prod.fst |>.subset hmem)
  · exact Or.inr ((MDs.mem_snodes_sublist he).map Prod.fst |>.subset hmem)

/-- **ANSWER TO QUESTION 3(b) — under INV-F the field descent's `comp₁` drops
    STRICTLY.**  This is the step `FieldCE.MLt_fails` shows is false today. -/
theorem fieldChild_comp₁_lt (d₀ : MD) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids)
    (hf : (parent d₀ t u kids).Fresh) :
    MDs.comp₁ (fieldChild d₀ e) < MDs.comp₁ (parent d₀ t u kids) :=
  card_lt_of_missing_stamp
    ((fieldChild_snodes_sublist d₀ t u he).subset)
    (mem_parent_head d₀ t u kids)
    (fieldChild_stamp_missing d₀ t u he hf)

/-- Packaged: the field descent maps a fresh parent to a fresh child with a
    strictly smaller `comp₁` — the two obligations `composeFuel`'s field case
    needs, on the mock. -/
theorem field_descent (d₀ : MD) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids)
    (hf : (parent d₀ t u kids).Fresh) :
    (fieldChild d₀ e).Fresh ∧
      MDs.comp₁ (fieldChild d₀ e) < MDs.comp₁ (parent d₀ t u kids) :=
  ⟨fieldChild_fresh d₀ t u he hf, fieldChild_comp₁_lt d₀ t u he hf⟩

/-! ### The same descent on a chain of ANY length

`parent`/`fieldChild` above are the two-element shape `FieldCE` builds.  The
argument does not use the length: every element to the left of the consumed
header is replaced by `Gen.fieldBlock` — its root stripped, its premise family
kept — and the consumed header contributes one field premise. -/

theorem MDs.snodes_append : ∀ (l₁ l₂ : MChain),
    MDs.snodes (l₁ ++ l₂) = MDs.snodes l₁ ++ MDs.snodes l₂
  | [], _ => rfl
  | d :: ds, l₂ => by
      simp only [List.cons_append, MDs.snodes_cons, MDs.snodes_append ds l₂,
        List.append_assoc]

/-- Each element replaced by the `Gen.fieldBlock` built from its premises. -/
def blocks (pre : MChain) : MChain := pre.map (fun d => .other d.kids)

theorem blocks_snodes_sublist : ∀ (pre : MChain),
    (MDs.snodes (blocks pre)).Sublist (MDs.snodes pre)
  | [] => List.Sublist.refl _
  | d :: ds => by
      simp only [blocks, List.map_cons, MDs.snodes_cons, MD.snodes]
      exact (MD.kids_snodes_sublist d).append (blocks_snodes_sublist ds)

def parentN (pre : MChain) (t : Nat) (u : DerivSkel) (kids : List MD) : MChain :=
  pre ++ [.unfold t u kids]

def fieldChildN (pre : MChain) (e : MD) : MChain := blocks pre ++ [e]

theorem parentN_snodes (pre : MChain) (t : Nat) (u : DerivSkel) (kids : List MD) :
    MDs.snodes (parentN pre t u kids)
      = MDs.snodes pre ++ ((t, u) :: MDs.snodes kids) := by
  simp only [parentN, MDs.snodes_append, MDs.snodes_cons, MDs.snodes_nil,
    List.append_nil, MD.snodes]

theorem fieldChildN_snodes_sublist (pre : MChain) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids) :
    (MDs.snodes (fieldChildN pre e)).Sublist
      (MDs.snodes (parentN pre t u kids)) := by
  rw [parentN_snodes, fieldChildN, MDs.snodes_append]
  simp only [MDs.snodes_cons, MDs.snodes_nil, List.append_nil]
  exact (blocks_snodes_sublist pre).append
    ((MDs.mem_snodes_sublist he).trans ((MDs.snodes kids).sublist_cons_self (t, u)))

/-- **QUESTION 3, in general.**  On a chain of any length, the ADT field descent
    preserves INV-F and drops `comp₁` strictly. -/
theorem field_descentN (pre : MChain) (t : Nat) (u : DerivSkel)
    {kids : List MD} {e : MD} (he : e ∈ kids)
    (hf : (parentN pre t u kids).Fresh) :
    (fieldChildN pre e).Fresh ∧
      MDs.comp₁ (fieldChildN pre e) < MDs.comp₁ (parentN pre t u kids) := by
  refine ⟨fresh_of_sublist (fieldChildN_snodes_sublist pre t u he) hf, ?_⟩
  have hp : MDs.stamps (parentN pre t u kids)
      = MDs.stamps pre ++ (t :: MDs.stamps kids) := by
    simp only [MDs.stamps, parentN_snodes, List.map_append, List.map_cons]
  rw [MChain.Fresh, hp] at hf
  have hmid : (t :: (MDs.stamps pre ++ MDs.stamps kids)).Nodup :=
    List.nodup_middle.mp hf
  have ht : t ∉ MDs.stamps pre ++ MDs.stamps kids := (List.nodup_cons.mp hmid).1
  refine card_lt_of_missing_stamp (x := (t, u))
    ((fieldChildN_snodes_sublist pre t u he).subset) ?_ ?_
  · rw [parentN_snodes]
    exact List.mem_append_right _ (by simp)
  · intro hmem
    refine ht ?_
    rw [fieldChildN, MDs.snodes_append] at hmem
    simp only [MDs.snodes_cons, MDs.snodes_nil, List.append_nil,
      List.map_append, List.mem_append] at hmem ⊢
    rcases hmem with hmem | hmem
    · exact Or.inl ((blocks_snodes_sublist pre).map Prod.fst |>.subset hmem)
    · exact Or.inr ((MDs.mem_snodes_sublist he).map Prod.fst |>.subset hmem)

/-- The two-element shapes are instances of the general ones. -/
theorem parent_eq (d₀ : MD) (t : Nat) (u : DerivSkel) (kids : List MD) :
    parent d₀ t u kids = parentN [d₀] t u kids := rfl

theorem fieldChild_eq (d₀ e : MD) : fieldChild d₀ e = fieldChildN [d₀] e := rfl

/-! ### Two other descents, for free

Every descent that only *copies* and *erases* occurrences — box, tuple, the ADT
type-argument and header descents, and normalisation's dropping of `refl`
elements — presents its child's nodes as a sublist of the parent's, so
`fresh_of_sublist` covers all of them at once.  Normalisation's *merging* of two
elements into one is even easier: it does not move an occurrence at all. -/

/-- **Merging two chain elements preserves INV-F** — the merged element holds
    exactly the same occurrences in the same order. -/
theorem merge_fresh (d₁ d₂ : MD) (rest : MChain)
    (hf : MChain.Fresh (d₁ :: d₂ :: rest)) :
    MChain.Fresh ((MD.other [d₁, d₂]) :: rest) := by
  refine fresh_of_sublist ?_ hf
  rw [show MDs.snodes ((MD.other [d₁, d₂]) :: rest)
        = MDs.snodes (d₁ :: d₂ :: rest) from by
      simp only [MDs.snodes_cons, MDs.snodes_nil, MD.snodes, List.append_nil,
        List.append_assoc]]

/-- **Extracting a sub-derivation of one element preserves INV-F** — the shape
    of `asBox?`, `asTuple?`, `asAdtArg?` and `asAdtHeader?`. -/
theorem descend_fresh {d e : MD} (he : e ∈ d.kids) (rest : MChain)
    (hf : MChain.Fresh (d :: rest)) : MChain.Fresh (e :: rest) := by
  refine fresh_of_sublist ?_ hf
  simp only [MDs.snodes_cons]
  exact ((MDs.mem_snodes_sublist he).trans (MD.kids_snodes_sublist d)).append
    (List.Sublist.refl _)

/-! ## 5 — QUESTION 4: reproduce `3` versus `2` on the counterexample


The mock derivations below are the stamped analogues of `FieldCE`'s `h₁`, `q`,
`h₂`, `h₂field` and `blk`.  They are *checked against the real ones*: each
`nodes_*` theorem below is proved by rewriting with `FieldCE`'s own theorems, so
the mock is not free to disagree with the construction. -/

/-- `h₂field : box L ≤ box L` by `Subtype-Box` — an ordinary rule with no
    unfolding node.  (`FieldCounterexample.lean:100`.) -/
def mh₂field : MD := .other []

/-- `h₂ : m ≤ b` by `Subtype-Adt-Struct`: an unfolding node with skeleton `u₂`,
    a refl type-argument premise and the field premise `h₂field`. -/
def mh₂ (t : Nat) : MD := .unfold t u₂ [.other [], mh₂field]

/-- `q : A ≤ L` by `Subtype-Cons-Adt`: an unfolding node with skeleton `uq`, a
    refl premise and **the field premise `h₂`** — the twin the refutation turns
    on. -/
def mq (s t : Nat) : MD := .unfold s uq [.other [], mh₂ t]

/-- `h₁ : a ≤ m` by `Subtype-Adt` — an ordinary rule whose single type-argument
    premise is `q`. -/
def mh₁ (s t : Nat) : MD := .other [mq s t]

/-! ### The mock agrees with the real derivations -/

theorem mnodes_h₂ (t : Nat) : (mh₂ t).nodes = h₂.nodes := by
  rw [nodes_h₂]; rfl

theorem mnodes_q (s t : Nat) : (mq s t).nodes = q.nodes := by
  rw [nodes_q]; rfl

theorem mnodes_h₁ (s t : Nat) : (mh₁ s t).nodes = h₁.nodes := by
  rw [nodes_h₁]; rfl

theorem mnodes_h₂field : mh₂field.nodes = [] := rfl

/-! ### The entry, stamped -/

/-- **The stamped entry chain.**  `MD.stampAt (mh₁ _ _) 0` and then `mh₂` from
    `MD.size (mh₁ _ _) = 2`. -/
noncomputable def mc : MChain := entry (mh₁ 0 0) (mh₂ 0)

theorem mc_eq : mc = [mh₁ 0 1, mh₂ 2] := rfl

theorem mc_snodes : MDs.snodes mc = [(0, uq), (1, u₂), (2, u₂)] := rfl

/-- **The mock chain has exactly the counterexample's node list** — checked
    against `FieldCE.nodes_c`, not asserted. -/
theorem mc_nodes : MDs.nodes mc = c.nodes := by
  rw [nodes_c]; rfl

/-- Freshness at the entry, on the counterexample itself. -/
theorem mc_fresh : mc.Fresh := entry_fresh _ _

/-! ### The field descent, on the counterexample -/

/-- **The stamped child.**  `.other (mh₁ 0 1).kids` is `Gen.fieldBlock` carrying
    `h₁`'s type-argument premise `q` — `FieldCE.blk`; `mh₂field` is `h₂`'s field
    premise. -/
noncomputable def mchild : MChain := fieldChild (mh₁ 0 1) mh₂field

theorem mchild_eq : mchild = [.other [mq 0 1], mh₂field] := rfl

theorem mchild_snodes : MDs.snodes mchild = [(0, uq), (1, u₂)] := rfl

/-- The `Gen.fieldBlock` element of the mock holds exactly `FieldCE.blk`'s
    nodes — checked against `FieldCE.nodes_blk`. -/
theorem mblk_nodes : (MD.other (mh₁ 0 1).kids).nodes = blk.nodes := by
  rw [nodes_blk]; rfl

/-- **The mock child has exactly the counterexample's child node list** —
    checked against `FieldCE.nodes_child`. -/
theorem mchild_nodes : MDs.nodes mchild = child.nodes := by
  rw [nodes_child]; rfl

/-- `mc` really is `parent` applied to the consumed header, so §4's theorems
    apply to it verbatim. -/
theorem mc_is_parent : mc = parent (mh₁ 0 1) 2 u₂ [.other [], mh₂field] := rfl

theorem mchild_is_fieldChild :
    mchild = fieldChild (mh₁ 0 1) mh₂field := rfl

/-! ### The two cardinalities -/

/-- The consumed header's field premises, as `parent`/`fieldChild` see them. -/
theorem mh₂field_mem : mh₂field ∈ [MD.other [], mh₂field] :=
  List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem mc_fresh_as_parent :
    (parent (mh₁ 0 1) 2 u₂ [MD.other [], mh₂field]).Fresh := mc_fresh

/-- The stamped nodes of `mc` are distinct — a **consequence of freshness**,
    not a separate computation: distinct stamps force distinct nodes. -/
theorem mc_snodes_nodup : (MDs.snodes mc).Nodup :=
  List.Nodup.of_map Prod.fst mc_fresh

theorem mchild_snodes_nodup : (MDs.snodes mchild).Nodup :=
  List.Nodup.of_map Prod.fst
    (fieldChild_fresh (mh₁ 0 1) 2 u₂ mh₂field_mem mc_fresh_as_parent)

/-- **`c.comp₁ = 3` under the stamp** (against `2` today, `FieldCE.comp₁_c`). -/
theorem mc_comp₁ : MDs.comp₁ mc = 3 := by
  rw [MDs.comp₁, SNode.card, List.Nodup.dedup mc_snodes_nodup, mc_snodes]
  rfl

/-- **`child.comp₁ = 2` under the stamp** (`2` today too,
    `FieldCE.comp₁_child`). -/
theorem mchild_comp₁ : MDs.comp₁ mchild = 2 := by
  rw [MDs.comp₁, SNode.card, List.Nodup.dedup mchild_snodes_nodup, mchild_snodes]
  rfl

/-- Sanity: the **unstamped** measure is still flat at `2`/`2` on the mock —
    i.e. the mock does reproduce today's failure before the stamp is read. -/
theorem mc_comp₁₀ : MDs.comp₁₀ mc = 2 := by
  rw [MDs.comp₁₀, mc_nodes]; exact comp₁_c

theorem mchild_comp₁₀ : MDs.comp₁₀ mchild = 2 := by
  rw [MDs.comp₁₀, mchild_nodes]; exact comp₁_child

/-- **ANSWER TO QUESTION 4 — the stamped measure gives the `MLt` the field case
    needs, on the very chain `FieldCE.MLt_fails` refutes.**

    `comp₂` and `comp₃` are the **real** ones (`FieldCE.c`, `FieldCE.child`);
    only `comp₁` is replaced by the stamped count.  The rise of `comp₂`
    (`FieldCE.decl_rises`) becomes irrelevant, exactly as
    `report-birth-stamp.md` §2 predicted. -/
theorem stamped_MLt :
    MLt (MDs.comp₁ mchild, child.decl, child.mass)
        (MDs.comp₁ mc, c.decl, c.mass) := by
  refine MLt.of_lt₁ ?_
  simp only [mc_comp₁, mchild_comp₁]
  omega

/-- Side by side with the refutation: the *same* chain, the *same* descent, the
    *same* `comp₂`/`comp₃` — the stamp is the only difference. -/
theorem the_point :
    MDs.comp₁₀ mc = 2 ∧ MDs.comp₁₀ mchild = 2 ∧
      ¬ MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass) ∧
      MDs.comp₁ mc = 3 ∧ MDs.comp₁ mchild = 2 ∧
      MLt (MDs.comp₁ mchild, child.decl, child.mass)
          (MDs.comp₁ mc, c.decl, c.mass) :=
  ⟨mc_comp₁₀, mchild_comp₁₀, MLt_fails, mc_comp₁, mchild_comp₁, stamped_MLt⟩

/-- And the general theorems of §§3–4 apply to it: freshness at the entry, and
    preservation plus the strict drop at the descent. -/
theorem counterexample_is_an_instance :
    mc.Fresh ∧ mchild.Fresh ∧ MDs.comp₁ mchild < MDs.comp₁ mc :=
  ⟨mc_fresh,
   fieldChild_fresh (mh₁ 0 1) 2 u₂ mh₂field_mem mc_fresh_as_parent,
   fieldChild_comp₁_lt (mh₁ 0 1) 2 u₂ mh₂field_mem mc_fresh_as_parent⟩

/-! ## 6 — The NEGATIVE control: the stamp alone is not enough

§102.3: *"`composeFuel` still accepts the counterexample chain **with equal
stamps**."*  Machine-checked here.  `mc₀` is the same chain carrying the stamp a
naive `Subtype.nonemptyT` would give — the field defaulted to `0` everywhere.
It is not fresh, `comp₁` is flat at `2`, and `MLt` fails exactly as today.

**This is why the invariant, and not merely the stamp, is the deliverable.** -/

/-- The counterexample chain with all stamps `0`. -/
def mc₀ : MChain := [mh₁ 0 0, mh₂ 0]

/-- Its field child. -/
def mchild₀ : MChain := fieldChild (mh₁ 0 0) mh₂field

theorem mc₀_not_fresh : ¬ mc₀.Fresh := by
  intro h
  rw [MChain.Fresh, show MDs.stamps mc₀ = [0, 0, 0] from rfl] at h
  simp at h

theorem mc₀_snodes : MDs.snodes mc₀ = [((0 : Nat), uq), (0, u₂), (0, u₂)] := rfl

theorem mchild₀_snodes : MDs.snodes mchild₀ = [((0 : Nat), uq), (0, u₂)] := rfl

theorem mc₀_comp₁ : MDs.comp₁ mc₀ = 2 := by
  rw [MDs.comp₁, mc₀_snodes, SNode.card]
  rw [List.dedup_cons_of_notMem (by simp [Prod.ext_iff, uq_ne_u₂])]
  rw [List.dedup_cons_of_mem (by simp)]
  rw [List.dedup_cons_of_notMem (by simp)]
  simp

theorem mchild₀_comp₁ : MDs.comp₁ mchild₀ = 2 := by
  rw [MDs.comp₁, mchild₀_snodes, SNode.card]
  rw [List.dedup_cons_of_notMem (by simp [Prod.ext_iff, uq_ne_u₂])]
  rw [List.dedup_cons_of_notMem (by simp)]
  simp

/-- **With equal stamps the counterexample survives verbatim.**  Same chain,
    same descent, same `comp₂`/`comp₃`; only the stamping differs from
    `stamped_MLt`. -/
theorem unfresh_MLt_fails :
    ¬ MLt (MDs.comp₁ mchild₀, child.decl, child.mass)
        (MDs.comp₁ mc₀, c.decl, c.mass) := by
  rw [mc₀_comp₁, mchild₀_comp₁]
  intro h
  rcases h with h | ⟨_, h | ⟨h, _⟩⟩
  · exact absurd h (Nat.lt_irrefl _)
  · exact absurd h (Nat.not_lt.mpr (Nat.le_of_lt (by
      simpa only [decl_c] using decl_rises)))
  · exact absurd h (Nat.ne_of_gt (by simpa only [decl_c] using decl_rises))

/-! ## 7 — Where INV-F would break: duplication

INV-F is an **occurrence-level** `Nodup`.  It is therefore falsified by any
construction that puts *one* occurrence into *two* chain positions, because the
two copies must (§4.6) keep the *same* stamp.  The witness: -/

/-- A chain element that holds the same sub-derivation twice. -/
def dup (d : MD) : MChain := [.other [d, d]]

/-- **INV-F fails on a duplicating element** — machine-checked. -/
theorem dup_not_fresh : ¬ (dup (mh₂ 7)).Fresh := by
  intro h
  rw [MChain.Fresh, show MDs.stamps (dup (mh₂ 7)) = [7, 7] from rfl] at h
  simp at h

/-- And when the duplicated node is the one the descent consumes, the drop
    itself fails: the consumed stamp survives in the copy, so the child's node
    set is not smaller. -/
theorem dup_blocks_drop :
    MDs.comp₁ [.other [mh₂ 7], .other [mh₂ 7]] = MDs.comp₁ [.other [mh₂ 7]] := by
  rw [MDs.comp₁, MDs.comp₁,
    show MDs.snodes [MD.other [mh₂ 7], MD.other [mh₂ 7]] = [(7, u₂), (7, u₂)] from rfl,
    show MDs.snodes [MD.other [mh₂ 7]] = [(7, u₂)] from rfl,
    SNode.card, SNode.card]
  rw [List.dedup_cons_of_mem (by simp)]

/-! ### What the two `Gen` duplication sites actually do

Both places the reports name as duplication threats turn out to concatenate
**two distinct sub-derivations**, not two copies of one:

* `SubtypeT.nodes_mutBorrow` (`GenNodes.lean:657`) is `hp.nodes ++ hc.nodes` for
  `hp : τ'_p ≤ τ_p` and `hc : τ_c ≤ τ'_c` — different judgements, so different
  occurrences and (after `stampAt`) different stamps;
* `Gen.toInvariant` (`Step/Adt.lean:932`) builds `.both g g'` from
  `g : x ≤ y` and `g' : y ≤ x`, and in the `invariant` case *drops* `g'`.

So `dup` above is a **hypothetical**, not a site found in the tree.  It is
recorded because it is the precise shape that would refute INV-F, and because
`report-birth-stamp.md` §4 asserted the sandwich *does* duplicate. -/

/-! ## 8 — No `sorry` -/

#print axioms entry_fresh
#print axioms field_descent
#print axioms field_descentN
#print axioms the_point
#print axioms counterexample_is_an_instance
#print axioms unfresh_MLt_fails
#print axioms dup_not_fresh

end StampFresh
end BorrowCheck.BC
