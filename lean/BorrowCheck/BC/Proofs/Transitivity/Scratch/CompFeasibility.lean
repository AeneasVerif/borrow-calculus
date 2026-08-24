import BorrowCheck.BC.Proofs.Transitivity.Scratch.AppendMeasure
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldCounterexample

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.CompFeasibility —
  **feasibility probe: is the `comp₁ ≤` form of GC-recursion node-conservation provable?**

  ⛔ **Scratch-only. No interface change. Nothing here may edit `ForgetBack.lean` or
  `SubtypeTCompose.lean`.**  The point of this module is to decide, *before* paying a
  ~18-arm blast radius, whether the surviving form of the bound is reachable at all.

  ## Why this module exists

  `hT` reduces to a bound on the GC recursion's output.  The strong form the bridge
  originally wanted,

      out_cov.nodes.Subperm k.nodes

  is **REFUTED**: `composeField` (`SubtypeTCompose.lean:519-541`) rebuilds unfold nodes via
  `consAdtV hadt.npromo (hadt.npromo+1) hadt … hfs` — the stamp is **recomputed** from the
  *composed* header and the children are **composed** sub-derivations, so the emitted
  `DerivSkel` subtree is simply not in `k.nodes`.  Fresh stamps (INV-F) are the cause, and no
  freshness invariant is threaded through `composeFuel` today.

  What might have survived is the weaker **cardinality** form — `comp₁ ≤`, i.e. a bound on
  `DerivSkel.card` rather than a sublist/subperm relation on the node list itself.  **This
  module REFUTES even that form for `composeField`** (§1): recomputation does not merely
  break `Subperm`, it inflates `DerivSkel.card` too.  `FieldCounterexample` ships a
  **reachable** chain `c` (`c.comp₁ = 2`) crossing `adt ≤ cons`; the reconstruction
  `composeField` performs on it (a `Subtype-Adt-Struct` derivation `hout`, the *only* rule
  that can conclude `adt ≤ cons`) has `comp₁ = 3 > 2`.  The fresh top `adtStruct` node carries
  the composite's **true** left endpoint `a`, a genuinely new `DerivSkel` distinct from the
  chain's internal `adtStruct` node `u₂` (left endpoint `m`) — so `card` rises.

  ⇒ The `comp₁ ≤` codomain would be **uninhabited** at this reachable input, so the interface
  change is not merely expensive but **impossible for `composeField`**.  Recommendation:
  **pivot** — the node-conservation route (in any form, `Subperm` or `comp₁ ≤`) is dead.

  ⚠ §2: the **`allBase` guard does NOT rescue it** (`guarded_card_bound_refuted`).
  `laneer2`'s `SpliceBounded`/`ComposeRecBounded`/`₃` guard the `card ≤` conjunct by
  `k.AllUses GenKinds.allBase`, but `allBase` forbids only symbolic *blocks*
  (`subst`/`declSub`/`flip`/`both`) — not a `Gen.base` derivation that crosses an ADT.
  `c` is `allBase` (`c_allBase`: every element is `Gen.base`), so the guard fires and the
  bound is still `3 ≤ 2`.  ⇒ `SpliceBounded` / `ComposeRecBounded`'s node conjunct is
  **refuted even on `allBase`**; phrasing the bound against `splice?` alone does not help.

  ## Scoping facts established read-only (all source-verified)

  * `gcRec` is **applied in exactly ONE place** — `FrozenGC.splice?` (`ForgetBack.lean:1352`).
    Everywhere else `gc`/`rec` is merely *threaded*.
  * Landing the bound would touch **18 `composeFuel` arms** (17 take `rec`; `composeShrBorrow`
    does not), **1 real consumer** (`splice?`), `zeroRec`'s type, and a ~30-file recompile sweep.
    ⛔ RETIRED — "**18** arms (17 take `rec`)".  The dispatch is **19**-way; the added arm
    `composeMutLoanRightInv` **does** take `rec`, so the figures are **19 arms, 18 taking
    `rec`**, `composeShrBorrow` still the sole exception.  ⚠ The blast radius this module
    was written to price is therefore one arm larger than every estimate below.
  * The blast radius is **unavoidable for this route**: a `Prop` field on `FrozenGC`, or a
    post-hoc `composeFuel_nodes` theorem, is **genuinely circular** — the freeze site
    (`composeForgetGate`, `:1701`) would have to supply a proof *about* `composeFuel` from
    *inside* `composeFuel`'s own definition.  Only strengthening `ComposeRec`'s codomain avoids
    the cycle.

  ## What this module decides

  The **per-arm inductive step** of the `comp₁ ≤` form, for the **unfold-creating arm**
  `composeField` (the one that refutes the strong form).  **Verdict: REFUTED** (§1,
  `composeField_comp₁_step_refuted`).  The reconstruction inflates `DerivSkel.card`, so the
  interface change is not worth paying for — pivot to the reordered `FMeasure'`
  (`StructArmNodes.lean` §4, which drops `comp₁`) or to a domain restriction instead.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace CompFeasibility

open BorrowCheck.BC.FieldCE

/-!
  ## §1 — The `composeField` per-arm `comp₁ ≤` step is REFUTED

  `FieldCounterexample` ships a machine-checked **reachable** chain
  `c : GenChain D Δ Γ .covariant a b` with `a = .adt "T" [] [A]`,
  `b = .cons "T" 0 [] [L] [.box L]`, and `c.comp₁ = 2`
  (`FieldCE.comp₁_c`, `FieldCE.c_reachable`).  This is exactly the
  ADT-crossing (`adt ≤ cons`, the `adtStruct` direction) that `composeField`
  collapses into a single unfold node.

  `composeField` applied to `c` must return a `SubtypeVT D Δ Γ .covariant a b`,
  i.e. `.covariant h` for some `h : SubtypeT D Δ Γ a b`.  `adt ≤ cons` is
  concluded by **exactly one** rule — `Subtype-Adt-Struct` — so `h` is an
  `adtStruct`, its header `adt "T" [] [A] ≤ adt "T" [] [L]` forces a
  `Subtype-Adt` descent into `A ≤ L` (a `Subtype-Cons-Adt`, the only rule for
  `cons ≤ adt`), whose field premise `m ≤ b` is again a `Subtype-Adt-Struct`.
  ⇒ **three distinct unfold nodes are forced**, so `h.comp₁ ≥ 3 > 2 = c.comp₁`
  for *every* `h`.  This module machine-checks the representative: `hout`, the
  canonical reconstruction `composeField`/`adtStructV` builds, has `comp₁ = 3`
  (`comp₁_hout`), and hence `¬ hout.comp₁ ≤ c.comp₁` (`composeField_comp₁_step_refuted`).
  The field-recursion IH is satisfied and irrelevant (the field reduces to
  `q : A ≤ L`, whose nodes are already counted in the header).

  The cause is exactly INV-F: the reconstructed top `adtStruct` node carries the
  composite's **true** left endpoint `a`, which is a genuinely new `DerivSkel`
  distinct from the chain's internal `adtStruct` node `u₂` (left endpoint `m`)
  — so it raises `DerivSkel.card`, not merely breaks `Subperm`.
-/

/-- `T`'s field type at type-argument `A` is `box A`. -/
theorem fieldTypes_T_A : (D.lookup "T").fieldTypes 0 [] [A] = [Value.box A] := by
  simp [DeclCtx.lookup, D, Tdecl, TypeDecl.fieldTypes, TypeDecl.ctor,
    Value.substDecl, TypeDecl.tyArg, A]

/-- The field premise the reconstruction is forced to carry: `box A ≤ box L`,
    via `Subtype-Box` over `q : A ≤ L`.  It carries `q`'s nodes `[uq, u₂]`. -/
def houtField : SubtypeT D Δ Γ (Value.box A) (Value.box L) := .box rfl rfl q

/-- **The canonical output `composeField` must produce on `c`** — a
    `Subtype-Adt-Struct` derivation of `a ≤ b`, the *only* rule that concludes
    `adt ≤ cons`.  Its header is `h₁ : a ≤ m` and its single field premise is
    `box A ≤ box L`. -/
def hout : SubtypeT D Δ Γ a b :=
  .adtStruct (T := "T") (αs := []) (τs := [A]) (αs' := []) (τs' := [L])
    (υs := [.box L]) (τf := [.box A]) 0 rfl rfl rfl h₁ fieldTypes_T_A rfl
    (fun k hk => match k, hk with
      | 0, _ => houtField
      | (_ + 1), hk => absurd hk (by simp))

/-- The fresh top `adtStruct` node of `hout`: left endpoint is `a`, **not** `m`. -/
def uout : DerivSkel :=
  .sub .adtStruct 0 a b
    [uh₁, .sub .box 0 (.box A) (.box L) [uq]]

theorem skel_hout : hout.skel = uout := rfl

theorem nodes_houtField : houtField.nodes = [uq, u₂] := by
  rw [SubtypeT.nodes]
  show (DerivSkel.sub .box 0 (.box A) (.box L) [q.skel]).nodes = _
  rw [DerivSkel.nodes_ordinary .box rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rw [← SubtypeT.nodes, nodes_q]

/-- The `box A ≤ box L` child node (as it sits inside `uout`) holds `[uq, u₂]`. -/
theorem hboxnode_nodes :
    (DerivSkel.sub .box 0 (.box A) (.box L) [uq]).nodes = [uq, u₂] := by
  rw [DerivSkel.nodes_ordinary .box rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact nodes_uq

/-- The header node `uh₁` holds `[uq, u₂]` (reuse of `FieldCE.nodes_h₁`). -/
theorem huh₁_nodes : uh₁.nodes = [uq, u₂] := by
  conv_lhs => rw [uh₁]
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, DerivSkel.nodes, nodes_uq]

/-- **`hout` holds three distinct nodes (with `uq`, `u₂` twice): `uout`, `uq`,
    `u₂`.** -/
theorem nodes_hout : hout.nodes = [uout, uq, u₂, uq, u₂] := by
  rw [SubtypeT.nodes, skel_hout]
  conv_lhs => rw [uout]
  rw [DerivSkel.nodes_unfold .adtStruct rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, huh₁_nodes, hboxnode_nodes]
  rfl

/-- `a ≠ m`: they differ in their sole type argument, `A` (a `cons`) vs `L`
    (an `adt`). -/
theorem a_ne_m : a ≠ m := by
  intro h; rw [a, m] at h
  rw [Value.adt.injEq] at h
  exact absurd h.2.2 (by simp [A, L])

theorem uout_ne_uq : uout ≠ uq := by
  intro h; rw [uout, uq] at h
  exact absurd (DerivSkel.sub.inj h).1 (by decide)

theorem uout_ne_u₂ : uout ≠ u₂ := by
  intro h; rw [uout, u₂] at h
  -- both `.adtStruct`; the fresh top node's left endpoint is `a`, `u₂`'s is `m`.
  exact a_ne_m (DerivSkel.sub.inj h).2.2.1

/-- **The reconstructed output has `comp₁ = 3`.** -/
theorem comp₁_hout :
    (GenChain.single (Gen.base (.covariant hout))).comp₁ = 3 := by
  rw [GenChain.comp₁]
  show DerivSkel.card ((SubtypeVT.covariant hout).nodes) = 3
  rw [SubtypeVT.nodes_covariant, nodes_hout, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by simp [uout_ne_uq, uout_ne_u₂]),
      List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_notMem (by simp [uq_ne_u₂]),
      List.dedup_cons_of_notMem (by simp)]
  simp

/-- ⛔⛔ **REFUTATION.**  There is a reachable chain `c` (`c.comp₁ = 2`) on which
    the reconstruction `composeField` performs necessarily produces an output of
    `comp₁ = 3`.  Since `composeField`'s output is a `SubtypeVT … a b` and the
    canonical (indeed forced) such derivation is `hout`, the per-arm step
    `(composeField output).comp₁ ≤ c.comp₁` is **false**: `3 ≤ 2` fails.

    The field-recursion IH is satisfied and irrelevant — the sole field premise
    `box A ≤ box L` reduces to `q : A ≤ L`, whose nodes are already counted in the
    header, so no recursive inflation is involved.  The `+1` is the reconstructed
    top `adtStruct` node alone. -/
theorem composeField_comp₁_step_refuted :
    c.comp₁ = 2 ∧
    (GenChain.single (Gen.base (.covariant hout))).comp₁ = 3 ∧
    ¬ (GenChain.single (Gen.base (.covariant hout))).comp₁ ≤ c.comp₁ := by
  refine ⟨comp₁_c, comp₁_hout, ?_⟩
  rw [comp₁_c, comp₁_hout]
  omega

/-! ## §2 — the `allBase` guard does NOT save `composeField`

`laneer2`'s re-pinned bound (`SpliceBounded` / `ComposeRecBounded` / the `₃`
form) guards node-conservation by `k.AllUses GenKinds.allBase`, on the (correct)
observation that ADT-unfolding off `allBase` mints fresh stamps.  But `allBase`
forbids only symbolic **blocks** (`subst`/`declSub`/`flip`/`both`); it does
**not** forbid a `Gen.base` derivation that crosses an ADT constructor.  The
counterexample chain `c` is `.cons (.base …) (.single (.base …))` — **every
element is `Gen.base`, so `c` IS `allBase`** — and it crosses `adt ≤ cons`.
Hence the guard fires (its hypothesis is satisfied) and the bound is still
violated. -/

/-- **`c` is `allBase`** — both elements are `Gen.base`
    (`Gen.Uses (.base _) = True`). -/
theorem c_allBase : c.AllUses GenKinds.allBase := ⟨trivial, trivial⟩

theorem card_covariant_hout : DerivSkel.card (SubtypeVT.covariant hout).nodes = 3 :=
  comp₁_hout

theorem card_c_nodes : DerivSkel.card c.nodes = 2 := comp₁_c

/-- ⛔⛔ **The `allBase`-guarded `card ≤` bound is REFUTED** — the first conjunct
    of `SpliceBounded` / `ComposeRecBounded` / `ForgetBackBudgetTotalOn₃`.  `c`
    satisfies the `AllUses GenKinds.allBase` guard, yet the forced output's
    node-cardinality (`3`) exceeds the chain's (`2`).  So the guarded subtype
    `{ out // c.AllUses allBase → card out.nodes ≤ card c.nodes ∧ … }` is **not
    inhabited by the (forced) reconstruction**, and — since every
    `out : SubtypeVT … a b` has `card ≥ 3` (only `Subtype-Adt-Struct` concludes
    `adt ≤ cons`, forcing three distinct unfold nodes) — is **uninhabited**.
    The `allBase` restriction does not rescue node/`card` conservation. -/
theorem guarded_card_bound_refuted :
    c.AllUses GenKinds.allBase ∧
    ¬ (DerivSkel.card (SubtypeVT.covariant hout).nodes ≤ DerivSkel.card c.nodes) := by
  refine ⟨c_allBase, ?_⟩
  rw [card_covariant_hout, card_c_nodes]
  omega

/-- ⭐ **(priority 3) The `card` rise is STAMP-INDEPENDENT — stamps COLLIDE, they do NOT
    accumulate.**  `uout` (the fresh top `adtStruct` node) and `u₂` (the chain's internal
    `adtStruct` node) carry the **same** birth stamp (`0`), yet are distinct — the extra node
    is forced by the composite's **endpoint** `a ≠ m` (`a_ne_m`), not by any fresh/global stamp.
    `SubtypeT.skel` is a pure function, so every stamp is deterministic in the derivation (there
    is no counter to accumulate; the `consAdtV`/`adtStructV` stamps in `composeField` are
    `hadt.npromo` / `hadt.npromo+1`, pure functions of the composed header).  ⇒ even **perfect**
    stamp collision does not conserve `card`: the node axis is unbounded for a **structural**
    reason (endpoints), independent of stamp policy.  So the `laneer2` walk's `hf`-card grows per
    composition regardless of whether stamps collide — the deterministic-stamp "hope" does not
    save it. -/
theorem card_rise_stamp_independent :
    (∃ st, uout = DerivSkel.sub .adtStruct st a b
              [uh₁, DerivSkel.sub .box 0 (.box A) (.box L) [uq]]
          ∧ u₂ = DerivSkel.sub .adtStruct st m b
              [skRefl m m, DerivSkel.sub .box 0 (.box L) (.box L) [skRefl L L]])
      ∧ uout ≠ u₂ :=
  ⟨⟨0, rfl, rfl⟩, uout_ne_u₂⟩


/-! ## §3 helpers + `∀ h` uninhabitedness -/

theorem unfold_self_mem {t : SubTag} (ht : t.isUnfold = true)
    {st : Nat} {x y : Value} {cs : List DerivSkel} :
    DerivSkel.sub t st x y cs ∈ (DerivSkel.sub t st x y cs).nodes := by
  rw [DerivSkel.nodes_unfold t ht]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_child_sub {t : SubTag} {st : Nat} {x y : Value}
    {cs : List DerivSkel} {child w : DerivSkel}
    (hc : child ∈ cs) (hw : w ∈ child.nodes) :
    w ∈ (DerivSkel.sub t st x y cs).nodes := by
  cases ht : t.isUnfold
  · rw [DerivSkel.nodes_ordinary t ht, List.mem_flatten]
    exact ⟨child.nodes, List.mem_map_of_mem hc, hw⟩
  · rw [DerivSkel.nodes_unfold t ht]
    exact List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨child.nodes, List.mem_map_of_mem hc, hw⟩)

theorem mem_child_subV {sv : SubVTag} {v : Variance} {x y : Value}
    {cs : List DerivSkel} {child w : DerivSkel}
    (hc : child ∈ cs) (hw : w ∈ child.nodes) :
    w ∈ (DerivSkel.subV sv v x y cs).nodes := by
  simp only [DerivSkel.nodes]
  exact List.mem_flatten.mpr ⟨child.nodes, List.mem_map_of_mem hc, hw⟩

theorem mb_node (hmb : SubtypeT D Δ Γ m b) :
    ∃ (st : Nat) (r : List DerivSkel), DerivSkel.sub .adtStruct st m b r ∈ hmb.nodes := by
  cases hmb
  case adtStruct => exact ⟨_, _, unfold_self_mem rfl⟩
  all_goals (exfalso; simp_all [m, b, A, L])

theorem AL_two_nodes (hd : SubtypeT D Δ Γ A L) :
    ∃ (st2 : Nat) (r2 : List DerivSkel) (st3 : Nat) (r3 : List DerivSkel),
      DerivSkel.sub .consAdt st2 A L r2 ∈ hd.nodes ∧
      DerivSkel.sub .adtStruct st3 m b r3 ∈ hd.nodes := by
  cases hd
  case consAdt s2 hn2 hft2 hlenυ2 hheader2 hf2 heqA heqL =>
    rw [show A = Value.cons "S" 0 [] [.lit .i32] [m] from rfl, Value.cons.injEq] at heqA
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heqA
    rw [show L = Value.adt "S" [] [.lit .i32] from rfl, Value.adt.injEq] at heqL
    obtain ⟨-, rfl, rfl⟩ := heqL
    rw [fieldTypes_S_lit] at hft2
    subst hft2
    obtain ⟨st3, r3, hN3⟩ := mb_node (hf2 0 (by simp))
    refine ⟨s2, _, st3, r3, unfold_self_mem rfl, ?_⟩
    refine mem_child_sub (child := (hf2 0 (by simp)).skel) ?_ hN3
    show (hf2 0 (by simp)).skel ∈ _
    simp [listUpTo]
  all_goals (exfalso; simp_all [A, L, m])

theorem vt_cov_nodes {x y : Value} (v : SubtypeVT D Δ Γ .covariant x y) :
    v.nodes = v.out_cov.nodes := by
  cases v with
  | covariant h => rw [SubtypeVT.nodes_covariant]; rfl

theorem mem_vt_of_mem_out_cov {x y : Value} (v : SubtypeVT D Δ Γ .covariant x y)
    {w : DerivSkel} (h : w ∈ v.out_cov.nodes) : w ∈ v.nodes := by
  rw [vt_cov_nodes v]; exact h

theorem header_nodes
    (hadt : SubtypeT D Δ Γ (Value.adt "T" [] [A]) (Value.adt "T" [] [L])) :
    ∃ (st2 : Nat) (r2 : List DerivSkel) (st3 : Nat) (r3 : List DerivSkel),
      DerivSkel.sub .consAdt st2 A L r2 ∈ hadt.nodes ∧
      DerivSkel.sub .adtStruct st3 m b r3 ∈ hadt.nodes := by
  cases hadt
  case adt hlenα hα hlenτ hτ heq0 heq1 =>
    rw [Value.adt.injEq] at heq0
    obtain ⟨rfl, rfl, rfl⟩ := heq0
    rw [Value.adt.injEq] at heq1
    obtain ⟨-, rfl, rfl⟩ := heq1
    have hp : (0 : Nat) < [A].length := Nat.lt_succ_self 0
    obtain ⟨st2, r2, st3, r3, h2, h3⟩ := AL_two_nodes ((hτ 0 hp).out_cov)
    exact ⟨st2, r2, st3, r3,
      mem_child_sub (child := (hτ 0 hp).skel) (by simp [listUpTo]) (mem_vt_of_mem_out_cov _ h2),
      mem_child_sub (child := (hτ 0 hp).skel) (by simp [listUpTo]) (mem_vt_of_mem_out_cov _ h3)⟩
  all_goals (exfalso; simp_all [A, L, m, b])

theorem card_ge_3 {x y z : DerivSkel} {l : List DerivSkel}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) : 3 ≤ DerivSkel.card l := by
  have hsub : [x, y, z] ⊆ l := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h <;> subst h <;> assumption
  have hcard : DerivSkel.card [x, y, z] = 3 := by
    rw [DerivSkel.card, List.dedup_cons_of_notMem (by simp [hxy, hxz]),
        List.dedup_cons_of_notMem (by simp [hyz])]
    simp
  calc (3 : Nat) = DerivSkel.card [x, y, z] := hcard.symm
    _ ≤ DerivSkel.card l := DerivSkel.card_le_card_of_subset hsub

theorem forced_ge_3 (h : SubtypeT D Δ Γ a b) : 3 ≤ DerivSkel.card h.nodes := by
  cases h
  case adtStruct s hcl hfteq hlenτf hadt hfields hva hvb =>
    rw [show a = Value.adt "T" [] [A] from rfl, Value.adt.injEq] at hva
    obtain ⟨rfl, rfl, rfl⟩ := hva
    rw [show b = Value.cons "T" 0 [] [L] [.box L] from rfl, Value.cons.injEq] at hvb
    obtain ⟨-, -, rfl, rfl, rfl⟩ := hvb
    obtain ⟨st2, r2, st3, r3, h2, h3⟩ := header_nodes hadt
    rw [SubtypeT.nodes]
    refine card_ge_3
      (x := DerivSkel.sub .adtStruct s a b
        (hadt.skel :: listUpTo _ (fun k hk => (hfields k hk).skel)))
      (y := DerivSkel.sub .consAdt st2 A L r2)
      (z := DerivSkel.sub .adtStruct st3 m b r3)
      ?_ ?_ ?_ (unfold_self_mem rfl)
      (mem_child_sub (child := hadt.skel) (by simp) h2)
      (mem_child_sub (child := hadt.skel) (by simp) h3)
    · intro heq; exact absurd (DerivSkel.sub.inj heq).1 (by decide)
    · intro heq; exact a_ne_m (DerivSkel.sub.inj heq).2.2.1
    · intro heq; exact absurd (DerivSkel.sub.inj heq).1 (by decide)
  all_goals (exfalso; simp_all [a, b, A, L, m])

/-! ## §3 — ⭐ the `∀ h` UNINHABITEDNESS: every `SubtypeVT … a b` has `card ≥ 3`

Mechanises what §1 argued: `adt ≤ cons` is concluded only by `Subtype-Adt-Struct`, whose
header forces a `Subtype-Adt` → `Subtype-Cons-Adt` (`A ≤ L`) → `Subtype-Adt-Struct` (`m ≤ b`)
spine — three distinct unfold nodes (`adtStruct(a)`, `consAdt(A)`, `adtStruct(m)`).  Each
lemma inverts its **own** local derivation, so the `listUpTo`-buried premises are never
inverted in place; node memberships are lifted up the spine via the child-navigation helpers.
⇒ the `card ≤ 2` codomain is genuinely **uninhabited** at `c`, not merely un-met by the
forced reconstruction. -/

theorem forced_covariant_ge_3 (out : SubtypeVT D Δ Γ .covariant a b) :
    3 ≤ DerivSkel.card out.nodes := by
  rw [vt_cov_nodes out]; exact forced_ge_3 out.out_cov

/-- ⛔⛔⛔ **The strengthened `card ≤` codomain is UNINHABITED on the reachable `allBase`
    chain `c`.**  `c` satisfies the `AllUses allBase` guard, and **every** covariant output
    over `a ≤ b` has `card ≥ 3 > 2 = c.comp₁`.  So neither `ComposeRecBounded`, `SpliceBounded`,
    nor the `₃` node conjunct can be inhabited/supplied — the node axis of GC-recursion
    conservation is dead, `allBase` guard and all. -/
theorem guarded_codomain_uninhabited :
    c.AllUses GenKinds.allBase ∧
    ∀ (out : SubtypeVT D Δ Γ .covariant a b),
      ¬ (DerivSkel.card out.nodes ≤ DerivSkel.card c.nodes) := by
  refine ⟨c_allBase, fun out => ?_⟩
  rw [card_c_nodes]
  have := forced_covariant_ge_3 out
  omega

/-! ## §4 — SINGLE-element chains do NOT inflate; the refutation needs length ≥ 2

A single-element base chain's `comp₁`/`mass` **equal** its element derivation's `card`/`size`
(both `rfl`).  Since `composeFuel` on a length-1 chain is the identity (nothing to compose), its
output IS that element, so `out.comp₁ = c.comp₁` and `out.size = c.mass` — the bounds hold with
**equality**, even when the element crosses an ADT.  The §1/§2 inflation (`card 2 → 3`) was an
artefact of the **2-element** chain's cross-element node-sharing: `c.comp₁ = 2` (`comp₁_c`)
*under-counts* because the two elements share `u₂` (dedup), while `composeField` combines them into
`hout` (`card 3`).  A single element has no cross-element sharing to under-count.

⚠ **This does NOT by itself rescue `hT`:** the splice calls `gcRec` on
`k = ccw.append (.cons gate pc.reverse)` (`ForgetBack.lean:1387`) — an **append of non-empty
chains, hence length ≥ 2** — regardless of whether the consumer feeds a single `g`.  So the safety
below applies to `gcRec`'s argument only when that argument is single/non-ADT-crossing; the danger
is a **multi-element ADT-crossing** spliced `k`. -/

theorem single_base_comp₁ {p : Variance} {x y : Value} (h : SubtypeVT D Δ Γ p x y) :
    (GenChain.single (Gen.base h)).comp₁ = DerivSkel.card h.nodes := rfl

theorem single_base_mass {p : Variance} {x y : Value} (h : SubtypeVT D Δ Γ p x y) :
    (GenChain.single (Gen.base h)).mass = h.size := rfl

/-- ⭐ **On a single ADT-crossing base, both bounds hold with EQUALITY.**  The single-element chain
    wrapping the forced `adtStruct` output `hout` has `comp₁ = 3 = card hout.nodes` and
    `mass = (covariant hout).size`, so `out.comp₁ ≤ c.comp₁` and `out.size ≤ c.mass` are
    `3 ≤ 3` and `size ≤ size` — no inflation. -/
theorem single_hout_bounds_hold :
    DerivSkel.card (SubtypeVT.covariant hout).nodes
      ≤ (GenChain.single (Gen.base (SubtypeVT.covariant hout))).comp₁ ∧
    (SubtypeVT.covariant hout).size
      ≤ (GenChain.single (Gen.base (SubtypeVT.covariant hout))).mass := by
  refine ⟨?_, ?_⟩
  · rw [comp₁_hout]; exact le_of_eq card_covariant_hout
  · exact le_of_eq (single_base_mass (SubtypeVT.covariant hout)).symm

/-! ## §5 — ⛔⛔ THE COUNTEREXAMPLE CHAIN `c` IS NOT `Fresh` — the refutation targets the wrong domain

`GenChain.Fresh c := c.stamps.Nodup` (INV-F, `SubtypeTNodes.lean:1434`).  `c.nodes = [uq, u₂, u₂]`
with **every stamp `0`** (`uq`/`u₂` are `.sub _ 0 …`), so `c.stamps = [0,0,0]` — **NOT `Nodup`**.
⇒ `c` is `Reachable` (`FieldCE.c_reachable`) but **NOT `Fresh`**.

⚠⚠ **`SpliceBounded` (`ForgetTotalBudget.lean:324`, `hF : k.Fresh`) and `ComposeRecBounded`
(`:308`, `c'.Fresh →`) only assert the node/size bound for `Fresh` `k`.**  So §1–§4's refutation —
which uses this non-`Fresh` `c` — does **NOT** refute them: it exhibits a chain **outside the
bound's domain**.  The `card 2 → 3` inflation was driven by the dedup **under-count** `c.comp₁ = 2`
(the two `u₂` occurrences collapse because they share stamp `0`); on a `Fresh` chain the stamps are
**distinct**, the two occurrences do **not** collapse, `c.comp₁` counts them separately, and the
under-count that powered the refutation **disappears**.  This is exactly the INV-F freshness the
stamped-node design (`Scratch/StampedFreshness.lean`) exists to provide. -/

theorem c_stamps : c.stamps = [0, 0, 0] := by
  show DerivSkel.stamps c.nodes = _
  rw [nodes_c]
  simp only [DerivSkel.stamps, List.map_cons, List.map_nil]
  rfl

/-- ⛔ **`c` is NOT `Fresh`** (INV-F violated: stamp `0` thrice).  ⇒ `c` lies outside the domain of
    `SpliceBounded`/`ComposeRecBounded`, which guard on `k.Fresh`.  The §1–§4 refutation does not
    apply to the `Fresh`-guarded bound. -/
theorem c_not_fresh : ¬ c.Fresh := by
  rw [GenChain.Fresh, c_stamps]; decide

theorem c_nodes_length : c.nodes.length = 3 := by rw [nodes_c]; rfl

/-- ⭐⭐ **On the Fresh domain the counterexample TIES — the overflow was PURELY the non-Fresh
    under-count.**  A `Fresh` chain has `comp₁ = card = length` (`dedup = id` when `Nodup`), so a
    `Fresh` variant of `c` has `comp₁ = c.nodes.length = 3`, which the forced output's `comp₁ = 3`
    meets with **equality**.  The refutation's gap (`3 > c.comp₁ = 2`) was exactly the ONE collapsed
    duplicate (`length 3 − card 2`, the two `u₂` occurrences sharing stamp `0`); distinct stamps
    remove it and the bound ties.  ⇒ this witness does **not** overflow on the domain the splice
    actually uses. -/
theorem output_ties_on_fresh :
    (GenChain.single (Gen.base (SubtypeVT.covariant hout))).comp₁ ≤ c.nodes.length := by
  rw [comp₁_hout, c_nodes_length]

#print axioms output_ties_on_fresh
#print axioms c_not_fresh

/-! ## §6 — splice-`k` freshness IS provable: the offset-range principle (TASK 16)

The `hT` freshness obligation is **not** `npromo` strict-monotonicity — it is the `stampAt`
**offset-range** scheme, already proven at the entry (`GenChain.entry_fresh`,
`SubtypeTNodes.lean:1468`) and preserved by every `Subperm` descent (`Fresh.of_subperm`).
`FrozenGC.splice?`'s `dite` demands `k.Fresh` of `k = ccw.append (.cons gate pc)`
(`forgetMutBorrow`, `ForgetBack.lean:1387`), a three-piece append of *different provenance*:
`ccw`, `pc` are `Sublist`s of the chain `c`; `gate = hend.1` is a `Sublist` of the transported
`hf` (`ForgettableT.descMutBorrow` types **both** its outputs as `_.nodes.Sublist h.nodes`,
`Step/Forget.lean:171+`).  The tool `GenChain.Fresh.append` (`InvSplit.lean:308`) needs stamp
**disjointness** of the pieces.

⭐ **The entry supplies exactly that, arithmetically.**  `Subtype.trans_of_compose`
(`SubtypeTTrans.lean:83`) stamps the chain `h₀.stampAt 0`/`h₁.stampAt h₀.npromo` and the
forgettability `hf.stampAt h.npromo` (`SubtypeTTrans.lean:100-101`), so `c`'s stamps land in
`[0, N)` and `hf`'s in `[N, …)` with `N = c`'s promotion count — **disjoint ranges**
(`stamps_stampAt = rng n npromo`, `SubtypeTNodes.lean:1386`; `mem_rng`, `:1069`).  `Sublist`
transports both bounds, so `ccw`/`pc` stay `< N` and `gate` stays `≥ N`, and the pieces are
disjoint.  gcRec outputs never re-enter a deeper call's `c` or `hf` (they are *returned*), so
the ranges are never contaminated — the supervisor's "`hf`-accumulation at depth" fear does
not bite.  The reusable core of that argument, machine-checked on the real `GenChain` type: -/

theorem splice_fresh_of_range_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b d : Value}
    (c : GenChain D Δ Γ p a b) (c' : GenChain D Δ Γ p b d)
    (hc : c.Fresh) (hc' : c'.Fresh) (N : Nat)
    (hlo : ∀ s ∈ c.stamps, s < N) (hhi : ∀ s ∈ c'.stamps, N ≤ s) :
    (c.append c').Fresh :=
  InvSplit.GenChain.Fresh.append c c' hc hc' fun s hs s' hs' => by
    have h1 := hlo s hs; have h2 := hhi s' hs'; omega

/-- A `Sublist` of the nodes keeps every stamp under the same range ceiling — the transport
    that carries `c`'s `[0,N)` bound onto its `ccw`/`pc` sub-chains. -/
theorem stamps_lt_of_sublist {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} (hsub : c'.nodes.Sublist c.nodes) {N : Nat}
    (hlo : ∀ s ∈ c.stamps, s < N) : ∀ s ∈ c'.stamps, s < N :=
  fun s hs => hlo s (by
    simp only [GenChain.stamps] at hs ⊢
    exact (List.Sublist.map DerivSkel.stamp hsub).mem hs)

/-- The dual lower-bound transport, for the `gate`/`hf`-side pieces (stamps `≥ N`). -/
theorem stamps_ge_of_sublist {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} (hsub : c'.nodes.Sublist c.nodes) {N : Nat}
    (hhi : ∀ s ∈ c.stamps, N ≤ s) : ∀ s ∈ c'.stamps, N ≤ s :=
  fun s hs => hhi s (by
    simp only [GenChain.stamps] at hs ⊢
    exact (List.Sublist.map DerivSkel.stamp hsub).mem hs)

/-- **The `stampAt` range ceiling**: after `h.stampAt n`, every stamp is `< n + h.npromo`.
    This is what pins `ccw`/`pc ⊂ c = _.stampAt 0` below `N`, and `gate ⊂ hf = _.stampAt N`
    at or above `N`. -/
theorem stamps_stampAt_lt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (h : SubtypeVT D Δ Γ p a b) (n : Nat) :
    ∀ s ∈ DerivSkel.stamps (h.stampAt n).nodes, s < n + h.npromo := by
  intro s hs
  rw [h.stamps_stampAt n] at hs
  exact (mem_rng hs).2

theorem stamps_stampAt_ge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (h : SubtypeVT D Δ Γ p a b) (n : Nat) :
    ∀ s ∈ DerivSkel.stamps (h.stampAt n).nodes, n ≤ s := by
  intro s hs
  rw [h.stamps_stampAt n] at hs
  exact (mem_rng hs).1

#print axioms splice_fresh_of_range_split
#print axioms stamps_lt_of_sublist
#print axioms stamps_stampAt_lt

/-! ## §7 — THE DECLINE-SET FORK: the borrow-mirror survivors ARE SERVED

`subtype-trans residue 3000 6 …` (the executable model's `composeFuel` fall-through
enumerator, `subtype-trans/src/shapes.rs:2130`) reports exactly **one** family in which
`AllElemView`, `NoStrandedIntro` and `NoStrandedElim` all hold and no arm fires:

    W3a. ⛔ counterexample shape: shrBorrowDeadRight+shrBorrow @ cov      (37 of 1 122 055)

⛔ **It is a MODEL DEFECT, not a Lean gap.**  `SubtypeT.pairContract?`
(`Step/Loans.lean:3036`) has exactly two rows and this is the first of them; the model's
`Ctx::peel_middle_loan` (`subtype-trans/src/step.rs:279`) implements only the *block* row
(`Gen.contractShrBlk?`) and the base×base **cancellation** row (`is_right_intro` ×
`is_left_elim`), so both base×base **contraction** rows are missing from it.

The two theorems below machine-check the Lean side, for **arbitrary** premises — no
witness construction is needed, because the contraction's guard reads nothing but the two
rules.  Together with `Gen.pairContractBlk?_isSome_of_pairContract?`
(`Step/BlockCancel.lean:142`) and `GenChain.asLoanCancelBlk?`'s `.cons g (.single h)` arm
they say: **arm 18, `composeLoanCancel`, fires on both borrow-mirror shapes.**
⛔ RETIRED — "arm **18**": `composeLoanCancel` is arm **19** since
`composeMutLoanRightInv` was inserted at position 18.  The claim is about the arm, not
its index, so only the number is wrong. -/

/-- **Row 1 of the borrow mirror fires**: `Subtype-SharedBorrow-Dead-Right` followed by
    the matching `Subtype-SharedBorrow` congruence contracts. -/
theorem shrBorrowMirror_pairContract_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {a m b : Value} (hwa : a.WellFormed D Δ)
    {α β : Option Lifetime} {τ τ' : Value}
    (hv : m = .shrBorrow α τ) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ))
    (hw' : b = .shrBorrow β τ') (hle : LftGe Γ α β)
    (hss : SharedSubtype D Δ Γ τ τ') :
    (SubtypeT.pairContract? hD hwa
      (SubtypeT.shrBorrowDeadRight hv hd hfg hc)
      (SubtypeT.shrBorrow hv hw' hle hss)).isSome = true := by
  subst hv
  rfl

/-- **Row 2 of the borrow mirror fires**: `Subtype-MutableBorrow-Dead-Right` followed by
    the matching `Subtype-MutableBorrow` congruence contracts. -/
theorem mutBorrowMirror_pairContract_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {a m b : Value} (hwa : a.WellFormed D Δ)
    {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value}
    (hv : m = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false a) (hpc : Compat D τ_p τ_c)
    (hc : Compat D a (.mutBorrow α τ_p τ_c))
    (hw' : b = .mutBorrow β τ'_p τ'_c) (hge : LftGe Γ α β)
    (hp : SubtypeT D Δ Γ τ'_p τ_p) (hcc : SubtypeT D Δ Γ τ_c τ'_c) :
    (SubtypeT.pairContract? hD hwa
      (SubtypeT.mutBorrowDeadRight hv hd hfg hpc hc)
      (SubtypeT.mutBorrow hv hw' hge hp hcc)).isSome = true := by
  subst hv
  rfl

#print axioms shrBorrowMirror_pairContract_isSome
#print axioms mutBorrowMirror_pairContract_isSome
end CompFeasibility
end BorrowCheck.BC





