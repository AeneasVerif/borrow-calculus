import BorrowCheck.BC.Proofs.Transitivity.Scratch.WallDispatch
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvContractRow —
  ⭐⭐ **The missing `(comparison, gate)` contraction row, built.**  `laneInv`.

  ⛔ **UNREGISTERED WORKING MODULE** (freeze discipline: the registered modules
  stay frozen; this one carries the prototype and the consolidated audit).

  `SubtypeT.pairContract?` has exactly two rows, both `(gate, congruence)`:
  `shrBorrowDeadRight ; shrBorrow` and `mutBorrowDeadRight ; mutBorrow`.  The
  mirror order `(congruence, gate)` has **no row in either orientation**, and
  `laneH4` ENTRY 17/49 recorded it as **unsound**:

  > *"`shrBorrowDeadRight` needs `ForgettableT v₀` at the pair's left endpoint;
  > from `a ≤ m` plus `ForgettableT m` you cannot get `ForgettableT a`."*

  ⛔ **That is false for the SHARED kind.**  In the `(shrBorrow,
  shrBorrowDeadRight)` row the left endpoint is *literally* `.shrBorrow α τ` —
  it is the congruence's own left index — and `ForgettableT.shrBorrow` is a
  **nullary** constructor.  Nothing is transported backwards.

  §1 builds the row.  §2 shows the row makes **both** directions of `ceChain2`
  contract, which is what `WallDispatch.pairContractInv` needs.

  No `sorry`, no `axiom`, no `native_decide`.  (audit regenerated)
-/

namespace BorrowCheck.BC
namespace InvContractRow

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the row -/

/-- ⭐⭐ **The missing `(comparison, gate)` row of `SubtypeT.pairContract?`,
    shared kind.**  A shared-borrow *congruence* followed by a dead-right shared
    borrow *gate*, collapsed to one gate at the pair's outer endpoints.

    * `ForgettableT D Δ Γ false a` — **free**: `a = .shrBorrow α τ` and
      `ForgettableT.shrBorrow` has no premises.  ⭐ This is the premise
      `laneH4` believed had to be transported backwards.
    * `LftDead Γ γ` — the gate's own, verbatim (the right endpoint is unchanged).
    * `Compat D a b` — `Compat.trans` of the congruence's `Compat D a m` with
      the gate's `Compat D m b`.
    * measure: `size` is `2 < 1 + (1 + hf.size)`, which needs only
      `0 < hf.size`; `npromo` is `0 ≤ _`; `nelem` is `[] ⊑ []`. -/
noncomputable def shrCmpGateRow {a m b : Value} {α β γ : Option Lifetime}
    {τ τ' σ : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .shrBorrow α τ) (hv' : m = .shrBorrow β τ')
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hw : b = .shrBorrow γ σ) (hd : LftDead Γ γ)
    (hf : ForgettableT D Δ Γ false m) (hc : Compat D m (.shrBorrow γ σ)) :
    SubtypeT.PairContract D Δ Γ a b
      (SubtypeT.shrBorrow hv hv' hle hss).npromo
      (SubtypeT.shrBorrowDeadRight hw hd hf hc).npromo
      (SubtypeT.shrBorrow hv hv' hle hss).size
      (SubtypeT.shrBorrowDeadRight hw hd hf hc).size
      (SubtypeT.shrBorrow hv hv' hle hss).nodes
      (SubtypeT.shrBorrowDeadRight hw hd hf hc).nodes := by
  have hca : Compat D a m :=
    Subtype.toCompat hD (SubtypeT.shrBorrow hv hv' hle hss).toProp hwa
  have hfp : 0 < hf.size := by
    cases hf <;> simp only [ForgettableT.size] <;> omega
  refine ⟨SubtypeT.shrBorrowDeadRight hw hd (ForgettableT.shrBorrow hv)
      (Compat.trans hca hc), ?_, ?_, ?_⟩
  · simp only [SubtypeT.npromo, ForgettableT.npromo]
    omega
  · simp only [SubtypeT.size, ForgettableT.size]
    omega
  · simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.skel,
      DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl,
      DerivSkel.nodes_ordinary .shrBorrow rfl, DerivSkel.nodes,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact List.Sublist.refl _

/-- The new row as an `Option`-valued dispatcher: `some` exactly on
    `(shrBorrow, shrBorrowDeadRight)`, `none` on every other pair. -/
noncomputable def shrCmpGate? {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairContract D Δ Γ a b hg.npromo hh.npromo hg.size hh.size
      hg.nodes hh.nodes) := by
  cases hg with
  | shrBorrow hv hv' hle hss =>
      cases hh with
      | shrBorrowDeadRight hw hd hf hc =>
          exact some (shrCmpGateRow hD hwa hv hv' hle hss hw hd hf hc)
      | _ => exact none
  | _ => exact none

/-! ## §2 — the widened `SubtypeT.pairContract?`

⭐ **Strictly additive.**  The new row is reached only where the shipped
definition already answered `none`, so every existing *positive* fact about
`SubtypeT.pairContract?` survives verbatim, and the only negatives that can die
are those about a `(shrBorrow, shrBorrowDeadRight)` pair. -/

/-- **`SubtypeT.pairContract?` widened by the `(comparison, gate)` row.** -/
noncomputable def pairContractW? {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairContract D Δ Γ a b hg.npromo hh.npromo hg.size hh.size
      hg.nodes hh.nodes) :=
  (SubtypeT.pairContract? hD hwa hg hh).orElse
    (fun _ => shrCmpGate? hD hwa hg hh)

/-- ⭐ **Conservativity, half 1**: wherever the shipped row fires, the widened
    one returns exactly the same thing. -/
theorem pairContractW?_eq_of_isSome {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b)
    (h : (SubtypeT.pairContract? hD hwa hg hh).isSome = true) :
    pairContractW? hD hwa hg hh = SubtypeT.pairContract? hD hwa hg hh := by
  unfold pairContractW?
  cases hc : SubtypeT.pairContract? hD hwa hg hh with
  | some _ => rfl
  | none => rw [hc] at h; exact absurd h (by simp)

/-- ⭐ **Conservativity, half 2**: the widened definition still declines on any
    pair whose LEFT element is not a shared-borrow congruence and which the
    shipped definition declined. -/
theorem pairContractW?_eq_of_none {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b)
    (h₀ : SubtypeT.pairContract? hD hwa hg hh = none)
    (h₁ : shrCmpGate? hD hwa hg hh = none) :
    pairContractW? hD hwa hg hh = none := by
  unfold pairContractW?; rw [h₀]; exact h₁

/-! ## §3 — the invariant lift, on the widened row

`WallDispatch.pairContractInv` verbatim, with `SubtypeT.pairContract?` replaced
by `pairContractW?`.  Nothing else changes — which is the point: the *gluing* was
never the problem. -/

/-- **The `invariant` branch body.**  Forward pair `g₀ ; h₀`, backward pair
    `h₁ ; g₁` read swapped, glued by `SubtypeVT.invariant`. -/
noncomputable def pairContractInvW {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (g₁ : SubtypeT D Δ Γ m a)
    (h₀ : SubtypeT D Δ Γ m b) (h₁ : SubtypeT D Δ Γ b m) :
    Option (SubtypeVT.PairContract D Δ Γ .invariant a b
      (SubtypeVT.invariant g₀ g₁).npromo (SubtypeVT.invariant h₀ h₁).npromo
      (SubtypeVT.invariant g₀ g₁).size (SubtypeVT.invariant h₀ h₁).size
      (SubtypeVT.invariant g₀ g₁).nodes (SubtypeVT.invariant h₀ h₁).nodes) :=
  match pairContractW? hD hwa g₀ h₀,
      pairContractW? hD
        ((Subtype.wellFormed_iff hD h₀.toProp).mp
          ((Subtype.wellFormed_iff hD g₀.toProp).mp hwa)) h₁ g₁ with
  | some r₀, some r₁ =>
      some ⟨.invariant r₀.elem r₁.elem,
        by
          have e₀ := r₀.hnpromo
          have e₁ := r₁.hnpromo
          simp only [SubtypeVT.npromo] at *
          omega,
        by
          have e₀ := r₀.hsize
          have e₁ := r₁.hsize
          simp only [SubtypeVT.size] at *
          omega,
        by
          rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant,
            SubtypeVT.nodes_invariant, ← List.append_assoc]
          exact append_sublist_append
            (r₀.nelem.trans ((g₀.nodes.sublist_append_left g₁.nodes).trans
              ((g₀.nodes ++ g₁.nodes).sublist_append_left h₀.nodes)))
            r₁.nelem⟩
  | _, _ => none

#print axioms shrCmpGateRow
#print axioms shrCmpGate?
#print axioms pairContractW?
#print axioms pairContractW?_eq_of_isSome
#print axioms pairContractW?_eq_of_none
#print axioms pairContractInvW

/-! ## §4 — ⭐⭐⭐ `ceChain2` IS SERVED: **both directions contract**

`InvGatedServe.ceChain2 = [shrHeadVt, shrGateVt]` with
`shrHeadVt = .invariant shrBorrow shrBorrow` (the comparison) and
`shrGateVt = .invariant shrBorrowDeadRight shrBorrowDeadRight` (the gate).

* its `a→b` half is `(shrBorrow, shrBorrowDeadRight)` — ⭐ **the new row**;
* its `b→a` half, read swapped, is `(shrBorrowDeadRight, shrBorrow)` — the
  shipped row.

⇒ `pairContractInvW` fires, and `laneH4`'s `ce2_fwd_pair_does_not_contract`
becomes false — which is exactly the intended death. -/

open InvGatedServe BotReach

/-- ⭐⭐ **THE HEADLINE.**  The forward half of `ceChain2` — which
    `InvGatedFamily.ce2_fwd_pair_does_not_contract` proves the shipped
    definition declines — **contracts** under the widened row. -/
theorem ce2_fwd_pair_contracts_W (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (pairContractW? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))).isSome = true := by
  rfl

/-- …and the backward half still contracts, by the shipped row, unchanged. -/
theorem ce2_bwd_pair_contracts_W (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (pairContractW? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))).isSome = true := by
  rfl

/-- ⭐⭐⭐ **THE INVARIANT CONTRACTION FIRES ON `ceChain2`.**  Both directions
    succeed *and* both contract, so the packaging is honest: `.invariant e₀ e₁`
    with `e₀` and `e₁` two genuine derivations, neither invented. -/
theorem ce2_pairContractInvW_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (pairContractInvW (Γ := Γ) hD hwa
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))).isSome = true := by
  rfl

#print axioms ce2_fwd_pair_contracts_W
#print axioms ce2_bwd_pair_contracts_W
#print axioms ce2_pairContractInvW_isSome

/-! ## §5 — ⭐⭐⭐ THE ROW IS AN INSTANCE OF A **MUCH WIDER FREE FAMILY**

The `(shrBorrow, shrBorrowDeadRight)` row of §1 works for one reason only:
**`ForgettableT D Δ Γ false a` was available at the pair's LEFT endpoint.**
That is the *whole* obstruction `laneH4` named, and it is available far more
often than at a shared-borrow congruence:

| left element `hg : a → m` | why `ForgettableT … a` | note |
|---|---|---|
| `shrBorrow` congruence | `a = .shrBorrow α τ`, `ForgettableT.shrBorrow` is nullary | §1 |
| `bot` **gate** | it *carries* `ForgettableT … a` as its own premise | ⭐ free |
| `shrBorrowDeadRight` **gate** | ditto | ⭐ free |
| `mutBorrowDeadRight` **gate** | ditto | ⭐ free |

and the *right* element only has to be a **forget gate**, because all three gate
rules are "jump to an arbitrary right-hand shape given `ForgettableT` at the
left" — their right-hand data is reused verbatim.

⇒ ⭐⭐ **`(left-supplies-Forgettable, gate)` is a free row family: 4 × 3 = 12
cells, of which the shipped definition serves 0.** -/

/-- The left element hands over a `ForgettableT` at `a`, within its own
    measure. -/
structure LeftForget (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a : Value)
    (ng sg : Nat) (dg : List DerivSkel) : Type where
  /-- the forgettability of the pair's left endpoint -/
  hf : ForgettableT D Δ Γ false a
  hnp : hf.npromo ≤ ng
  hsz : hf.size ≤ sg
  hnd : hf.nodes.Sublist dg

/-- ⭐ Which left elements supply one. -/
noncomputable def leftForget? {a m : Value} (hg : SubtypeT D Δ Γ a m) :
    Option (LeftForget D Δ Γ a hg.npromo hg.size hg.nodes) := by
  cases hg with
  | shrBorrow hv hv' hle hss =>
      exact some ⟨ForgettableT.shrBorrow hv, by
        simp only [SubtypeT.npromo, ForgettableT.npromo]; omega, by
        simp only [SubtypeT.size, ForgettableT.size]; omega, by
        simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
          ForgettableT.skel, DerivSkel.nodes, List.map_nil, List.flatten_nil]
        exact List.nil_sublist _⟩
  | bot hv hw hf hc =>
      subst hv
      exact some ⟨hf, by simp only [SubtypeT.npromo]; omega, by
        simp only [SubtypeT.size]; omega, by
        simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
          DerivSkel.nodes_ordinary .bot rfl, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        exact List.Sublist.refl _⟩
  | shrBorrowDeadRight hw hd hf hc =>
      exact some ⟨hf, by simp only [SubtypeT.npromo]; omega, by
        simp only [SubtypeT.size]; omega, by
        simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
          DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        exact List.Sublist.refl _⟩
  | mutBorrowDeadRight hw hd hf hpc hc =>
      exact some ⟨hf, by simp only [SubtypeT.npromo]; omega, by
        simp only [SubtypeT.size]; omega, by
        simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
          DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        exact List.Sublist.refl _⟩
  | _ => exact none

#print axioms LeftForget
#print axioms leftForget?

/-- ⭐⭐ **Replay the right element's forget gate at the pair's LEFT endpoint.**
    All three gate rules keep their entire right-hand payload (`LftDead`, the
    borrow's own `Compat`, the `.bot` witness) verbatim; only the
    `ForgettableT` premise moves, and `LeftForget` has already supplied it.
    `Compat` is closed under `trans` and `symm`, so the endpoint compatibility
    is free. -/
noncomputable def replayGate? {a m b : Value} {ng sg : Nat}
    {dg : List DerivSkel} (hca : Compat D a m)
    (lf : LeftForget D Δ Γ a ng sg dg) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairContract D Δ Γ a b ng hh.npromo sg hh.size dg
      hh.nodes) := by
  cases hh with
  | shrBorrowDeadRight hw hd hf hc =>
      have hfp : 0 < hf.size := by
        cases hf <;> simp only [ForgettableT.size] <;> omega
      exact some ⟨.shrBorrowDeadRight hw hd lf.hf (Compat.trans hca hc),
        by simpa only [SubtypeT.npromo] using Nat.le_add_right_of_le lf.hnp,
        by simp only [SubtypeT.size]; have := lf.hsz; omega,
        by simpa only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
            DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, List.map_cons,
            List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil] using lf.hnd⟩
  | mutBorrowDeadRight hw hd hf hpc hc =>
      have hfp : 0 < hf.size := by
        cases hf <;> simp only [ForgettableT.size] <;> omega
      exact some ⟨.mutBorrowDeadRight hw hd lf.hf hpc (Compat.trans hca hc),
        by simpa only [SubtypeT.npromo] using Nat.le_add_right_of_le lf.hnp,
        by simp only [SubtypeT.size]; have := lf.hsz; omega,
        by simpa only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
            DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl, List.map_cons,
            List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil] using lf.hnd⟩
  | bot hv hw hf hc =>
      subst hv
      have hfp : 0 < hf.size := by
        cases hf <;> simp only [ForgettableT.size] <;> omega
      exact some ⟨.bot rfl hw lf.hf (Compat.trans hc hca.symm),
        by simpa only [SubtypeT.npromo] using Nat.le_add_right_of_le lf.hnp,
        by simp only [SubtypeT.size]; have := lf.hsz; omega,
        by simpa only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
            DerivSkel.nodes_ordinary .bot rfl, List.map_cons,
            List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil] using lf.hnd⟩
  | _ => exact none

#print axioms replayGate?

/-! ## §6 — the full widened definition, and `ceChain2` under it -/

/-- ⭐⭐⭐ **THE NEW ROW FAMILY**: the left element supplies `ForgettableT` at
    `a`, the right element is a forget gate.  **12 cells** (4 left sources × 3
    gate targets), of which the shipped `SubtypeT.pairContract?` serves **0**. -/
noncomputable def gateReplayRow? {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairContract D Δ Γ a b hg.npromo hh.npromo hg.size hh.size
      hg.nodes hh.nodes) :=
  (leftForget? hg).bind
    (fun lf => replayGate? (Subtype.toCompat hD hg.toProp hwa) lf hh)

/-- **`SubtypeT.pairContract?` widened by the whole family.**  ⭐ Strictly
    additive: the new family is consulted only where the shipped definition
    already answered `none`. -/
noncomputable def pairContractG? {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairContract D Δ Γ a b hg.npromo hh.npromo hg.size hh.size
      hg.nodes hh.nodes) :=
  (SubtypeT.pairContract? hD hwa hg hh).orElse
    (fun _ => gateReplayRow? hD hwa hg hh)

/-- **The invariant branch, on the fully widened row set.** -/
noncomputable def pairContractInvG {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (g₁ : SubtypeT D Δ Γ m a)
    (h₀ : SubtypeT D Δ Γ m b) (h₁ : SubtypeT D Δ Γ b m) :
    Option (SubtypeVT.PairContract D Δ Γ .invariant a b
      (SubtypeVT.invariant g₀ g₁).npromo (SubtypeVT.invariant h₀ h₁).npromo
      (SubtypeVT.invariant g₀ g₁).size (SubtypeVT.invariant h₀ h₁).size
      (SubtypeVT.invariant g₀ g₁).nodes (SubtypeVT.invariant h₀ h₁).nodes) :=
  match pairContractG? hD hwa g₀ h₀,
      pairContractG? hD
        ((Subtype.wellFormed_iff hD h₀.toProp).mp
          ((Subtype.wellFormed_iff hD g₀.toProp).mp hwa)) h₁ g₁ with
  | some r₀, some r₁ =>
      some ⟨.invariant r₀.elem r₁.elem,
        by
          have e₀ := r₀.hnpromo
          have e₁ := r₁.hnpromo
          simp only [SubtypeVT.npromo] at *
          omega,
        by
          have e₀ := r₀.hsize
          have e₁ := r₁.hsize
          simp only [SubtypeVT.size] at *
          omega,
        by
          rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant,
            SubtypeVT.nodes_invariant, ← List.append_assoc]
          exact append_sublist_append
            (r₀.nelem.trans ((g₀.nodes.sublist_append_left g₁.nodes).trans
              ((g₀.nodes ++ g₁.nodes).sublist_append_left h₀.nodes)))
            r₁.nelem⟩
  | _, _ => none

/-- ⭐⭐⭐ `ceChain2` is served by the fully widened branch too. -/
theorem ce2_pairContractInvG_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (pairContractInvG (Γ := Γ) hD hwa
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))).isSome = true := by
  rfl

/-- ⭐ **`(gate, gate)` contracts too** — a `bot` gate followed by a dead-right
    shared-borrow gate.  This cell is in **no** orientation of the shipped
    definition, at any polarity, and it is free. -/
theorem gateGate_contracts (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (pairContractG? (Γ := Γ) hD hwa
      (SubtypeT.bot (v₀ := .shrBorrow none Z) (v₁ := Value.bot (.shrBorrow none Z))
        rfl rfl (ForgettableT.shrBorrow rfl) (Compat.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := Value.bot (.shrBorrow none Z))
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.bot rfl)
        (Compat.bot rfl (Compat.refl rfl)))).isSome = true := by
  rfl

/-- ⛔ **CANARY, in the negative direction**: a covariant `(mutLoanRight,
    mutLoan)` pair — `ChainCombination.gateThenCompare_pairContract_none`'s
    shape — **still declines**, because `mutLoan` is not a forget gate.  This is
    the Group-2 over-widening test, run against the WIDEST version. -/
theorem gateThenCompare_still_declines
    {a m b : Value} {α β : Option Lifetime} {τ τ' σ σ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = σ) (hv' : m = .mutLoan α σ')
    (hsub : SubtypeT D Δ (Γ.kill α) σ σ') (hfg : ForgettableT D Δ Γ true σ)
    (hw : m = .mutLoan α τ) (hw' : b = .mutLoan β τ')
    (hle : LftLe Γ α β) (hch : SubtypeT D Δ Γ τ τ') :
    pairContractG? hD hwa (SubtypeT.mutLoanRight hv hv' hsub hfg)
      (SubtypeT.mutLoan hw hw' hle hch) = none :=
  rfl

#print axioms gateReplayRow?
#print axioms pairContractG?

/-- ⭐⭐⭐ **THE LANDING-PROTOCOL THEOREM.**  The widened definition agrees with
    the shipped one wherever the shipped one **fires**.  ⇒ **no POSITIVE fact
    about `SubtypeT.pairContract?` anywhere in the tree can break.**

    This is what makes the landing safe for `Hole11Fuse.gated_cons_ext` — which
    is cited by `globalCoverageA`'s *proof term*, not merely its signature — and
    for the 125 `.isSome` facts the RULE 63 enumeration found.  Only
    **negatives** can decay, and only those whose pair matches a new row. -/
theorem pairContractG?_eq_of_isSome {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b)
    (h : (SubtypeT.pairContract? hD hwa hg hh).isSome = true) :
    pairContractG? hD hwa hg hh = SubtypeT.pairContract? hD hwa hg hh := by
  unfold pairContractG?
  cases hc : SubtypeT.pairContract? hD hwa hg hh with
  | some _ => rfl
  | none => rw [hc] at h; exact absurd h (by simp)

/-- ⭐ …and the same for the invariant lift: it is `none` unless **both**
    directions produce a genuine `SubtypeT.PairContract`.  One direction alone
    can never be packaged as `.invariant` — the soundness constraint the
    shipped `| invariant _ _ => exact none` was encoding. -/
theorem pairContractInvG_eq_none_of_fwd_none {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (g₁ : SubtypeT D Δ Γ m a)
    (h₀ : SubtypeT D Δ Γ m b) (h₁ : SubtypeT D Δ Γ b m)
    (h : pairContractG? hD hwa g₀ h₀ = none) :
    pairContractInvG hD hwa g₀ g₁ h₀ h₁ = none := by
  unfold pairContractInvG
  rw [h]

#print axioms pairContractG?_eq_of_isSome
#print axioms pairContractInvG_eq_none_of_fwd_none
#print axioms pairContractInvG
#print axioms ce2_pairContractInvG_isSome
#print axioms gateGate_contracts
#print axioms gateThenCompare_still_declines

end InvContractRow
end BorrowCheck.BC
