/-
  BorrowCheck.BC.Proofs.Transitivity.InvSplit —
  **the structural polarity split of a chain.**

  An *invariant* `GenChain` splits into two **covariant** ones, and a
  *contravariant* one reverses into a covariant one.  `GenChain.covHalf`
  (`SubtypeTGen.lean:452`) already projects an invariant chain, but it goes
  through `Gen.denote`, which materialises a substitution block into a `base`
  element — its own docstring forbids using it on a chain about to be `rec`'d.

  The split here is **structural**: it never calls `Gen.denote`.  It can, because
  `Gen` is *polarity-thin* — the polarity index occurs only in the conclusion of
  `base`/`subst`/`declSub` (modulo side conditions already antitone in it:
  `WfVariance.of_le`, `SubtypeV` inversion), `flip` swaps the two halves, and
  `both` **is** the two halves.

  Every measure component is proved not to rise, and `GenChain.Fresh` is
  preserved, for an **arbitrary** chain — `Gen.subst` and `Gen.declSub` included.

  ⚠ The split is measure-**flat**, not strictly decreasing (a `Gen.subst` element
  ties all three components), so it does not by itself justify a recursive call
  against `(comp₁, decl, mass)`.  Consuming it needs a fourth, *least
  significant* key component; that part is deliberately **not** landed here.

  This module is additive: it changes no existing declaration.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.MutLoanRight
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance
import BorrowCheck.BC.Proofs.VarianceTransport

namespace BorrowCheck.BC
namespace InvSplit

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — `SubtypeV` at invariant reads at either polarity

`WfVariance.of_le` already gives the `Gen.subst` side; `Gen.declSub` needs the
same for its `Prop`-valued declaration derivation. -/

theorem Variance.eq_inv_of_reverse {q : Variance} (h : q.reverse = .invariant) :
    q = .invariant := by
  cases q <;> simp_all [Variance.reverse]

theorem SubtypeV.of_inv {Δ' : TyVarCtx} {Γ' : LftCtx} {p : Variance}
    {x y : Value} (h : SubtypeV D Δ' Γ' .invariant x y) :
    SubtypeV D Δ' Γ' p x y := by
  cases h with
  | invariant h₀ h₁ =>
      cases p
      · exact SubtypeV.covariant h₀
      · exact SubtypeV.contravariant h₁
      · exact SubtypeV.invariant h₀ h₁

/-! ## §2 — the structural split

`Gen.halvesS g hp` returns **both** covariant readings of an invariant element:
`a → b` and `b → a`.  Returning them together is what lets the `flip` case be a
plain swap, so no mutual recursion is needed.

⚠ Nothing here calls `Gen.denote`. -/

noncomputable def Gen.halvesS :
    {p : Variance} → {a b : Value} → Gen D Δ Γ p a b → p = .invariant →
      Gen D Δ Γ .covariant a b × Gen D Δ Γ .covariant b a
  | _, _, _, .base h, hp =>
      ⟨.base (.covariant (hp ▸ h).out_inv.1),
        .base (.covariant (hp ▸ h).out_inv.2)⟩
  | _, _, _, .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps, hp =>
      ⟨.subst T_d σ αs αs' τs τs' (hv.of_le (hp ▸ trivial)) hwf har hα hτsh hok ps,
        .flip (.subst T_d σ αs αs' τs τs'
          (p := .contravariant) (hv.of_le (hp ▸ trivial))
          hwf har hα hτsh hok ps)⟩
  | _, _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p, hp =>
      ⟨.declSub T_d σ_c σ_p Γ_d αs τs hD (SubtypeV.of_inv (hp ▸ hsub)) hok
          har_c har_p hwf_c hwf_p,
        .flip (.declSub (p := .contravariant) T_d σ_c σ_p Γ_d αs τs hD
          (SubtypeV.of_inv (hp ▸ hsub)) hok har_c har_p hwf_c hwf_p)⟩
  | _, _, _, .flip g, hp =>
      let r := Gen.halvesS g (Variance.eq_inv_of_reverse hp)
      ⟨r.2, r.1⟩
  | _, _, _, .both g g', _ => ⟨g, g'⟩

/-- The covariant `a → b` half. -/
noncomputable abbrev Gen.covHalfS {a b : Value} (g : Gen D Δ Γ .invariant a b) :
    Gen D Δ Γ .covariant a b := (Gen.halvesS g rfl).1

/-- The covariant `b → a` half. -/
noncomputable abbrev Gen.conHalfS {a b : Value} (g : Gen D Δ Γ .invariant a b) :
    Gen D Δ Γ .covariant b a := (Gen.halvesS g rfl).2

/-! ## §3 — the split raises **no** measure component

Each of the three: `comp₁`'s node list, `comp₂`'s `declSize`, `comp₃`'s `mass`.
`nodes` comes out a `Sublist`, which is what `GenChain.Fresh` needs as well. -/

theorem Gen.halvesS_nodes :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) → (hp : p = .invariant) →
      (Gen.halvesS g hp).1.nodes.Sublist g.nodes ∧
      (Gen.halvesS g hp).2.nodes.Sublist g.nodes
  | _, _, _, .base h, hp => by
      subst hp
      cases h with
      | invariant h₀ h₁ =>
          simp only [Gen.halvesS, Gen.nodes, SubtypeVT.out_inv,
            SubtypeVT.nodes_covariant, SubtypeVT.nodes_invariant]
          exact ⟨(List.sublist_append_left _ _), (List.sublist_append_right _ _)⟩
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hp => by
      subst hp
      simp only [Gen.halvesS, Gen.nodes]
      exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hp => by
      subst hp
      simp only [Gen.halvesS, Gen.nodes]
      exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | _, _, _, .flip g, hp => by
      have ih := Gen.halvesS_nodes g (Variance.eq_inv_of_reverse hp)
      simp only [Gen.halvesS, Gen.nodes]
      exact ⟨ih.2, ih.1⟩
  | _, _, _, .both g g', _ => by
      simp only [Gen.halvesS, Gen.nodes]
      exact ⟨List.sublist_append_left _ _, List.sublist_append_right _ _⟩

theorem Gen.halvesS_declSize :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) → (hp : p = .invariant) →
      (Gen.halvesS g hp).1.declSize ≤ g.declSize ∧
      (Gen.halvesS g hp).2.declSize ≤ g.declSize
  | _, _, _, .base h, hp => by
      subst hp
      cases h with
      | invariant h₀ h₁ =>
          simp only [Gen.halvesS, Gen.declSize]
          omega
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hp => by
      subst hp; simp only [Gen.halvesS, Gen.declSize]; omega
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hp => by
      subst hp; simp only [Gen.halvesS, Gen.declSize]; omega
  | _, _, _, .flip g, hp => by
      have ih := Gen.halvesS_declSize g (Variance.eq_inv_of_reverse hp)
      simp only [Gen.halvesS, Gen.declSize]
      exact ⟨ih.2, ih.1⟩
  | _, _, _, .both g g', _ => by
      simp only [Gen.halvesS, Gen.declSize]; omega

theorem Gen.halvesS_mass :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) → (hp : p = .invariant) →
      (Gen.halvesS g hp).1.mass ≤ g.mass ∧ (Gen.halvesS g hp).2.mass ≤ g.mass
  | _, _, _, .base h, hp => by
      subst hp
      cases h with
      | invariant h₀ h₁ =>
          simp only [Gen.halvesS, Gen.mass, SubtypeVT.out_inv, SubtypeVT.size]
          omega
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hp => by
      subst hp; simp only [Gen.halvesS, Gen.mass]; omega
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hp => by
      subst hp; simp only [Gen.halvesS, Gen.mass]; omega
  | _, _, _, .flip g, hp => by
      have ih := Gen.halvesS_mass g (Variance.eq_inv_of_reverse hp)
      simp only [Gen.halvesS, Gen.mass]
      exact ⟨ih.2, ih.1⟩
  | _, _, _, .both g g', _ => by
      simp only [Gen.halvesS, Gen.mass]; omega

/-! ## §4 — the chain level

`covHalfS` is elementwise.  The *other* half needs no separate recursion:
`.invariant.reverse` is `.invariant`, so `GenChain.reverse` already turns an
invariant chain into an invariant chain running the other way, and the second
half is `covHalfS` of that.  `GenChain.reverse` is structural (`Gen.flip`), and
`MutLoanRight.lean` already proves it moves no measure component. -/

noncomputable def GenChain.covHalfS :
    {a b : Value} → GenChain D Δ Γ .invariant a b →
      GenChain D Δ Γ .covariant a b
  | _, _, .single g => .single (Gen.covHalfS g)
  | _, _, .cons g t => .cons (Gen.covHalfS g) (GenChain.covHalfS t)

/-- **The second half.**  `c.reverse : GenChain .invariant b a`. -/
noncomputable abbrev GenChain.conHalfS {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) : GenChain D Δ Γ .covariant b a :=
  GenChain.covHalfS c.reverse

theorem GenChain.covHalfS_nodes :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      (GenChain.covHalfS c).nodes.Sublist c.nodes
  | _, _, .single g => by
      simpa only [GenChain.covHalfS, GenChain.nodes] using (Gen.halvesS_nodes g rfl).1
  | _, _, .cons g t => by
      simp only [GenChain.covHalfS, GenChain.nodes]
      exact ((Gen.halvesS_nodes g rfl).1).append (GenChain.covHalfS_nodes t)

theorem GenChain.covHalfS_decl :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      (GenChain.covHalfS c).decl ≤ c.decl
  | _, _, .single g => by
      simpa only [GenChain.covHalfS, GenChain.decl] using (Gen.halvesS_declSize g rfl).1
  | _, _, .cons g t => by
      simp only [GenChain.covHalfS, GenChain.decl, Gen.covHalfS]
      have := (Gen.halvesS_declSize g rfl).1
      have := GenChain.covHalfS_decl t
      omega

theorem GenChain.covHalfS_mass :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      (GenChain.covHalfS c).mass ≤ c.mass
  | _, _, .single g => by
      simpa only [GenChain.covHalfS, GenChain.mass] using (Gen.halvesS_mass g rfl).1
  | _, _, .cons g t => by
      simp only [GenChain.covHalfS, GenChain.mass, Gen.covHalfS]
      have := (Gen.halvesS_mass g rfl).1
      have := GenChain.covHalfS_mass t
      omega

/-! ### `GenChain.reverse` moves nothing — lifted from the `reverseAux` lemmas -/

theorem GenChain.reverse_decl {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.reverse.decl = c.decl
  | _, _, .single g => by simp only [GenChain.reverse, GenChain.decl, Gen.declSize]
  | _, _, .cons g t => by
      rw [GenChain.reverse, GenChain.reverseAux_decl t (.single g.flip)]
      simp only [GenChain.decl, Gen.declSize]
      omega

theorem GenChain.reverse_mass {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.reverse.mass = c.mass
  | _, _, .single g => by simp only [GenChain.reverse, GenChain.mass, Gen.mass]
  | _, _, .cons g t => by
      rw [GenChain.reverse, GenChain.reverseAux_mass t (.single g.flip)]
      simp only [GenChain.mass, Gen.mass]
      omega

theorem GenChain.reverse_nodes_perm {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.reverse.nodes.Perm c.nodes
  | _, _, .single g => by
      simp only [GenChain.reverse, GenChain.nodes, Gen.nodes]
      exact List.Perm.refl _
  | _, _, .cons g t => by
      refine List.Perm.trans
        (GenChain.reverseAux_nodes_perm t (.single g.flip)) ?_
      simp only [GenChain.nodes, Gen.nodes]
      exact List.perm_append_comm

/-! ### …hence neither does the second half -/

theorem GenChain.conHalfS_nodes_subperm {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) :
    (GenChain.conHalfS c).nodes.Subperm c.nodes :=
  ((GenChain.covHalfS_nodes c.reverse).subperm).trans
    (GenChain.reverse_nodes_perm c).subperm

theorem GenChain.conHalfS_decl {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) :
    (GenChain.conHalfS c).decl ≤ c.decl :=
  (GenChain.reverse_decl c) ▸ GenChain.covHalfS_decl c.reverse

theorem GenChain.conHalfS_mass {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) :
    (GenChain.conHalfS c).mass ≤ c.mass :=
  (GenChain.reverse_mass c) ▸ GenChain.covHalfS_mass c.reverse

/-! ### The three fuel bounds and freshness, in the form `composeFuel` wants -/

theorem GenChain.covHalfS_comp₁ {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) :
    (GenChain.covHalfS c).comp₁ ≤ c.comp₁ :=
  DerivSkel.card_le_card_of_subset (GenChain.covHalfS_nodes c).subset

theorem GenChain.conHalfS_comp₁ {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) :
    (GenChain.conHalfS c).comp₁ ≤ c.comp₁ :=
  DerivSkel.card_le_card_of_subset (GenChain.conHalfS_nodes_subperm c).subset

theorem GenChain.covHalfS_fresh {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (hf : c.Fresh) :
    (GenChain.covHalfS c).Fresh :=
  GenChain.Fresh.of_sublist (GenChain.covHalfS_nodes c) hf

theorem GenChain.conHalfS_fresh {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (hf : c.Fresh) :
    (GenChain.conHalfS c).Fresh :=
  GenChain.Fresh.of_subperm (GenChain.conHalfS_nodes_subperm c) hf


/-! ## §14 — the missing tool: `Fresh` under **concatenation**

The development's only `Fresh` maintenance lemmas are `of_subperm` and
`of_sublist`, and **both go downward**.  `FrozenGC.splice?`'s `dite` nevertheless
demands `k.Fresh` of a chain appended from three pieces of different provenance —
so the *upward* direction is an unproved side condition that predates this
design, and it is the second of `splice?`'s two silent declines.

Here is the tool.  It is not deep; the development simply did not have it. -/

theorem GenChain.append_nodes {p : Variance} :
    {a b d : Value} → (c : GenChain D Δ Γ p a b) → (c' : GenChain D Δ Γ p b d) →
      (c.append c').nodes = c.nodes ++ c'.nodes
  | _, _, _, .single _, _ => by simp only [GenChain.append, GenChain.nodes]
  | _, _, _, .cons g s, t => by
      simp only [GenChain.append, GenChain.nodes, GenChain.append_nodes s t,
        List.append_assoc]

/-- ✅ **`Fresh` survives concatenation, given stamp-disjointness.**  The exact
    upward lemma `FrozenGC.splice?`'s `Fresh` guard needs, and the one a
    concatenation of two split halves would need. -/
theorem GenChain.Fresh.append {p : Variance} {a b d : Value}
    (c : GenChain D Δ Γ p a b) (c' : GenChain D Δ Γ p b d)
    (hc : c.Fresh) (hc' : c'.Fresh)
    (hdisj : ∀ s ∈ c.stamps, ∀ s' ∈ c'.stamps, s ≠ s') :
    (c.append c').Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, DerivSkel.stamps,
    GenChain.append_nodes, List.map_append] at *
  exact List.nodup_append.mpr ⟨hc, hc', hdisj⟩

/-- …and the converse, which is what makes it usable as a *test*: a concatenation
    that is `Fresh` has disjoint stamps. -/
theorem GenChain.Fresh.of_append {p : Variance} {a b d : Value}
    (c : GenChain D Δ Γ p a b) (c' : GenChain D Δ Γ p b d)
    (h : (c.append c').Fresh) :
    c.Fresh ∧ c'.Fresh ∧ ∀ s ∈ c.stamps, ∀ s' ∈ c'.stamps, s ≠ s' := by
  simp only [GenChain.Fresh, GenChain.stamps, DerivSkel.stamps,
    GenChain.append_nodes, List.map_append] at *
  exact List.nodup_append.mp h

/-! ### …and what it says about the two halves

⚠ **It does not rescue the block case, and it proves that it cannot.**
`subst_halves_share_nodes` (§12) gives `(halvesS g).1.nodes = (halvesS g).2.nodes
= g.nodes` on a block, so the two stamp lists are **equal**, not disjoint — and
`List.Disjoint` on a non-empty list with itself is false.  So for a
block-carrying chain the hypothesis of `Fresh.append` is provably unavailable.

For the **block-free** case the halves *do* partition, element by element. -/

/-- ✅ **On a block-free element the two halves partition the nodes.**  `noBlock`
    leaves only `base`, `flip` and `both`, and each splits its node list in two
    without duplication. -/
theorem Gen.halvesS_nodes_perm_of_noBlock :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) → (hp : p = .invariant) →
      g.Uses GenKinds.noBlock →
      ((Gen.halvesS g hp).1.nodes ++ (Gen.halvesS g hp).2.nodes).Perm g.nodes
  | _, _, _, .base h, hp, _ => by
      subst hp
      cases h with
      | invariant h₀ h₁ =>
          simp only [Gen.halvesS, Gen.nodes, SubtypeVT.out_inv,
            SubtypeVT.nodes_covariant, SubtypeVT.nodes_invariant]
          exact List.Perm.refl _
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hp, h => by
      subst hp; exact absurd h (by simp [Gen.Uses, GenKinds.noBlock])
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hp, h => by
      subst hp; exact absurd h (by simp [Gen.Uses, GenKinds.noBlock])
  | _, _, _, .flip g, hp, h => by
      have ih := Gen.halvesS_nodes_perm_of_noBlock g
        (Variance.eq_inv_of_reverse hp) h.2
      simp only [Gen.halvesS, Gen.nodes]
      exact List.perm_append_comm.trans ih
  | _, _, _, .both g g', _, _ => by
      simp only [Gen.halvesS, Gen.nodes]
      exact List.Perm.refl _

theorem GenChain.reverse_comp₁_eq {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) : c.reverse.comp₁ = c.comp₁ :=
  Nat.le_antisymm
    (DerivSkel.card_le_card_of_subset (GenChain.reverse_nodes_perm c).subset)
    (DerivSkel.card_le_card_of_subset (GenChain.reverse_nodes_perm c).symm.subset)

/-! ### The `Uses` family — constructor-set invariants across the split

`Gen.Uses`/`GenChain.AllUses` is the project's own constructor-set invariant, and
the split preserves **every** such invariant that permits `flip` — which
`GenKinds.noBlock` and `GenKinds.noDeclSub` both do.  So the split cannot
manufacture a residue shape: whatever the covariant enumeration says about a
constructor-restricted covariant chain applies verbatim to the image of the
split. -/

theorem Gen.halvesS_uses {S : GenKinds} (hS : S.flip) :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) → (hp : p = .invariant) →
      g.Uses S →
      (Gen.halvesS g hp).1.Uses S ∧ (Gen.halvesS g hp).2.Uses S
  | _, _, _, .base _, hp, _ => by subst hp; exact ⟨trivial, trivial⟩
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hp, h => by
      subst hp; exact ⟨h, hS, h⟩
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hp, h => by
      subst hp; exact ⟨h, hS, h⟩
  | _, _, _, .flip g, hp, h => by
      have ih := Gen.halvesS_uses hS g (Variance.eq_inv_of_reverse hp) h.2
      exact ⟨ih.2, ih.1⟩
  | _, _, _, .both g g', _, h => ⟨h.2.1, h.2.2⟩

theorem GenChain.covHalfS_uses {S : GenKinds} (hS : S.flip) :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) → c.AllUses S →
      (GenChain.covHalfS c).AllUses S
  | _, _, .single g, h => (Gen.halvesS_uses hS g rfl h).1
  | _, _, .cons g t, h =>
      ⟨(Gen.halvesS_uses hS g rfl h.1).1, GenChain.covHalfS_uses hS t h.2⟩

theorem GenChain.reverseAux_uses {S : GenKinds} (hS : S.flip) {p : Variance}
    {d : Value} : {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) → t.AllUses S → acc.AllUses S →
    (GenChain.reverseAux t acc).AllUses S
  | _, _, .single _, _, h, hacc => ⟨⟨hS, h⟩, hacc⟩
  | _, _, .cons g t, acc, h, hacc =>
      GenChain.reverseAux_uses hS t (.cons g.flip acc) h.2 ⟨⟨hS, h.1⟩, hacc⟩

theorem GenChain.reverse_uses {S : GenKinds} (hS : S.flip) {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllUses S →
      c.reverse.AllUses S
  | _, _, .single _, h => ⟨hS, h⟩
  | _, _, .cons g t, h =>
      GenChain.reverseAux_uses hS t (.single g.flip) h.2 ⟨hS, h.1⟩

theorem GenChain.conHalfS_uses {S : GenKinds} (hS : S.flip) {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (h : c.AllUses S) :
    (GenChain.conHalfS c).AllUses S :=
  GenChain.covHalfS_uses hS c.reverse (GenChain.reverse_uses hS c h)

/-- ✅ **A block-free invariant chain splits into block-free covariant chains.** -/
theorem covHalfS_noBlock {a b : Value} (c : GenChain D Δ Γ .invariant a b)
    (h : c.AllUses GenKinds.noBlock) :
    (GenChain.covHalfS c).AllUses GenKinds.noBlock ∧
      (GenChain.conHalfS c).AllUses GenKinds.noBlock :=
  ⟨GenChain.covHalfS_uses trivial c h, GenChain.conHalfS_uses trivial c h⟩

/-- ✅ …and a `declSub`-free chain splits into `declSub`-free chains. -/
theorem covHalfS_noDeclSub {a b : Value} (c : GenChain D Δ Γ .invariant a b)
    (h : c.AllUses GenKinds.noDeclSub) :
    (GenChain.covHalfS c).AllUses GenKinds.noDeclSub ∧
      (GenChain.conHalfS c).AllUses GenKinds.noDeclSub :=
  ⟨GenChain.covHalfS_uses trivial c h, GenChain.conHalfS_uses trivial c h⟩

/-- ✅ …and the contravariant reduction likewise. -/
theorem reverse_noDeclSub {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.AllUses GenKinds.noDeclSub) :
    c.reverse.AllUses GenKinds.noDeclSub :=
  GenChain.reverse_uses trivial c h


end InvSplit
end BorrowCheck.BC
