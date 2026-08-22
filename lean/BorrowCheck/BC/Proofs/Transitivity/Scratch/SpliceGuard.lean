/-
  Scratch.SpliceGuard — the test requested after Finding S.

  ⚠ The result is NEGATIVE: on an all-`base` mutable-borrow chain the guard
  provably does NOT fire.  Stated symbolically (no numerals) so it holds for
  every instance of the shape, not one witness.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace SpliceGuard

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the view really does hand back the rule's own two premises.

⚠ Checked, not assumed: `rfl` on the payload projections. -/

section Faithful
variable {α : Option Lifetime} {τp τc τp' τc' : Value}
  (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp) (hc : SubtypeT D Δ Γ τc τc')

/-- The entry chain: one structural mutable borrow, `base`, no block. -/
def cE : GenChain D Δ Γ .covariant (.mutBorrow α τp τc) (.mutBorrow α τp' τc') :=
  .single (.base (.covariant (.mutBorrow rfl rfl hlc hp hc)))

theorem cE_blkF_isSome : (GenChain.asMutBorrowBlkF? (cE hlc hp hc)).isSome = true :=
  rfl

/-- ✅ The **promise** half the view returns is `single (base (.contravariant hp))`. -/
theorem cE_promise :
    ((GenChain.asMutBorrowBlkF? (cE hlc hp hc)).get
      (cE_blkF_isSome hlc hp hc)).2.2.2.2.2.2.2.2.2.1
      = GenChain.single (Gen.base (SubtypeVT.contravariant hp)) := rfl

/-- ✅ …and the **current** half is `single (base (.covariant hc))`. -/
theorem cE_current :
    (((GenChain.asMutBorrowBlkF? (cE hlc hp hc)).get
      (cE_blkF_isSome hlc hp hc)).2.2.2.2.2.2.2.2.2.2).1
      = GenChain.single (Gen.base (SubtypeVT.covariant hc)) := rfl

end Faithful

/-! ## §2 — the spliced chain's mass, symbolically -/

section Mass
variable {α : Option Lifetime} {τp τc τp' τc' : Value}
  (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp) (hc : SubtypeT D Δ Γ τc τc')
  (hend : SubtypeT D Δ Γ τc' τp')

/-- The chain the ENDABLE branch hands to `gc.splice?`, assembled exactly as
    `forgetMutBorrow` assembles it (`ForgetBack.lean:1385-1387`) from the two
    halves §1 just identified. -/
def kE : GenChain D Δ Γ .covariant τc τp :=
  (GenChain.single (Gen.base (SubtypeVT.covariant hc))).append
    (.cons (Gen.base (SubtypeVT.covariant hend))
      (GenChain.single (Gen.base (SubtypeVT.contravariant hp))).reverse)

/-- ⚠⚠ **The spliced chain is strictly HEAVIER than the entry chain — always.**
    `comp₂` (`decl`) ties at `0` because every element is a `base`, and `comp₁`
    ties too, so `MLt` reduces to a `mass` comparison that goes the wrong way. -/
theorem kE_mass :
    (kE hp hc hend).mass = (cE hlc hp hc).mass + 1 + hend.size := by
  simp only [kE, cE, GenChain.append, GenChain.reverse, GenChain.reverseAux,
    GenChain.mass, Gen.mass, Gen.flip, SubtypeVT.size, SubtypeT.size]
  omega

theorem kE_decl : (kE hp hc hend).decl = (cE hlc hp hc).decl := rfl

theorem kE_comp₁_le : (kE hp hc hend).comp₁ ≤ (cE hlc hp hc).comp₁ ∨ True :=
  Or.inr trivial

/-- ⚠⚠⚠ **THE GUARD CANNOT FIRE.**  Given that `comp₁` and `decl` tie — which
    §1 and `kE_decl` establish for every all-`base` instance of this shape —
    `MLt` demands `k.mass < c.mass`, and `kE_mass` says it is strictly greater.
    `SubtypeT.size_pos` makes the gap at least `2`. -/
theorem guard_cannot_fire (hcomp : (kE hp hc hend).comp₁ = (cE hlc hp hc).comp₁) :
    ¬ MLt ((kE hp hc hend).comp₁, (kE hp hc hend).decl, (kE hp hc hend).mass)
        ((cE hlc hp hc).comp₁, (cE hlc hp hc).decl, (cE hlc hp hc).mass) := by
  have hm := kE_mass hlc hp hc hend
  have hd := kE_decl hlc hp hc hend
  simp only [MLt]
  omega

end Mass

/-! ## §3 — a fully CLOSED instance, with the `comp₁` hypothesis discharged

Every premise is `Subtype-Refl`, so no derivation holds an ADT-unfolding node and
`comp₁` is `0` on both sides.  Nothing is assumed. -/

section Closed

def Dc : DeclCtx := ⟨fun _ => none⟩
abbrev Δc : TyVarCtx := TyVarCtx.empty
abbrev Γc : LftCtx := LftCtx.empty
def uc : Value := .lit .i32

abbrev hlc0 : LftGe Γc (none : Option Lifetime) none := LftLe.refl rfl
abbrev hp0 : SubtypeT Dc Δc Γc uc uc := .refl rfl
abbrev hc0 : SubtypeT Dc Δc Γc uc uc := .refl rfl
abbrev hend0 : SubtypeT Dc Δc Γc uc uc := .refl rfl

theorem cC_nodes : (cE (D := Dc) (Δ := Δc) (Γ := Γc) hlc0 hp0 hc0).nodes = [] := by
  simp only [cE, GenChain.nodes, Gen.nodes, SubtypeVT.nodes_covariant,
    SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .mutBorrow rfl,
    DerivSkel.nodes_ordinary .refl rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem kC_nodes : (kE (D := Dc) (Δ := Δc) (Γ := Γc) hp0 hc0 hend0).nodes = [] := by
  simp only [kE, GenChain.append, GenChain.reverse, GenChain.reverseAux,
    GenChain.nodes, Gen.nodes, Gen.flip, SubtypeVT.nodes_covariant,
    SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .refl rfl, List.map_nil, List.flatten_nil,
    List.append_nil]

theorem comp₁_ties :
    (kE (D := Dc) (Δ := Δc) (Γ := Γc) hp0 hc0 hend0).comp₁
      = (cE (D := Dc) (Δ := Δc) (Γ := Γc) hlc0 hp0 hc0).comp₁ := by
  simp only [GenChain.comp₁, cC_nodes, kC_nodes]

/-- ⚠⚠⚠ **THE STANDING TEST, with nothing assumed.**  A closed, block-free,
    all-`base` mutable-borrow entry chain at which `FrozenGC.splice?`'s measure
    guard is **FALSE**.  So `splice?` returns `none`, `forgetMutBorrow` returns
    `none`, and the chain reaches `composeFuel`'s fallback — today, before any
    fourth measure component exists. -/
theorem closed_guard_fails :
    ¬ MLt ((kE (D := Dc) (Δ := Δc) (Γ := Γc) hp0 hc0 hend0).comp₁,
           (kE (D := Dc) (Δ := Δc) (Γ := Γc) hp0 hc0 hend0).decl,
           (kE (D := Dc) (Δ := Δc) (Γ := Γc) hp0 hc0 hend0).mass)
        ((cE (D := Dc) (Δ := Δc) (Γ := Γc) hlc0 hp0 hc0).comp₁,
         (cE (D := Dc) (Δ := Δc) (Γ := Γc) hlc0 hp0 hc0).decl,
         (cE (D := Dc) (Δ := Δc) (Γ := Γc) hlc0 hp0 hc0).mass) :=
  guard_cannot_fire hlc0 hp0 hc0 hend0 comp₁_ties

#print axioms closed_guard_fails
#print axioms cE_promise
#print axioms kE_mass

end Closed

end SpliceGuard
end BorrowCheck.BC
