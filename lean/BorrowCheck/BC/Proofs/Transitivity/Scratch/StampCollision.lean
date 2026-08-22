/-
  Scratch.StampCollision — a COLLIDING WITNESS for the second silent-decline
  condition of `FrozenGC.splice?`.

  §0.3.3 established that nothing relates a forgettability derivation's birth
  stamps to the chain's.  This module shows the collision is not hypothetical:
  a `Fresh` chain and a `ForgettableT` whose own nodes are `Nodup`, whose join
  `ForgetState.nodes c hf` is **not**.

  ⚠ Both `SubtypeT.consAdt` and `SubtypeT.adtStruct` carry the stamp as ordinary
  data (`(s : Nat)`, `SubtypeT.lean`), and `DerivSkel.stamp` reads it back
  (`SubtypeTNodes.lean:1102`).  So the same stamp can simply be written twice.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace StampCollision

/-- `J⟨W⟩` with a single **nullary** constructor — so `fieldTypes` is `[]` and
    both unfolding rules apply with no field premises at all. -/
def Jdecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"W", .covariant⟩]
  constructors := [⟨[]⟩]
  move := none
  forget := none
  «end» := [false]
  lifetimeConstraints := ∅

def Dj : DeclCtx := ⟨fun s => if s = "J" then some Jdecl else none⟩
abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty

def x : Value := .lit .i32
/-- The folded ADT. -/
def A : Value := .adt "J" [] [x]
/-- The constructor value. -/
def C : Value := .cons "J" 0 [] [x] []

theorem listUpTo_zero {α : Type} (f : (i : Nat) → i < 0 → α) :
    listUpTo 0 f = [] := rfl

theorem ctors_len : (Dj.lookup "J").constructors.length = 1 := rfl
theorem fieldTypes_nil : (Dj.lookup "J").fieldTypes 0 [] [x] = [] := rfl

/-- `C ≤ A` by **Subtype-Cons-Adt**, carrying birth stamp `s`. -/
def hcons (s : Nat) : SubtypeT Dj Δ Γ C A :=
  .consAdt s rfl rfl (.refl rfl) (by rw [ctors_len]; omega) fieldTypes_nil rfl
    (fun k hk => absurd hk (by simp))

/-- `A ≤ C` by **Subtype-Adt-Struct**, carrying birth stamp `s`. -/
def hstruct (s : Nat) : SubtypeT Dj Δ Γ A C :=
  .adtStruct s rfl rfl ctors_len (.refl rfl) fieldTypes_nil rfl
    (fun k hk => absurd hk (by simp))

/-! ## The chain and the forgettability derivation — **stamp `7` in both** -/

def MB  : Value := .mutBorrow none C C
def MB' : Value := .mutBorrow none A C

/-- The chain's element carries `hstruct 7` as its **promise** premise. -/
def hMB : SubtypeT Dj Δ Γ MB MB' :=
  .mutBorrow rfl rfl (LftLe.refl rfl) (hstruct 7) (.refl rfl)

def c : GenChain Dj Δ Γ .covariant MB MB' := .single (.base (.covariant hMB))

/-- The forgettability derivation at the chain's right end carries `hcons 7`. -/
def hf : ForgettableT Dj Δ Γ true MB' := .mutBorrowEndable rfl (hcons 7)

/-! ## The collision -/

theorem c_stamps : DerivSkel.stamps c.nodes = [7] := by
  simp [c, hMB, hstruct, GenChain.nodes, Gen.nodes, SubtypeVT.nodes_covariant,
    SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_unfold .adtStruct rfl,
    DerivSkel.nodes_ordinary .mutBorrow rfl, DerivSkel.nodes_ordinary .refl rfl,
    DerivSkel.stamps, DerivSkel.stamp, listUpTo_zero]

theorem hf_stamps : DerivSkel.stamps hf.nodes = [7] := by
  simp [hf, hcons, ForgettableT.nodes, ForgettableT.skel, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes_unfold .consAdt rfl,
    DerivSkel.nodes_ordinary .refl rfl, DerivSkel.stamps, DerivSkel.stamp,
    listUpTo_zero, DerivSkel.nodes]

/-- ✅ The chain is `Fresh`… -/
theorem c_fresh : c.Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, c_stamps]
  simp

/-- ✅ …and the forgettability derivation's own stamps are `Nodup` too. -/
theorem hf_nodup : (DerivSkel.stamps hf.nodes).Nodup := by
  rw [hf_stamps]; simp

/-- ⚠⚠⚠ **THE COLLISION.**  The join the forget machinery forms is `[7, 7]`. -/
theorem join_stamps :
    DerivSkel.stamps (ForgetState.nodes c hf) = [7, 7] := by
  simp only [ForgetState.nodes, DerivSkel.stamps, List.map_append]
  rw [show (List.map DerivSkel.stamp c.nodes) = [7] from c_stamps,
    show (List.map DerivSkel.stamp hf.nodes) = [7] from hf_stamps]
  rfl

/-- ⚠⚠⚠ **…so the join is NOT `Nodup`**, though both sides are.  The stamp
    supply is genuinely shared across the two provenances: nothing in the
    development stops a `ForgettableT` premise from reusing a stamp the chain
    already holds. -/
theorem join_not_nodup : ¬ (DerivSkel.stamps (ForgetState.nodes c hf)).Nodup := by
  rw [join_stamps]
  simp

/-! ## The ASSEMBLED splice chain — what `splice?`'s `dite` actually inspects

⚠ `join_not_nodup` above is about `ForgetState.nodes c hf`, the development's own
join.  `FrozenGC.splice?` tests `k.Fresh` for the **assembled** chain.  Below is
that chain, built with the same expression `forgetMutBorrow` uses
(`ForgetBack.lean:1385-1387`), on halves this module first checks the view really
returns. -/

theorem c_blkF_isSome : (GenChain.asMutBorrowBlkF? c).isSome = true := rfl

/-- ✅ The **promise** half the view hands back. -/
theorem c_promise :
    ((GenChain.asMutBorrowBlkF? c).get c_blkF_isSome).2.2.2.2.2.2.2.2.2.1
      = GenChain.single (Gen.base (SubtypeVT.contravariant (hstruct 7))) := rfl

/-- ✅ …and the **current** half. -/
theorem c_current :
    (((GenChain.asMutBorrowBlkF? c).get c_blkF_isSome).2.2.2.2.2.2.2.2.2.2).1
      = GenChain.single (Gen.base (SubtypeVT.covariant
          (SubtypeT.refl (D := Dj) (Δ := Δ) (Γ := Γ) (v₀ := C) (τ := C) rfl)))
      := rfl

/-- **The assembled spliced chain** — endable branch, `hend = hcons 7`. -/
def k : GenChain Dj Δ Γ .covariant C C :=
  (GenChain.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.refl (D := Dj) (Δ := Δ) (Γ := Γ) (v₀ := C) (τ := C) rfl)))).append
    (.cons (Gen.base (SubtypeVT.covariant (hcons 7)))
      (GenChain.single (Gen.base (SubtypeVT.contravariant (hstruct 7)))).reverse)

theorem k_stamps : DerivSkel.stamps k.nodes = [7, 7] := by
  simp [k, hcons, hstruct, GenChain.append, GenChain.reverse,
    GenChain.reverseAux, GenChain.nodes, Gen.nodes, Gen.flip,
    SubtypeVT.nodes_covariant, SubtypeVT.nodes_contravariant, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes_unfold .consAdt rfl,
    DerivSkel.nodes_unfold .adtStruct rfl, DerivSkel.nodes_ordinary .refl rfl,
    DerivSkel.stamps, DerivSkel.stamp, listUpTo_zero, DerivSkel.nodes]

/-- ⚠⚠⚠ **`splice?`'s `Fresh` conjunct FAILS on the object the `dite`
    inspects.**  Not on a proxy: on the assembled chain itself. -/
theorem k_not_fresh : ¬ k.Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, k_stamps]
  simp

#print axioms k_not_fresh
#print axioms join_not_nodup
#print axioms c_fresh

end StampCollision
end BorrowCheck.BC
