module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl

/-!
# The content interface of the ACT-LIFT / SLR-W leaf, re-rooted low (round m561A)

`reports/bc3-wA-m561.md` (C2 of `reports/bc3-wC-m558.md`). The structure `Value.LeafRel_m531A`
(round m531A) is MOVED here verbatim (name, namespace and statement kept) from
`Cleanup/PostWalk.lean`, so that the End exit's SLR-DEMOTE step (`SlrStep453.lean`, below
`Cleanup/PostWalk.lean` in the import order) can state its content relation with it.
`Cleanup/PostWalk.lean` re-imports it (through `SlrStep453.lean`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m531A, `reports/bc3-wA-m531.md`; P1′ of `reports/bc3-wI-m508.md`): **the
    content relation of the walk-side ACT-LIFT leaf**, as the facts the readers of an AWc step read
    (the leaf `Value.ActLeaf_m452I` lives below the value-level guided erasure `Value.VGE_m123D` in the
    import order, so the interface is stated here and established from a VGE later,
    `Value.VGE_m123D.leafRel_m531A`): every mutable borrow of `v'` is one of `v` at the same position
    with the same header whose content typings in `Γh` and in its kills carry over (a VGE lowers the
    view, `Value.VGE_m123D.viewDown`); shared borrows, variable payloads, pinned borrows (up to their
    stored current), reserved borrows (up to their promise sequence) and folded values with a flag
    are `v`'s; the folded values hiding a lifetime are kept; the unreserved loans and the fold anchors
    are kept; the folds differ only by folds hiding nothing; no open borrow and no live reservation
    is added. Round m561A: moved from `Cleanup/PostWalk.lean` (unchanged). -/
structure Value.LeafRel_m531A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (v v' : Value) :
    Prop where
  mb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), Read v' R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∃ w, Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      ∀ (o : Option Lifetime) (τ : BC.Ty), (HasType D Δ Γh ∅ w τ → HasType D Δ Γh ∅ w' τ) ∧
        (HasType D Δ (Γh.killOpt o) ∅ w τ → HasType D Δ (Γh.killOpt o) ∅ w' τ)
  sb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ₀ : BC.Ty) (α : Option Lifetime)
    (τ : BC.Ty), Read v' R (.shrBorrow ℓ α₀ τ₀ α τ) → Read v R (.shrBorrow ℓ α₀ τ₀ α τ)
  var : ∀ (R : PathElems) (name : String) (w : Value), Read v' R (.var name w) →
    Read v R (.var name w)
  rb : ∀ (R : PathElems) (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty)
    (τs : List BC.Ty) (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    Read v' R (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
    ∃ τs₀, Read v R (.resBorrow res ℓ α₀ α τ_p τs₀ β₀ β τ_f_0 τ_f)
  pmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
    (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), Read v' R (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) →
    ∃ τ_c₀, Read v R (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c₀ u)
  phi : ∀ (R : PathElems) (T : String) (n : Nat) (cons : Bool) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime),
    Read v' R (.adt T n cons hdr τs vs ηs ζ true) → Read v R (.adt T n cons hdr τs vs ηs ζ true)
  hide : ∀ (R : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v R (.adt T n false hdr τs vs ηs ζ φ) → ηs ≠ [] →
    Read v' R (.adt T n false hdr τs vs ηs ζ φ)
  res : v.ResKept v'
  anchors : ∀ Γa : BC.LftCtx, (v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
    (v.AnchorsContained Γa → v'.AnchorsContained Γa)
  folds : ∃ (L L' M : List (List Lifetime × Option Lifetime)), v.folds.Perm (L ++ M) ∧
    v'.folds.Perm (L' ++ M) ∧ (∀ f ∈ L, f.1 = []) ∧ ∀ f ∈ L', f.1 = []
  counts : v'.openMbCount ≤ v.openMbCount ∧ v'.rlFreeCount ≤ v.rlFreeCount

end BorrowCheck.LLBCA

end
