module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

/-!
# LLBCα lifetime contexts

`doc/Proofs/llbca.typ`, § Statement evaluation, *Lifetime contexts and ghost
lifetimes*: an LLBCα lifetime context is a BC lifetime context together with a
finite set of *ghost* lifetimes. The BC operations on lifetime contexts are
lifted: they act on the underlying BC context and keep the ghosts, except that
killing removes the lifetimes it ends from the ghosts (so that the ghosts stay
live) and from the anchors (so that the anchors stay frozen), and that a lifetime substitution
maps them.
-/

namespace BorrowCheck.LLBCA

/-- An LLBCα lifetime context `Γ`: a BC lifetime context together with the finite
    set `Γ.ghosts ⊆ Γ.live` of its (live) ghost lifetimes and the finite set
    `Γ.anchors ⊆ Γ.frozen` of its anchor lifetimes (RC-11), the only lifetimes that may protect
    a function-pointer comparison (`Safe-Anchor`, `Safe-Dead`). -/
structure LftCtx extends BC.LftCtx where
  ghosts : Finset BC.Lifetime
  ghostsLive : ghosts ⊆ live
  anchors : Finset BC.Lifetime
  anchorsFrozen : anchors ⊆ frozen

attribute [typst "lghosts" [true] false] LftCtx.ghosts
attribute [typst "lanchors" [true] false] LftCtx.anchors

/-- The underlying BC lifetime context, which the reference also writes `Γ`:
    liveness, deadness, validity, freshness, the orderings and the BC judgements
    are read in it. -/
instance : Coe LftCtx BC.LftCtx := ⟨LftCtx.toLftCtx⟩

/-- A BC lifetime context, read as the LLBCα lifetime context with no ghosts, whose anchors
    are its frozen lifetimes. -/
def LftCtx.ofBC (Γ : BC.LftCtx) : LftCtx :=
  { toLftCtx := Γ, ghosts := ∅, ghostsLive := Finset.empty_subset _, anchors := Γ.frozen
    anchorsFrozen := subset_refl _ }

/-- `Γ^ghost ::= kill(Γ, Γ.ghosts)`: the typing context of `Γ`, in which its ghost
    lifetimes are ended. -/
@[typst "lghost" [true] false]
noncomputable def LftCtx.killGhosts (Γ : LftCtx) : BC.LftCtx :=
  Γ.toLftCtx.killSet Γ.ghosts

/-- `freeze(Γ)`, the body context of a regular call, keeping the ghosts and the anchors
    frozen in `Γ` (RC-11). -/
@[typst "lfreezeall" [true] false]
def LftCtx.freeze (Γ : LftCtx) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freeze, ghosts := Γ.ghosts, ghostsLive := Γ.ghostsLive
    anchors := Γ.anchors ∩ Γ.frozen
    anchorsFrozen := fun _ h => Finset.mem_union_right _ (Finset.mem_inter.mp h).2 }

/-- `freeze_ptr(Γ)`, the body context of a function-pointer call: `freeze(Γ)`, whose anchors
    are all the lifetimes live in `Γ` (RC-11b). -/
@[typst "lfreezeptr" [true] false]
def LftCtx.freezePtr (Γ : LftCtx) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freeze, ghosts := Γ.ghosts, ghostsLive := Γ.ghostsLive
    anchors := Γ.live
    anchorsFrozen := fun _ h => Finset.mem_union_left _ h }

/-- `kill(Γ, Α)`: also removes the lifetimes it ends from the ghosts
    (`kill(Γ, Α).ghosts = Γ.ghosts ∩ kill(Γ, Α).live`) and keeps the anchors that stay frozen
    (`kill(Γ, Α).anchors = Γ.anchors ∩ kill(Γ, Α).frozen`). -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.killSet Alpha
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.killSet Alpha).live
    ghostsLive := Finset.inter_subset_right
    anchors := Γ.anchors ∩ (Γ.toLftCtx.killSet Alpha).frozen
    anchorsFrozen := Finset.inter_subset_right }

/-- `kill(Γ, α^?)`: `kill(Γ, {α})` for a non-empty `α`, and `Γ` for `∅`; it also
    removes the lifetimes it ends from the ghosts and from the anchors. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) (α : Option BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.kill α
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.kill α).live
    ghostsLive := Finset.inter_subset_right
    anchors := Γ.anchors ∩ (Γ.toLftCtx.kill α).frozen
    anchorsFrozen := Finset.inter_subset_right }

/-- `Γ ∪ {β⃗, C}` (`extend`) lifted to LLBCα lifetime contexts (§ *Lifetime contexts and
    ghost lifetimes*): it acts on the underlying BC context and removes the lifetimes it ends
    from the ghosts, `ghosts(Γ ∪ {β⃗, C}) ::= ghosts(Γ) ∩ (Γ ∪ {β⃗, C}).live`, and from the
    anchors, `anchors(Γ ∪ {β⃗, C}) ::= anchors(Γ) ∩ (Γ ∪ {β⃗, C}).frozen`, as for `kill`.
    Read in `SubtypeMixed-FnPtr-Pos` and `SharedSubtypeMixed-FnPtr-Pos`. Named `liftExtend`
    so that `Γ.extend` keeps resolving to BC's `extend` on the underlying context. -/
@[typst "lextend" [true, true, true] false]
noncomputable def LftCtx.liftExtend (Γ : LftCtx) (βs : List BC.Lifetime)
    (C : List BC.LftOptConstraint) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.extend βs C
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.extend βs C).live
    ghostsLive := Finset.inter_subset_right
    anchors := Γ.anchors ∩ (Γ.toLftCtx.extend βs C).frozen
    anchorsFrozen := Finset.inter_subset_right }

/-- `returned_ghost_min(Γ)` (`doc/Proofs/llbca.typ`, *Returned ghosts*): a ghost that is not
    frozen has no live lifetime below it but itself. The reference states it as a conjunct of
    `sim_invariant`, which is mechanized in the proof layer
    (`LLBCA/Proofs/Sim/Environment/Invariant.lean`, `Env.SimInvariant`). -/
@[typst "preturnedghostmin" [true] false]
def LftCtx.ReturnedGhostMin (Γ : LftCtx) : Prop :=
  ∀ g ∈ Γ.ghosts \ Γ.frozen, ∀ x,
    BC.LftLive Γ.toLftCtx x ∧ BC.LftLe Γ.toLftCtx (some x) (some g) → x = g

/-- `ghosts_frozen(Γ)` (`doc/Proofs/llbca.typ`, *Frozen ghosts*): every ghost is frozen. The
    reference states it as a conjunct of `sim_invariant` (`Env.SimInvariant`); it implies
    `returned_ghost_min(Γ)`, which the proofs use for the contexts inside an
    `Eval-CallPtr-Body-Return` step. -/
@[typst "pghostsfrozen" [true] false]
def LftCtx.GhostsFrozen (Γ : LftCtx) : Prop :=
  Γ.ghosts ⊆ Γ.frozen

/-- `Γ` extended with a fresh live lifetime `γ` below every live lifetime of `Γ`,
    keeping the ghosts. -/
def LftCtx.freshBelow (Γ : LftCtx) (γ : BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freshBelow γ, ghosts := Γ.ghosts
    ghostsLive := fun _ h => Finset.mem_insert_of_mem (Γ.ghostsLive h)
    anchors := Γ.anchors, anchorsFrozen := Γ.anchorsFrozen }

/-- `Γ ∪ {α}`, keeping the ghosts. -/
@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.addLive α, ghosts := Γ.ghosts
    ghostsLive := fun _ h => by
      have := Γ.ghostsLive h
      simp [BC.LftCtx.addLive]; grind
    anchors := Γ.anchors, anchorsFrozen := Γ.anchorsFrozen }

/-- `Γ ∪^ghost {α}`: `Γ ∪ {α}` with `(Γ ∪^ghost {α}).ghosts ::= Γ.ghosts ∪ {α}`
    (`Reorg-FreshGhost`). -/
@[typst "laddghost" [true, true] false]
def LftCtx.addGhost (Γ : LftCtx) (α : BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.addLive α, ghosts := Γ.ghosts ∪ {α}
    ghostsLive := fun _ h => by
      have := Γ.ghostsLive
      simp [BC.LftCtx.addLive] at h ⊢; grind
    anchors := Γ.anchors, anchorsFrozen := Γ.anchorsFrozen }

/-- `Γ ∪ {α ≤ β}`, keeping the ghosts. -/
@[typst "laddconstraint" [true, true, false, false] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : BC.LftConstraint)
    (hshorter : c.shorter ∈ Γ.live := by grind)
    (hlonger : c.longer ∈ Γ.live := by grind) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.addConstraint c hshorter hlonger, ghosts := Γ.ghosts
    ghostsLive := Γ.ghostsLive, anchors := Γ.anchors, anchorsFrozen := Γ.anchorsFrozen }

/-- `σ(Γ)`: the substitution also maps the ghosts and the anchors. -/
@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes (σ : BC.Lifetime → BC.Lifetime) (Γ : LftCtx) : LftCtx :=
  { toLftCtx := BC.LftCtx.substLifetimes σ Γ.toLftCtx, ghosts := Γ.ghosts.image σ
    ghostsLive := Finset.image_subset_image Γ.ghostsLive, anchors := Γ.anchors.image σ
    anchorsFrozen := Finset.image_subset_image Γ.anchorsFrozen }

/-- `Γ ≤ Γ'`: the underlying BC contexts satisfy `Γ ≤ Γ'`, and the ghosts and the anchors
    are the same. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  Γ.toLftCtx.Le Γ'.toLftCtx ∧ Γ.ghosts = Γ'.ghosts ∧ Γ.anchors = Γ'.anchors

end BorrowCheck.LLBCA
