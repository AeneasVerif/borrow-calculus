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
live) and the anchor pairs `(g, r)` one of whose components it unfreezes (so that both
components of every pair stay frozen), and that a lifetime substitution maps them.
-/

namespace BorrowCheck.LLBCA

/-- An LLBCα lifetime context `Γ`: a BC lifetime context together with the finite
    set `Γ.ghosts ⊆ Γ.live` of its (live) ghost lifetimes and the finite set `Γ.anchors` of its
    anchors (RC-11, RC-22), pairs `(g, r)` of frozen lifetimes, `r` being an anchor for the
    ghost `g`: the only lifetimes that may protect a function-pointer comparison against `g`
    (`Safe-Anchor`, `Safe-Dead`). -/
structure LftCtx extends BC.LftCtx where
  ghosts : Finset BC.Lifetime
  ghostsLive : ghosts ⊆ live
  anchors : Finset (BC.Lifetime × BC.Lifetime)
  anchorsFrozen : ∀ p ∈ anchors, p.1 ∈ frozen ∧ p.2 ∈ frozen

attribute [typst "lghosts" [true] false] LftCtx.ghosts
attribute [typst "lanchors" [true] false] LftCtx.anchors

/-- The underlying BC lifetime context, which the reference also writes `Γ`:
    liveness, deadness, validity, freshness, the orderings and the BC judgements
    are read in it. -/
instance : Coe LftCtx BC.LftCtx := ⟨LftCtx.toLftCtx⟩

/-- A BC lifetime context, read as the LLBCα lifetime context with no ghost and no anchor
    (RC-22). -/
def LftCtx.ofBC (Γ : BC.LftCtx) : LftCtx :=
  { toLftCtx := Γ, ghosts := ∅, ghostsLive := Finset.empty_subset _, anchors := ∅
    anchorsFrozen := fun _ h => absurd h (Finset.notMem_empty _) }

/-- `Γ^ghost ::= kill(Γ, Γ.ghosts)`: the typing context of `Γ`, in which its ghost
    lifetimes are ended. -/
@[typst "lghost" [true] false]
noncomputable def LftCtx.killGhosts (Γ : LftCtx) : BC.LftCtx :=
  Γ.toLftCtx.killSet Γ.ghosts

/-- `freeze(Γ)`, the body context of a regular call, keeping the ghosts and the anchors
    `(g, r)` with `g` and `r` frozen in `Γ` (RC-11). -/
@[typst "lfreezeall" [true] false]
def LftCtx.freeze (Γ : LftCtx) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freeze, ghosts := Γ.ghosts, ghostsLive := Γ.ghostsLive
    anchors := Γ.anchors.filter (fun p => p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen)
    anchorsFrozen := fun _ h => ⟨Finset.mem_union_right _ (Finset.mem_filter.mp h).2.1,
      Finset.mem_union_right _ (Finset.mem_filter.mp h).2.2⟩ }

/-- `freeze_ptr(Γ)`, the body context of a function-pointer call: `freeze(Γ)`, whose anchors
    add every lifetime live in `Γ` as an anchor for the ghosts not frozen in `Γ` (the ghost of
    the call; RC-11b, RC-22): `anchors(Γ) ∪ (ghosts(Γ) \ Γ.frozen) × Γ.live`. -/
@[typst "lfreezeptr" [true] false]
def LftCtx.freezePtr (Γ : LftCtx) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freeze, ghosts := Γ.ghosts, ghostsLive := Γ.ghostsLive
    anchors := Γ.anchors ∪ (Γ.ghosts \ Γ.frozen) ×ˢ Γ.live
    anchorsFrozen := fun p h => by
      rcases Finset.mem_union.mp h with h | h
      · exact ⟨Finset.mem_union_right _ (Γ.anchorsFrozen p h).1,
          Finset.mem_union_right _ (Γ.anchorsFrozen p h).2⟩
      · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
        exact ⟨Finset.mem_union_left _ (Γ.ghostsLive (Finset.mem_sdiff.mp h₁).1),
          Finset.mem_union_left _ h₂⟩ }

/-- `kill(Γ, Α)`: also removes the lifetimes it ends from the ghosts
    (`kill(Γ, Α).ghosts = Γ.ghosts ∩ kill(Γ, Α).live`) and keeps the anchors that stay frozen
    (`kill(Γ, Α).anchors = {(g, r) ∈ Γ.anchors | g, r ∈ kill(Γ, Α).frozen}`). -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.killSet Alpha
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.killSet Alpha).live
    ghostsLive := Finset.inter_subset_right
    anchors := Γ.anchors.filter (fun p => p.1 ∈ (Γ.toLftCtx.killSet Alpha).frozen ∧
      p.2 ∈ (Γ.toLftCtx.killSet Alpha).frozen)
    anchorsFrozen := fun _ h => (Finset.mem_filter.mp h).2 }

/-- `kill(Γ, α^?)`: `kill(Γ, {α})` for a non-empty `α`, and `Γ` for `∅`; it also
    removes the lifetimes it ends from the ghosts and from the anchors. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) (α : Option BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.kill α
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.kill α).live
    ghostsLive := Finset.inter_subset_right
    anchors := Γ.anchors.filter (fun p => p.1 ∈ (Γ.toLftCtx.kill α).frozen ∧
      p.2 ∈ (Γ.toLftCtx.kill α).frozen)
    anchorsFrozen := fun _ h => (Finset.mem_filter.mp h).2 }

/-- `Γ ∪ {β⃗, C}` (`extend`) lifted to LLBCα lifetime contexts (§ *Lifetime contexts and
    ghost lifetimes*): it acts on the underlying BC context and removes the lifetimes it ends
    from the ghosts, `ghosts(Γ ∪ {β⃗, C}) ::= ghosts(Γ) ∩ (Γ ∪ {β⃗, C}).live`, and from the
    anchors, `anchors(Γ ∪ {β⃗, C}) ::= {(g, r) ∈ anchors(Γ) | g, r ∈ (Γ ∪ {β⃗, C}).frozen}`, as
    for `kill`.
    Read in `SubtypeMixed-FnPtr-Pos` and `SharedSubtypeMixed-FnPtr-Pos`. Named `liftExtend`
    so that `Γ.extend` keeps resolving to BC's `extend` on the underlying context. -/
@[typst "lextend" [true, true, true] false]
noncomputable def LftCtx.liftExtend (Γ : LftCtx) (βs : List BC.Lifetime)
    (C : List BC.LftOptConstraint) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.extend βs C
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.extend βs C).live
    ghostsLive := Finset.inter_subset_right
    anchors := Γ.anchors.filter (fun p => p.1 ∈ (Γ.toLftCtx.extend βs C).frozen ∧
      p.2 ∈ (Γ.toLftCtx.extend βs C).frozen)
    anchorsFrozen := fun _ h => (Finset.mem_filter.mp h).2 }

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
    ghostsLive := Finset.image_subset_image Γ.ghostsLive
    anchors := Γ.anchors.image (Prod.map σ σ)
    anchorsFrozen := fun _ h => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Finset.mem_image_of_mem σ (Γ.anchorsFrozen p hp).1,
        Finset.mem_image_of_mem σ (Γ.anchorsFrozen p hp).2⟩ }

/-- `Γ ≤ Γ'`: the underlying BC contexts satisfy `Γ ≤ Γ'`, and the ghosts and the anchors
    are the same. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  Γ.toLftCtx.Le Γ'.toLftCtx ∧ Γ.ghosts = Γ'.ghosts ∧ Γ.anchors = Γ'.anchors

end BorrowCheck.LLBCA
