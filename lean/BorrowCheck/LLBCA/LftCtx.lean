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
live) and that a lifetime substitution maps them.
-/

namespace BorrowCheck.LLBCA

/-- An LLBCα lifetime context `Γ`: a BC lifetime context together with the finite
    set `Γ.ghosts ⊆ Γ.live` of its (live) ghost lifetimes. -/
structure LftCtx extends BC.LftCtx where
  ghosts : Finset BC.Lifetime
  ghostsLive : ghosts ⊆ live

attribute [typst "lghosts" [true] false] LftCtx.ghosts

/-- The underlying BC lifetime context, which the reference also writes `Γ`:
    liveness, deadness, validity, freshness, the orderings and the BC judgements
    are read in it. -/
instance : Coe LftCtx BC.LftCtx := ⟨LftCtx.toLftCtx⟩

/-- A BC lifetime context, read as the LLBCα lifetime context with no ghosts. -/
def LftCtx.ofBC (Γ : BC.LftCtx) : LftCtx :=
  { toLftCtx := Γ, ghosts := ∅, ghostsLive := Finset.empty_subset _ }

/-- `Γ^ghost ::= kill(Γ, Γ.ghosts)`: the typing context of `Γ`, in which its ghost
    lifetimes are ended. -/
@[typst "lghost" [true] false]
noncomputable def LftCtx.killGhosts (Γ : LftCtx) : BC.LftCtx :=
  Γ.toLftCtx.killSet Γ.ghosts

/-- `freeze(Γ)`, keeping the ghosts. -/
@[typst "lfreezeall" [true] false]
def LftCtx.freeze (Γ : LftCtx) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freeze, ghosts := Γ.ghosts, ghostsLive := Γ.ghostsLive }

/-- `kill(Γ, Α)`: also removes the lifetimes it ends from the ghosts
    (`kill(Γ, Α).ghosts = Γ.ghosts ∩ kill(Γ, Α).live`). -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.killSet Alpha
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.killSet Alpha).live
    ghostsLive := Finset.inter_subset_right }

/-- `kill(Γ, α^?)`: `kill(Γ, {α})` for a non-empty `α`, and `Γ` for `∅`; it also
    removes the lifetimes it ends from the ghosts. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) (α : Option BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.kill α
    ghosts := Γ.ghosts ∩ (Γ.toLftCtx.kill α).live
    ghostsLive := Finset.inter_subset_right }

/-- `Γ` extended with a fresh live lifetime `γ` below every live lifetime of `Γ`,
    keeping the ghosts. -/
def LftCtx.freshBelow (Γ : LftCtx) (γ : BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freshBelow γ, ghosts := Γ.ghosts
    ghostsLive := fun _ h => Finset.mem_insert_of_mem (Γ.ghostsLive h) }

/-- `Γ ∪ {α}`, keeping the ghosts. -/
@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.addLive α, ghosts := Γ.ghosts
    ghostsLive := fun _ h => by
      have := Γ.ghostsLive h
      simp [BC.LftCtx.addLive]; grind }

/-- `Γ ∪^ghost {α}`: `Γ ∪ {α}` with `(Γ ∪^ghost {α}).ghosts ::= Γ.ghosts ∪ {α}`
    (`Reorg-FreshGhost`). -/
@[typst "laddghost" [true, true] false]
def LftCtx.addGhost (Γ : LftCtx) (α : BC.Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.addLive α, ghosts := Γ.ghosts ∪ {α}
    ghostsLive := fun _ h => by
      have := Γ.ghostsLive
      simp [BC.LftCtx.addLive] at h ⊢; grind }

/-- `Γ ∪ {α ≤ β}`, keeping the ghosts. -/
@[typst "laddconstraint" [true, true, false, false] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : BC.LftConstraint)
    (hshorter : c.shorter ∈ Γ.live := by grind)
    (hlonger : c.longer ∈ Γ.live := by grind) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.addConstraint c hshorter hlonger, ghosts := Γ.ghosts
    ghostsLive := Γ.ghostsLive }

/-- `σ(Γ)`: the substitution also maps the ghosts. -/
@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes (σ : BC.Lifetime → BC.Lifetime) (Γ : LftCtx) : LftCtx :=
  { toLftCtx := BC.LftCtx.substLifetimes σ Γ.toLftCtx, ghosts := Γ.ghosts.image σ
    ghostsLive := Finset.image_subset_image Γ.ghostsLive }

/-- `Γ ≤ Γ'`: the underlying BC contexts satisfy `Γ ≤ Γ'` and the ghosts are the
    same. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  Γ.toLftCtx.Le Γ'.toLftCtx ∧ Γ.ghosts = Γ'.ghosts

end BorrowCheck.LLBCA
