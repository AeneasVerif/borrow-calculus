/-
  BorrowCheck.LLBCA.LftCtx — LLBC^α lifetime contexts

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts): an LLBC^α lifetime context is
  a BC lifetime context together with a finite set of *hidden lifetimes*, the
  lifetimes that BC has hidden by folding constructors with existential
  lifetimes, which are live but invisible to BC.
-/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime LftConstraint LftOptConstraint LftLive)

/-- An LLBC^α lifetime context `Γ`: a BC lifetime context (`Γ.toLftCtx`, in which the
    hidden lifetimes are ordinary live lifetimes) together with the finite set
    `Γ.hidden` of hidden lifetimes.

    BC judgements and operations applied to `Γ` use its BC lifetime context (the
    coercion below, which the generated document leaves implicit). The conditions
    relating `Γ.hidden` to the rest of the context are not intrinsic: they are the
    first point of `hidden_wf(Γ, Ω)` (`Env.HiddenWf`).

    The flag `Γ.sealed` is set by `seal(Γ)` (below a shared loan) and unset by the
    other operations on contexts: as in BC, subtyping in a sealed context neither
    folds, unfolds nor hides the existential lifetimes of constructors, nor replaces
    ghost types (Subtype-Ghost). -/
structure LftCtx extends BC.LftCtx where
  /-- The hidden lifetimes. -/
  hidden : Finset Lifetime
  /-- The seal flag. -/
  sealed : Bool := false

/-- `seal(Γ)`: the context `Γ` with its seal flag set. -/
def LftCtx.seal (Γ : LftCtx) : LftCtx := { Γ with sealed := true }

/-- BC judgements and operations applied to an LLBC^α lifetime context use its BC
    lifetime context. -/
instance : Coe LftCtx BC.LftCtx := ⟨LftCtx.toLftCtx⟩

open Classical in
/-- Lean-only: the BC lifetime context written as the record
    `{live = L, frozen = F, constraints = C}` when this record is a well-formed BC
    lifetime context (well-formedness is intrinsic to `BC.LftCtx`), and `Γ₀`
    otherwise. The reference only writes such records when they are well formed
    (under `hidden_wf`, for `toBC(Γ)` and `Γ ◁ Γ'`); the fallback makes the
    operations total. -/
noncomputable def bcLftCtxRecord (L F : Finset Lifetime) (C : Finset LftConstraint)
    (Γ₀ : BC.LftCtx) : BC.LftCtx :=
  if h : F ⊆ L ∧ ∀ c ∈ C, c.shorter ∈ L ∧ c.longer ∈ L then
    { live := L, frozen := F, constraints := C, frozenLive := h.1, liveValid := h.2 }
  else Γ₀

/-- `toBC(Γ) ::= {live = Γ.live ∖ Γ.hidden, frozen = Γ.frozen,
    constraints = Γ.constraints}`: the lifetime context BC sees.

    Lean-only: the record is built with `bcLftCtxRecord`, as it is a well-formed BC
    lifetime context only when no frozen lifetime and no constraint mentions a
    hidden lifetime (first point of `hidden_wf`). -/
@[typst "tobc" [false] false]
noncomputable def LftCtx.toBC (Γ : LftCtx) : BC.LftCtx :=
  bcLftCtxRecord (Γ.live \ Γ.hidden) Γ.frozen Γ.constraints Γ.toLftCtx

/-- `Γ ≤ Γ'`: the inclusion of LLBC^α lifetime contexts is the BC inclusion with
    `Γ.hidden = Γ'.hidden`. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  BC.LftCtx.Le Γ Γ' ∧ Γ.hidden = Γ'.hidden

/-- `Γ ◁ Γ' ::= {live = (Γ.live ∖ Γ.hidden) ∪ Γ'.hidden, frozen = Γ.frozen,
    constraints = Γ.constraints, hidden = Γ'.hidden}`: after a call, the caller
    takes over the hidden lifetimes of the final context `Γ'` of the callee.

    Lean-only: the BC part is built with `bcLftCtxRecord`, as for `toBC(Γ)`. -/
@[typst "lretake" [true, true] false]
noncomputable def LftCtx.retake (Γ Γ' : LftCtx) : LftCtx where
  toLftCtx := bcLftCtxRecord ((Γ.live \ Γ.hidden) ∪ Γ'.hidden) Γ.frozen Γ.constraints
    Γ.toLftCtx
  hidden := Γ'.hidden

/-- `kill(Γ, Α)`: the BC `kill` of the lifetime context of `Γ`, keeping the hidden
    lifetimes which are still live. -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.killSet (Γ : LftCtx) (Α : Finset Lifetime) : LftCtx where
  toLftCtx := Γ.toLftCtx.killSet Α
  hidden := Γ.hidden ∩ (Γ.toLftCtx.killSet Α).live

/-- `kill(Γ, α^?)`: `kill(Γ, {α})` for a non-empty `α`, and `Γ` for `∅`. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) : Option Lifetime → LftCtx
  | some α => Γ.killSet {α}
  | none => Γ

/-- `Γ ∪ {β⃗, 𝒞}`: the BC extension of the lifetime context of `Γ`, keeping the
    hidden lifetimes which are still live. -/
@[typst "lextend" [true, true, true] false]
noncomputable def LftCtx.extend (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) : LftCtx where
  toLftCtx := Γ.toLftCtx.extend βs C
  hidden := Γ.hidden ∩ (Γ.toLftCtx.extend βs C).live

/-- `Γ ∪ 𝒞 ::= Γ ∪ {[], 𝒞}`. -/
@[typst "lextendc" [true, true] false]
noncomputable def LftCtx.extendC (Γ : LftCtx) (C : List LftOptConstraint) : LftCtx :=
  Γ.extend [] C

/-- `{α^? ≤ η | η ∈ H}`: the constraints placing every lifetime of the finite set
    `H` above `α^?` (Forgettable-MutableBorrow, Forgettable-ReservedLoan and
    `endable_dying`). Lean-only: `Γ ∪ 𝒞` takes a list of constraints, so the set is
    enumerated (`Finset.toList`); the order is irrelevant. -/
@[typst "lconstrsleset" [true, true] false]
noncomputable def LftOptConstraint.leSet (α : Option Lifetime) (H : Finset Lifetime) :
    List LftOptConstraint :=
  H.toList.map (fun η => ⟨α, some η⟩)

/-- `Γ ∪ {α}`: `Γ` with the additional live lifetime `α`. -/
@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx where
  toLftCtx := Γ.toLftCtx.addLive α
  hidden := Γ.hidden

/-- `Γ ∖ L`: `Γ` without the constraints that have an endpoint in `L` (the kill-step
    contexts of Forgettable-MutableBorrow, Forgettable-ReservedLoan and `endable_dying`). -/
@[typst "ldropc" [true, true] false]
def LftCtx.dropConstraints (Γ : LftCtx) (L : Finset Lifetime) : LftCtx where
  live := Γ.live
  frozen := Γ.frozen
  constraints := Γ.constraints.filter (fun c => c.shorter ∉ L ∧ c.longer ∉ L)
  frozenLive := Γ.frozenLive
  liveValid := fun c hc => Γ.liveValid c (Finset.mem_filter.mp hc).1
  hidden := Γ.hidden

/-- `Γ ∪ {V}`: `Γ` with the additional live lifetimes `V`. -/
@[typst "laddlivev" [true, true] false]
def LftCtx.addLiveSet (Γ : LftCtx) (V : Finset Lifetime) : LftCtx where
  live := Γ.live ∪ V
  frozen := Γ.frozen
  constraints := Γ.constraints
  frozenLive := fun _ hα => Finset.mem_union_left _ (Γ.frozenLive hα)
  liveValid := fun c hc =>
    ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1, Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
  hidden := Γ.hidden

/-- `Γ ∪ {α ≤ β}`: `Γ` with the additional constraint `α ≤ β` between lifetimes
    live in `toBC(Γ)` (Reorg-AddConstraint). The proofs that the result is a
    well-formed BC lifetime context are Lean-only arguments, not rendered. -/
@[typst "laddconstraint" [true, true, false, false] false]
noncomputable def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint)
    (hshorter : LftLive Γ.toBC c.shorter) (hlonger : LftLive Γ.toBC c.longer) : LftCtx :=
  have hlive : ∀ α, LftLive Γ.toBC α → α ∈ Γ.live := by
    intro α h
    simp only [LftCtx.toBC, bcLftCtxRecord, BC.LftLive] at h
    split at h
    · exact (Finset.mem_sdiff.mp h).1
    · exact h
  { toLftCtx := Γ.toLftCtx.addConstraint c (hlive _ hshorter) (hlive _ hlonger)
    hidden := Γ.hidden }

/-- `freeze(Γ) ::= {live = Γ.live, frozen = toBC(Γ).live ∪ Γ.frozen,
    constraints = Γ.constraints, hidden = Γ.hidden}`: freezing leaves the hidden
    lifetimes unfrozen, so that a callee may reveal them. -/
@[typst "lfreezeall" [true] false]
noncomputable def LftCtx.freeze (Γ : LftCtx) : LftCtx where
  live := Γ.live
  frozen := Γ.toBC.live ∪ Γ.frozen
  constraints := Γ.constraints
  frozenLive := by
    intro α hα
    rcases Finset.mem_union.mp hα with h | h
    · simp only [LftCtx.toBC, bcLftCtxRecord] at h
      split at h
      · exact (Finset.mem_sdiff.mp h).1
      · exact h
    · exact Γ.frozenLive h
  liveValid := Γ.liveValid
  hidden := Γ.hidden

/-- `σ(Γ)`: `σ` mapped over the live and frozen lifetime sets, over both endpoints
    of every constraint, and over the hidden lifetimes. -/
@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx where
  toLftCtx := BC.LftCtx.substLifetimes σ Γ.toLftCtx
  hidden := Γ.hidden.image σ

/-- `Γ = {live = L, frozen = F, constraints = C, hidden = H}`: an LLBC^α lifetime
    context written as a record (Reorg-Subtype-Exists). Lean-only: stated as a
    predicate on `Γ`, as the record is a well-formed BC lifetime context only under
    the premises of the rule and `hidden_wf`. -/
@[typst "llctxrecordeq" [true, true, true, true, true] false]
def LftCtx.IsRecord (Γ : LftCtx) (L F : Finset Lifetime) (C : Finset LftConstraint)
    (H : Finset Lifetime) : Prop :=
  Γ.live = L ∧ Γ.frozen = F ∧ Γ.constraints = C ∧ Γ.hidden = H

/-- `hidden_step(Γ, cons, η⃗, cons', η⃗')`: Subtype-Adt folds a constructor with
    existential lifetimes only at hidden lifetimes (keeping the hidden list of a
    constructor application, if any), and unfolds it only at a hidden list which is
    no longer hidden (revealed by Reorg-Subtype-Exists); in a sealed context it
    neither folds nor unfolds them, nor hides the existentials of an application. -/
@[typst "phiddenstep" [true, true, true, true, true] false]
def LftCtx.HiddenStep (Γ : LftCtx) (cons : Bool) (ηs : List Lifetime) (cons' : Bool)
    (ηs' : List Lifetime) : Prop :=
  (cons = true ∧ cons' = true ∧
    (ηs' = ηs ∨ ηs' = [] ∨
      (ηs = [] ∧ ηs'.toFinset ⊆ Γ.hidden ∧ ηs'.Nodup ∧ Γ.sealed = false))) ∨
  (cons = true ∧ cons' = false ∧ (ηs ≠ [] → ηs' = ηs) ∧
    ηs'.toFinset ⊆ Γ.hidden ∧ ηs'.Nodup ∧ (ηs' ≠ [] → Γ.sealed = false)) ∨
  (cons = false ∧ cons' = false ∧ ηs' = ηs) ∨
  (cons = false ∧ cons' = true ∧ ηs' = [] ∧ ηs.toFinset ∩ Γ.hidden = ∅ ∧
    (ηs ≠ [] → Γ.sealed = false))

/-- Lean-only: the BC lifetime context in which the hidden lifetimes of `Γ` count as
    frozen (`valuefrozen(Γ, v)` and the *outer frames are frozen* invariant,
    `doc/Proofs/llbca.typ`, § Environments). The hidden lifetimes are added to the
    live set too, so that the record is a well-formed BC lifetime context. -/
@[typst "lxctximplicit" [true] false]
def LftCtx.hiddenFrozen (Γ : LftCtx) : BC.LftCtx where
  live := Γ.live ∪ Γ.hidden
  frozen := Γ.frozen ∪ Γ.hidden
  constraints := Γ.constraints
  frozenLive := by
    intro α hα
    rcases Finset.mem_union.mp hα with h | h
    · exact Finset.mem_union_left _ (Γ.frozenLive h)
    · exact Finset.mem_union_right _ h
  liveValid := fun c hc =>
    ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
      Finset.mem_union_left _ (Γ.liveValid c hc).2⟩

/-! ### DocGen annotations -/
attribute [typst "lxctximplicit" [true] false] LftCtx.toLftCtx
attribute [typst "lhidden" [true] false] LftCtx.hidden
attribute [typst "lsealed" [true] false] LftCtx.sealed
attribute [typst "lseal" [true] false] LftCtx.seal

end BorrowCheck.LLBCA

end
