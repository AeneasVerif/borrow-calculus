/-
  BorrowCheck.LLBCA.LftCtx — LLBC^α lifetime contexts

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts): an LLBC^α lifetime context is
  a BC lifetime context together with a set of *hidden* lifetimes, the lifetimes
  hidden in folded constructors, which are live but invisible to BC.
-/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftConstraint LftOptConstraint)

/-- An LLBC^α lifetime context: a BC lifetime context (`Γ.toLftCtx`, the
    *lifetime context of `Γ`*, in which the hidden lifetimes are ordinary live
    lifetimes) together with the finite set `Γ.hidden` of hidden lifetimes.

    As for the BC lifetime context, the well-formedness conditions of the
    reference (`doc/Proofs/llbca.typ`, § Statement evaluation: the hidden
    lifetimes are live, are not frozen, and a hidden lifetime is the shorter
    lifetime of a constraint only if the longer one is hidden too) are fields of
    the structure. The operations of the reference which are not total on
    well-formed contexts (`with_hidden`, `σ(Γ)`, `Γ ∪ C` and the contexts written
    as records) are stated as relations (`LftCtx.IsWithHidden`, `LftCtx.IsSubst`,
    `LftCtx.IsExtendC`, `LftCtx.IsRecord`): a rule using one of them only applies
    when the context it describes is well formed. -/
structure LftCtx extends BC.LftCtx where
  /-- The hidden lifetimes. -/
  hidden : Finset BC.Lifetime
  hiddenLive : hidden ⊆ live
  hiddenFrozen : hidden ∩ frozen = ∅
  hiddenConstraints : ∀ c ∈ constraints, c.shorter ∈ hidden → c.longer ∈ hidden

/-- The BC judgements and operations use the lifetime context of an LLBC^α
    lifetime context, in which the hidden lifetimes are ordinary live lifetimes. -/
instance : Coe LftCtx BC.LftCtx := ⟨LftCtx.toLftCtx⟩

/-- `Γ.hconstraints ::= {(α ≤ β) ∈ Γ.constraints | β ∈ Γ.hidden}`: the hidden
    constraints, whose longer lifetime is hidden. -/
@[typst "lhconstraints" [true] false]
def LftCtx.hconstraints (Γ : LftCtx) : Finset LftConstraint :=
  Γ.constraints.filter (fun c => c.longer ∈ Γ.hidden)

/-- `toBC(Γ)`: the lifetime context BC sees, without the hidden lifetimes and the
    constraints mentioning them. -/
@[typst "tobc" [false] false]
def LftCtx.toBC (Γ : LftCtx) : BC.LftCtx where
  live := Γ.live \ Γ.hidden
  frozen := Γ.frozen
  constraints := Γ.constraints.filter (fun c => c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden)
  frozenLive := by
    intro α hα
    exact Finset.mem_sdiff.mpr ⟨Γ.frozenLive hα, fun hh => (by have h := Finset.mem_inter.mpr ⟨hh, hα⟩; rw [Γ.hiddenFrozen] at h; exact Finset.notMem_empty _ h)⟩
  liveValid := by
    intro c hc
    obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp hc
    exact ⟨Finset.mem_sdiff.mpr ⟨(Γ.liveValid c hc).1, hs⟩,
      Finset.mem_sdiff.mpr ⟨(Γ.liveValid c hc).2, hl⟩⟩

/-- `Γ ≤ Γ'`: the BC inclusion of the lifetime contexts, with the same hidden
    lifetimes. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  BC.LftCtx.Le Γ.toLftCtx Γ'.toLftCtx ∧ Γ.hidden = Γ'.hidden

/-- `kill(Γ, Α)`: kill the lifetimes of the lifetime context of `Γ`, keeping the
    hidden lifetimes which are still live. -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.killSet (Γ : LftCtx) (Α : Finset BC.Lifetime) : LftCtx where
  toLftCtx := Γ.toLftCtx.killSet Α
  hidden := Γ.hidden ∩ (Γ.toLftCtx.killSet Α).live
  hiddenLive := Finset.inter_subset_right
  hiddenFrozen := by
    apply Finset.eq_empty_of_forall_notMem
    intro α hα
    obtain ⟨⟨hh, _⟩, hf⟩ := Finset.mem_inter.mp hα |>.imp_left Finset.mem_inter.mp
    have hf' : α ∈ Γ.frozen := by
      simp only [BC.LftCtx.killSet, Finset.mem_filter] at hf
      exact hf.1
    have h := Finset.mem_inter.mpr ⟨hh, hf'⟩; rw [Γ.hiddenFrozen] at h; exact Finset.notMem_empty _ h
  hiddenConstraints := by
    intro c hc hs
    have hc' : c ∈ Γ.constraints := by
      simp only [BC.LftCtx.killSet, Finset.mem_filter] at hc
      exact hc.1
    obtain ⟨hs, _⟩ := Finset.mem_inter.mp hs
    exact Finset.mem_inter.mpr
      ⟨Γ.hiddenConstraints c hc' hs, ((Γ.toLftCtx.killSet Α).liveValid c hc).2⟩

/-- `kill(Γ, α^?)`: `kill(Γ, {α})` for a non-empty `α`, and `Γ` for `∅`. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) : Option BC.Lifetime → LftCtx
  | some α => Γ.killSet {α}
  | none => Γ

/-- `freeze(Γ) ::= {live = Γ.live, frozen = (Γ.live ∖ Γ.hidden) ∪ Γ.frozen,
    constraints = Γ.constraints, hidden = Γ.hidden}`: the hidden lifetimes are not
    frozen. -/
@[typst "lfreezeall" [true] false]
def LftCtx.freeze (Γ : LftCtx) : LftCtx where
  live := Γ.live
  frozen := (Γ.live \ Γ.hidden) ∪ Γ.frozen
  constraints := Γ.constraints
  frozenLive := by
    intro α hα
    rcases Finset.mem_union.mp hα with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · exact Γ.frozenLive h
  liveValid := Γ.liveValid
  hidden := Γ.hidden
  hiddenLive := Γ.hiddenLive
  hiddenFrozen := by
    apply Finset.eq_empty_of_forall_notMem
    intro α hα
    obtain ⟨hh, hf⟩ := Finset.mem_inter.mp hα
    rcases Finset.mem_union.mp hf with h | h
    · exact (Finset.mem_sdiff.mp h).2 hh
    · have h := Finset.mem_inter.mpr ⟨hh, h⟩; rw [Γ.hiddenFrozen] at h; exact Finset.notMem_empty _ h
  hiddenConstraints := Γ.hiddenConstraints

/-- `Γ ∪ {α}`: `Γ` with the additional live lifetime `α`. -/
@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : BC.Lifetime) : LftCtx where
  toLftCtx := Γ.toLftCtx.addLive α
  hidden := Γ.hidden
  hiddenLive := fun _ h => Finset.mem_insert_of_mem (Γ.hiddenLive h)
  hiddenFrozen := Γ.hiddenFrozen
  hiddenConstraints := Γ.hiddenConstraints

/-- `Γ ∪ {α ≤ β}`: `Γ` with the additional constraint `α ≤ β` between live
    lifetimes, the shorter one not being hidden. The proofs that the result is
    well formed are Lean-only arguments, which are not rendered. -/
@[typst "laddconstraint" [true, true, false, false, false] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint)
    (hshorter : c.shorter ∈ Γ.live) (hlonger : c.longer ∈ Γ.live)
    (hhidden : c.shorter ∉ Γ.hidden) : LftCtx where
  toLftCtx := Γ.toLftCtx.addConstraint c hshorter hlonger
  hidden := Γ.hidden
  hiddenLive := Γ.hiddenLive
  hiddenFrozen := Γ.hiddenFrozen
  hiddenConstraints := by
    intro c' hc' hs
    simp only [BC.LftCtx.addConstraint, Finset.mem_insert] at hc'
    rcases hc' with rfl | hc'
    · exact absurd hs hhidden
    · exact Γ.hiddenConstraints c' hc' hs

/-- The lifetime context of `Γ ∪ C ::= Γ ∪ {[], C}` (`lextendc`): the BC extension of
    the lifetime context of `Γ` with the constraints `C` (`BC.LftCtx.extend`). -/
@[typst "lextendc" [true, true] false]
noncomputable def LftCtx.extendC (Γ : LftCtx) (C : Finset LftConstraint) : BC.LftCtx :=
  Γ.toLftCtx.extend [] (C.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)))

/-- `Γ' = Γ ∪ C`: the lifetime context of `Γ'` is the extension of the lifetime
    context of `Γ` with the constraints `C` (`LftCtx.extendC`), and `Γ'` keeps the
    hidden lifetimes of `Γ` which are still live. -/
@[typst "lisextendc" [true, true, true] false]
def LftCtx.IsExtendC (Γ' Γ : LftCtx) (C : Finset LftConstraint) : Prop :=
  Γ'.toLftCtx = Γ.extendC C ∧ Γ'.hidden = Γ.hidden ∩ Γ'.live

/-- `Γ = {live = L, frozen = F, constraints = C, hidden = H}`: an LLBC^α lifetime
    context written as a record. -/
@[typst "llctxrecord" [true, true, true, true, true] false]
def LftCtx.IsRecord (Γ : LftCtx) (L F : Finset BC.Lifetime) (C : Finset LftConstraint)
    (H : Finset BC.Lifetime) : Prop :=
  Γ.live = L ∧ Γ.frozen = F ∧ Γ.constraints = C ∧ Γ.hidden = H

/-- `Γ_r = with_hidden(Γ, Γ')`: after a call, the caller takes over the hidden
    lifetimes of the callee, and its hidden constraints whose shorter lifetime is
    still live: `with_hidden(Γ, Γ') ::= {live = L, frozen = Γ.frozen,
    hidden = Γ'.hidden, constraints = toBC(Γ).constraints ∪
    {(α ≤ β) ∈ Γ'.hconstraints | α ∈ L}}` where `L = (Γ.live ∖ Γ.hidden) ∪ Γ'.hidden`. -/
@[typst "lwithhiddeneq" [true, true, true] false]
def LftCtx.IsWithHidden (Γ_r Γ Γ' : LftCtx) : Prop :=
  let L := (Γ.live \ Γ.hidden) ∪ Γ'.hidden
  Γ_r.IsRecord L Γ.frozen
    (Γ.toBC.constraints ∪ Γ'.hconstraints.filter (fun c => c.shorter ∈ L)) Γ'.hidden

/-- `σ(Γ) = Γ'`: `σ` is mapped over the live, frozen and hidden lifetime sets and
    over both endpoints of every constraint. -/
@[typst "lsubsteq" [true, true, true] false]
def LftCtx.IsSubst (σ : BC.Lifetime → BC.Lifetime) (Γ Γ' : LftCtx) : Prop :=
  Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx ∧ Γ'.hidden = Γ.hidden.image σ

/-- `lifetimes(Γ)`: the lifetimes of the lifetime context of `Γ` (the hidden
    lifetimes are live). -/
@[typst "plfts" [true] false]
def LftCtx.lifetimes (Γ : LftCtx) : Finset BC.Lifetime :=
  Γ.toLftCtx.lifetimes

/-! ### DocGen annotations -/
attribute [typst "lxctximplicit" [true] false] LftCtx.toLftCtx
attribute [typst "lhidden" [true] false] LftCtx.hidden

end BorrowCheck.LLBCA

end
