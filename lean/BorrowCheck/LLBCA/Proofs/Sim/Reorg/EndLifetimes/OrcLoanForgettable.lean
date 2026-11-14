module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.BC.Proofs.BotRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin

/-!
# Outer loans are forgettable, from `outer_revealed_covered` (round 32)

`reports/bc3-atk-r2736.md` (follow-up): the fact `OuterLoansForgettable` that the K4 / R-b′ routes
need (`reports/bc3-atk-walk2.md` §3) is **derived** from the existing conjunct
`outer_revealed_covered` (`Env.OuterRevealedCovered`), not a new conjunct. Mechanized here:

* `Value.BcSeeAt`: a read through nodes whose BC view shows the child (tuple, box, mutable-borrow
  current, constructed ADT field, fake mutable loan, shared loan); it is a `BC.Ty.ForgetAt` path
  of the BC views (`Value.BcSeeAt.forgetAt`), closed under prefixes and suffixes;
* `Env.OuterRevealedCovered.loanForgettable_bc`: an outer mutable loan below a visible typed
  container, reached from the container's child by `Value.BcSeeAt` on a forgettability-source-free
  path, whose initial lifetime is neither frozen nor hidden, has its latest future forgettable in
  `Γ^Ω`: ORC's forgettable ancestor, then `BC.Forgettable.descend` along the BC views (no LLBCα
  well-formedness, live hidden lifetimes or dead fold anchors needed — the attacker's
  `of_toBC` route is avoided);
* `Env.landedKillForm_of_forgettable`, `Env.landedKillForm_struct`, `Env.giveBack_landedKillForm`:
  the K4 leaf at a give-back (the landed value's BC view is the loan's latest future exactly).

What is **not** mechanized (`reports/bc3-atk-r2736.md`): a loan below an anchored fold, another
container or a reserved loan on the way from the innermost container (choose `y` the innermost
container: then only `var` nodes and reserved loans `RL(true)` can block `Value.BcSeeAt`), loans
below a forgettability source, the coverage of loans below no visible container (needs a coverage
fact on `Environment/**`, owned elsewhere this round: `Env.outerNonFrozenLoan_underCover`), and the transport across the reveal rename (`BC.Forgettable.collapse`)
or fresh lifetimes (`BC.Forgettable.keep`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: **`v` reads `m` at `P` through nodes whose BC view shows the child** (round 32):
    tuple components, box contents, mutable-borrow currents, fields of constructed ADT values, and
    the contents of fake mutable loans and shared loans. Along such a path the BC view of `m` is a
    `BC.Ty.ForgetAt` node of `v`'s (`Value.BcSeeAt.forgetAt`). -/
inductive Value.BcSeeAt : Value → PathElems → Value → Prop
  | nil {v : Value} : Value.BcSeeAt v [] v
  | tuple {vs : List Value} {i : Nat} {c m : Value} {P : PathElems} :
      vs[i]? = some c → Value.BcSeeAt c P m → Value.BcSeeAt (.tuple vs) (.field i :: P) m
  | box {c m : Value} {P : PathElems} :
      Value.BcSeeAt c P m → Value.BcSeeAt (.box c) (.deref :: P) m
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {c m : Value} {P : PathElems} :
      Value.BcSeeAt c P m → Value.BcSeeAt (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) (.deref :: P) m
  | cons {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c m : Value}
      {P : PathElems} :
      vs[i]? = some c → Value.BcSeeAt c P m →
      Value.BcSeeAt (.adt T n true hdr τs vs ηs ζ φ) (.field i :: P) m
  | fakeMutLoan {γ : Option Lifetime} {c m : Value} {P : PathElems} :
      Value.BcSeeAt c P m → Value.BcSeeAt (.fakeMutLoan γ c) (.loan :: P) m
  | shrLoan {vis : Bool} {ℓ : LoanId} {β : Option Lifetime} {c m : Value} {P : PathElems} :
      Value.BcSeeAt c P m → Value.BcSeeAt (.shrLoan vis ℓ β c) (.loan :: P) m

namespace Value.BcSeeAt

theorem read {v m : Value} {P : PathElems} (h : Value.BcSeeAt v P m) : Read v P m := by
  induction h with
  | nil => exact .base rfl rfl
  | tuple hget _ ih => exact Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hget, ih⟩
  | box _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | mutBorrow _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | cons hget _ ih => exact Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hget, ih⟩
  | fakeMutLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | shrLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩

theorem forgetAt {v m : Value} {P : PathElems} (h : Value.BcSeeAt v P m) :
    BC.Ty.ForgetAt v.toBC m.toBC := by
  induction h with
  | nil => exact .nil
  | tuple hget _ ih =>
      simp only [Value.toBC]
      exact .tuple (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) ih
  | box _ ih =>
      simp only [Value.toBC]
      exact .box ih
  | mutBorrow _ ih =>
      simp only [Value.toBC]
      exact .mutBorrow ih
  | cons hget _ ih =>
      simp only [Value.toBC]
      exact .cons (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) ih
  | fakeMutLoan _ ih =>
      simp only [Value.toBC]
      exact .mutLoan ih
  | @shrLoan vis _ _ _ _ _ _ ih =>
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .shrLoan ih
      | false =>
          simp only [Value.toBC]
          exact ih

/-- The suffix of a `BcSeeAt` path below any node read on it. -/
theorem split {v m w : Value} :
    ∀ {P₁ P₂ : PathElems}, Value.BcSeeAt v (P₁ ++ P₂) m → Read v P₁ w → Value.BcSeeAt w P₂ m
  | [], _, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | e :: P₁, P₂, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases h with
      | tuple hget h' =>
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact split h' hcr
      | box h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact split h' hcr
      | mutBorrow h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact split h' hcr
      | cons hget h' =>
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact split h' hcr
      | fakeMutLoan h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact split h' hcr
      | shrLoan h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact split h' hcr

/-- The prefix of a `BcSeeAt` path up to any node read on it. -/
theorem «prefix» {v m w : Value} :
    ∀ {P₁ P₂ : PathElems}, Value.BcSeeAt v (P₁ ++ P₂) m → Read v P₁ w → Value.BcSeeAt v P₁ w
  | [], _, _, hr => by
      cases Read.det hr (.base rfl rfl)
      exact .nil
  | e :: P₁, P₂, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases h with
      | tuple hget h' =>
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact .tuple hget («prefix» h' hcr)
      | box h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .box («prefix» h' hcr)
      | mutBorrow h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .mutBorrow («prefix» h' hcr)
      | cons hget h' =>
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact .cons hget («prefix» h' hcr)
      | fakeMutLoan h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .fakeMutLoan («prefix» h' hcr)
      | shrLoan h' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .shrLoan («prefix» h' hcr)

end Value.BcSeeAt

/-- **The BC view of an outer container's child is well formed** (the routine premise of
    `Env.OuterRevealedCovered.loanForgettable_bc`): the binding is well formed in `Γ^Ω`, so is
    every value read in it (`Value.WellFormed.read_at`), and a well-formed value's BC view is
    (`Value.WeakWellFormed.toBCWF`). -/
theorem Env.WellFormed.childToBCWF_orl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γw : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γw Ω ad) {x : String} {root : Value}
    {Q₀ : PathElems} {y c : Value} {e : PathElem}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) (hry : Read root Q₀ y)
    (hc : y.childAt e = some c) : c.toBC.WellFormed D Δ.toBC := by
  have hroot := hwf.bindingsWf _ (Env.mem_bindings_of_mem_outFrames hmem)
  have hrc : Read root (Q₀ ++ [e]) c := hry.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  exact ((hroot.read_at hrc hwf.declsWf).weak hwf.declsWf).toBCWF

/-- **`OuterLoansForgettable` from `outer_revealed_covered`, through BC views** (round 32: the
    descent premise of `Env.OuterRevealedCovered.loanForgettable` discharged in BC): when the loan is
    reached from the container's child through nodes whose BC view shows their child
    (`Value.BcSeeAt` — no fold, no other container, no forgettability source, no reserved loan on
    the way), ORC's forgettable ancestor `w` forgets the loan's BC view (`BC.Forgettable.descend`
    along `ForgetAt`), hence its latest future (Subtype-MutableLoan-Right for a visible loan; a
    hidden loan's view is its latest future). Only the BC well-formedness of the child's view is
    assumed. -/
theorem Env.OuterRevealedCovered.loanForgettable_bc {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed) (horc : Env.OuterRevealedCovered D Δ Γ Ω)
    {x : String} {root : Value} {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y c : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) (hvis : root.VisibleAlong Q₀)
    (hry : Read root Q₀ y) (hcont : y.IsContentContainer) (hc : y.childAt e = some c)
    (hsee : Value.BcSeeAt c R (.mutLoan vis ℓ α₀ α τ_f τs))
    (hff : root.ForgetFreeAlong (Q₀ ++ e :: R)) (hα₀ : α₀ ∉ Γ.frozen) (hh : α₀ ∉ Ω.hidden)
    (hwc : c.toBC.WellFormed D Δ.toBC) :
    ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside (latestFuture τ_f τs) := by
  obtain ⟨R₁, R₂, w, rfl, hrw, Α, inside, hfw⟩ := horc x root Q₀ e R y c (.mutLoan vis ℓ α₀ α τ_f τs)
    hmem hvis hry hcont hc hsee.read hff (fun _ _ _ _ _ _ he => by cases he)
    ⟨α₀, by simp [Value.hardInitLfts], hα₀, hh⟩
  have hww : w.toBC.WellFormed D Δ.toBC := (hsee.prefix hrw).forgetAt.wellFormed hwc
  obtain ⟨Α', inside', hfl⟩ := BC.Forgettable.descend hD (hsee.split hrw).forgetAt hww hfw
  cases vis with
  | true =>
      simp only [Value.toBC] at hfl
      exact ⟨_, _, .subtype (.mutLoanRightOld (α := some α) rfl rfl (.reflOld rfl)) hfl⟩
  | false =>
      simp only [Value.toBC] at hfl
      exact ⟨_, _, hfl⟩

/-- **The K4 leaf: a landed borrow's kill-form from a forgettable type** (round 32): a mutable
    borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` whose BC view is reached, through structural steps and loan
    contents, in a type forgettable in `Θ` (at any index and flag) has its kill-form at its view in
    every weakening `Ξ` of `Θ` (Forgettable-MutableBorrow, `BC.Forgettable.forgetAt_kill`). With the
    landed value's BC view exactly the loan's latest future and `Θ = Γ^Ω`
    (`Env.OuterRevealedCovered.loanForgettable`), this is K4 for every kind of view (frozen, `∅`,
    dead, live non-frozen; `reports/bc3-atk-walk2.md` §3). -/
theorem Env.landedKillForm_of_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ Ξ : BC.LftCtx}
    (hD : D.WellFormed) {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hf : BC.Forgettable D Δ.toBC Θ Α inside τ) (hwτ : τ.WellFormed D Δ.toBC)
    (hat : BC.Ty.ForgetAt τ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hle : BC.Ctx.Le Θ Ξ) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hat
  have h := BC.Forgettable.forgetAt_kill hD hat rfl hwτ hf
  simp only [BC.LftVar.toFree?_ofOpt] at h
  exact HasType.mono (hle.kill α) h

/-- **K4 at a give-back, structurally landed** (round 32): the given-back value `v_f` of a
    give-back step ends a subtyped-value sequence of the loan's views, so its BC view is the loan's
    latest future exactly (`subtypedValSequence.toBC_latest`); a mutable borrow landed at a structural
    path of `v_f` is a `ForgetAt` node of it, so a forgettable latest future gives its kill-form
    (`Env.landedKillForm_of_forgettable`). -/
theorem Env.landedKillForm_struct {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs Θ Ξ : BC.LftCtx}
    (hD : D.WellFormed) {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Α : BC.LftSet} {inside : Bool}
    (hseq : subtypedValSequence D Δ Γs Α_l Λ v_c (τ_f :: τs) v_f) (hR : v_f.StructAlong R)
    (hr : Read v_f R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hf : BC.Forgettable D Δ.toBC Θ Α inside (latestFuture τ_f τs))
    (hwf : (latestFuture τ_f τs).WellFormed D Δ.toBC) (hle : BC.Ctx.Le Θ Ξ) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hat := (Read.structAt_toBC hr hR).forgetAt
  rw [subtypedValSequence.toBC_latest hseq] at hat
  exact Env.landedKillForm_of_forgettable hD hf hwf hat hle

/-- **K4 for an outer give-back** (round 32; `reports/bc3-inv-walk2.md` §4.3, `reports/bc3-atk-walk2.md`
    §3, `reports/bc3-atk-r2736.md`): at a state `s` with `outer_revealed_covered` in `K`, a give-back
    into an outer mutable loan whose initial lifetime is dead in the step context `Γ^s` (so neither
    frozen nor hidden), below a visible typed container on a source-free path, lands every mutable
    borrow at a structural path of the given-back value `v_f` with its kill-form at its view in
    `Γ^s`, whatever the view (the former K4b/K4c/K4d and the live non-frozen kind uniformly), when
    the loan is reached from the container's child through BC-transparent nodes
    (`Env.OuterRevealedCovered.loanForgettable_bc`). -/
theorem Env.giveBack_landedKillForm {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {s : Env}
    (hD : D.WellFormed) (horc : Env.OuterRevealedCovered D Δ K s) {x : String}
    {root : Value} {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y c : Value} {vis : Bool}
    {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings) (hvis : root.VisibleAlong Q₀)
    (hry : Read root Q₀ y) (hcont : y.IsContentContainer) (hc : y.childAt e = some c)
    (hsee : Value.BcSeeAt c R (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hff : root.ForgetFreeAlong (Q₀ ++ e :: R)) {Γw : BC.LftCtx} {ad : Bool}
    (hwfE : Env.WellFormed D Δ Γw s ad) (hdead : BC.LftDead (Env.hctx K s) (some α₀))
    (hwfτ : (latestFuture τ_f τs).WellFormed D Δ.toBC)
    {Γs : BC.LftCtx} {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value}
    (hseq : subtypedValSequence D Δ Γs Α_l Λ v_c (τ_f :: τs) v_f) {RE : PathElems}
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hRE : v_f.StructAlong RE) (hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ ((Env.hctx K s).killOpt β) ∅ w σ := by
  have hnl : α₀ ∉ (Env.hctx K s).live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  have hfz : α₀ ∉ K.frozen := fun h =>
    hnl ((Env.hctx K s).frozenLive (Env.frozen_subset_hctx K s h))
  have hh : α₀ ∉ s.hidden := fun h => hnl ((Env.hctx_live_mem_iff K s α₀).mpr (.inr h))
  obtain ⟨Α, inside, hf⟩ := horc.loanForgettable_bc hD hmem hvis hry hcont hc hsee hff hfz hh
    (hwfE.childToBCWF_orl hmem hry hc)
  exact Env.landedKillForm_struct hD hseq hRE hrE hf hwfτ (BC.Ctx.Le.refl _)

end BorrowCheck.LLBCA

end
