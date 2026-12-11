module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeKit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryN258
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews

/-!
# The tracked-free fact across the checked refinements and the symbolic expansion (round m315B)

The `Env.TrackedFree_m312A` twins of `Call/Frame/CarryN258.lean`'s refinement and expansion
transports:
* `CyclicRepr.spineNames_back_m315B` (a cyclic representation keeps an ADT's type arguments and
  keeps or erases its header, and a reservation's initial lifetimes),
  `Env.TrackedFree_m312A.envWrite_cyclicRepr_m315B`, `.shrBorrow_retype_m315B`,
  `.directRefine_m315B`, `.refine_m315B`, `.initialPreparation_m315B`, `.cyclicPreparation_m315B`;
* `Value.spineNames_expandFn_m315B` (an expansion maps type arguments, whose lifetimes only shrink,
  `BC.Ty.mem_lifetimes_expandFn`), `Env.TrackedFree_m312A.expandFn_m315B`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The checked refinements -/

/-- **A cyclic representation names only what its source names.** -/
theorem CyclicRepr.spineNames_back_m315B {G : LftCtx} {r s : Value}
    (h : BorrowCheck.LLBCA.CyclicRepr D Δ G r s)
    {a : Lifetime} (hn : s.SpineNames_m312A a) : r.SpineNames_m312A a := by
  cases s with
  | adt T n c hd τs vs ηs ζ φ =>
      cases r with
      | adt T' n' c' hd' τs' vs' ηs' ζ' φ' =>
          simp only [CyclicRepr] at h
          obtain ⟨-, -, rfl, hhd, -⟩ := h
          rcases hhd with ⟨-, rfl⟩ | ⟨-, -, rfl, -⟩
          · cases hd with
            | none => simp [Value.SpineNames_m312A] at hn
            | some p =>
                obtain ⟨αs, θ⟩ := p
                simpa [Value.SpineNames_m312A] using hn
          · simp [Value.SpineNames_m312A] at hn
      | variants =>
          simp only [CyclicRepr] at h
          obtain ⟨-, -, -, -, rfl, -⟩ := h
          simp [Value.SpineNames_m312A] at hn
      | _ => simp [CyclicRepr] at h
  | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f ts =>
      cases r with
      | resLoan res' ℓ' α₀' α' τ_p' c' vis' β₀' β' τ_f' ts' =>
          simp only [CyclicRepr, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, -, rfl, -, -, -, rfl, -⟩, -⟩ := h
          cases res with
          | false => simp [Value.SpineNames_m312A] at hn
          | true => simpa [Value.SpineNames_m312A] using hn
      | _ => simp [CyclicRepr] at h
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.SpineNames_m312A] at hn
      | some u => simp [Value.SpineNames_m312A] at hn
  | _ => simp [Value.SpineNames_m312A] at hn

/-- **The fact across the replacement of a whole binding by a spine-fixed cyclic representation**
    (twin of `Env.TrackedUnexposed.envWrite_cyclicRepr_m258B`). -/
theorem Env.TrackedFree_m312A.envWrite_cyclicRepr_m315B {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {i : Nat} {v v' : Value} {G : LftCtx}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hl : Ω.lookup i = some v)
    (hcr : BorrowCheck.LLBCA.CyclicRepr D Δ G v v')
    (hsf : Value.SpineFixed v v') (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.TrackedFree_m312A D L Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = v at hroot
  subst hroot
  refine h.update_m312A hget fun _ _ _ _ S y' a hrr hn _ _ hx => ?_
  obtain ⟨y, hy, hyy⟩ := hcr.read_back hrr
  exact ⟨S, y, hy, hyy.spineNames_back_m315B hn, hx.of_spineFixed_m258B hsf⟩

/-- **The fact across the rewrite of one shared borrow's type annotations**: a leaf write. -/
theorem Env.TrackedFree_m312A.shrBorrow_retype_m315B {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {i : Nat} {v v' : Value} {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ'₀ τ' : BC.Ty} {α : Option Lifetime} (h : Env.TrackedFree_m312A D L Φ Ω)
    (hl : Ω.lookup i = some v) (hwv : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ') v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Env.TrackedFree_m312A D L Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  exact h.envWrite_leaf_m312A (π := ⟨i, Pi⟩) (.base hl hwv rfl)
    (fun e Y hY => by simp [Value.FoldedSpineAlong] at hY)
    (fun _ h => by simp [Value.SpineNames_m312A] at h)

/-- **The fact across one checked refinement step** (twin of
    `Env.TrackedUnexposed.directRefine_m258B`). -/
theorem Env.TrackedFree_m312A.directRefine_m315B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Env.TrackedFree_m312A D L Φ Ω)
    (hr : DirectRefine D Δ Γ Ω Ω') : Env.TrackedFree_m312A D L Φ Ω' := by
  cases hr with
  | physical hl _ _ _ _ hw hi _ =>
      cases hw with
      | base _ _ hΩ =>
          subst hΩ
          exact h.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hi)
  | initial hl _ _ _ hwv _ hw => exact h.shrBorrow_retype_m315B hl hwv hw
  | current hl _ _ _ _ hwv _ hw => exact h.shrBorrow_retype_m315B hl hwv hw
  | cyclic hl hcr _ _ _ _ hw hsf => exact h.envWrite_cyclicRepr_m315B hl hcr hsf hw

/-- The fact across a checked refinement. -/
theorem Env.TrackedFree_m312A.refine_m315B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  induction h with
  | refl h => exact h ▸ hP
  | step h₁ _ ih => exact ih (hP.directRefine_m315B h₁)

/-- The fact across the initial preparation. -/
theorem Env.TrackedFree_m312A.initialPreparation_m315B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' :=
  Env.TrackedFree_m312A.refine_m315B h.refinement hP

/-- The fact across the cyclic preparation. -/
theorem Env.TrackedFree_m312A.cyclicPreparation_m315B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' :=
  Env.TrackedFree_m312A.refine_m315B h.refinement hP

/-! ### The symbolic expansion -/

/-- **An expanded node that is no guard of the expanded identifier names only what it named.** -/
theorem Value.spineNames_expandFn_m315B {s : SymbolicId} {b : Bool} {v : Value}
    (hg : v.isGuard s = false) {a : Lifetime} (hn : (v.expandFn s b).SpineNames_m312A a) :
    v.SpineNames_m312A a := by
  cases v with
  | adt T n cons hd τs vs ηs ζ φ =>
      cases hd with
      | none => cases cons with
        | true => simp [Value.expandFn, Value.SpineNames_m312A] at hn
        | false => simp [Value.expandFn, Value.SpineNames_m312A] at hn
      | some p =>
          obtain ⟨αs, θ⟩ := p
          cases cons with
          | true => simpa [Value.expandFn, Value.SpineNames_m312A] using hn
          | false =>
              simp only [Value.expandFn, Bool.false_eq_true, if_false, Option.map_some,
                Value.SpineNames_m312A] at hn
              rcases hn with hm | ⟨τ, hτ, ha⟩
              · exact .inl hm
              · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact .inr ⟨τ₀, hτ₀, BC.Ty.mem_lifetimes_expandFn s b τ₀ ha⟩
  | resLoan res =>
      cases res with
      | false => simp [Value.expandFn, Value.SpineNames_m312A] at hn
      | true => simpa [Value.expandFn, Value.SpineNames_m312A] using hn
  | ifThenElse s' b' w τ_i_0 τ =>
      have hne : s ≠ s' := fun he => by simp [Value.isGuard, he] at hg
      simp [Value.expandFn, hne, Value.SpineNames_m312A] at hn
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.expandFn, Value.SpineNames_m312A] at hn
      | some u => simp [Value.expandFn, Value.SpineNames_m312A] at hn
  | _ => simp [Value.expandFn, Value.SpineNames_m312A] at hn

/-- **The fact across a symbolic expansion** whose guards on `s` agree with `c` (twin of
    `Env.TrackedUnexposed.expandFn_m258B`). -/
theorem Env.TrackedFree_m312A.expandFn_m315B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (s : SymbolicId) (c : Bool) (hD : D.WellFormed) (hg : Ω.GuardsAgree s c)
    (h : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ (Ω.expandFn s c) := by
  intro d π x root' v' a ho hb hr hn hL hΦ hx
  rw [Call.Env.iterate_outFrames_expandFn] at ho hb
  have ho' : ∀ P, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, P⟩ := by
    intro P
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.expand_curFrame, Env.expand_bindings, List.length_map] at ho
    exact ho
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgr : root.GuardsAgree s c := by
    intro P b' w τ_i_0 τ hite
    have hv' := hv
    rw [Env.iterate_outFrames_getElem?] at hv'
    have hl : Ω.lookup (Call.Env.outOffset d Ω + π.pos) = some root := by
      simp [Env.lookup, hv']
    exact hg (π := ⟨Call.Env.outOffset d Ω + π.pos, P⟩) (.base hl hite)
  obtain ⟨y, hy, rfl, hgy⟩ := Value.read_back_expandFn s c root π.projs hr
  exact h d ⟨π.pos, root.backProjs s π.projs⟩ x root y a (ho' _) hv hy
    (Value.spineNames_expandFn_m315B hgy hn) hL hΦ (hx.of_expandFn_m23 hD hr hgr)

end BorrowCheck.LLBCA

end
