module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.Tactics.StorageDead

/-!
# The validity hypothesis `hval` of the fold's pass (ledger #15)

`reports/bc3-inv-crossing.md` §2.3, `reports/bc3-hcs-design-v17.md` R27.11. A Reorg-Fold hiding
`γ⃗` (`BCFoldStep`) writes the folded type `τ'` at the path `π` of the folded place and requires
`kill(Γ, γ⃗) ⊢ valid(Ω')` of the result. `Env.FoldHval` states this of the BC view of an LLBCα
environment. It depends on the BC view only, and every step of the fold's pass keeps the BC view
(`Env.FoldPassStep`, third conjunct), so it is preserved for free; the lemmas below state it for
`Env.FoldPassStep` and for each kind of step the pass takes (PIN, NORM, LOWER, WRAP, outer WRAP).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only, **`hval`**: writing the folded type `τ'` at the path `π` of the folded place in the
    BC view (renamed by `σ`) of `Ω` gives an environment whose lifetimes are valid in
    `kill(Γ, γ⃗)` (the `BC.Env.ValidLifetimes` premise of Reorg-Fold). -/
def Env.FoldHval (Γ : BC.LftCtx) (γs : List Lifetime) (π : BC.Path) (τ' : BC.Ty)
    (σ : SymbolicId → SymbolicId) (Ω : Env) : Prop :=
  ∃ E_r, BC.Env.Write (Ω.toBCWithSymbolicIds σ) π τ' E_r ∧
    BC.Env.ValidLifetimes (Γ.kill γs.toFinset) E_r

section
variable {Γ : BC.LftCtx} {γs : List Lifetime} {π : BC.Path} {τ' : BC.Ty}
  {σ : SymbolicId → SymbolicId}

/-- `hval` depends on the BC view only. -/
theorem Env.FoldHval.of_toBC_eq {Ω Ω' : Env} (hto : Ω'.toBC = Ω.toBC)
    (h : Env.FoldHval Γ γs π τ' σ Ω) : Env.FoldHval Γ γs π τ' σ Ω' := by
  unfold Env.FoldHval Env.toBCWithSymbolicIds at *
  rw [hto]
  exact h

theorem Env.FoldHval.congr_toBC {Ω Ω' : Env} (hto : Ω'.toBC = Ω.toBC) :
    Env.FoldHval Γ γs π τ' σ Ω' ↔ Env.FoldHval Γ γs π τ' σ Ω :=
  ⟨Env.FoldHval.of_toBC_eq hto.symm, Env.FoldHval.of_toBC_eq hto⟩

/-- A step of the fold's pass keeps `hval`. -/
theorem Env.FoldPassStep.foldHval {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} (hstep : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (h : Env.FoldHval Γ γs π τ' σ Ω) : Env.FoldHval Γ γs π τ' σ Ω' :=
  h.of_toBC_eq hstep.2.2.1

/-- **PIN** (Reorg-PinDeadMutableBorrow, `fold_pass_pin`) keeps `hval`. -/
theorem Env.SimInvariant.pinDeadMutBorrow_foldHval {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Ω Ω' : Env} {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hm : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π_b.projs)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) ∅ v_c.toBC τ_p)
    (hw : EnvWrite Ω π_b (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω')
    (hloc : π_b.pos < Ω.curFrame.bindings.length ∨ ¬ root.VisibleAlong π_b.projs)
    (h : Env.FoldHval Γ γs π τ' σ Ω) : Env.FoldHval Γ γs π τ' σ Ω' :=
  h.of_toBC_eq (hinv.pinDeadMutBorrow hget hm hpa hsub hw hloc).2.2

/-- **NORM** (`Env.NormStepAtDepthF`, `fold_pass_norm`) keeps `hval`. -/
theorem Env.NormStepAtDepthF.foldHval {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ₀ Ω)
    (hn : Env.NormStepAtDepthF D Δ Γ₀ i Ω Ω') (h : Env.FoldHval Γ γs π τ' σ Ω) :
    Env.FoldHval Γ γs π τ' σ Ω' :=
  h.of_toBC_eq (hn.simInvariantCore_outer hinv).2.2.1

/-- **LOWER** (`Env.LowerStepAtDepthF`) keeps `hval`. -/
theorem Env.LowerStepAtDepthF.foldHval {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ₀ Ω)
    (hl : Env.LowerStepAtDepthF D Δ Γ₀ i Ω Ω') (h : Env.FoldHval Γ γs π τ' σ Ω) :
    Env.FoldHval Γ γs π τ' σ Ω' :=
  h.of_toBC_eq (hl.simInvariantCore_outer hinv).2.2.1

/-- **WRAP** at depth (`Env.WrapStepAtDepthF`, `fold_pass_wrap`) keeps `hval`. -/
theorem Env.WrapStepAtDepthF.foldHval {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (hwr : Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ₀ Ω Ω') (hvv : Env.VariantsValid Γ₀ Ω)
    (h : Env.FoldHval Γ γs π τ' σ Ω) : Env.FoldHval Γ γs π τ' σ Ω' :=
  h.of_toBC_eq (hwr.reorg hwf hacyc hcc hlive hvv).2.2.2.2.1

/-- An **outer WRAP** at depth (`Env.OuterWrapStepAtDepthF`) keeps `hval`. -/
theorem Env.OuterWrapStepAtDepthF.foldHval {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Tr : Lifetime → Prop} {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (hwr : Env.OuterWrapStepAtDepthF D Δ Γ₀ Tr Ω Ω') (hlive : Env.WrapStepPathLive D Γ₀ Ω Ω')
    (hvv : Env.VariantsValid Γ₀ Ω)
    (h : Env.FoldHval Γ γs π τ' σ Ω) : Env.FoldHval Γ γs π τ' σ Ω' :=
  hwr.toWrapStepAtDepthF.foldHval hwf hacyc hcc hlive hvv h

/-! ### Reading `hval` at a visible header -/

/-- The BC view of a visible child of a value with valid lifetimes has valid lifetimes. -/
theorem Value.toBC_allValid_visibleChildAt {Ξ : BC.LftCtx} {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) (hv : v.toBC.ValidLifetimes Ξ) :
    c.toBC.ValidLifetimes Ξ := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.toBC, BC.Ty.ValidLifetimes_tuple] at hv
          exact hv _ (List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩)
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow] at hv
          exact hv.2.2
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan] at hv
          exact hv.2
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | false =>
              simp only [Value.toBC] at hv
              exact hv
          | true =>
              simp only [Value.toBC, BC.Ty.ValidLifetimes_shrLoan] at hv
              exact hv.2
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.toBC, BC.Ty.ValidLifetimes_resLoan] at hv
              exact hv.2.2.2.1
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.ValidLifetimes_box] at hv
          exact hv
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.toBC, BC.Ty.ValidLifetimes_cons] at hv
              exact hv _ (List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩)
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.visibleChildAt, hn, if_true] at h
            simp only [Value.toBC, BC.Ty.ValidLifetimes_variants] at hv
            exact hv _ (List.mem_set hn _) _ (List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩)
          · simp [Value.visibleChildAt, hn] at h
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, if_false,
                BC.Ty.ValidLifetimes_ifThenElse] at hv
              exact hv.2
          | true =>
              simp only [Value.toBC, if_true, BC.Ty.ValidLifetimes_ifThenElse] at hv
              exact hv.1
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- The BC view of a value read along a visible path, in a value with valid lifetimes, has valid
    lifetimes. -/
theorem Read.toBC_allValid {Ξ : BC.LftCtx} {v r : Value} {P : PathElems} (h : Read v P r)
    (hvis : v.VisibleAlong P) (hv : v.toBC.ValidLifetimes Ξ) :
    r.toBC.ValidLifetimes Ξ := by
  induction P generalizing v with
  | nil =>
      cases Read.det h (.base rfl rfl)
      exact hv
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hvis'⟩ := Value.visibleAlong_cons.mp hvis
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact ih hcr hvis' (Value.toBC_allValid_visibleChildAt hc' hv)

/-- `hval` at a binding of the BC view that the Reorg-Fold does not write. -/
theorem Env.FoldHval.allValid_of_ne {Ω : Env} (h : Env.FoldHval Γ γs π τ' σ Ω) {j : Nat}
    (hj : j ≠ π.pos) {x : String} {τ : BC.Ty} (hget : Ω.toBC.bindings[j]? = some (x, τ)) :
    τ.ValidLifetimes (Γ.kill γs.toFinset) := by
  obtain ⟨E_r, hw, hvalid⟩ := h
  cases hw with
  | @base _ τ_w _ _ he =>
      subst he
      have hget' : (Ω.toBCWithSymbolicIds σ).bindings[j]? = some (x, τ.substSymbolicIds σ) := by
        simp [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds, hget]
      have hmem : (x, τ.substSymbolicIds σ) ∈
          ((Ω.toBCWithSymbolicIds σ).update π.pos τ_w).bindings := by
        apply List.mem_of_getElem? (i := j)
        rw [BC.Tactics.Env.update_getElem?, hget']
        simp [hj]
      exact (allValidLifetimes_substSymbolicIds σ _ τ).mp (hvalid _ _ hmem)

/-- `hval` at a named binding of the BC view other than the written one. -/
theorem Env.FoldHval.allValid_of_mem {Ω : Env} (h : Env.FoldHval Γ γs π τ' σ Ω) {x : String}
    {τ : BC.Ty} (hmem : (x, τ) ∈ Ω.toBC.bindings)
    (hx : ∀ τ₀, Ω.toBC.bindings[π.pos]? ≠ some (x, τ₀)) :
    τ.ValidLifetimes (Γ.kill γs.toFinset) := by
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  have hget' : Ω.toBC.bindings[j]? = some (x, τ) := List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩
  refine h.allValid_of_ne (fun he => hx τ ?_) hget'
  rw [← he]
  exact hget'

/-- A named binding of the current frame is seen by BC. -/
theorem Env.mem_toBC_of_mem_curFrame {Ω : Env} {x : String} {root : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings) :
    (x, root.toBC) ∈ Ω.toBC.bindings :=
  List.mem_filterMap.mpr ⟨_, hmem, rfl⟩

/-- **`hval` at a visible header** (the input `hβ` of `Env.foldPass_anchorPath_dead`): in a binding
    of the BC view that the Reorg-Fold does not write, the lifetimes of the header of a folded value
    read along a visible path are `∅` or live in `kill(Γ, γ⃗)`. -/
theorem Env.FoldHval.header_live {Ω : Env} (h : Env.FoldHval Γ γs π τ' σ Ω) {x : String}
    {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings)
    (hx : ∀ τ₀, Ω.toBC.bindings[π.pos]? ≠ some (x, τ₀))
    {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hvis : root.VisibleAlong Q₀) :
    (∀ β ∈ αs, BC.LftValid (Γ.kill γs.toFinset) β) ∧
      ∀ τ ∈ τs, τ.ValidLifetimes (Γ.kill γs.toFinset) := by
  have hK := Read.toBC_allValid hr hvis
    (h.allValid_of_mem (Env.mem_toBC_of_mem_curFrame hmem) hx)
  simp only [Value.toBC, BC.Ty.ValidLifetimes_adt] at hK
  refine ⟨fun β hβ => ?_, hK.2⟩
  have h1 := hK.1 _ (List.mem_flatMap.mpr ⟨β, hβ, List.mem_singleton_self _⟩)
  rcases β with _ | b
  · exact BC.LftValid_none
  · simpa [BC.LftValidV, BC.LftVar.toFree?] using h1

end

end BorrowCheck.LLBCA

end
