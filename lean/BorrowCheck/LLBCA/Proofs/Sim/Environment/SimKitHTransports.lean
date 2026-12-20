module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Kit transports without the header-relative dead forms (proof layer)

`reports/bc3-hcs-design-v17.md` R27.26 §4, route (K); `reports/bc3-w2-r2b.md`, `bc3-w2-r2c.md`. The
evaluation and reorganization producers transport the conjuncts `Env.SimKitB`
(`pmb_anchors_hidden`, `phi_fold_exists`; `VarFrozen.lean`) across their step;
the E2 conjunct of the kit (`dead_forms_outer`; `dead_forms`, `pinned_dead_forms` and, in `sim_inv`,
`dead_forms_outer` itself are derived) of the target comes from the kit `Env.SimKitH`
(`Env.SimInvariant.PreFlip.toSimB`, `Env.SimInvariant.Base.toSimB`), which every producer supplies.

This file holds the step transports of `Env.SimKitB` at the evaluation shapes (pushes, pops, stack
collapses, wraps, moves, swaps). The per-binding assembly is `Env.SimKitB.of_parts`
(`KitSteps.lean`), the generic ones `SimKitBase.lean`; the hidden-loan wrap is
`Env.SimKitB.hiddenWrapPush` (`Rvalue/HiddenWrapLost.lean`). -/

/-! ### Pushing and popping a value without hidden lifetimes -/

/-- **Pushing an anonymous value without hidden lifetimes**. -/
theorem Env.SimKitB.consAnon_plain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {u : Value} (hk : Env.SimKitB D Δ Γ Ω)
    (hu : u.hidden = []) (hpfe : Value.PhiFoldExistsV u)
    (hpmb : Value.PmbAnchorsHidden (Env.hctx Γ Ω) u) : Env.SimKitB D Δ Γ (Env.consAnon u Ω) := by
  have hK : Env.hctx Γ (Env.consAnon u Ω) = Env.hctx Γ Ω := Env.hctx_consAnon_of_hidden_nil hu
  refine Env.SimKitB.of_parts ?_ ?_
  · exact (Env.phiFoldExists_iff_in.mp hk.phiFoldExists).consAnon hpfe
  · rw [hK]
    exact (Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden).consAnon hpmb

/-- **Popping an anonymous value without hidden lifetimes**. -/
theorem Env.SimKitB.of_consAnon_plain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {u : Value} (hk : Env.SimKitB D Δ Γ (Env.consAnon u Ω)) (hu : u.hidden = []) :
    Env.SimKitB D Δ Γ Ω := by
  have hK : Env.hctx Γ (Env.consAnon u Ω) = Env.hctx Γ Ω := Env.hctx_consAnon_of_hidden_nil hu
  refine Env.SimKitB.of_parts ?_ ?_
  · exact (Env.phiFoldExists_iff_in.mp hk.phiFoldExists).of_consAnon
  · rw [← hK]
    exact (Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden).of_consAnon

/-- **Pushing a leaf without hidden lifetimes** (literals, function
    pointers, fresh shared borrows). -/
theorem Env.SimKitB.consAnon_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {u : Value} (hk : Env.SimKitB D Δ Γ Ω)
    (hu : u.hidden = []) (hleaf : ∀ e, u.childAt e = none)
    (hpmb : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, u ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (hφ : ∀ T n cons hdr τs vs ηs ζ, u ≠ .adt T n cons hdr τs vs ηs ζ true) :
    Env.SimKitB D Δ Γ (Env.consAnon u Ω) :=
  hk.consAnon_plain hu (.of_leaf hleaf hφ) (.of_leafNode hleaf hpmb)

/-! ### Collapsing the stack into a tuple or a constructor application -/

/-- **Collapsing the top `vals` of the stack into a tuple or a constructor application without
    hidden lifetimes** (Rv-Tuple, Rv-Adt). -/
theorem Env.SimKitB.consAnon_stack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω₀ : Env}
    {vals : List Value} {w : Value} (hk : Env.SimKitB D Δ Γ (Env.consAnonList vals.reverse Ω₀))
    (hw : w = .tuple vals ∨ ∃ T n τs, w = .adt T n true none τs vals [] none false) :
    Env.SimKitB D Δ Γ (Env.consAnon w Ω₀) := by
  set Ωs := Env.consAnonList vals.reverse Ω₀ with hΩs
  have hK : Env.hctx Γ (Env.consAnon w Ω₀) = Env.hctx Γ Ωs := by
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · exact Env.hctx_consAnon_tuple Γ vals Ω₀
    · exact Env.hctx_consAnon_adt_nil Γ T n true none τs vals none false Ω₀
  have hmemv : ∀ {i : Nat} (hi : i < vals.length), (BC.Binder.anon, vals[i]) ∈ Ωs.bindings := by
    intro i hi
    rw [hΩs, Env.bindings_consAnonList]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨vals[i], List.mem_reverse.mpr
      (List.getElem_mem hi), rfl⟩)
  have hmem₀ : ∀ p ∈ Ω₀.bindings, p ∈ Ωs.bindings := fun p hp => by
    rw [hΩs, Env.bindings_consAnonList]
    exact List.mem_append_right _ hp
  have hchild : ∀ e c, w.childAt e = some c → ∃ i, ∃ hi : i < vals.length, c = vals[i] := by
    intro e c hc
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨i, hi, rfl⟩
      | _ => simp [Value.childAt] at hc
    · cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨i, hi, rfl⟩
      | _ => simp [Value.childAt] at hc
  have hpfe := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  refine Env.SimKitB.of_parts ?_ ?_
  · refine (hpfe.of_bindings hmem₀).consAnon (Value.PhiFoldExistsV.of_node ?_ fun e c hc => ?_)
    · intro T n cons hdr τs vs ηs ζ he
      rcases hw with rfl | ⟨T', n', τs', rfl⟩
      · cases he
      · cases he
    · obtain ⟨i, hi, rfl⟩ := hchild e c hc
      exact hpfe _ _ (hmemv hi)
  · rw [hK]
    refine Env.PmbAnchorsHiddenIn.consAnon (fun b v hm => hpmb b v (hmem₀ _ hm))
      (Value.PmbAnchorsHidden.of_node ?_ fun e c hc => ?_)
    · intro ℓ α₀ β τ_p_0 τ_p τ_c c he
      rcases hw with rfl | ⟨T', n', τs', rfl⟩
      · cases he
      · cases he
    · obtain ⟨i, hi, rfl⟩ := hchild e c hc
      exact hpmb _ _ (hmemv hi)

/-! ### Wrapping the top value -/

/-- **Wrapping the top anonymous value** (Rv-New). -/
theorem Env.SimKitB.wrapTop {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {u v : Value} {e₀ : PathElem} (hk : Env.SimKitB D Δ Γ (Env.consAnon v Ω))
    (hwr : Value.WrapOf u v e₀)
    (hpmbN : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, u ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (hφN : ∀ T n cons hdr τs vs ηs ζ, u ≠ .adt T n cons hdr τs vs ηs ζ true)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω).hidden ↔ a ∈ (Env.consAnon v Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω).anchors ↔ p ∈ (Env.consAnon v Ω).anchors) :
    Env.SimKitB D Δ Γ (Env.consAnon u Ω) := by
  have hK : Env.hctx Γ (Env.consAnon u Ω) = Env.hctx Γ (Env.consAnon v Ω) := Env.hctx_congr hH hA
  have hpfe := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  refine Env.SimKitB.of_parts ?_ ?_
  · exact hpfe.of_consAnon.consAnon (hpfe.top.wrap hwr
      fun T n cons hdr τs vs ηs ζ he => absurd he (hφN T n cons hdr τs vs ηs ζ))
  · rw [hK]
    exact hpmb.of_consAnon.consAnon ((hpmb .anon v (by simp)).wrap hwr hpmbN)

/-! ### Writing a visible place of the current frame and pushing -/

/-- No pinned mutable borrow is dereferenced along a visible path. -/
theorem Env.noPmbDeref_of_visible {Ω : Env} {π : Path} {x : String} {root : Value}
    (hbr : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hvr : root.VisibleAlong π.projs) :
    ¬ ∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
      (τ_p_0 τ_p τ_c : BC.Ty) (c : Value), π.projs = R ++ .deref :: S ∧
      EnvRead Ω ⟨π.pos, R⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) := by
  rintro ⟨R, S, ℓ, α₀, β, τ_p_0, τ_p, τ_c, c, hP, hR⟩
  obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hR
  change Ω.bindings[π.pos]? = _ at hb'
  rw [hbr] at hb'
  cases hb'
  rw [hP] at hvr
  have := ((Read.visibleAlong_append hrd _).mp hvr).2
  simp [Value.VisibleAlong] at this

/-- **Writing a leaf at a visible place of the current frame and pushing the value read there**,
    possibly wrapped (Op-Move, Rv-MutBorrow). -/
theorem Env.SimKitB.movePush {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω₀ Ω₁ : Env}
    {π : Path} {v nt u : Value} (hk : Env.SimKitB D Δ Γ Ω₀)
    (hr : EnvRead Ω₀ π v) (hw : EnvWrite Ω₀ π nt Ω₁) (hvis : Ω₀.VisiblePath π)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω₀.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω₀.anchors)
    (hleaf : ∀ e, nt.childAt e = none)
    (hntpmb : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (hntphi : ∀ T n cons hdr τs vs ηs ζ, nt ≠ .adt T n cons hdr τs vs ηs ζ true)
    (hu : u = v ∨ (∃ e₀, Value.WrapOf u v e₀ ∧
      (∀ ℓ α₀ β τ_p_0 τ_p τ_c c, u ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) ∧
      (∀ T n cons hdr τs vs ηs ζ, u ≠ .adt T n cons hdr τs vs ηs ζ true) ∧
      (∀ ℓ α₀ α τ_p_0 τ_p w, u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → α₀ ∉ Ω₀.hidden)) ∨
      ∃ e₀, Value.WrapOf v u e₀) :
    Env.SimKitB D Δ Γ (Env.consAnon u Ω₁) := by
  have hK : Env.hctx Γ (Env.consAnon u Ω₁) = Env.hctx Γ Ω₀ :=
    Env.hctx_congr hH hA (by cases hw; subst_vars; rfl)
  obtain ⟨x, root, hbr, hvr⟩ := hvis
  have hrr : Read root π.projs v := by
    obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hbr] at hb'
    cases hb'
    exact hrd
  have hmem : (BC.Binder.named x, root) ∈ Ω₀.bindings := List.mem_of_getElem? hbr
  have hpfev : Value.PhiFoldExistsV v :=
    ((Env.phiFoldExists_iff_in.mp hk.phiFoldExists) _ _ hmem).read hrr
  have hpmbv : Value.PmbAnchorsHidden (Env.hctx Γ Ω₀) v :=
    ((Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden) _ _ hmem).read hrr
  have hpfeu : Value.PhiFoldExistsV u := by
    rcases hu with h | h | h
    · rw [h]; exact hpfev
    · obtain ⟨e₀, hwr, -, hφ, -⟩ := h
      exact hpfev.wrap hwr fun T n cons hdr τs vs ηs ζ he => absurd he (hφ T n cons hdr τs vs ηs ζ)
    · obtain ⟨e₀, hwr⟩ := h
      exact hpfev.read hwr.read_child
  have hpmbu : Value.PmbAnchorsHidden (Env.hctx Γ Ω₀) u := by
    rcases hu with h | h | h
    · rw [h]; exact hpmbv
    · obtain ⟨e₀, hwr, hp, -⟩ := h
      exact hpmbv.wrap hwr hp
    · obtain ⟨e₀, hwr⟩ := h
      exact hpmbv.read hwr.read_child
  refine Env.SimKitB.of_parts ?_ ?_
  · exact ((Env.phiFoldExists_iff_in.mp hk.phiFoldExists).envWrite hw
      (Value.PhiFoldExistsV.of_leaf hleaf hntphi)).consAnon hpfeu
  · rw [hK]
    refine (Env.PmbAnchorsHiddenIn.envWrite (Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden)
      hw hr ?_ (fun h => absurd h (Env.noPmbDeref_of_visible hbr hvr))).consAnon hpmbu
    intro Q ℓ α₀ β τ_p_0 τ_p τ_c c hrd _
    obtain ⟨-, he⟩ := Read.eq_of_leaf hleaf hrd
    exact absurd he.symm (hntpmb ℓ α₀ β τ_p_0 τ_p τ_c c)

/-- **Wrapping the value of a visible place of the current frame in place and pushing a leaf
    without hidden lifetimes** (Rv-ReservedBorrow,
    Rv-SharedBorrow-Fresh). -/
theorem Env.SimKitB.wrapPlacePush {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω₀ Ω₁ : Env}
    {π : Path} {v nt u : Value} {e₀ : PathElem} (hk : Env.SimKitB D Δ Γ Ω₀)
    (hr : EnvRead Ω₀ π v) (hw : EnvWrite Ω₀ π nt Ω₁) (hvis : Ω₀.VisiblePath π)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω₀.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω₀.anchors)
    (hwr : Value.WrapOf nt v e₀)
    (hntpmb : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (hntphi : ∀ T n cons hdr τs vs ηs ζ, nt ≠ .adt T n cons hdr τs vs ηs ζ true)
    (hleaf : ∀ e, u.childAt e = none)
    (hupmb : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, u ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (huphi : ∀ T n cons hdr τs vs ηs ζ, u ≠ .adt T n cons hdr τs vs ηs ζ true) :
    Env.SimKitB D Δ Γ (Env.consAnon u Ω₁) := by
  have hK : Env.hctx Γ (Env.consAnon u Ω₁) = Env.hctx Γ Ω₀ :=
    Env.hctx_congr hH hA (by cases hw; subst_vars; rfl)
  obtain ⟨x, root, hbr, hvr⟩ := hvis
  have hrr : Read root π.projs v := by
    obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hbr] at hb'
    cases hb'
    exact hrd
  have hmem : (BC.Binder.named x, root) ∈ Ω₀.bindings := List.mem_of_getElem? hbr
  have hpfev : Value.PhiFoldExistsV v :=
    ((Env.phiFoldExists_iff_in.mp hk.phiFoldExists) _ _ hmem).read hrr
  have hpmbv : Value.PmbAnchorsHidden (Env.hctx Γ Ω₀) v :=
    ((Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden) _ _ hmem).read hrr
  refine Env.SimKitB.of_parts ?_ ?_
  · exact ((Env.phiFoldExists_iff_in.mp hk.phiFoldExists).envWrite hw
      (hpfev.wrap hwr fun T n cons hdr τs vs ηs ζ he => absurd he (hntphi T n cons hdr τs vs ηs ζ))).consAnon
      (.of_leaf hleaf huphi)
  · rw [hK]
    exact (Env.PmbAnchorsHiddenIn.envWrite (Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden)
      hw hr (hpmbv.wrap hwr hntpmb) (fun h => absurd h (Env.noPmbDeref_of_visible hbr hvr))).consAnon
      (.of_leafNode hleaf hupmb)

/-- **Swapping the top anonymous value into a visible place of the current frame** and pushing
    the old value of the place (Eval-Assign). -/
theorem Env.SimKitB.swapPlace {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ : Env}
    {π : Path} {u v : Value} (hk : Env.SimKitB D Δ Γ (Env.consAnon u Ω))
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π u Ω₁) (hvis : Ω.VisiblePath π)
    (hH : ∀ a, a ∈ (Env.consAnon v Ω₁).hidden ↔ a ∈ (Env.consAnon u Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon v Ω₁).anchors ↔ p ∈ (Env.consAnon u Ω).anchors) :
    Env.SimKitB D Δ Γ (Env.consAnon v Ω₁) := by
  set Ω' := Env.consAnon v Ω₁
  have hK : Env.hctx Γ Ω' = Env.hctx Γ (Env.consAnon u Ω) :=
    Env.hctx_congr hH hA (by cases hw; subst_vars; rfl)
  obtain ⟨x, root, hbr, hvr⟩ := hvis
  have hrr : Read root π.projs v := by
    obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hbr] at hb'
    cases hb'
    exact hrd
  have hbr0 : (Env.consAnon u Ω).bindings[π.pos + 1]? = some (BC.Binder.named x, root) := by
    simpa using hbr
  have hmem : (BC.Binder.named x, root) ∈ (Env.consAnon u Ω).bindings :=
    List.mem_of_getElem? hbr0
  have hpfe := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  refine Env.SimKitB.of_parts ?_ ?_
  · exact (hpfe.of_consAnon.envWrite hw hpfe.top).consAnon ((hpfe _ _ hmem).read hrr)
  · rw [hK]
    exact (Env.PmbAnchorsHiddenIn.envWrite hpmb.of_consAnon hw hr (hpmb .anon u (by simp))
      (fun h => absurd h (Env.noPmbDeref_of_visible hbr hvr))).consAnon ((hpmb _ _ hmem).read hrr)

end BorrowCheck.LLBCA

end
