module

public import BorrowCheck.LLBCA.Proofs.Tests.CallPtrDeadLifetimeArg
public import BorrowCheck.LLBCA.Proofs.FnPtrFresh
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedFresh

@[expose] public section

/-! Counterexample E9 under the *ghost-lifetime* design (`reports/ghost-phase0.md`, §2 (d)).
Reuses the definitions of `Tests/CallPtrDeadLifetimeArg.lean`.

At the pointer call `p⟨⟩(x)` of E9, the pre-call reorganization adds a fresh `γ` below every
live lifetime and marks it as a ghost (`Γ₀ = Γ_γ`, `Γ₀.ghosts = {γ}`), and the lifetime
parameter is instantiated with `σ('a) = γ`. Then

* the liveness premise of `Eval-CallPtr-Body-*` (`Γ₀ ⊢ σ('a)` live) holds in the *machine*
  context `Γ₀` (`ghost.e9_param_live`); the BC replay of the callee sees `γ` live and frozen;
* the argument premise `⊢_ghost x ≤ S_x[γ]` (the mixed typing `HasTypeGhost`, whose
  function-pointer comparisons are checked in the *typing* context `Γ₀♭ = kill(Γ₀, {γ})`), holds for every argument whose BC type is below `V` in the caller's
  context `Γ` (`ghost.e9_arg_hasType`), where E9's current premise `has_type(Γ₀, x, S_x[λ])`
  (more generally, the premise at any `G` for which `σ('a)` stays live in `kill(Γ₀, G)`)
  is unsatisfiable for every live `λ` (`e9.callPtrBody_premises_fail`);
* the ghost is invisible to the typing of the caller: `Γ ≤ Γ₀♭` (`ghost.e9_ctx_le`).

Not imported by any aggregator (a test). -/

namespace BorrowCheck.BC

/-- `V ≤ S_x[γ]` as soon as `γ` is dead (`Lft-Dead-Le` for the opened `γ ≤ β`). -/
theorem ghost.e9_argSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    Subtype D Δ Γ Α e9.V (e9.arg (some (.free γ))) := by
  refine .fnPtr (βs := []) rfl rfl rfl ⟨rfl, List.nodup_nil, by simp⟩ (by
      simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]) rfl (by
      simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]) (by
      simp [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
        LftCtx.SatisfiesList]) ?_ (.refl rfl)
  intro k hk
  match k, hk with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map]
    refine e9.inner_sub D Δ _ ∅ (some γ) ?_
    intro β _ hne
    refine .deadLe (.mem ?_)
    intro h
    rcases (LftCtx.extend_nil_live _ [β] γ).mp h with h | h
    · exact hγ ((LftCtx.extend_nil_live Γ [] γ).mp h |>.resolve_right (by simp))
    · exact hne γ rfl (List.mem_singleton.mp h)

/-- The caller's typing context weakens to the typing context of the call (`γ` is a ghost). -/
theorem ghost.e9_ctx_le {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    Ctx.Le Γ ((Γ.freshBelow γ).killSet {γ}) := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · have hl : LftLive Γ c.shorter := (Γ.liveValid c hc).1
    exact ((LftLe.assum (α := c.shorter) hc).freshBelow_of_live hl).killSet_mono _
  · by_cases hxγ : x = γ
    · subst hxγ; exact LftDead.killSet_mem _ (Finset.mem_singleton_self _)
    · refine LftDead.killSet_mono _ (.mem fun h => ?_)
      rcases Finset.mem_insert.mp h with h | h
      · exact hxγ h
      · exact hx h

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The liveness premise of the ghost `Eval-CallPtr-Body-*`, in the machine context. -/
theorem ghost.e9_param_live {Γ : BC.LftCtx} {γ : Lifetime} {σ : BC.Subst}
    (hσ : σ.applyLft ⟨"a"⟩ = γ) :
    ∀ (i : Nat) α, e9.decl.lifetimes[i]? = some α →
      BC.LftLive (Γ.freshBelow γ) (σ.applyLft α) := by
  intro i α h
  match i, h with
  | 0, h =>
    simp only [e9.decl, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [hσ]
    exact Finset.mem_insert_self _ _

/-- **E9 under ghosts: the argument premise holds** in the mixed typing `⊢_ghost` of
    `Eval-CallPtr-Body-*` (`HasTypeGhost`, whose function-pointer comparisons are read in
    `Γ₀^ghost = kill(Γ₀, {γ})`), for every argument `υ` whose BC type is below the visible
    input `V` in the caller's context `Γ` (as BC `Eval-CallPtr` guarantees, possibly after
    the pre-call reorganization). `Γ₀` is the machine context `Γ_γ` of the call, with the
    ghost `γ`; `γ` is fresh, so it does not occur in the argument's type. -/
theorem ghost.e9_arg_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γ₀ : LftCtx}
    {γ : Lifetime} {σ : BC.Subst} (hγ : γ ∉ Γ.live)
    (hΓ₀ : Γ₀.toLftCtx = Γ.freshBelow γ) (hG : Γ₀.ghosts = {γ})
    (hσ : σ.applyLft ⟨"a"⟩ = γ)
    {υs : Nat → Value} (hV : BC.Subtype D Δ.toBC Γ ∅ (υs 0).toBC BC.e9.V)
    (hγυ : γ ∉ (υs 0).toBC.allLifetimes) :
    ∀ k < e9.decl.inputs.length, ∀ x τ, e9.decl.inputs[k]? = some (x, τ) →
      HasTypeGhost D Δ Γ₀ ∅ (υs k) (τ.subst σ) := by
  intro k hk x τ h
  match k, hk with
  | 0, _ =>
    simp only [e9.decl, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [HasTypeGhost, hG, HasTypeMixed, BC.Value.subst, BC.Subst.shift, List.map,
      Option.map, BC.LftVar.rename]
    have hσ' : σ.lft ⟨"a"⟩ = γ := hσ
    rw [hσ']
    have hdead : γ ∉ (Γ₀.toLftCtx.killSet {γ}).live := fun h =>
      (BC.LftDead.killSet_mem Γ₀.toLftCtx (Finset.mem_singleton_self γ)).not_live h
    have h₁ : SubtypeMixed D Δ Γ₀ {γ} .circ ∅ (υs 0).toBC BC.e9.V :=
      (SubtypeMixed.of_bc (Γ := LftCtx.ofBC Γ) (G := ∅) hV).freshBelow hΓ₀
        (Finset.empty_subset _) hγ hγυ
        (by simp [BC.Value.allLifetimes, BC.LftVarConstraint.lifetimes])
        (by simp [BC.LftSet.lifetimes])
    have h₂ : SubtypeMixed D Δ Γ₀ {γ} .circ ∅ BC.e9.V (BC.e9.arg (some (.free γ))) :=
      .fnPtr rfl rfl (BC.ghost.e9_argSubtype D Δ.toBC _ ∅ hdead)
    exact .transRule h₁ h₂

end BorrowCheck.LLBCA

end
