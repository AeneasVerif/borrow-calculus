module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Parametric.Weakening
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution

@[expose] public section

/-!
# Spike (B18, parametric callee): by-value wrapping, callee transport, unwrapping

SPIKE FILE — not imported by the main build (parametric callee simulation
spike, step S2).

* `parametric_sourceTransport`: the unchanged callee transport
  `callee_sourceTransport`, instantiated with the type arguments `var T#_j`
  (fresh names of the extended context `Δ'`), needs none of the liveness,
  endability and callability facts on the actual type arguments that make B18
  false: every type-argument premise is discharged by the constraints recorded
  for `T#_j` in `Δ'`.
* `wrap_byValue`: a by-value argument `υ` of the concrete type `⌊τ_j⌋ = Δ'[T#_j]`
  wraps to `Var T#_j υ`, typed at `var T#_j` and locally well-formed, under the
  payload conditions of `Value.WellFormed` (frozen content).
* `unwrap_subtype`: a BC subtyping derivation of the callee (in `Δ'`) is mapped to
  the caller (in `Δ`) by the substitution `T#_j ↦ ⌊τ_j⌋`.
-/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.LLBCA

/-- **The callee transport at the type arguments `var T#⃗`.** Compare with the
    direct-call use of `callee_sourceTransport`, which needs `hlLive`, `heargs`
    and `hcallτ` on the actual (concrete) type arguments. -/
theorem parametric_sourceTransport
    {D : BC.DeclCtx} {Δ' : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {Ts : List String}
    {saved : Env}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlenτ : f_d.typeVars.length = Ts.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      (Ts.map BC.Value.var)[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs (Ts.map BC.Value.var) saved)
    (hnames : ∀ T ∈ Ts, Δ'.Contains T)
    (hmoveC : ∀ j T, Ts[j]? = some T → f_d.moveClause j = true → TyVarMove Δ' T)
    (hforgetC : ∀ j T, Ts[j]? = some T → f_d.forgetClause j = true → TyVarForget Δ' T)
    (hcallC : ∀ j T, Ts[j]? = some T → f_d.callableClause j = true →
      TyVarCallable Δ' T)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) :
    SourceTransport D Δ' Γ₀ Γ f_d σ saved := by
  have hvar : ∀ τ ∈ Ts.map BC.Value.var, ∃ T ∈ Ts, τ = BC.Value.var T := by
    intro τ hτ
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hτ
    exact ⟨T, hT, rfl⟩
  have hget : ∀ (j : Nat) (τ : BC.Value), (Ts.map BC.Value.var)[j]? = some τ → ∃ T, Ts[j]? = some T ∧ τ = BC.Value.var T := by
    intro j τ hj
    rw [List.getElem?_map] at hj
    cases hT : Ts[j]? with
    | none => simp [hT] at hj
    | some T =>
        rw [hT] at hj
        exact ⟨T, rfl, (Option.some.inj hj).symm⟩
  refine callee_sourceTransport hD hwf (by simpa using hlenτ) hσlft hσty hfallback hfresh
    ?hαlive ?hw ?hsym ?hlive ?hend ?hmove ?hforget ?hcall hΓ₀
  case hαlive =>
    intro τ hτ x hx _
    obtain ⟨T, -, rfl⟩ := hvar τ hτ
    simp [BC.Value.allLifetimes] at hx
  case hw =>
    intro τ hτ
    obtain ⟨T, hT, rfl⟩ := hvar τ hτ
    exact ⟨trivial, (BC.Value.WellFormedL.var_iff).mpr (hnames T hT)⟩
  case hsym =>
    intro τ hτ
    obtain ⟨T, -, rfl⟩ := hvar τ hτ
    simp [BC.Value.symbols]
  case hlive =>
    intro τ hτ
    obtain ⟨T, -, rfl⟩ := hvar τ hτ
    simp [BC.Value.AllLiveLifetimes]
  case hend =>
    intro τ hτ
    obtain ⟨T, -, rfl⟩ := hvar τ hτ
    simp [BC.Value.Endable]
  case hmove =>
    intro j τ hj hc
    obtain ⟨T, hT, rfl⟩ := hget j τ hj
    exact hmoveC j T hT hc
  case hforget =>
    intro j τ hj hc
    obtain ⟨T, hT, rfl⟩ := hget j τ hj
    exact .var rfl (hforgetC j T hT hc)
  case hcall =>
    intro j τ hj hc
    obtain ⟨T, hT, rfl⟩ := hget j τ hj
    simpa [BC.Value.Callable, BC.Value.CallableAt] using hcallC j T hT hc

/-- **Wrapping a by-value argument.** The premises are exactly the type-variable
    clause of `Value.WellFormed`; the non-trivial ones are `hfrozen` (the payload
    is frozen in the callee context) and, through `TyVarCtx.WellFormed`, the
    frozenness of the concretization `Δ'[T]`. -/
theorem wrap_byValue {D : BC.DeclCtx} {Δ' : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {τ_j : BC.Value} {υ : Value}
    (hT : Δ'.types T = some τ_j)
    (hwfυ : υ.WellFormed D Δ' Γ Α true)
    (htype : HasType D Δ' Γ Α υ τ_j)
    (hfrozen : υ.Frozen Γ)
    (hwfτ : BC.Value.WellFormed D Δ'.toBC τ_j)
    (hforget : TyVarForget Δ' T → Forgettable D Δ' Γ ∅ false υ) :
    (Value.var T υ).WellFormed D Δ' Γ Α ∧ HasType D Δ' Γ Α (.var T υ) (.var T) :=
  ⟨⟨τ_j, hT, hwfυ, htype, hfrozen, hwfτ, hforget⟩, .refl (by simp [Value.toBC])⟩

/-- The substitution `T#_j ↦ ⌊τ_j⌋` that unwraps a callee type. -/
def unwrapSubst (conc : String → Option BC.Value) : BC.Subst where
  lft := id
  ty a := (conc a).getD (.var a)

private theorem mapFree_unwrap {conc : String → Option BC.Value} (α : Option BC.LftVar) :
    BC.LftVar.mapFree (Option.map (unwrapSubst conc).applyLft) α = α := by
  rcases α with _ | (x | x)
  · rfl
  · rfl
  · rfl

private theorem rename_unwrap {conc : String → Option BC.Value} (α : Option BC.LftVar) :
    Option.map (BC.LftVar.rename (unwrapSubst conc).lft) α = id α := by
  rcases α with _ | (x | x)
  · rfl
  · rfl
  · rfl

/-- **Unwrapping a callee subtyping derivation.** A BC derivation in the callee
    context `Δ'` maps to the caller context `Δ` along `T#_j ↦ ⌊τ_j⌋`. The
    finiteness hypothesis `hfin` is needed by the substitution lemma (the forget
    constraints of `Δ'` must be covered by a finite set); the proof-side
    `TyVarCtx.WellFormed` does not record it today. -/
theorem unwrap_subtype {D : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {conc : String → Option BC.Value} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hfin : ∀ x, BC.TyVarForget Δ'.toBC x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ'.toBC.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ'.toBC x →
      BC.Forgettable D Δ.toBC Γ ∅ false ((conc x).getD (.var x)))
    (hwfv : ∀ x, BC.TyVarForget Δ'.toBC x →
      ((conc x).getD (.var x)).WellFormed D Δ.toBC)
    (hnames : ∀ x ∈ Δ'.toBC.names, ((conc x).getD (.var x)).WellFormed D Δ.toBC)
    (hcallv : ∀ x, BC.TyVarCallable Δ'.toBC x →
      x ∈ Δ'.toBC.names ∧ ((conc x).getD (.var x)).Callable D Δ.toBC)
    (ha : a.WellFormedLayout D Δ'.toBC) (hcs : a.WellFormedCS D Δ'.toBC)
    (h : BC.Subtype D Δ'.toBC Γ Α a b) :
    BC.Subtype D Δ.toBC Γ Α (a.subst (unwrapSubst conc)) (b.subst (unwrapSubst conc)) := by
  have hm : FrozenForget.LftMorphism (Option.map (unwrapSubst conc).applyLft) Γ Γ := by
    refine ⟨rfl, fun {α β} hle => ?_, fun {α} hd => ?_⟩
    · rw [mapFree_unwrap, mapFree_unwrap]
      exact hle
    · rw [mapFree_unwrap]
      exact hd
  have h' := subtype_subst hD B hm hfin hnamesB hvars hwfv hnames hcallv ha hcs h
  have hΑ : Α.image (Option.map (BC.LftVar.rename (unwrapSubst conc).lft)) = Α := by
    conv_rhs => rw [← Finset.image_id (s := Α)]
    apply Finset.image_congr
    intro α _
    exact rename_unwrap α
  rw [hΑ] at h'
  exact h'

end BorrowCheck.LLBCA.Call

end
