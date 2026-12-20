module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# Members below a `var` payload are outside the moving rests' classes (round m42, L2′/L3′)

Of the child steps of a value, the forgettability route `Env.ForgetRouteM40` stops only at a `var`
payload. A mutable borrow below such a payload at a state of the End run has its initial lifetime
and its view frozen in the phase witness's context (`var_frozen`), hence not hidden (`hidden_wf_end`)
and frozen in the context the phase starts from (`Env.varPayload_frozen_m42`). It is then a
member of none of the classes whose moving rest is asked: Route K's (`ReorgEnd.KSClass`), OUT-A's
(`ReorgEnd.KSClassA`), O1's at a non-frozen view (`ReorgEnd.KSClassO1M35`), M5's
(`ReorgEnd.KSClassM41`) and P2-K's gate class (`Env.G2Gate`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A mutable borrow below a `var` payload at a state of the phase is frozen** (m42): read at
    `π` through a `var` payload, at a state `x` with a phase witness whose context is the phase
    context of `Γ`, `Α` and the phase start `Ω₀`, its initial lifetime is frozen in `Γ` and not
    hidden at `Ω₀`, and so is its view. -/
theorem Env.varPayload_frozen_m42 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {A₀ Alpha : Finset Lifetime} {Ω_r : BC.Env} {x Ω₀ : Env}
    (hri : Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r x) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hΞ : Env.hctx (Γ₀.kill A₀) x = Env.hctx (Γ.kill Alpha) Ω₀)
    (hX : ∀ a, a ∈ x.hidden ↔ a ∈ Ω₀.hidden)
    {b : BC.Binder} {root : Value} {i : Nat} (hb : x.bindings[i]? = some (b, root))
    {P : PathElems} {name : String} {w : Value} (hv : Read root P (.var name w))
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v : Value} (hr : Read w R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) :
    (α₀ ∈ Γ.frozen ∧ α₀ ∉ Ω₀.hidden) ∧ ∀ a, α = some a → a ∈ Γ.frozen ∧ a ∉ Ω₀.hidden := by
  have hw : w.Frozen Γ₀ := hri.varFrozen _ (List.mem_of_getElem? hb) hv
  have hm := hw.read hr
  simp only [Value.Frozen] at hm
  obtain ⟨hα₀, hα, -⟩ := hm
  have key : ∀ y, y ∈ Γ₀.frozen → y ∈ Γ.frozen ∧ y ∉ Ω₀.hidden := by
    intro y hy
    have hnh : y ∉ Ω₀.hidden := by
      intro hh
      have hz : y ∈ x.hidden.toFinset ∩ Γ₀.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hX y).mpr hh),
          Finset.mem_union_right _ hy⟩
      rw [hri.hiddenWf.2.1] at hz
      exact absurd hz (Finset.notMem_empty y)
    have hy' : y ∈ (Env.hctx (Γ.kill Alpha) Ω₀).frozen := by
      rw [← hΞ]
      exact Env.frozen_subset_hctx _ x (by rw [hri.group.killSet_frozen]; exact hy)
    rw [Env.hctx_frozen, hgroup.killSet_frozen] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact ⟨h, hnh⟩
    · exact absurd (List.mem_toFinset.mp (Env.frz_subset_hidden _ _ h)) hnh
  refine ⟨key α₀ hα₀, fun a ha => ?_⟩
  subst ha
  exact key a hα

/-- **Below a `var` payload: none of the moving rests' classes** (m42). -/
theorem Env.varPayload_notClass_m42 {Γ : BC.LftCtx} {Ω₀ t : Env} {π : Path} {α₀ : Lifetime}
    {α : Option Lifetime}
    (h : (α₀ ∈ Γ.frozen ∧ α₀ ∉ Ω₀.hidden) ∧ ∀ a, α = some a → a ∈ Γ.frozen ∧ a ∉ Ω₀.hidden) :
    ¬ ReorgEnd.KSClass Γ Ω₀ t π α₀ α ∧ ¬ ReorgEnd.KSClassA Γ Ω₀ t π α₀ α ∧
      ¬ ReorgEnd.KSClassO1M35 Γ Ω₀ π α₀ α ∧ ¬ ReorgEnd.KSClassM41 Ω₀ π α₀ α ∧
      ¬ Env.OuterGateClass (Env.G2Gate Γ Ω₀) t π α₀ α := by
  obtain ⟨⟨hf, hnh⟩, hview⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hc | ⟨-, hc, -⟩, -⟩
    · exact hnh (List.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1)
    · exact hc (Finset.mem_union_left _ hf)
  · rintro ⟨-, hh, -⟩
    exact hnh (List.mem_toFinset.mp hh)
  · rintro ⟨-, -, a, rfl, -, ha⟩
    exact ha (hview a rfl).1
  · rintro ⟨-, hh, -⟩
    exact hnh hh
  · rintro ⟨-, a, -, hh, -⟩
    exact hnh (List.mem_toFinset.mp hh)

/-! ### Off `Env.ForgetRouteM40`: below a `var`, or a forget-free named path (L2′/L3′ mechanized) -/

/-- Every child step but a `var` payload is a `Value.ForgetStepM40` (a set of variants being
    guarded, `n < |V|`, as a well-formed one is). -/
theorem Value.forgetStepM40_of_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c)
    (he : e ≠ .var) (hvl : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length) :
    v.ForgetStepM40 e c := by
  by_cases hf : v.forgetChildAt e = some c
  · exact .inl (.inl hf)
  · cases v with
    | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c d =>
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at h
            subst h
            exact .inl (.inr (.inl ⟨rfl, ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl⟩))
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
    | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c d =>
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at h
            subst h
            exact .inl (.inr (.inr ⟨rfl, ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩))
        | var | loan | deref | bot | field | ifThenElse => simp [Value.childAt] at h
    | adt T n cons αs τs vs ηs ζ φ =>
        cases e with
        | field i =>
            cases ζ with
            | none => simp_all [Value.childAt, Value.forgetChildAt]
            | some z => exact .inr ⟨T, n, cons, αs, τs, vs, ηs, z, φ, i, rfl, rfl, h⟩
        | var | loan | deref | bot | cycle | ifThenElse => simp [Value.childAt] at h
    | variants T n τs vs V =>
        cases e with
        | field i =>
            exact absurd (by simpa [Value.forgetChildAt, Value.childAt, hvl T n τs vs V rfl] using h)
              hf
        | var | loan | deref | bot | cycle | ifThenElse => simp [Value.childAt] at h
    | var x w =>
        cases e with
        | var => exact absurd rfl he
        | field | loan | deref | bot | cycle | ifThenElse => simp [Value.childAt] at h
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
        cases v? with
        | none =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.childAt] at h
        | some u =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp_all [Value.childAt, Value.forgetChildAt]
    | deadShrBorrow α τ₀ τ v? =>
        cases v? with
        | none =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.childAt] at h
        | some u =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp_all [Value.childAt, Value.forgetChildAt]
    | bot v? τ =>
        cases v? with
        | none =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.childAt] at h
        | some u =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp_all [Value.childAt, Value.forgetChildAt]
    | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | virtualMutLoan
    | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr
    | ifThenElse =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp_all [Value.childAt, Value.forgetChildAt]

/-- A path with no `var` step is a `Value.ForgetAlongM40` path (the sets of variants read in the
    value being guarded). -/
theorem Value.forgetAlongM40_of_read : ∀ {P : PathElems} {v r : Value}, Read v P r →
    PathElem.var ∉ P →
    (∀ Q T n τs vs V, Read v Q (.variants T n τs vs V) → n < V.length) → v.ForgetAlongM40 P
  | [], _, _, _, _, _ => trivial
  | e :: P, v, r, hr, hP, hg => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or] at hP
      refine ⟨c, Value.forgetStepM40_of_childAt hc (Ne.symm hP.1) fun T n τs vs V hv => ?_,
        Value.forgetAlongM40_of_read hcr hP.2 fun Q T n τs vs V hQ => ?_⟩
      · subst hv
        exact hg [] T n τs vs V (.base rfl rfl)
      · exact hg (e :: Q) T n τs vs V (Read.cons_iff.mpr ⟨c, hc, hQ⟩)

/-- A read path that is not forget-free crosses a forgettability source. -/
theorem Value.forgetSource_of_not_forgetFree : ∀ {P : PathElems} {v r : Value}, Read v P r →
    ¬ v.ForgetFreeAlong P → ∃ P₁ e P₂ y c, P = P₁ ++ e :: P₂ ∧ Read v P₁ y ∧
      y.forgetSourceAt e = some c ∧ Read c P₂ r
  | [], _, _, _, h => absurd trivial h
  | e :: P, v, r, hr, h => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      by_cases hs : v.forgetSourceAt e = none
      · have hn : ¬ c.ForgetFreeAlong P := fun hc' =>
          h ⟨hs, fun c' hc'' => by rw [hc] at hc''; cases hc''; exact hc'⟩
        obtain ⟨P₁, e', P₂, y, d, rfl, hy, hd, hdr⟩ :=
          Value.forgetSource_of_not_forgetFree hcr hn
        exact ⟨e :: P₁, e', P₂, y, d, rfl, Read.cons_iff.mpr ⟨c, hc, hy⟩, hd, hdr⟩
      · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hs
        have hcd : d = c := Option.some.inj ((Value.childAt_of_forgetSourceAt hd).symm.trans hc)
        subst hcd
        exact ⟨[], e, P, v, d, rfl, .base rfl rfl, hd, hcr⟩

/-- **The positions off `Env.ForgetRouteM40`** (m42): a read position not reached by forgettability
    lies below a `var` payload, or in a named binding along a forget-free path. -/
theorem Env.offForgetRoute_shape_m42 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {allowDead : Bool} {x : Env} (hwf : Env.WellFormed D Δ Γ x allowDead) {π : Path} {r : Value}
    (hr : EnvRead x π r) (hnf : ¬ x.ForgetRouteM40 π) :
    PathElem.var ∈ π.projs ∨ ∃ (y : String) (root : Value),
      x.bindings[π.pos]? = some (.named y, root) ∧ root.ForgetFreeAlong π.projs := by
  by_cases hv : PathElem.var ∈ π.projs
  · exact .inl hv
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hg : ∀ Q T n τs vs V, Read root Q (.variants T n τs vs V) → n < V.length := by
    intro Q T n τs vs V hQ
    obtain ⟨_, hw⟩ := hwf.readValue_hctx (π := ⟨π.pos, Q⟩)
      (.base (by simp [Env.lookup, hb]) hQ)
    obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hw
    obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
    obtain rfl := hd.unique hd'
    rw [List.length_set] at hlenV
    omega
  cases b with
  | anon => exact absurd ⟨_, root, hb, .inl ⟨rfl, Value.forgetAlongM40_of_read hrd hv hg⟩⟩ hnf
  | named y =>
      refine .inr ⟨y, root, hb, ?_⟩
      by_contra hff
      obtain ⟨P₁, e, P₂, z, c, hP, hz, hc, hcr⟩ := Value.forgetSource_of_not_forgetFree hrd hff
      refine hnf ⟨_, root, hb, .inr ⟨P₁, e, P₂, z, c, hP, hz, hc, ?_⟩⟩
      refine Value.forgetAlongM40_of_read hcr (fun hm => hv ?_) fun Q T n τs vs V hQ => ?_
      · rw [hP]
        simp [hm]
      · exact hg (P₁ ++ e :: Q) T n τs vs V
          (hz.append (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hc, hQ⟩))

/-- **Off `Env.FormedAtM21`, a member of a moving rest's class is at a forget-free named path**
    (m42, L2′/L3′): at a state of the phase with a witness, a mutable borrow read at a position
    not reached by forgettability that is a member of Route K's, OUT-A's, O1's, M5's or P2-K's
    class lies in a named binding along a forget-free path. -/
theorem Env.classMember_forgetFree_m42 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {A₀ Alpha : Finset Lifetime} {Ω_r : BC.Env} {x Ω₀ : Env}
    (hri : Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r x) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hΞ : Env.hctx (Γ₀.kill A₀) x = Env.hctx (Γ.kill Alpha) Ω₀)
    (hX : ∀ a, a ∈ x.hidden ↔ a ∈ Ω₀.hidden) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hr : EnvRead x π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) (hnf : ¬ x.ForgetRouteM40 π)
    (hcls : ReorgEnd.KSClass Γ Ω₀ x π α₀ α ∨ ReorgEnd.KSClassA Γ Ω₀ x π α₀ α ∨
      ReorgEnd.KSClassO1M35 Γ Ω₀ π α₀ α ∨ ReorgEnd.KSClassM41 Ω₀ π α₀ α ∨
      Env.OuterGateClass (Env.G2Gate Γ Ω₀) x π α₀ α) :
    ∃ (y : String) (root : Value),
      x.bindings[π.pos]? = some (.named y, root) ∧ root.ForgetFreeAlong π.projs := by
  rcases Env.offForgetRoute_shape_m42 hri.wellFormed hr hnf with hv | h
  · exfalso
    obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    obtain ⟨Q, R, name, w, hQ, hR, -⟩ := hrd.var_ancestor hv
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
      Env.varPayload_notClass_m42 (t := x) (π := π)
        (Env.varPayload_frozen_m42 hri hgroup hΞ hX hb hQ hR)
    rcases hcls with h | h | h | h | h
    · exact h₁ h
    · exact h₂ h
    · exact h₃ h
    · exact h₄ h
    · exact h₅ h
  · exact h

end BorrowCheck.LLBCA

end
