/-
  The reveal-unfold step of BC's `Eval-Match-Adt` on a constructor with existential lifetimes
  in a callee body (`reports/callee-o9-design.md` §6.4 and §4): the callee's BC branch runs at
  the instantiation `θ⃗ = σ(γ⃗_c)` of the fresh lifetimes BC picks, so LLBCα first renames the
  hidden list `η⃗` of the matched value to `θ⃗` (Reorg-SubstLifetimes), then reveals it and
  unfolds the value (`revealPlace_sim`). The renaming may move lifetimes of the saved caller
  frames; it is recorded in the twist of the frame certificate (`SavedFrame`), undone at the
  callee's exit (`SourceResult.untwist`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatchReveal
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTwist
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- `no_shared` is kept by the instantiation of a callee's BC view. -/
theorem bcNoShared_instantiate (ν : SymbolId → SymbolId) (σ : BC.Subst) {τ : BC.Value}
    {Pi : BC.PathElems} (h : BC.NoShared τ Pi) :
    BC.NoShared (instantiateValueWithSymbols ν σ τ) Pi := by
  induction h with
  | empty hp => exact .empty hp
  | box hv hp _ ih =>
      subst hv
      simp only [instantiateValueWithSymbols]
      exact .box rfl hp ih
  | mutBorrow hv hp _ ih =>
      subst hv
      simp only [instantiateValueWithSymbols, BC.LftVar.map_rename_bind]
      exact .mutBorrow rfl hp ih
  | mutLoan hv hp _ ih =>
      subst hv
      simp only [instantiateValueWithSymbols, BC.LftVar.map_rename_bind]
      exact .mutLoan rfl hp ih
  | resLoan hv hp _ ih =>
      subst hv
      simp only [instantiateValueWithSymbols, BC.LftVar.map_rename_bind]
      exact .resLoan rfl hp ih
  | fieldTuple hv hg hp _ ih =>
      subst hv
      simp only [instantiateValueWithSymbols]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih
  | fieldCons hv hg hp _ ih =>
      subst hv
      simp only [instantiateValueWithSymbols]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih

theorem bcEnvNoShared_instantiate (ν : SymbolId → SymbolId) (σ : BC.Subst) {Ω : BC.Env}
    {π : BC.Path} (h : BC.EnvNoShared Ω π) :
    BC.EnvNoShared (instantiateEnvWithSymbols ν σ Ω) π := by
  cases h with
  | base hl hns =>
      refine .base ?_ (bcNoShared_instantiate ν σ hns)
      simp only [BC.Env.lookup, instantiateEnvWithSymbols, List.getElem?_map] at hl ⊢
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
      simp only [hq, Option.map_some]

/-- `Ξ ∪ {β⃗, ∅}` lifted over `Γ`: the lifted callee context with `σ(β⃗)` added to its live
    set. -/
theorem liftContext_extend_nil (Γ Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) (βs : List Lifetime) :
    (liftContext Γ (Ξ.extend βs []) σ).live =
        (liftContext Γ Ξ σ).live ∪ βs.toFinset.image σ ∧
      (liftContext Γ (Ξ.extend βs []) σ).frozen = (liftContext Γ Ξ σ).frozen ∧
      (liftContext Γ (Ξ.extend βs []) σ).constraints = (liftContext Γ Ξ σ).constraints := by
  obtain ⟨hl, hf, hc⟩ := bcLftCtx_extend_nil_eq Ξ βs
  simp only [liftContext, BC.LftCtx.substLifetimes, hl, hf, hc, Finset.image_union,
    Finset.union_assoc, and_self]

/-- **The reveal-unfold step of Eval-Match-Adt in a callee body.** The callee's BC branch writes
    the constructor view at `θ⃗` (the instantiation of BC's fresh `γ⃗_c`), fresh for `Γ`. LLBCα
    renames the hidden list `η⃗` of the matched value to `θ⃗` (Reorg-SubstLifetimes, fixing every
    other live lifetime of `Γ`; stale occurrences of `θ⃗` go to fresh lifetimes), reveals `θ⃗` and
    unfolds the value (`revealPlace_sim`). The renaming composes with the twist of the frame
    certificate (`SavedTwist.comp`). The reached context is `Γ` with `η⃗` no longer hidden and
    `θ⃗` visible. -/
theorem callee_match_reveal
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {E saved : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {c : Nat} {cons : Bool}
    {αs' : Option (List (Option Lifetime))} {τs' : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {π_v : Path}
    {θs : List Lifetime} {Ω_r : BC.Env}
    (S : Finset SymbolId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hseal : Γ.sealed = false)
    (hvars : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.frozen)
    {B : Finset Lifetime} {Kt : Set Lifetime}
    (hB : ∀ x ∈ B, x ∈ Γ.toBC.live) (hK : ∀ x ∈ Γ.hidden, x ∈ Kt)
    (hsaved : SavedFrame B Kt saved E.outFrames)
    (ha : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c ≠ [])
    (hpl : Place Γ E p .immut (.adt T c cons αs' τs' vs ηs τ_h_0?) π_v)
    (hns : BC.EnvNoShared (E.toBCWithSymbols ν) π)
    (hθ : BC.Fresh (T_d.ctorExists c).length θs Γ.live)
    (hθsaved : ∀ x ∈ θs, x ∉ saved.lifetimeSet)
    (hw : BC.EnvWrite (E.toBCWithSymbols ν) π
      (.cons T c τs (T_d.fieldTypes c αs τs (θs.map some))) Ω_r) :
    ∃ (Γ₁ : LftCtx) (E₁ E' : Env) (η : SymbolId → SymbolId),
      Reorg D Δ Γ E Γ₁ E₁ ∧
      (∃ cons₁ αs₁ τs₁ vs₁ τ₁, Place Γ₁ E₁ p .immut (.adt T c cons₁ αs₁ τs₁ vs₁ θs τ₁) π_v) ∧
      RawRefine D Δ Γ₁ E₁ E' ∧ Env.SimInvariant D Δ Γ₁ [] E' ∧
      Function.Injective η ∧ NamespaceAgrees S ν η ∧
      BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀) ∧
      SavedFrame B Kt saved E'.outFrames ∧
      Γ₁.sealed = false ∧ Γ₁.hidden = Γ.hidden \ ηs.toFinset ∧
      Γ₁.toBC.live = Γ.toBC.live ∪ θs.toFinset ∧ Γ₁.toBC.frozen = Γ.toBC.frozen ∧
      Γ₁.toBC.constraints = Γ.toBC.constraints := by
  have hctx := hi.hiddenCtxWf
  have hwfE : Env.WellFormedAndLive D Δ Γ E := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  -- the identity namespace
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha hns hw
  have hco : (do let a ← αs; pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
    clear ha hw
    induction αs with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, ← ih]
        rfl
  have ha₀ := ha.substSymbols η.symm
  simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] at ha₀
  set τs₀ := τs.map (BC.Value.substSymbols η.symm) with hτs₀
  have hns₀ : BC.EnvNoShared E.toBC π := by
    have h := bcEnvNoShared_substSymbols hns η.symm
    rwa [toBCWithSymbols_perm_pullback] at h
  have hw₀ := hw.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hw₀
  have hwE₀ : ∀ q ∈ E.toBC.bindings, q.2.WellFormedL D Δ.toBC ∧ q.2.Closed := fun q hq =>
    ⟨hwfE.toBC_wellFormedL q hq, hwfE.toBC_closed q hq⟩
  have hwΩ₀ : ∀ q ∈ E.toBC.bindings, q.2.WellFormedV D Δ.toBC := fun q hq =>
    ⟨(hwE₀ q hq).2, (hwE₀ q hq).1⟩
  have hav : BCEnvAvoids Γ.hidden E.toBC := by
    simpa only [Env.toBCWithSymbols_id] using hi.toBC_avoids id
  have haΓ := (hctx.envAccess ha₀ hav (CapaAvoids.of_ne_deref (fun _ h => by cases h))).1
  rw [← hco] at haΓ
  -- the hidden list of the matched value
  obtain ⟨Ωd, hwd⟩ := bcEnvWrite_exists hw₀
    (.cons T c τs₀ (T_d.fieldTypes c αs τs₀ (ηs.map some)))
  obtain ⟨-, -, -, -, -, -, hηnd, hηH, hηlen, -, -⟩ := revealPlace_sim hD hi haΓ hd hpl hns₀ hwd
  have hηh : ∀ x ∈ ηs, x ∈ Γ.hidden := fun x hx => hηH (List.mem_toFinset.mpr hx)
  /- the renaming `η⃗ ↦ θ⃗`, fixing the other lifetimes of `Γ`; stale occurrences of `θ⃗` go to
     fresh `γ⃗`, outside the saved caller frames and their twist -/
  obtain ⟨ρ₀, hadm₀, hft₀⟩ := hsaved
  have hθL : ∀ x ∈ θs, x ∉ Γ.live := fun x hx hl =>
    Finset.notMem_empty x (hθ.2.2 ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, hl⟩)
  have hηL : ∀ x ∈ ηs, x ∈ Γ.live := fun x hx => hctx.1 (hηh x hx)
  obtain ⟨X, hX⟩ : ∃ X : Finset Lifetime, X = (Γ.live \ ηs.toFinset) ∪
      ((saved.lifetimeSet ∪ saved.lifetimeSet.image ρ₀) \ (ηs.toFinset ∪ θs.toFinset)) :=
    ⟨_, rfl⟩
  have hηX : ∀ x ∈ ηs, x ∉ X := by
    intro x hx hm
    rw [hX] at hm
    rcases Finset.mem_union.mp hm with h | h
    · exact (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hx)
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have hθX : ∀ x ∈ θs, x ∉ X := by
    intro x hx hm
    rw [hX] at hm
    rcases Finset.mem_union.mp hm with h | h
    · exact hθL x hx (Finset.mem_sdiff.mp h).1
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
  have hηθ : ∀ x ∈ ηs, x ∉ θs := fun x hx hθx => hθL x hθx (hηL x hx)
  obtain ⟨γs, hγlen, hγnd, hγfr⟩ := BC.Lifetime.exists_fresh_list
    (X ∪ ηs.toFinset ∪ θs.toFinset ∪ saved.lifetimeSet ∪ saved.lifetimeSet.image ρ₀)
    (T_d.ctorExists c).length
  have hγ : ∀ x ∈ γs, x ∉ X ∧ x ∉ ηs ∧ x ∉ θs ∧ x ∉ saved.lifetimeSet ∧
      x ∉ saved.lifetimeSet.image ρ₀ := by
    intro x hx
    have h := hγfr x hx
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hfresh (l : List Lifetime) (Y : Finset Lifetime) (hl : ∀ x ∈ l, x ∉ Y) :
      l.toFinset ∩ Y = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx =>
      hl x (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
  obtain ⟨ρ₁, hmap₁, hfix₁⟩ := BC.Fresh.exists_perm (X := X ∪ ηs.toFinset)
    ⟨hθ.1, hθ.2.1, hfresh θs _ fun x hx hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact hθX x hx h
      · exact hηθ x (List.mem_toFinset.mp h) hx⟩
    ⟨hγlen, hγnd, hfresh γs _ fun x hx hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact (hγ x hx).1 h
      · exact (hγ x hx).2.1 (List.mem_toFinset.mp h)⟩
  obtain ⟨ρ₂, hmap₂, hfix₂⟩ := BC.Fresh.exists_perm (X := X ∪ γs.toFinset)
    ⟨hηlen hex, hηnd, hfresh ηs _ fun x hx hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact hηX x hx h
      · exact (hγ x (List.mem_toFinset.mp h)).2.1 hx⟩
    ⟨hθ.1, hθ.2.1, hfresh θs _ fun x hx hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact hθX x hx h
      · exact (hγ x (List.mem_toFinset.mp h)).2.2.1 hx⟩
  set ρ : Equiv.Perm Lifetime := ρ₁.trans ρ₂ with hρdef
  have hfix : ∀ x ∈ X, ρ x = x := fun x hx => by
    rw [hρdef, Equiv.trans_apply, hfix₁ x (Finset.mem_union_left _ hx),
      hfix₂ x (Finset.mem_union_left _ hx)]
  have hmap : ηs.map ρ = θs := by
    rw [← hmap₂, hρdef]
    refine List.map_congr_left fun x hx => ?_
    rw [Equiv.trans_apply, hfix₁ x (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))]
  have hρθ : ∀ x ∈ θs, ρ x ∈ γs := by
    intro x hx
    have h₁ : ρ₁ x ∈ γs := hmap₁ ▸ List.mem_map_of_mem hx
    rw [hρdef, Equiv.trans_apply, hfix₂ _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h₁))]
    exact h₁
  have hfixL : ∀ x ∈ Γ.live, x ∉ ηs → ρ x = x := fun x hx hxη =>
    hfix x (hX ▸ Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨hx, fun h => hxη (List.mem_toFinset.mp h)⟩))
  have hfixV : ∀ x ∈ Γ.live, x ∉ Γ.hidden → ρ x = x := fun x hx hxh =>
    hfixL x hx (fun h => hxh (hηh x h))
  have hfixF : ∀ x ∈ Γ.frozen, ρ x = x := by
    intro x hx
    refine hfixV x (Γ.frozenLive hx) (fun hh => ?_)
    have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, hx⟩
    rw [hctx.2.1] at hm
    exact Finset.notMem_empty x hm
  /- a moved lifetime of the twisted saved frames lands outside them: `η⃗` goes to `θ⃗`, stale
     `θ⃗` to `γ⃗` -/
  have hmoved : ∀ z ∈ saved.lifetimeSet ∪ saved.lifetimeSet.image ρ₀, ρ z ≠ z →
      z ∈ ηs ∨ z ∈ θs := by
    intro z hz hne
    by_contra hn
    simp only [not_or] at hn
    refine hne (hfix z (hX ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, fun hm => ?_⟩)))
    rcases Finset.mem_union.mp hm with h | h
    · exact hn.1 (List.mem_toFinset.mp h)
    · exact hn.2 (List.mem_toFinset.mp h)
  have hadm : SavedTwist B Kt saved (ρ₀.trans ρ) := by
    refine hadm₀.comp (fun a ha => hfixV a (hctx.toBC_live_iff.mp (hB a ha)).1
      (hctx.toBC_live_iff.mp (hB a ha)).2) (fun x hx hne => ?_) (fun x hx hne _ => ?_)
    · rcases hmoved (ρ₀ x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)) hne
        with h | h
      · have hm : ρ (ρ₀ x) ∈ θs := hmap ▸ List.mem_map_of_mem h
        exact hθsaved _ hm
      · exact (hγ _ (hρθ _ h)).2.2.2.1
    · rcases hmoved x (Finset.mem_union_left _ hx) hne with h | h
      · exact hK x (hηh x h)
      · exact absurd hx (hθsaved x h)
  -- Reorg-SubstLifetimes
  have hr₁ : Reorg D Δ Γ E (LftCtx.substLifetimes ρ Γ) (E.substLifetimes ρ) :=
    Reorg.single (.substLifetimes ρ.injective hfixF rfl rfl)
  have hi₁ : Env.SimInvariant D Δ (LftCtx.substLifetimes ρ Γ) [] (E.substLifetimes ρ) :=
    hi.substLifetimes ρ (LftSubstCompat.of_injective ρ.injective) hfixF
      (fun _ _ h _ => ρ.injective h)
  have hctx₁ := hi₁.hiddenCtxWf
  have hΓ₁BC : (LftCtx.substLifetimes ρ Γ).toBC = Γ.toBC := by
    rw [hctx.toBC_substLifetimes ρ.injective]
    refine BC.LftCtx.substLifetimes_eq_self ρ fun x hx => ?_
    have hl := hctx.toBC_live_iff.mp (BC.LftCtx.lifetimes_sub_live _ x hx)
    exact hfixV x hl.1 hl.2
  -- the BC view is renamed up to layout
  have hvisE : ∀ q ∈ E.toBC.bindings, ∀ x ∈ q.2.lifetimes, x ∈ Γ.live ∧ x ∉ Γ.hidden := by
    intro q hq x hx
    have hq' : q ∈ (E.toBCWithSymbols id).bindings := by rwa [Env.toBCWithSymbols_id]
    exact hctx.toBC_live_iff.mp
      (BC.Value.AllValidLifetimes.live_of_mem q.2 (image_allValid_toBC hi id q hq') hx)
  have hR1 : BC.Env.LayoutEquivalent D E.toBC (E.toBC.substLifetimes ρ) :=
    bcEnv_layout_substLifetimes hD hwE₀ fun q hq x hx =>
      hfixV x (hvisE q hq x hx).1 (hvisE q hq x hx).2
  have hbc₁ : (E.substLifetimes ρ).toBC = E.toBC.substLifetimes ρ := Env.toBC_substLifetimes ρ E
  -- the matched value, renamed
  have hpl₁ := Place.substLifetimes ρ.injective hseal hpl
  simp only [Value.substLifetimes, Capa.substLifetimes, hmap] at hpl₁
  -- BC's access in the renamed environment
  have hwfE₁ : Env.WellFormedAndLive D Δ (LftCtx.substLifetimes ρ Γ) (E.substLifetimes ρ) := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hwΩ₁ : ∀ q ∈ (E.substLifetimes ρ).toBC.bindings, q.2.WellFormedV D Δ.toBC := fun q hq =>
    ⟨hwfE₁.toBC_closed q hq, hwfE₁.toBC_wellFormedL q hq⟩
  obtain ⟨υ, ha₁, hυ⟩ := hR1.symm.access ha₀
  obtain ⟨us, hlen, rfl, hargs⟩ := hυ.adt_right
  rw [← hbc₁] at ha₁
  have hwt := envAccess_wellFormed hwΩ₁ ha₁
  rw [← hΓ₁BC] at ha₁
  have hav₁ : BCEnvAvoids (LftCtx.substLifetimes ρ Γ).hidden (E.substLifetimes ρ).toBC := by
    simpa only [Env.toBCWithSymbols_id] using hi₁.toBC_avoids id
  have haΓ₁ := (hctx₁.envAccess ha₁ hav₁ (CapaAvoids.of_ne_deref (fun _ h => by cases h))).1
  rw [← hco] at haΓ₁
  have hns₁ : BC.EnvNoShared (E.substLifetimes ρ).toBC π := by
    rw [hbc₁]
    exact bcEnvNoShared_layoutEquivalent hR1.symm hns₀
  -- BC's write, without symbols
  have hwΩ : ∀ q ∈ (E.toBCWithSymbols η).bindings, q.2.WellFormedV D Δ.toBC := fun q hq =>
    ⟨(hwfE.toBCWithSymbols_wellFormedL η q hq).2, (hwfE.toBCWithSymbols_wellFormedL η q hq).1⟩
  have hwroot := envAccess_wellFormed hwΩ ha
  have hnew := unfold_cons_rename_layout_at (γs := θs.map some) η.symm hD hd hc hwroot.2
    hwroot.1
  obtain ⟨W₀, hW₀, hlayW⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  have hwroot₀ := envAccess_wellFormed hwΩ₀ ha₀
  have hnewv := unfold_cons_layout_at (n := c) (γs := θs.map some) hD hd hwt hwroot₀.2
    hlen hargs
  obtain ⟨Ω_c, hWc, hlayC⟩ := hR1.symm.write hnewv hW₀
  rw [← hbc₁] at hWc
  -- reveal and unfold
  obtain ⟨E', hr₂, hplace₂, hrefine, hi', hbc', -, -, -, hsub', hafter⟩ :=
    revealPlace_sim hD hi₁ haΓ₁ hd hpl₁ hns₁ hWc
  have hctx' := hi'.hiddenCtxWf
  have hout : E'.outFrames = (E.substLifetimes ρ).outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) hafter
  have hhid : (LftCtx.substLifetimes ρ Γ).hidden \ θs.toFinset = Γ.hidden \ ηs.toFinset := by
    ext y
    simp only [LftCtx.substLifetimes, Finset.mem_sdiff, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyθ⟩
      by_cases hxη : x ∈ ηs
      · exact absurd (hmap ▸ List.mem_map_of_mem hxη) hyθ
      · rw [hfixL x (hctx.1 hx) hxη]
        exact ⟨hx, hxη⟩
    · rintro ⟨hy, hyη⟩
      refine ⟨⟨y, hy, hfixL y (hctx.1 hy) hyη⟩, fun hyθ => hθL y hyθ (hctx.1 hy)⟩
  have hlive : (LftCtx.substLifetimes ρ Γ).live = (Γ.live \ ηs.toFinset) ∪ θs.toFinset := by
    ext y
    simp only [LftCtx.substLifetimes, BC.LftCtx.substLifetimes, Finset.mem_image,
      Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxη : x ∈ ηs
      · exact .inr (hmap ▸ List.mem_map_of_mem hxη)
      · rw [hfixL x hx hxη]
        exact .inl ⟨hx, hxη⟩
    · rintro (⟨hy, hyη⟩ | hyθ)
      · exact ⟨y, hy, hfixL y hy hyη⟩
      · rw [← hmap] at hyθ
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hyθ
        exact ⟨x, hctx.1 (hηh x hx), rfl⟩
  have hlay : BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r := by
    have h := env_layout_substSymbols (hlayC.trans hlayW) η
    rw [env_substSymbols_perm_symm] at h
    simpa only [Env.toBCWithSymbols, hbc'] using h
  refine ⟨_, E.substLifetimes ρ, E', η, hr₁.trans hr₂, ⟨_, _, _, _, _, hplace₂⟩, hrefine, hi',
    η.injective, hagree, hlay,
    envSubtype_preserves_var_frozen hsub' (rename_env_var_frozen (fun α ha => hfixF α (hf₀ ha))
      hvars),
    ⟨ρ₀.trans ρ, hadm, by
      rw [hout, rename_outFrames]
      have h' := FrameTransport.substLifetimes ρ hft₀
      rwa [Env.substLifetimes_comp, ← Equiv.coe_trans] at h'⟩, rfl, hhid, ?_, ?_, ?_⟩
  · rw [hctx'.toBC_live, hctx.toBC_live]
    change (LftCtx.substLifetimes ρ Γ).live \ ((LftCtx.substLifetimes ρ Γ).hidden \ θs.toFinset) = _
    rw [hlive, hhid]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hy, hyη⟩ | hyθ, hyh⟩
      · exact .inl ⟨hy, fun hh => hyh ⟨hh, hyη⟩⟩
      · exact .inr hyθ
    · rintro (⟨hy, hyh⟩ | hyθ)
      · exact ⟨.inl ⟨hy, fun hη => hyh (hηh y hη)⟩, fun hh => hyh hh.1⟩
      · exact ⟨.inr hyθ, fun hh => hθL y hyθ (hctx.1 hh.1)⟩
  · rw [hctx'.toBC_frozen, hctx.toBC_frozen]
    change Γ.frozen.image ρ = Γ.frozen
    conv_rhs => rw [← Finset.image_id (s := Γ.frozen)]
    exact Finset.image_congr fun x hx => hfixF x hx
  · rw [hctx'.toBC_constraints, hctx.toBC_constraints]
    change Γ.constraints.image (BC.LftConstraint.substLifetimes ρ) = Γ.constraints
    conv_rhs => rw [← Finset.image_id (s := Γ.constraints)]
    refine Finset.image_congr fun c hc => ?_
    obtain ⟨hs, hl⟩ := Γ.liveValid c hc
    obtain ⟨hsh, hlh⟩ := hctx.2.2 c.shorter c.longer hc
    simp only [BC.LftConstraint.substLifetimes, hfixV _ hs hsh, hfixV _ hl hlh, id_eq]

end BorrowCheck.LLBCA.Call

end
