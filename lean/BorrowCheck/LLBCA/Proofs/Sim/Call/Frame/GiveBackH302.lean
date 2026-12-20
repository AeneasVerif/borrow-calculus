module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KSaGiveBack226
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RWalk297

/-!
# The give-back forms at a hidden initial lifetime, and the End run of the reach-tracked forms
  (round m302A, R1 of `reports/bc3-wA-m297.md` cp. 6)

`Env.GiveBackFormsM44` (the kill-step at its view of a member landed by a give-back at an outer
position) is guarded by `α₀ ∉ Ξ.frozen ∨ view ∉ Ξ.frozen`, which the reach-tracked subjects of a
callee body (hidden `α₀`, frozen-reached) fail. Its proof (`Env.giveBackFormsN_m221I`) uses the
guard only to exclude the members below a `var` payload, whose initial lifetime and view are in
`Γ₀.frozen` — not hidden. Taking the residual at the non-hidden frozen lifetimes
`Ξ.frozen \ hidden(t)` serves the extra disjunct `α₀ ∈ t.hidden`: `Env.GiveBackFormsH_m302A`,
proved by `Env.giveBackFormsH_m302A`, and its seven give-back slices `Env.GBSliceH_m302A.*`
(text twins of `Env.GBSliceM44.*`, the guard passed through). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m302A): **the give-back forms at a hidden initial lifetime**:
    `Env.GiveBackFormsN_m221I` with the extra disjunct `α₀ ∈ t.hidden` in its guard. -/
def Env.GiveBackFormsH_m302A (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Ξ : BC.LftCtx} {Ω₁ t : Env} {π_w : Path} {v_w new : Value},
    Env.StateFactsM21 D Δ Ξ t → EnvRead Ω₁ π_w v_w → EnvWrite Ω₁ π_w new t →
    Env.VariantsWf D Δ Ω₁ → (∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC v_w.toBC) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.OuterRevealedCoveredAt D Δ Ξ t.hidden Ξ Ω₁ →
    (∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings → Read root π_w.projs v_w →
      ¬ root.VisibleAlong π_w.projs ∧
        ((∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ t.hidden) ∨ v_w.EscapedAt root π_w.projs)) →
    t.OutsideCurFrame π_w →
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value},
      Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) ∨ α₀ ∈ t.hidden ∨
        ∃ a, α = some a ∧ a ∈ t.hidden) →
      HasType D Δ (Ξ.killOpt α) ∅ w τ_p

/-- **The give-back forms at a hidden initial lifetime hold** (round m302A): the proof of
    `Env.giveBackFormsN_m221I`, the residual at `Ξ.frozen \\ hidden(t)`. -/
theorem Env.giveBackFormsH_m302A :
    Env.GiveBackFormsH_m302A D Δ := by
  intro Ξ Ω₁ t π_w v_w new hst hr hw hvw₁ hsub hn horc hob hout S ℓ α₀ a τ_p_0 τ_p w hS htr
  obtain ⟨hwf, hanon, hid, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hst
  have hD : D.WellFormed := hwf.declsWf
  have hext : Ξ.extend t.hidden [] = Ξ := BC.LftCtx.extend_nil_of_live fun x hx => by
    rw [← hid]
    exact (Env.hctx_live_mem_iff Ξ t x).2 (.inr hx)
  have hf : Env.CleanupFacts D Δ (Ξ.extend t.hidden []) t := by
    rw [hext, heq]
    exact ⟨fun p hp => hri.wellFormed.bindingsWf p hp, hri.anonDroppable,
      fun p hp => Value.AnchorsDead.hctx_iff_hctx.mp (hri.hiddenWf.2.2.2.1 p.1 p.2 hp), _,
      hri.allValid⟩
  have hA : Env.AnchorFacts (Ξ.extend t.hidden []) t := by
    rw [hext]
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [← hid]
      exact Env.anchorClosed_of_mem (b := p.1) hp
    · rw [heq]
      exact hri.hiddenWf.2.2.2.2 p.1 p.2 hp
  have hfz : Γ₀.frozen ⊆ Ξ.frozen := fun x hx => by
    rw [heq]
    exact Env.frozen_subset_hctx _ t (by rw [hri.group.killSet_frozen]; exact hx)
  /- round m302A: the residual is taken at the non-hidden frozen lifetimes `Φk`; `Γ₀`'s frozen
     lifetimes are not hidden (`hidden_wf_end`) -/
  have hnh : ∀ x ∈ Γ₀.frozen, x ∉ t.hidden := fun x hx hh => by
    have hl : x ∈ t.hidden.toFinset ∩ Γ₀.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, Finset.mem_union_right _ hx⟩
    rw [hri.hiddenWf.2.1] at hl
    exact Finset.notMem_empty x hl
  have hΦ : ∀ x ∈ Γ₀.frozen, x ∈ Ξ.frozen \ t.hidden.toFinset := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hfz hx, fun h => hnh x hx (List.mem_toFinset.mp h)⟩
  /- a mutable borrow below a `var` payload of the target is frozen -/
  have hvarF : ∀ {P : PathElems} {b : BC.Binder} {root : Value} {ℓ' : LoanId} {β₀ : Lifetime}
      {β : Option Lifetime} {σ₀ σ : BC.Ty} {w' : Value}, (b, root) ∈ t.bindings →
      Read root P (.mutBorrow ℓ' β₀ β σ₀ σ w') → PathElem.var ∈ P →
      β₀ ∈ Ξ.frozen \ t.hidden.toFinset ∧ ∀ c, β = some c → c ∈ Ξ.frozen \ t.hidden.toFinset := by
    intro P b root ℓ' β₀ β σ₀ σ w' hm hrd hv
    obtain ⟨Q, R, name, pl, hQ, hR, -⟩ := hrd.var_ancestor hv
    have hfr := (hri.varFrozen _ hm hQ).read hR
    simp only [Value.Frozen] at hfr
    refine ⟨hΦ _ hfr.1, fun c hc => ?_⟩
    subst hc
    exact hΦ _ hfr.2.1
  have htrack : ∀ {β₀ : Lifetime} {β : Option Lifetime},
      (β₀ ∉ Ξ.frozen \ t.hidden.toFinset ∨ ∃ c, β = some c ∧ c ∉ Ξ.frozen \ t.hidden.toFinset) →
      ¬ (β₀ ∈ Ξ.frozen \ t.hidden.toFinset ∧
        ∀ c, β = some c → c ∈ Ξ.frozen \ t.hidden.toFinset) := by
    rintro β₀ β (h | ⟨c, rfl, h⟩) ⟨h₁, h₂⟩
    · exact h h₁
    · exact h (h₂ c rfl)
  have hkill : Env.ContainerKillResidualN_m221I D Δ Ξ t.hidden (Ξ.frozen \ t.hidden.toFinset) 0 Ω₁ t π_w := by
    intro S' ℓ' β₀ β σ₀ σ w' root root' hl hl' hrr htr' hcase
    have hl'' : t.lookup π_w.pos = some root' := hl'
    obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl''
    change r = root' at hrb
    subst hrb
    have hm : (b, r) ∈ t.bindings := List.mem_of_getElem? hget
    rcases hcase with ⟨Q, e, R, y, d, hP, hy, hyd, hdR, ⟨name, rfl⟩ | ⟨-, hbot⟩⟩ |
        ⟨Q, e, R, y, c, hP, -, hyc, name, rfl⟩
    · exfalso
      cases e with
      | var =>
          refine htrack htr' (hvarF hm hrr ?_)
          rw [hP]
          simp
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
    · have hre : EnvRead t ⟨π_w.pos, π_w.projs ++ S'⟩ (.mutBorrow ℓ' β₀ β σ₀ σ w') :=
        .base (by simp [Env.lookup, hget]) hrr
      by_cases hfr : t.ForgetRouteM40 ⟨π_w.pos, π_w.projs ++ S'⟩
      · have hanon' : Env.AnonDroppable D Δ (Env.hctx Ξ t) t := by
          rw [hid]
          exact hanon
        have hk := Env.ForgetRouteM40.mutBorrow_kill hwf hanon' hfr hre
        rw [hid] at hk
        rw [hext]
        exact hk
      · exfalso
        rcases Env.offForgetRoute_shape_m42 hwf hre hfr with hv | ⟨y', root'', hb', hff⟩
        · exact htrack htr' (hvarF hm hrr hv)
        · rw [hget] at hb'
          cases hb'
          refine Value.ForgetFreeAlong.bot_not_mem_m44 hrr hff ?_
          rw [hP]
          simp [hbot]
    · exfalso
      cases e with
      | var =>
          refine htrack htr' (hvarF hm hrr ?_)
          simp [hP]
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
  have hx : EnvRead (Env.outFrames^[0] t) (π_w ++ S) (.mutBorrow ℓ α₀ a τ_p_0 τ_p w) :=
    EnvRead.append (EnvWrite.read_written hw) hS
  have htr' : α₀ ∉ Ξ.frozen \ t.hidden.toFinset ∨ ∃ c, a = some c ∧ c ∉ Ξ.frozen \ t.hidden.toFinset := by
    rcases htr with (h | ⟨c, rfl, h⟩) | h | ⟨c, rfl, h⟩
    · exact .inl fun hm => h (Finset.mem_sdiff.mp hm).1
    · exact .inr ⟨c, rfl, fun hm => h (Finset.mem_sdiff.mp hm).1⟩
    · exact .inl fun hm => (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr h)
    · exact .inr ⟨c, rfl, fun hm => (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr h)⟩
  have hk := Env.killAtViewN_of_write_m221I (Φk := Ξ.frozen \ t.hidden.toFinset) 0 hD hf
    (fun x hx => hx) hr hw hvw₁ (fun Α => by rw [hext]; exact hsub Α) rfl rfl
    (.inl ⟨hn, by rw [hext]; exact horc, hob⟩) hA hkill hx hout htr'
  rw [hext] at hk
  exact hk

/-- Proof-only (round m302A): `Env.GBSliceM44` with the guard of `Env.GiveBackFormsH_m302A`. -/
def Env.GBSliceH_m302A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (s t : Env) (π_w : Path)
    (new : Value) (S : PathElems) : Prop :=
  Env.StateFactsM21 D Δ Ξ s ∧ Env.StateFactsM21 D Δ Ξ t ∧ t.OutsideCurFrame π_w ∧
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) ∨ α₀ ∈ t.hidden ∨
          ∃ a, α = some a ∧ a ∈ t.hidden)

/-- `Env.GiveBackFormsM44.apply_m44` for `Env.GiveBackFormsH_m302A` (round m302A). -/
theorem Env.GiveBackFormsH_m302A.applyH_m302A {Δ : TyVarCtx} (hG : Env.GiveBackFormsH_m302A D Δ)
    {Ξ Γk Γf : BC.LftCtx} {X : List Lifetime} {Ω₁ t : Env} {π_w : Path} {v_w new : Value}
    (ht : Env.StateFactsM21 D Δ Ξ t)
    (horc : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁) (hΓk : Γk.frozen ⊆ Ξ.frozen)
    (hX : ∀ a, a ∈ X → a ∈ t.hidden)
    (hF : Env.OuterFramesFrozen Γf Ω₁) (hΓf : Γf.frozen ⊆ Ξ.live)
    (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new t) (hvw₁ : Env.VariantsWf D Δ Ω₁)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC v_w.toBC)
    (hn : ∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {a₀ : Lifetime} (hai : a₀ ∈ v_w.initLfts) (hah : a₀ ∈ v_w.hardInitLfts)
    (hd : BC.LftDead Ξ (some a₀)) (hout : t.OutsideCurFrame π_w)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hS : Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (htr : (α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) ∨ α₀ ∈ t.hidden ∨
      ∃ a, α = some a ∧ a ∈ t.hidden) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hnl : a₀ ∉ Ξ.live := by
    cases hd with
    | emptyDead h => cases h
    | dead h hn' => cases h; exact hn'
  have hid : Env.hctx Ξ t = Ξ := ht.2.2.1
  refine hG ht hr hw hvw₁ hsub hn (horc.mono_m44 hΓk hX) ?_ hout hS htr
  intro x root hm hrd
  refine ⟨fun hvis => hnl (hΓf ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
      (hrd.initLfts_subset hvis)).trans (hF x root hm) (Finset.mem_union_right _ hai))),
    .inl ⟨a₀, hah, fun h => hnl (Ξ.frozenLive h), fun h => hnl ?_⟩⟩
  have hl := (Env.hctx_live_mem_iff Ξ t a₀).mpr (.inr h)
  rwa [hid] at hl

theorem Env.GBSliceH_m302A.mutBorrowKill_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hrb : EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hrl : EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  have hnl : α₀ ∉ Ξ.live := by
    cases hα₀ with
    | emptyDead h => cases h
    | dead h hn' => cases h; exact hn'
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
  rw [hΞ] at hv
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrb hw₁ fun root root' hlk hrd hwr _ hvisF =>
      horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk)
        (fun hvis => hnl (hΓf ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts])))))
        (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
        (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
          Value.childAt_deadMutBorrow_m44))
  obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hrb hw₁ fun _ _ hold _ =>
    (hnl (hΓf (hold (by simp [Value.initLfts])))).elim
  exact hG.applyH_m302A ht h₁ hΓk (fun a ha => hhid a (hXs a ha)) hF₁ hΓf
    ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
    (hw₁.variantsWf hs.1.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
    (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2)))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- **PMB-Kill on the give-back slice** (m44): as `Env.GBSliceH_m302A.mutBorrowKill_m44`. -/
theorem Env.GBSliceH_m302A.pinnedMutBorrowKill_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hrb : EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hrl : EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
  rw [hΞ] at hv
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrb hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_b.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], Value.childAt_deadMutBorrow_m44⟩
      · exact horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            Value.childAt_deadMutBorrow_m44))
  obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hrb hw₁ fun _ _ hold _ =>
    ⟨fun x hx => hold (by
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto), .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  exact hG.applyH_m302A ht h₁ hΓk (fun a ha => hhid a (hXs a ha)) hF₁ hΓf
    ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
    (hw₁.variantsWf hs.1.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
    (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2)))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- **VML on the give-back slice** (m44): `Env.GiveBackFormsH_m302A.applyH_m302A` at the step source. -/
theorem Env.GBSliceH_m302A.virtualMutLoan_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet}
    (hr : EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs)) (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none))
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f)
    (hw : EnvWrite s π_l (.fakeMutLoan α' v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_l (.fakeMutLoan α' v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (.fakeMutLoan α' v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, -, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  exact hG.applyH_m302A ht horc hΓk (fun a ha => hhid a (hXs a ha)) hF hΓf hr hw hs.1.variantsWf
    (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2)))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- **CRB-MutReturn on the give-back slice** (m44): `Env.GiveBackFormsH_m302A.applyH_m302A` at the step
    source. -/
theorem Env.GBSliceH_m302A.cyclicResBorrowMutReturn_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet}
    (hrl : EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c))
    (hβ₀ : BC.LftDead Ξ (some β₀))
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f)
    (hw : EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t)
    {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S)
    {ℓ' : LoanId} {β₀' : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S
      (.mutBorrow ℓ' β₀' β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, -, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  exact hG.applyH_m302A ht horc hΓk (fun a ha => hhid a (hXs a ha)) hF hΓf hrl hw hs.1.variantsWf
    (Value.giveBackLe_mutReturn_m44 hseq.toBC_latest (BC.LftLe.endLft_left _))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hβ₀
    hout hS₁ htr
theorem Env.GBSliceH_m302A.cyclicMutBorrow_m218I {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Α_l : BC.LftSet}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hrb : EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hrl : EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α_l v_f else v_f) S (.mutBorrow ℓ' β₀ β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
  rw [hΞ] at hv
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrb hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_b.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], Value.childAt_deadMutBorrow_m44⟩
      · exact horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (And.left (And.right hv))) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            Value.childAt_deadMutBorrow_m44))
  obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hrb hw₁ fun _ _ hold _ =>
    ⟨fun x hx => hold (by
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto), .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  refine hG ht ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
    (hw₁.variantsWf hs.1.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
    (Value.giveBack_cyclicMutLoan_le hseq.toBC_latest) (fun _ _ _ _ _ _ h => by cases h)
    (h₁.mono_m44 hΓk fun a ha => hhid a (hXs a ha)) ?_ hout hS₁ htr
  intro x root hm hrd
  obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
  have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
  refine ⟨fun hvis => ?_, .inr (.inr ⟨ℓ, rfl, fun S T y hPS hT hy hid => ?_⟩)⟩
  · have := hC₁.read (π := ⟨j, π_l.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
      (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
    simp [Value.isCycleEntry] at this
  · have hq : EnvRead Ω₁ ⟨j, S⟩ y := .base hlk hy
    rcases EnvWrite.read_cases hw₁ hq with ⟨hd, hq₀⟩ | ⟨S', hqe, hS'⟩ |
        ⟨S', hpe, hS'ne, old, hold, hwo⟩
    · have he := hwf.borrowUnique hrb hq₀ (by simp [Value.mutBorrowId]) hid
      subst he
      exact hd.left ⟨rfl, List.prefix_refl _⟩
    · cases S' with
      | nil =>
          obtain rfl : y = _ := Read.det hS' (.base rfl rfl)
          simp [Value.mutBorrowId] at hid
      | cons e S' =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hS'
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
    · cases S' with
      | nil => exact hS'ne rfl
      | cons e₁ S' =>
          have he := hwf.borrowUnique hrb hold (by simp [Value.mutBorrowId])
            (hwo.mutBorrowId_cons ▸ hid)
          rw [he] at hpe
          have := congrArg (fun p : Path => p.projs.length) hpe
          simp at this

/-- **CRB activation on the give-back slice** (m218I): the twin for ReorgEnd-CyclicReservedBorrow.
    The cyclic reserved borrow written over is an escaped cycle entry unconditionally
    (`Value.escKind = some none`); the new borrow has its BC view
    (`Value.cyclicResBorrow_mutBorrow`). -/
theorem Env.GBSliceH_m302A.cyclicResBorrow_m218I {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet}
    (hrl : EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hrb : EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p)
    (hw₁ : EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) S)
    {ℓ' : LoanId} {β₀' : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) S (.mutBorrow ℓ' β₀' β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrl hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_l.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer],
            fun e => by cases e with | _ => rfl⟩
      · exact horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk) hvis
          (fun Α => by
            cases vis with
            | false | true =>
              simp only [Value.toBC]
              exact .reflOld rfl)
          (hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne)
            (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (fun e => by cases e with | _ => rfl)))
  obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hrl hw₁ fun _ _ hold _ =>
    ⟨fun x hx => hold (by
      cases vis with
      | false => simpa [Value.toBC, Value.initLfts] using hx
      | true =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
            at hx ⊢
          tauto), .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  refine hG ht ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
    (hw₁.variantsWf hs.1.variantsWf Value.VariantsWf.mutLoan)
    (fun _ => .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest))
    (fun _ _ _ _ _ _ h => by cases h)
    (h₁.mono_m44 hΓk fun a ha => hhid a (hXs a ha)) ?_ hout hS₁ htr
  intro x root hm hrd
  obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
  have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
  refine ⟨fun hvis => ?_, .inr (.inl rfl)⟩
  have := hC₁.read (π := ⟨j, π_b.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
    (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
  simp [Value.isCycleEntry] at this

/-- **RB activation on the give-back slice** (m218I): the twin for ReorgEnd-ReservedBorrow-Activate,
    with the loan-side value `nl` abstract as in the field, under its two extra premises. The
    reserved borrow written over has the dying `α₀` as a hard initial lifetime; the new borrow has
    its BC view (`Value.resActivate_borrow`). -/
theorem Env.GBSliceH_m302A.resBorrowActivate_m218I {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsH_m302A D Δ)
    {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value}
    (hΞ : Env.hctx Ξ s = Ξ)
    (hrl : EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrb : EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hα₀ : BC.LftDead Ξ (some α₀)) (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p)
    (heq : nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC)
    (hnlw : nl.VariantsWf D Δ.toBC)
    (hnlH : res_l = true ∨ nl.HardWithin
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts)
    (hw₁ : EnvWrite s π_l nl Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceH_m302A D Δ Ξ s t π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) S)
    {ℓ' : LoanId} {β₀' : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) S (.mutBorrow ℓ' β₀' β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  have hnl : α₀ ∉ Ξ.live := by
    cases hα₀ with
    | emptyDead h => cases h
    | dead h hn' => cases h; exact hn'
  have hq : α₀ ∉ Γk.frozen ∧ α₀ ∉ X := by
    refine ⟨fun h => hnl (Ξ.frozenLive (hΓk h)), fun h => hnl ?_⟩
    have hl := (Env.hctx_live_mem_iff Ξ s α₀).mpr (.inr (hXs _ h))
    rwa [hΞ] at hl
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrl hw₁ fun root root' hlk hrd hwr _ hvisF => by
      have hPv : ¬ root.VisibleAlong π_l.projs := fun hvis => hnl (hΓf
        ((hvisF hvis).left (Finset.mem_union_right _ (by simp [Value.initLfts]))))
      refine horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk) hPv (fun Α => .reflOld heq) ?_
      rcases hnlH with hres | hH
      · subst hres
        exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
          (by simp [Value.hardInitLfts]) hq
      · exact hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) hH
  obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hrl hw₁ fun _ _ hold _ =>
    (hnl (hΓf (hold (by simp [Value.initLfts])))).elim
  exact hG.applyH_m302A ht h₁ hΓk (fun a ha => hhid a (hXs a ha)) hF₁ hΓf
    ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
    (hw₁.variantsWf hs.1.variantsWf hnlw)
    (fun _ => .reflOld (Value.resActivate_borrow hseq.toBC_latest))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

end BorrowCheck.LLBCA.Call

end
