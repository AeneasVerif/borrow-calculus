module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.BC.Proofs.EndRename
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands

/-! # Evaluation along a layout equivalence

The checking map of a callee body under a symbol renaming (`renamedCheckingBodyMap`)
replays the source evaluation in an environment which is only layout-equivalent to the
renamed source environment. This file transports the reorganizations along such a layout
equivalence (`Reorg.layoutEquivalent`); the lifetime-ending part keeps the very same
result (`Value.LayoutEquivalent.endLifetimes_left`): ending may replace the layout
annotations by any compatible ones. Proof-only. -/

@[expose] public section

namespace BorrowCheck.BC

/-- Ending the lifetimes of a layout-equivalent value may produce the same result:
    `End-Bottom` and `End-Cons` replace the layout annotations by any compatible ones,
    and the binder of a function pointer is opened at lifetimes fresh for both values
    (`Value.EndLifetimes.fnPtr_at`). -/
theorem Value.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) :
    ∀ {Γ : LftCtx} {u : Value}, EndLifetimes D Γ w u → EndLifetimes D Γ v u := by
  induction h with
  | refl hv =>
      subst hv
      exact fun he => he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | tuple he hu hl hh =>
          cases he
          exact .tuple rfl hu (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | adt he | cons he | mutBorrowDead he | mutBorrowLive he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | mutBorrowDead he hu hd hep hec =>
          cases he
          exact .mutBorrowDead rfl hu hd (ihp hep) (ihc hec)
      | mutBorrowLive he hu hl hep hec =>
          cases he
          exact .mutBorrowLive rfl hu hl (ihp hep) (ihc hec)
      | lit he | var he | tuple he | adt he | cons he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | shrBorrowDead he hu hd hh =>
          cases he
          exact .shrBorrowDead rfl hu hd (ih hh)
      | shrBorrowLive he hu hl hh =>
          cases he
          exact .shrBorrowLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | mutLoanDead he hu hd hh =>
          cases he
          exact .mutLoanDead rfl hu hd (ih hh)
      | mutLoanLive he hu hl hh =>
          cases he
          exact .mutLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | shrLoanDead he hu hd hh =>
          cases he
          exact .shrLoanDead rfl hu hd (ih hh)
      | shrLoanLive he hu hl hh =>
          cases he
          exact .shrLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | resBorrow he hu hα hβ hep hef =>
          cases he
          exact .resBorrow rfl hu hα hβ (ihp hep) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resLoan he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | resLoan he hu hα hβ hep hec hef =>
          cases he
          exact .resLoan rfl hu hα hβ (ihp hep) (ihc hec) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | box he hu hh =>
          cases he
          exact .box rfl hu (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | adt he hu hlα hα hl hh =>
          cases he
          exact .adt rfl hu hlα hα (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | tuple he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | cons he hu hlt hh hlf hf =>
          cases he
          exact .cons rfl hu (hlent.trans hlt)
            (fun i hi => (ht i hi).trans (hh i (by omega)))
            (hlen.trans hlf) (fun i hi => ih i hi (hf i (by omega)))
      | lit he | var he | tuple he | adt he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | bot he hu hh =>
          cases he
          exact .bot rfl hu (hc.trans hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | symbolic he | ifThenElse he | fnPtr he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | ifThenElse he hu hh₀ hh₁ =>
          cases he
          exact .ifThenElse rfl hu (iha hh₀) (ihb hh₁)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | fnPtr he => cases he
  | @fnPtr v w n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Γ u he
      obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n C τs' τ').allLifetimes ∪ u.allLifetimes) n
      have hfr_w : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          u.allLifetimes) := hfr.mono fun x hx => by
        simp only [Finset.mem_union] at hx ⊢
        tauto
      have hfr_v : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
        hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          tauto
      obtain ⟨τs'', τ''₀, hlen'', hends, hend, hC, rfl⟩ := he.fnPtr_at hfr_w
      exact .fnPtr rfl rfl hfr_v rfl (hlen.trans hlen'') (by simp only [List.length_map]; omega)
        (fun k hk => ihs βs hfr.1 k hk (hends k (by omega)))
        (fun k hk => by simp only [List.getElem_map]) (ih βs hfr.1 hend) rfl hC rfl

/-- `Value.LayoutEquivalent.endLifetimes_left`, binding by binding. -/
theorem Env.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (h : LayoutEquivalent D Ω_a Ω) (he : Env.EndLifetimes D Γ Ω Ω') :
    Env.EndLifetimes D Γ Ω_a Ω' := by
  unfold LayoutEquivalent Env.EndLifetimes at *
  generalize Ω_a.bindings = ps, Ω.bindings = qs, Ω'.bindings = rs at *
  induction h generalizing rs with
  | nil =>
      cases he with
      | nil => exact .nil
  | cons hp hs ih =>
      cases he with
      | cons hq ht =>
          exact .cons ⟨hp.1.trans hq.1, hp.2.endLifetimes_left hq.2⟩ (ih _ ht)

/-- One reorganization step transported along a layout equivalence of the source
    environment. -/
theorem DirectReorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', DirectReorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  suffices h : ∃ Ω_a', DirectReorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' from by
    obtain ⟨Ω_a', he, hr⟩ := h
    exact ⟨Ω_a', he, hr, LLBCA.Call.directReorg_wellFormed_full hD he hwa⟩
  cases he with
  | endLifetimes hg hend hfinish hΓ =>
      exact ⟨Ω', .endLifetimes hg (hr.symm.endable hD hw (fun p hp => (hwa p hp).toL) hend)
        (hr.endLifetimes_left hfinish) hΓ, .refl Ω'⟩
  | subtype hΓ hs hv =>
      exact ⟨Ω', .subtype hΓ (hr.subtype_leftV hD (fun p hp => (hwa p hp).toL) hw hs) hv,
        .refl Ω'⟩
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨Ω_a, .equiv hle hge rfl, hr⟩
  | freshLifetime hf hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_a, .freshLifetime hf hΓ rfl, hr⟩
  | addConstraint hα hβ hf hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_a, .addConstraint hα hβ hf hΓ rfl, hr⟩
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ω'
      exact ⟨_, .collapseLifetimes hm he hn hf hΓ rfl,
        hr.substLifetimes hD _ (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toL)⟩
  | substLifetimes hi hf hΓ hΩ =>
      subst Ω'
      exact ⟨_, .substLifetimes hi hf hΓ rfl,
        hr.substLifetimes hD _ (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toL)⟩
  | freshSymbolic hf ha hwrite hΓ =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      obtain rfl := hv.eq_of_lit_right
      obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.refl rfl) hwrite
      exact ⟨Ω_a', .freshSymbolic (hr.symbols ▸ hf) ha' hwrite' hΓ, hr'⟩
  | addIfThenElseTrue hg ha hc hl hwτ hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compatV hD hv'.toL hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl hτ (.refl rfl)) hwrite
      exact ⟨Ω_a', .addIfThenElseTrue hg' ha' hc' hl hwτ hwrite' hΓ, hr'⟩
  | addIfThenElseFalse hg ha hc hl hwτ hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compatV hD hv'.toL hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl (.refl rfl) hτ) hwrite
      exact ⟨Ω_a', .addIfThenElseFalse hg' ha' hc' hl hwτ hwrite' hΓ, hr'⟩

/-- A reorganization transported along a layout equivalence of the source
    environment. -/
theorem Reorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : Reorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', Reorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have key : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen (fun s t : LftCtx × Env =>
        DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D Δ) →
      ∀ Ω_a, (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
      Env.LayoutEquivalent D Ω_a s.2 →
      ∃ Ω_a', Reorg D Δ s.1 Ω_a t.1 Ω_a' ∧
        Env.LayoutEquivalent D Ω_a' t.2 ∧
        (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormedV D Δ) := by
    intro s t h
    induction h with
    | refl =>
        intro hw Ω_a hwa hr
        exact ⟨Ω_a, .refl, hr, hwa, hw⟩
    | tail hpre hstep ih =>
        intro hw Ω_a hwa hr
        obtain ⟨Ω_i, hi, hri, hwi, hws⟩ := ih hw Ω_a hwa hr
        obtain ⟨Ω_a', he', hr', hw'⟩ := hstep.layoutEquivalent hD hws hwi hri
        exact ⟨Ω_a', hi.tail he', hr', hw',
          LLBCA.Call.directReorg_wellFormed_full hD hstep hws⟩
  obtain ⟨Ω_a', he', hr', hw', -⟩ := key he hw Ω_a hwa hr
  exact ⟨Ω_a', he', hr', hw'⟩

/-- Callability does not depend on symbol names. -/
theorem Value.CallableAt.substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {live : LftCtx → Option Lifetime → Prop} (σ : SymbolId → SymbolId) :
    ∀ {Γ : LftCtx} {τ : Value}, τ.CallableAt D Δ (live := live) Γ →
      (τ.substSymbols σ).CallableAt D Δ (live := live) Γ := by
  intro Γ τ h
  induction h with
  | lit heq =>
      subst heq
      simp only [Value.substSymbols]
      exact .lit rfl
  | var heq hv =>
      subst heq
      simp only [Value.substSymbols]
      exact .var rfl hv
  | tuple heq _ ih =>
      subst heq
      simp only [Value.substSymbols]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow heq hlv _ _ ihp ihc =>
      subst heq
      simp only [Value.substSymbols]
      exact .mutBorrow rfl hlv ihp ihc
  | shrBorrow heq hlv _ ih =>
      subst heq
      simp only [Value.substSymbols]
      exact .shrBorrow rfl hlv ih
  | box heq _ ih =>
      subst heq
      simp only [Value.substSymbols]
      exact .box rfl ih
  | adt heq hd hc hαs _ ih =>
      subst heq
      simp only [Value.substSymbols]
      exact .adt rfl hd hc hαs (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons heq _ ih =>
      subst heq
      simp only [Value.substSymbols]
      exact .cons rfl (fun k hk => by
        simpa only [List.getElem_map] using ih k (by simpa using hk))
  | @fnPtr Γ v n C τs τ βs heq hfr _ _ ihs ih =>
      subst heq
      simp only [Value.substSymbols]
      refine .fnPtr (βs := βs) rfl ?_ (fun k hk => ?_) ?_
      · have := Value.allLifetimes_substSymbols σ (Value.fnPtr n C τs τ)
        simp only [Value.substSymbols] at this
        rwa [this]
      · have hk' : k < τs.length := by simpa using hk
        simpa only [List.getElem_map, Value.substSymbols_openBody] using ihs k hk'
      · simpa only [Value.substSymbols_openBody] using ih

/-- Callability transfers from the right to the left of a layout equivalence:
    layout annotations are not inspected, and the binder of a function pointer is
    re-opened at lifetimes fresh for both values (`Value.CallableAt.fnPtr_forall`). -/
theorem Value.LayoutEquivalent.callableAt_left {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α →
      live (Γ.substLifetimes ρ) (α.map ρ)) :
    ∀ {Γ : LftCtx}, w.CallableAt D Δ (live := live) Γ → v.CallableAt D Δ (live := live) Γ := by
  induction h with
  | refl hv =>
      subst hv
      exact fun hc => hc
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Γ hc
      cases hc with
      | tuple he hτs =>
          cases he
          exact .tuple rfl (fun i hi => ih i hi (hτs i (by omega)))
      | lit he | var he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | mutBorrow he hlv hp' hc' =>
          cases he
          exact .mutBorrow rfl hlv (ihp hp') (ihc hc')
      | lit he | var he | tuple he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | shrBorrow he hlv h'' =>
          cases he
          exact .shrBorrow rfl hlv (ih h'')
      | lit he | var he | tuple he | mutBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | box he h'' =>
          cases he
          exact .box rfl (ih h'')
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | adt he | cons he
      | fnPtr he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | adt he hd' hc hαs hτs =>
          cases he
          exact .adt rfl hd' hc hαs (fun j hj => ih j hj (hτs j (by omega)))
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | cons he
      | fnPtr he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | cons he hυs =>
          cases he
          exact .cons rfl (fun k hk => ih k hk (hυs k (by omega)))
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he
      | fnPtr he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | @fnPtr v w n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Γ h'
      obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n C τs' τ').allLifetimes) n
      have hfr_w : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) :=
        hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          tauto
      have hfr_v : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
        hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          tauto
      obtain ⟨hτs', hτ'⟩ := h'.fnPtr_forall hl hfr_w
      exact .fnPtr rfl hfr_v
        (fun k hk => ihs βs hfr.1 k hk (hτs' _ (List.getElem_mem (by omega))))
        (ih βs hfr.1 hτ')

/-- Inversion of a layout equivalence with a function pointer on the right. -/
theorem Value.LayoutEquivalent.fnPtr_right {D : DeclCtx} {v : Value} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : LayoutEquivalent D v (.fnPtr n C τs τ)) :
    ∃ τs' τ', v = .fnPtr n C τs' τ' ∧ τs'.length = τs.length ∧
      (∀ βs : List Lifetime, βs.length = n → ∀ i (hi : i < τs'.length) (hi' : i < τs.length),
        LayoutEquivalent D (τs'[i].openBody (βs.map some)) (τs[i].openBody (βs.map some))) ∧
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ'.openBody (βs.map some)) (τ.openBody (βs.map some))) := by
  cases h with
  | refl he => exact ⟨τs, τ, he, rfl, fun _ _ _ _ _ => .refl rfl, fun _ _ => .refl rfl⟩
  | fnPtr hv hw hlen hs ht =>
      cases hw
      exact ⟨_, _, hv, hlen, fun βs hβ i hi _ => hs βs hβ i hi, ht⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw => cases hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

/-- Rvalue evaluation preserves the well-formedness (outside layout annotations) of the
    environment and produces a well-formed value. -/
theorem evalRv_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (hD : D.WellFormed) (he : BC.EvalRv D Δ Γ Ω rv τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    τ.WellFormedV D Δ ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  cases he with
  | op hrv hop =>
      subst hrv
      exact evalOp_wellFormed hD hop hw
  | mutBorrow hrv ha hc hl hb hge hwrite hτ =>
      subst hrv; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hcp := (hc.closed_iff hD).mpr hwc.closed
      have hwp : _ := (hc.wellFormedL_iff hD hcp).mpr hwc.toL
      refine ⟨BC.Value.WellFormedV.mutBorrow_iff.mpr ⟨hc, ⟨hcp, hwp⟩, hwc, trivial⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.mutLoan (α := some _) rfl hc)⟩
  | resBorrow hrv hτ ha hα hβ hge hpc hpf hlp hlf hwrite =>
      subst hrv; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hcp := (hpc.closed_iff hD).mpr hwc.closed
      have hwp : _ := (hpc.wellFormedL_iff hD hcp).mpr hwc.toL
      have hcf := (hpf.closed_iff hD).mp hcp
      have hwf : _ := (hpf.wellFormedL_iff hD hcp).mp hwp
      refine ⟨BC.Value.WellFormedV.resBorrow_iff.mpr ⟨hpf, ⟨hcp, hwp⟩, ⟨hcf, hwf⟩, trivial,
        trivial⟩, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
          (.resLoan (α := some _) (β := some _) rfl hpc (hpc.symm.trans hpf) (.refl rfl))⟩
  | shrBorrowFresh hrv ha hb hge hss hl hwrite hτ =>
      subst hrv; subst hτ
      have hwa := envAccess_wellFormed hw ha
      have hc := hss.toCompatRec hD hwa.toL hwa.closed
      have hcc := (hc.closed_iff hD).mp hwa.closed
      have hwc : _ := (hc.wellFormedL_iff hD hwa.closed).mp hwa.toL
      exact ⟨BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨⟨hcc, hwc⟩, trivial⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.shrLoan (α := some _) rfl (.refl rfl))⟩
  | shrBorrowBorrow hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      have hwl := (BC.Value.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hw ha)).1
      have hwa := read_wellFormed (access_read hproj) hwl
      have hc := hss.toCompatRec hD hwa.toL hwa.closed
      have hcc := (hc.closed_iff hD).mp hwa.closed
      have hwc : _ := (hc.wellFormedL_iff hD hwa.closed).mp hwa.toL
      exact ⟨BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨⟨hcc, hwc⟩, trivial⟩, hw⟩
  | shrBorrowLoan hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      have hwl := (BC.Value.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hw ha)).1
      have hwa := read_wellFormed (access_read hproj) hwl
      have hc := hss.toCompatRec hD hwa.toL hwa.closed
      have hcc := (hc.closed_iff hD).mp hwa.closed
      have hwc : _ := (hc.wellFormedL_iff hD hwa.closed).mp hwa.toL
      exact ⟨BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨⟨hcc, hwc⟩, trivial⟩, hw⟩
  | boolNeg hrv hop hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop hw
  | u32Add hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
  | new hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨hwτ, hwΩ⟩ := evalOp_wellFormed hD hop hw
      exact ⟨BC.Value.WellFormedV.box_iff.mpr hwτ, hwΩ⟩
  | fnPtr hrv hf hlα hlτ hfresh hsig hshape hαs hΓ' hτl hτw hmove hforget hcall hcallsig
      hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      rw [hsig, hf.fnSig_eq]
      exact ⟨(BC.FunDecl.sig_wellFormed hD hf _ _ hlτ hτw).toV, hw⟩

/-- The symbol-renaming compatibility condition of the namespace transports. -/
theorem compat_substSymbols_cond (ρ : SymbolId → SymbolId) {D : BC.DeclCtx} :
    ∀ {Δ : BC.TyVarCtx} {τ : BC.Value}, τ.WellFormedL D Δ → τ.LCv [] →
      BC.Compat D τ (τ.substSymbols ρ) :=
  fun hw hc => hw.compat_substSymbols hc ρ

/-- Shared subtyping of a renamed accessed type, from an actual type layout-equivalent
    to it. -/
private theorem shared_renamed_layout {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) {v τ_a τ_c : BC.Value}
    (hv : BC.Value.LayoutEquivalent D v (τ_a.substSymbols ρ))
    (hwv : v.WellFormedV D Δ) (hwa : τ_a.WellFormedV D Δ)
    (hss : BC.SharedSubtype D Δ Γ τ_a τ_c) :
    BC.SharedSubtype D Δ Γ v (τ_c.substSymbols ρ) := by
  have hcc := ((hss.toCompatRec hD hwa.toL hwa.closed).closed_iff hD).mp hwa.closed
  have hbridge := (hv.subtypeV hD Δ Γ ∅ hwv (hwa.substSymbols ρ).toL).1.toSharedRec hD
    hwv.toL hwv.closed
  exact .transRule hbridge (hss.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
    hwa.toL hwa.closed hcc)

/-- **Rvalue evaluation under a symbol renaming, along a layout equivalence.** -/
theorem evalRv_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalRv D Δ Γ Ω rv τ Ω') (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbols ρ rv) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      τ_a.WellFormedV D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ := by
  suffices h : ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbols ρ rv) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) from by
    obtain ⟨τ_a, Ω_a', he, hτ, hΩ⟩ := h
    obtain ⟨hwτ, hwΩ⟩ := evalRv_wellFormed hD he hwa
    exact ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩
  cases he with
  | op hrv hop =>
      subst hrv
      obtain ⟨τ_a, Ω_a', he, hτ, hΩ, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbols]
      exact ⟨τ_a, Ω_a', .op rfl he, hτ, hΩ⟩
  | mutBorrow hrv ha hc hl hb hge hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hcp := (hc.closed_iff hD).mpr hwc.closed
      have hwp : BC.Value.WellFormedV D Δ _ := ⟨hcp, (hc.wellFormedL_iff hD hcp).mpr hwc.toL⟩
      have hwv := envAccess_wellFormed hwa ha'
      have hc' := (hc.substSymbols hwp.toWF hwc.toWF ρ).trans
        (hv.compatV hD hwv.toL (hwc.substSymbols ρ)).symm
      have hl' := (allValidLifetimes_substSymbols ρ _ _).mpr hl
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.refl rfl) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .mutBorrow rfl ha' hc' hl' hb hge hwrite' rfl,
        .mutBorrow rfl rfl (.refl rfl) hv, hΩ⟩
  | resBorrow hrv hτ ha hα hβ hge hpc hpf hlp hlf hwrite =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hcp := (hpc.closed_iff hD).mpr hwc.closed
      have hwp : BC.Value.WellFormedV D Δ _ := ⟨hcp, (hpc.wellFormedL_iff hD hcp).mpr hwc.toL⟩
      have hwf : BC.Value.WellFormedV D Δ _ :=
        ⟨(hpf.closed_iff hD).mp hcp, (hpf.wellFormedL_iff hD hcp).mp hwp.toL⟩
      have hwv := envAccess_wellFormed hwa ha'
      have hpc' := (hpc.substSymbols hwp.toWF hwc.toWF ρ).trans
        (hv.compatV hD hwv.toL (hwc.substSymbols ρ)).symm
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ :=
        hr.write (.resLoan rfl rfl (.refl rfl) hv (.refl rfl)) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .resBorrow rfl rfl ha' hα hβ hge hpc'
        (hpf.substSymbols hwp.toWF hwf.toWF ρ)
        ((allValidLifetimes_substSymbols ρ _ _).mpr hlp)
        ((allValidLifetimes_substSymbols ρ _ _).mpr hlf) hwrite', .refl rfl, hΩ⟩
  | shrBorrowFresh hrv ha hb hge hss hl hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwv := envAccess_wellFormed hwa ha'
      have hss' := shared_renamed_layout ρ hD hv hwv hwc hss
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.shrLoan rfl rfl hv) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .shrBorrowFresh rfl ha' hb hge hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) hwrite' rfl, .refl rfl, hΩ⟩
  | shrBorrowBorrow hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrBorrow_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbols ρ)
      have hroot := (BC.Value.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hwa ha')).1
      have hwv := read_wellFormed (access_read hproj') hroot
      have hwroot := (BC.Value.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hw ha)).1
      have hws := read_wellFormed (access_read hproj) hwroot
      have hss' := shared_renamed_layout ρ hD hwrel hwv hws hss
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a, .shrBorrowBorrow rfl ha' hb hge hproj' hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) rfl rfl, .refl rfl, hr⟩
  | shrBorrowLoan hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrLoan_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbols ρ)
      have hroot := (BC.Value.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hwa ha')).1
      have hwv := read_wellFormed (access_read hproj') hroot
      have hwroot := (BC.Value.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hw ha)).1
      have hws := read_wellFormed (access_read hproj) hwroot
      have hss' := shared_renamed_layout ρ hD hwrel hwv hws hss
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a, .shrBorrowLoan rfl ha' hb hge hproj' hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) rfl rfl, .refl rfl, hr⟩
  | boolNeg hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Value.substSymbols] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .boolNeg rfl he' rfl, .refl rfl, hΩ⟩
  | u32Add hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Value.substSymbols] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω₂, .u32Add rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | new hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .new rfl he' rfl, .box rfl rfl hv, hΩ⟩
  | fnPtr hrv hf hlα hlτ hfresh hsig hshape hαs hΓ' hτl hτw hmove hforget hcall hcallsig
      hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      have hτsym : ∀ τ ∈ _, BC.Value.symbols τ = ∅ := hsym
      simp only [rvalueWithSymbols]
      refine ⟨_, Ω_a, .fnPtr rfl hf hlα hlτ hfresh hsig hshape hαs hΓ' hτl hτw hmove hforget
        hcall hcallsig rfl rfl, ?_, hr⟩
      rw [hsig, hf.fnSig_eq, BC.Value.substSymbols_eq_self_of_symbols _
        (BC.FunDecl.sig_symbols_empty (hD.2 _ _ hf) hτsym)]
      exact .refl rfl

/-- `Eval-Assign` under a symbol renaming, along a layout equivalence. -/
theorem evalAssign_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {rv : BC.Rvalue} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.assign p rv) Out) (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.assign p rv))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | assign he hrv ha hf hc hwrite hOut =>
      cases he
      obtain ⟨hwτ, hw₁⟩ := evalRv_wellFormed hD hrv hw
      have hwdest := envAccess_wellFormed hw₁ ha
      obtain ⟨τ_a, Ω_a₁, hrv_a, hτ_a, hΩ_a₁, hwτ_a, hwΩ_a₁⟩ :=
        evalRv_renameSymbols_layout ρ hD hrv hsym hw Ω_a hwa hr
      obtain ⟨dest, ha_a, hdest⟩ := hΩ_a₁.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hwΩ_a₁ ha_a
      have hfρ := hf.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
        hwdest.toL hwdest.closed
      have hf_a := hdest.symm.forgettableV hD (hwdest.substSymbols ρ) hwdest_a.toL hfρ
      have hc_a := (hτ_a.compatV hD hwτ_a.toL (hwτ.substSymbols ρ)).trans
        ((hc.substSymbols hwτ.toWF hwdest.toWF ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a₂, hwrite_a, hΩ_a₂⟩ := hΩ_a₁.write hτ_a (hwrite.substSymbols ρ)
      refine ⟨_, Ω_a₂, hOut, ?_, hΩ_a₂,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwΩ_a₁ hc_a⟩
      simp only [statementWithSymbols]
      exact .assign rfl hrv_a ha_a hf_a hc_a hwrite_a rfl
  | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-Free` under a symbol renaming, along a layout equivalence. -/
theorem evalFree_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.free p) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.free p))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | free he ha hf hc hwrite hOut =>
      cases he
      rename_i τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ := BC.Value.WellFormedV.box_iff.mp hwbox
      have hcb := (hc.closed_iff hD).mpr hwbox.closed
      have hwb : BC.Value.WellFormedV D Δ τ_b := ⟨hcb, (hc.wellFormedL_iff hD hcb).mpr hwbox.toL⟩
      obtain ⟨v, ha_a, hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.box_right
      have hwbox_a := envAccess_wellFormed hwa ha_a
      have hwu := BC.Value.WellFormedV.box_iff.mp hwbox_a
      have hfρ := hf.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ) hwτ.toL
        hwτ.closed
      have hf_a := hu.symm.forgettableV hD (hwτ.substSymbols ρ) hwu.toL hfρ
      have hbox : BC.Value.LayoutEquivalent D (.box u) ((.box τ : BC.Value).substSymbols ρ) := by
        simp only [BC.Value.substSymbols]
        exact .box rfl rfl hu
      have hc_a := (hwb.compat_substSymbols ρ).trans
        ((hc.substSymbols hwb.toWF hwbox.toWF ρ).trans
          (hbox.compatV hD hwbox_a.toL (hwbox.substSymbols ρ)).symm)
      have hwriteρ := hwrite.substSymbols ρ
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hr.write (.refl rfl) hwriteρ
      simp only [BC.Value.substSymbols] at hwrite_a
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc),
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwa (.bot rfl hc_a)⟩
      simp only [statementWithSymbols]
      exact .free rfl ha_a hf_a hc_a hwrite_a rfl
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-Call` under a symbol renaming, along a layout equivalence, for symbol-free
    type arguments. -/
theorem evalCall_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.call p f αs τs ops) Out)
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.abort, .state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.call p f αs τs ops))
        {.abort, .state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have hmap : τs.map (BC.Value.substSymbols ρ) = τs := by
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => BC.Value.substSymbols_eq_self_of_symbols _ (hτsym τ hτ)
  cases he with
  | call he hd hα hty hmops hinputs hαlive hargsLive hargsWF
      hconstraints hmv hfg hcl hzero hops hargs hout ha hdrop hc hwrite hOut =>
      cases he
      rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D Δ := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD
              (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
              (ih (by omega))).2
      have hvals : ∀ k < m, (υs k).WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD
          (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
          (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates m (by omega)) ha
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hdecltypes, -, -, -, hdeclsymbols, -⟩ := hD.2 _ _ hd
      have hwoutput := hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hwout : τ_out.WellFormed D Δ := by
        rw [hout]
        exact substFunDecl_wellFormed (αs := αs) hD hty hargsWF hwoutput
      have houtrel : BC.Value.LayoutEquivalent D τ_out (τ_out.substSymbols ρ) := by
        have h := substFunDecl_substSymbols_layout (αs := αs) ρ hD hty.symm hargsWF hwoutput
          (hdeclsymbols _ (List.mem_append_right _ (List.mem_singleton_self _)))
        rw [hmap, ← hout] at h
        exact h.symm
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := m)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs i.val).substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbols ρ (ops[i.val]'(by omega))) v E' ∧
          BC.Value.LayoutEquivalent D v ((υs i.val).substSymbols ρ) ∧
          v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbols_layout ρ hD
              (hops i.val i.isLt ops[i.val] (List.getElem?_eq_getElem (by omega)))
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      let E : Nat → BC.Env := fun k => if h : k ≤ m then Es ⟨k, by omega⟩ else Ω_a
      let values : Nat → BC.Value := fun k => if h : k < m then ts ⟨k, h⟩ else .lit .bool
      have hEm : E m = Es ⟨m, by omega⟩ := by simp only [E, le_refl, ↓reduceDIte]
      have hEw : ∀ q ∈ (E m).bindings, q.2.WellFormedV D Δ := by
        rw [hEm]
        exact (hRs ⟨m, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D (E m) ((Ωs m).substSymbols ρ) := by
        rw [hEm]
        exact (hRs ⟨m, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
        hwdest.toL hwdest.closed
      have hdrop_a := hdest.symm.forgettableV hD (hwdest.substSymbols ρ) hwdest_a.toL hdropρ
      have hc_a := (houtrel.compat hD hwout (hwout.toV.substSymbols ρ).toWF).trans
        ((hc.substSymbols hwout hwdest.toWF ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbols ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates m (by omega)) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbols, hmap]
      refine .call (Ωs := E) (υs := values) rfl hd hα hty
        (by simpa only [List.length_map] using hmops) hinputs hαlive hargsLive hargsWF
        hconstraints hmv hfg hcl ?_ ?_ ?_ hout ha_a hdrop_a hc_a hwrite_a rfl
      · simpa [E] using hEs
      · intro k hk op hget
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
        have hop : operandWithSymbols ρ ops[k] = op := Option.some.inj hget
        rw [← hop]
        simpa only [E, values, dif_pos (Nat.le_of_lt hk), dif_pos hk,
          dif_pos (Nat.succ_le_of_lt hk), Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
            (hPs ⟨k, hk⟩).1
      · intro k hk x τ_k hget
        have hmem := List.mem_of_getElem? hget
        have hwt := hdecltypes τ_k
          (List.mem_append_left _ (List.mem_map.mpr
            ⟨(x, τ_k), List.mem_append_left _ hmem, rfl⟩))
        have hsymbol := hdeclsymbols τ_k
          (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ_k), hmem, rfl⟩))
        have hwtarg := substFunDecl_wellFormed (αs := αs) hD hty hargsWF hwt
        have hcl_t := hwtarg.closed
        have hsubρ := (hargs k hk x τ_k hget).substSymbols_of_compatRec hD
          (compat_substSymbols_cond ρ) (hvals k hk).toL (hvals k hk).closed hcl_t
        have hargrel := substFunDecl_substSymbols_layout (αs := αs) ρ hD hty.symm hargsWF hwt
          hsymbol
        rw [hmap] at hargrel
        have h₀ := ((hPs ⟨k, hk⟩).2.1.subtypeV hD Δ Γ ∅ (hPs ⟨k, hk⟩).2.2
          ((hvals k hk).substSymbols ρ).toL).1
        have h₁ := (hargrel.subtype hD Δ Γ ∅ (hwtarg.toV.substSymbols ρ).toWF hwtarg).1
        simpa only [values, dif_pos hk] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-CallPtr` under a symbol renaming, along a layout equivalence. The pointer
    read in the actual environment is only layout-equivalent to the renamed one: its
    components are compared after opening at the call's lifetime arguments. -/
theorem evalCallPtr_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.callPtr p op αs ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.abort, .state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.callPtr p op αs ops))
        {.abort, .state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have hl : ∀ (σ : Equiv.Perm Lifetime) Γ α, BC.LftLiveNonempty Γ α →
      BC.LftLiveNonempty (Γ.substLifetimes σ) (α.map σ) :=
    fun σ _ _ h => (BC.LftLiveNonempty.substLifetimes_iff σ).mpr h
  cases he with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ'_out τ_dest π_dest Ω' n C αs₀ τs τs' Ωs υs
      he hzero hop hαlen hαlive hlenτs' hτs' hτout hC hsat hcl hclout hmops hmτs hops hargs ha
      hdrop hc hwrite hOut =>
      injection he with hp hopeq hαeq hopseq
      subst hp; subst hopeq; subst hαeq; subst hopseq; subst hτout
      have hτs'eq : τs' = τs.map (BC.Value.openBody (αs.map some)) := by
        apply List.ext_getElem?
        intro k
        rw [List.getElem?_map]
        cases hk : τs[k]? with
        | none =>
            have hle := List.getElem?_eq_none_iff.mp hk
            exact List.getElem?_eq_none_iff.mpr (by omega)
        | some τ_k => exact hτs' k τ_k hk
      subst hτs'eq
      have hw₀ : ∀ q ∈ (Ωs 0).bindings, q.2.WellFormedV D Δ := hzero ▸ hw
      obtain ⟨hwfn, hw₁⟩ := evalOp_wellFormed hD hop hw₀
      obtain ⟨-, hwτs, hwτout⟩ := hwfn.toWF.fnPtr_at hD (γs := αs) hαlen
      have hwout : (τ_out.openBody (αs.map some)).WellFormedV D Δ := hwτout.toV
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormedV D Δ := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD
              (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
              (ih (by omega))).2
      have hvals : ∀ k < m, (υs k).WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD
          (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
          (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates m le_rfl) ha
      obtain ⟨v₀, E₁, hop_a, hv₀, hE₁, hwv₀, hwE₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw₀ Ω_a hwa (by simpa only [hzero] using hr)
      simp only [BC.Value.substSymbols] at hv₀
      obtain ⟨τsa, τa, rfl, hlenτa, hτsa, hτa⟩ := hv₀.fnPtr_right
      simp only [List.length_map] at hlenτa
      obtain ⟨-, hwτsa, hwτa⟩ := hwv₀.toWF.fnPtr_at hD (γs := αs) hαlen
      have houtrel : BC.Value.LayoutEquivalent D (τa.openBody (αs.map some))
          ((τ_out.openBody (αs.map some)).substSymbols ρ) := by
        rw [BC.Value.substSymbols_openBody]
        exact hτa αs hαlen
      have hwouta : (τa.openBody (αs.map some)).WellFormedV D Δ := hwτa.toV
      have hargrel : ∀ k (hk : k < τsa.length) (hk' : k < τs.length),
          BC.Value.LayoutEquivalent D (τsa[k].openBody (αs.map some))
            ((τs[k].openBody (αs.map some)).substSymbols ρ) := by
        intro k hk hk'
        rw [BC.Value.substSymbols_openBody]
        have h := hτsa αs hαlen k hk (by simpa using hk')
        rwa [List.getElem_map] at h
      have hcl_a : ∀ τ'_k ∈ τsa.map (BC.Value.openBody (αs.map some)),
          τ'_k.Callable D Δ Γ := by
        intro τ'_k hτ'_k
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ'_k
        have hk₀ : k < τsa.length := by simpa using hk
        have hk' : k < τs.length := by omega
        have hsrc := hcl _ (List.mem_map.mpr ⟨τs[k], List.getElem_mem hk', rfl⟩)
        have h := (hargrel k hk₀ hk').callableAt_left hl (BC.Value.CallableAt.substSymbols ρ hsrc)
        simp only [List.getElem_map]
        exact h
      have hclout_a : (τa.openBody (αs.map some)).Callable D Δ Γ :=
        houtrel.callableAt_left hl (BC.Value.CallableAt.substSymbols ρ hclout)
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := m)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs (i.val + 1)).substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbols ρ (ops[i.val]'(by omega))) v E' ∧
          BC.Value.LayoutEquivalent D v ((υs i.val).substSymbols ρ) ∧
          v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbols_layout ρ hD
              (hops i.val i.isLt ops[i.val] (List.getElem?_eq_getElem (by omega)))
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        E₁ ⟨hwE₁, hE₁⟩
      let E : Nat → BC.Env := fun k =>
        if k = 0 then Ω_a else if h : k - 1 ≤ m then Es ⟨k - 1, by omega⟩ else Ω_a
      have hEsucc : ∀ k (hk : k ≤ m), E (k + 1) = Es ⟨k, by omega⟩ := by
        intro k hk
        simp only [E, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hk, dif_pos]
      let values : Nat → BC.Value := fun k => if h : k < m then ts ⟨k, h⟩ else .lit .bool
      have hEw : ∀ q ∈ (E (m + 1)).bindings, q.2.WellFormedV D Δ := by
        rw [hEsucc m le_rfl]
        exact (hRs ⟨m, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D (E (m + 1)) ((Ωs (m + 1)).substSymbols ρ) := by
        rw [hEsucc m le_rfl]
        exact (hRs ⟨m, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
        hwdest.toL hwdest.closed
      have hdrop_a := hdest.symm.forgettableV hD (hwdest.substSymbols ρ) hwdest_a.toL hdropρ
      have hc_a := (houtrel.compatV hD hwouta.toL (hwout.substSymbols ρ)).trans
        ((hc.substSymbols hwout.toWF hwdest.toWF ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbols ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates m le_rfl) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbols]
      have hE0 : E 0 = Ω_a := by simp only [E, if_true]
      have hE1 : E 1 = E₁ := by
        rw [hEsucc 0 (Nat.zero_le _)]
        exact hEs
      refine .callPtr (Ωs := E) (υs := values) (τs' := τsa.map (BC.Value.openBody (αs.map some)))
        rfl hE0 (by rw [hE0, hE1]; exact hop_a) hαlen hαlive
        (by simp only [List.length_map]) ?_ rfl hC hsat hcl_a hclout_a
        (by simpa only [List.length_map] using hmops)
        (by rw [hlenτa]; exact hmτs) ?_ ?_ ha_a hdrop_a hc_a hwrite_a rfl
      · intro k τ_k hget
        rw [List.getElem?_map, hget, Option.map_some]
      · intro k hk o hget
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
        have hop : operandWithSymbols ρ ops[k] = o := Option.some.inj hget
        rw [← hop, hEsucc k (by omega), hEsucc (k + 1) (by omega)]
        simpa only [values, dif_pos hk, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
          (hPs ⟨k, hk⟩).1
      · intro k hk τ_k hget
        have hka : k < τsa.length := by omega
        have hk' : k < τs.length := by omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hka, Option.map_some,
          Option.some.injEq] at hget
        subst hget
        have hw₀_k : (τs[k].openBody (αs.map some)).WellFormedV D Δ :=
          (hwτs _ (List.getElem_mem hk')).toV
        have hwa_k : (τsa[k].openBody (αs.map some)).WellFormedV D Δ :=
          (hwτsa _ (List.getElem_mem hka)).toV
        have hsubρ := (hargs k hk (τs[k].openBody (αs.map some))
          (by rw [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some])).substSymbols_of_compatRec
          hD (compat_substSymbols_cond ρ) (hvals k hk).toL (hvals k hk).closed hw₀_k.closed
        have h₀ := ((hPs ⟨k, hk⟩).2.1.subtypeV hD Δ Γ ∅ (hPs ⟨k, hk⟩).2.2
          ((hvals k hk).substSymbols ρ).toL).1
        have h₁ := ((hargrel k hka hk').subtypeV hD Δ Γ ∅ hwa_k (hw₀_k.substSymbols ρ).toL).2
        simpa only [values, dif_pos hk] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he
  | switchSymbolic he | call he => cases he

end BorrowCheck.LLBCA.Call

end
