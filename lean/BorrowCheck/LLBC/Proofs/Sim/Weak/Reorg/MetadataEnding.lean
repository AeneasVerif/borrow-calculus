module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.EndLifetimes.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hn : v.noLifetimeFor Γ) :
    BC.Compat D v.toBC w.toBC :=
  ((h.toBC hn).wellFormedL_compat hD).2 hw.toBC

private theorem weak_sequence_end {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {t t' : BC.Value} {ts ts' : List BC.Value}
    (hD : D.WellFormed) (he : t.EndLifetimes D Γ t') (hlen : ts.length = ts'.length)
    (hes : ∀ i (hi : i < ts.length), ts[i].EndLifetimes D Γ ts'[i])
    (hw : t.WellFormedL D δ)
    (hs : ∀ s ∈ ts, s.WellFormedL D δ ∧ BC.Compat D t s) :
    t'.WellFormedL D δ ∧ ∀ s ∈ ts', s.WellFormedL D δ ∧ BC.Compat D t' s := by
  have ht := he.wellFormedL_compat (Δ := δ) hD
  refine ⟨ht.1.mp hw, ?_⟩
  intro s hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hi₀ : i < ts.length := by omega
  obtain ⟨hwi, hci⟩ := hs _ (List.getElem_mem hi₀)
  have hei := (hes i hi₀).wellFormedL_compat (Δ := δ) hD
  exact ⟨hei.1.mp hwi, (ht.2 hw).symm.trans (hci.trans (hei.2 hwi))⟩

private theorem coeLfts_eq_map (as : List (Option Lifetime)) :
    (do let a ← as; pure (BC.LftVar.ofOpt a)) = as.map BC.LftVar.ofOpt := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

private theorem weak_adt_from_ctor {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {ts : List BC.Value} {vs : List Value}
    (hD : D.WellFormed) (hc : (BC.Value.cons T n ts (vs.map Value.toBC)).WellFormedL D Δ.toBC)
    (hshape : cons = true ↔ αs = none)
    (hdecl : (Value.adt T n cons αs ts vs).CtorDeclared D)
    (hvs : Values.WeakWellFormed D Δ vs) :
    (Value.adt T n cons αs ts vs).WeakWellFormed D Δ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem Value.EndLifetimes.weak_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hn : v.noLifetimeFor Γ) :
    w.WeakWellFormed D Δ := by
  revert hw hn
  induction h with
  | fnPtr hv hw hτs hτ hτ₀ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow hv hw hp hlen hs hf₀ hf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResBorrow hv hw hp hlen hs hf₀ hf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResBorrow hv hw hp hf he ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan hv hw hp he hf hlen hs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResLoan hv hw hp hc hf he ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResLoan hv hw hf hlen hs he ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit hv hw =>
      intro hweak hno
      subst hv; subst hw
      trivial
  | ifThenElse hv hw he hi₀ ht ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | var hv hw he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨τ, hl, ht, hc, hv⟩ := hweak
      exact ⟨τ, hl, ht, (he.weak_compat hD hv hno).symm.trans hc, ih hv hno⟩
  | @tuple v w vs ws hv hw hlen hes ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      apply Values.WeakWellFormed.of_mem
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hiv : i < vs.length := by omega
      exact ih i hiv (hweak.get (List.getElem?_eq_getElem hiv))
        (hno _ (List.getElem_mem hiv))
  | @mutLoan v w vis ℓ α₀ α tf tf' ts ts' hv hw hf hlen hts =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow hv hw hpin hp he ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadMutBorrow hv hw hp₀ hp hc₀ hc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | @cyclicMutLoan v w vis ℓ A α tf tf' ts ts' hv hw hf hlen hts =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | @virtualMutLoan v w vi wi α₀ α tf tf' ts ts' hv hw he hf hlen hts ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fakeMutLoan hv hw he ih | shrLoan hv hw he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      exact ih hweak hno.2
  | shrBorrow hv hw h₀ he =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadShrBorrow hv hw h₀ he =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | box hv hw he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      exact ih hweak hno
  | @adt v w T n αs ts ts' vs vs' hv hw hlenτ het hlenv hev ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | @cons v w T n ts ts' vs vs' hv hw hlenτ het hlenv hev ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      have hwhole : Value.EndLifetimes D Γ (.adt T n true none ts vs)
          (.adt T n true none ts' vs') := .cons rfl rfl hlenτ het hlenv hev
      have hc := hwhole.ctorWf hD (hweak.ctorWf hD)
        (by simpa only [Value.noLifetimeFor] using hno) rfl
      have hd : (Value.adt T n true none ts' vs').CtorDeclared D := by
        intro T' tag cons as ts'' vs'' he
        exact hwhole.declared (OperandPreservation.Declared.of_weak hweak) (.base rfl he.symm)
      apply weak_adt_from_ctor hD hc (by simp) hd
      apply Values.WeakWellFormed.of_mem
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi₀ : i < vs.length := by omega
      exact ih i hi₀ (hweak.2.1.get (List.getElem?_eq_getElem hi₀))
        (hno _ (List.getElem_mem hi₀))
  | botNone hv hw hc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | botSome hv hw he hc ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

theorem Value.EndLifetimes.childAt {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) (e : PathElem) :
    Option.Rel (Value.EndLifetimes D Γ) (v.childAt e) (w.childAt e) := by
  cases h with
  | resBorrow hv hw | cyclicResBorrow hv hw =>
      subst hv; subst hw
      simp [Value.childAt]
  | activatedResBorrow hv hw hp hf he | activatedResLoan hv hw hp hc hf he
  | resLoan hv hw hp he hf hlen hts | cyclicResLoan hv hw hf hlen hts he =>
      subst hv; subst hw
      cases e with
      | loan => exact .some he
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]
  | lit hv hw | mutLoan hv hw | cyclicMutLoan hv hw | shrBorrow hv hw
  | deadMutBorrow hv hw | deadShrBorrow hv hw | botNone hv hw | fnPtr hv hw =>
      subst hv; subst hw
      simp [Value.childAt]
  | ifThenElse hv hw he ht =>
      subst hv; subst hw
      cases e with
      | ifThenElse => exact .some he
      | var | deref | loan | bot | cycle | field => simp [Value.childAt]
  | var hv hw he =>
      subst hv; subst hw
      cases e with
      | var => exact .some he
      | deref | loan | bot | cycle | field i | ifThenElse => simp [Value.childAt]
  | mutBorrow hv hw hpin hp he | box hv hw he =>
      subst hv; subst hw
      cases e with
      | deref => exact .some he
      | var | loan | bot | cycle | field i | ifThenElse => simp [Value.childAt]
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he =>
      subst hv; subst hw
      cases e with
      | cycle => exact .some he
      | var | deref | loan | bot | field i | ifThenElse => simp [Value.childAt]
  | botSome hv hw he hc =>
      subst hv; subst hw
      cases e with
      | bot => exact .some he
      | var | deref | loan | cycle | field i | ifThenElse => simp [Value.childAt]
  | virtualMutLoan hv hw he | fakeMutLoan hv hw he | shrLoan hv hw he =>
      subst hv; subst hw
      cases e with
      | loan => exact .some he
      | var | deref | bot | cycle | field i | ifThenElse => simp [Value.childAt]
  | @tuple v w vs ws hv hw hlen hes =>
      subst hv; subst hw
      cases e with
      | field i =>
          by_cases hi : i < vs.length
          · have hi' : i < ws.length := by omega
            simpa only [Value.childAt, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem hi'] using Option.Rel.some (hes i hi)
          · have hi' : ¬ i < ws.length := by omega
            simp [Value.childAt, List.getElem?_eq_none (by omega : vs.length ≤ i),
              List.getElem?_eq_none (by omega : ws.length ≤ i)]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt]
  | @adt v w T n αs ts ts' vs ws hv hw hlenτ het hlen hes
  | @cons v w T n ts ts' vs ws hv hw hlenτ het hlen hes =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

theorem Value.EndLifetimes.read {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w u : Value} {P : PathElems} (h : Value.EndLifetimes D Γ v w) (hr : Read v P u) :
    ∃ u', Read w P u' ∧ Value.EndLifetimes D Γ u u' := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨v₁, hv, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hv] at hc
      cases hw : w.childAt e with
      | none =>
          rw [hw] at hc
          cases hc
      | some w₁ =>
          rw [hw] at hc
          cases hc with
          | some hs =>
              obtain ⟨u', hr', hs'⟩ := ih hs hr
              exact ⟨u', Read.cons_iff.mpr ⟨w₁, hw, hr'⟩, hs'⟩

theorem Value.EndLifetimes.ids {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  cases h with
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | mutLoan hv hw | mutBorrow hv hw
  | deadMutBorrow hv hw | cyclicMutLoan hv hw
  | cyclicMutBorrow hv hw | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw
  | shrBorrow hv hw | deadShrBorrow hv hw
  | box hv hw | adt hv hw | cons hv hw | botNone hv hw | botSome hv hw
  | resBorrow hv hw | activatedResBorrow hv hw | cyclicResBorrow hv hw
  | resLoan hv hw | activatedResLoan hv hw | cyclicResLoan hv hw | fnPtr hv hw =>
      subst hv; subst hw
      exact ⟨rfl, rfl⟩

theorem Value.EndLifetimes.mutable_heads {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match v with
    | .mutLoan vis ℓ α₀ α tf _ =>
        ∃ tf' ts', w = .mutLoan vis ℓ α₀ α tf' ts' ∧ BC.Value.EndLifetimes D Γ tf tf'
    | .mutBorrow ℓ α₀ α _ tp vc =>
        ∃ tp₀' tp' vc', w = .mutBorrow ℓ α₀ α tp₀' tp' vc' ∧
          BC.Value.EndLifetimes D Γ tp tp' ∧ Value.EndLifetimes D Γ vc vc'
    | .cyclicMutLoan vis ℓ A α tf _ =>
        ∃ tf' ts', w = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Γ A) α tf' ts' ∧
          BC.Value.EndLifetimes D Γ tf tf'
    | .cyclicMutBorrow ℓ A α _ _ _ _ vc =>
        ∃ tp'₀ tp' tc'₀ tc' vc',
          w = .cyclicMutBorrow ℓ (BC.LftSet.validIn Γ A) α tp'₀ tp' tc'₀ tc' vc' ∧
          Value.EndLifetimes D Γ vc vc'
    | _ => True := by
  cases h with
  | mutLoan hv hw hf hlen hts => subst hv; exact ⟨_, _, hw, hf⟩
  | mutBorrow hv hw hpin hp he => subst hv; exact ⟨_, _, _, hw, hp, he⟩
  | cyclicMutLoan hv hw hf hlen hts => subst hv; exact ⟨_, _, hw, hf⟩
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he => subst hv; exact ⟨_, _, _, _, _, hw, he⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | deadMutBorrow hv hw
  | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw | shrBorrow hv hw
  | deadShrBorrow hv hw | box hv hw | adt hv hw | cons hv hw
  | botNone hv hw | botSome hv hw | resBorrow hv hw | activatedResBorrow hv hw
  | cyclicResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw | cyclicResLoan hv hw | fnPtr hv hw =>
      subst hv; trivial

theorem Value.EndLifetimes.mutable_heads_back {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match w with
    | .mutLoan vis ℓ α₀ α tf _ =>
        ∃ tf₀ ts₀, v = .mutLoan vis ℓ α₀ α tf₀ ts₀ ∧ BC.Value.EndLifetimes D Γ tf₀ tf
    | .mutBorrow ℓ α₀ α _ tp vc =>
        ∃ pin₀ tp₀ vc₀, v = .mutBorrow ℓ α₀ α pin₀ tp₀ vc₀ ∧
          BC.Value.EndLifetimes D Γ tp₀ tp ∧ Value.EndLifetimes D Γ vc₀ vc
    | .cyclicMutLoan vis ℓ A α tf _ =>
        ∃ A₀ tf₀ ts₀, v = .cyclicMutLoan vis ℓ A₀ α tf₀ ts₀ ∧
          A = BC.LftSet.validIn Γ A₀ ∧ BC.Value.EndLifetimes D Γ tf₀ tf
    | .cyclicMutBorrow ℓ A α _ _ _ _ vc =>
        ∃ A₀ tp₀₀ tp₀ tc₀₀ tc₀ vc₀, v = .cyclicMutBorrow ℓ A₀ α tp₀₀ tp₀ tc₀₀ tc₀ vc₀ ∧
          A = BC.LftSet.validIn Γ A₀ ∧ Value.EndLifetimes D Γ vc₀ vc
    | _ => True := by
  cases h with
  | mutLoan hv hw hf hlen hts => subst hw; exact ⟨_, _, hv, hf⟩
  | mutBorrow hv hw hpin hp he => subst hw; exact ⟨_, _, _, hv, hp, he⟩
  | cyclicMutLoan hv hw hf hlen hts => subst hw; exact ⟨_, _, _, hv, rfl, hf⟩
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he => subst hw; exact ⟨_, _, _, _, _, _, hv, rfl, he⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | deadMutBorrow hv hw
  | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw | shrBorrow hv hw
  | deadShrBorrow hv hw | box hv hw | adt hv hw | cons hv hw
  | botNone hv hw | botSome hv hw | resBorrow hv hw | activatedResBorrow hv hw
  | cyclicResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw | cyclicResLoan hv hw | fnPtr hv hw =>
      subst hw; trivial

private theorem Value.EndLifetimes.cyclicReserved_heads {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match v with
    | .cyclicResBorrow ℓ A β₀ β _ _ _ _ =>
        ∃ f₀ f p ts, w = .cyclicResBorrow ℓ (BC.LftSet.validIn Γ A) β₀ β f₀ f p ts
    | .cyclicResLoan vis ℓ A β₀ β _ _ _ =>
        ∃ f ts c, w = .cyclicResLoan vis ℓ (BC.LftSet.validIn Γ A) β₀ β f ts c
    | _ => True := by
  cases h with
  | cyclicResBorrow hv hw => subst hv; exact ⟨_, _, _, _, hw⟩
  | cyclicResLoan hv hw => subst hv; exact ⟨_, _, _, hw⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | mutLoan hv hw | mutBorrow hv hw
  | deadMutBorrow hv hw | cyclicMutLoan hv hw
  | cyclicMutBorrow hv hw | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw
  | shrBorrow hv hw | deadShrBorrow hv hw
  | box hv hw | adt hv hw | cons hv hw | botNone hv hw | botSome hv hw
  | resBorrow hv hw | activatedResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw | fnPtr hv hw =>
      subst hv; trivial

private theorem Value.EndLifetimes.cyclicReserved_heads_back {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match w with
    | .cyclicResBorrow ℓ A β₀ β _ _ _ _ =>
        ∃ A₀ f₀ f p ts, v = .cyclicResBorrow ℓ A₀ β₀ β f₀ f p ts ∧ A = BC.LftSet.validIn Γ A₀
    | .cyclicResLoan vis ℓ A β₀ β _ _ _ =>
        ∃ A₀ f ts c, v = .cyclicResLoan vis ℓ A₀ β₀ β f ts c ∧ A = BC.LftSet.validIn Γ A₀
    | _ => True := by
  cases h with
  | cyclicResBorrow hv hw => subst hw; exact ⟨_, _, _, _, _, hv, rfl⟩
  | cyclicResLoan hv hw => subst hw; exact ⟨_, _, _, _, hv, rfl⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | mutLoan hv hw | mutBorrow hv hw
  | deadMutBorrow hv hw | cyclicMutLoan hv hw
  | cyclicMutBorrow hv hw | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw
  | shrBorrow hv hw | deadShrBorrow hv hw
  | box hv hw | adt hv hw | cons hv hw | botNone hv hw | botSome hv hw
  | resBorrow hv hw | activatedResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw | fnPtr hv hw =>
      subst hw; trivial

theorem Env.EndLifetimes.lookup {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.EndLifetimes D Γ Ω Ω') (i : Nat) :
    Option.Rel (Value.EndLifetimes D Γ) (Ω.lookup i) (Ω'.lookup i) := by
  have hlen := h.2.length_eq
  by_cases hi : i < Ω.bindings.length
  · have hi' : i < Ω'.bindings.length := by omega
    simp only [Env.lookup, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some]
    exact .some (h.2.get hi hi').2
  · have hi' : ¬ i < Ω'.bindings.length := by omega
    simp [Env.lookup, List.getElem?_eq_none (by omega : Ω.bindings.length ≤ i),
      List.getElem?_eq_none (by omega : Ω'.bindings.length ≤ i)]

theorem Env.EndLifetimes.read {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ Value.EndLifetimes D Γ v w := by
  cases hr with
  | base hl hr =>
      have hrel := h.lookup π.pos
      rw [hl] at hrel
      cases ht : Ω'.lookup π.pos with
      | none => rw [ht] at hrel; cases hrel
      | some w =>
          rw [ht] at hrel
          cases hrel with
          | some he =>
              obtain ⟨u, hu, he'⟩ := he.read hr
              exact ⟨u, .base ht hu, he'⟩

theorem Env.EndLifetimes.read_inv {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {π : Path} {w : Value} (hr : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ Value.EndLifetimes D Γ v w := by
  cases hr with
  | base hl hr =>
      have hrel := h.lookup π.pos
      rw [hl] at hrel
      cases ht : Ω.lookup π.pos with
      | none => rw [ht] at hrel; cases hrel
      | some v =>
          rw [ht] at hrel
          cases hrel with
          | some he =>
              obtain ⟨u, hu, he'⟩ := he.read_inv hr
              exact ⟨u, .base ht hu, he'⟩

theorem Env.EndLifetimes.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Env.EndLifetimes D Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Ξ) (hn : Ω.noLifetimeFor Γ) (hcl : Ω.ClosedCycles) :
    Ω'.WeakWellFormed D Δ Ξ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have hl : Ω'.lookup i = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
    obtain ⟨v, hv, hval⟩ := h.read_inv (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))
    exact hval.weak_value hs.declsWf (hs.read hv) (hn.read hv)
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨v₁, h₁, he₁⟩ := h.read_inv hr'
    exact hs.loanUnique h₀ h₁ (he₀.ids.1.trans hid) (he₁.ids.1.trans hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨v₁, h₁, he₁⟩ := h.read_inv hr'
    exact hs.borrowUnique h₀ h₁ (he₀.ids.2.trans hid) (he₁.ids.2.trans hid')
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

  · intros; rename_i hl hb
    obtain ⟨vl, hl₀, hel⟩ := h.read_inv hl
    obtain ⟨vb, hb₀, heb⟩ := h.read_inv hb
    cases hel with
    | resLoan hv ht hp hc hf hn hts =>
        subst vl
        cases ht
        cases heb with
        | resBorrow hv ht hp' hn' hts' hf₀' hf' =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit hv ht | ifThenElse hv ht
        | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
        | deadMutBorrow hv ht | cyclicMutLoan hv ht
        | cyclicMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht | shrLoan hv ht
        | shrBorrow hv ht | deadShrBorrow hv ht
        | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
        | activatedResBorrow hv ht | cyclicResBorrow hv ht | resLoan hv ht
        | activatedResLoan hv ht | cyclicResLoan hv ht | fnPtr hv ht => cases ht
    | lit hv ht | ifThenElse hv ht
    | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
    | deadMutBorrow hv ht | cyclicMutLoan hv ht
    | cyclicMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht | shrLoan hv ht
    | shrBorrow hv ht | deadShrBorrow hv ht
    | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
    | resBorrow hv ht | activatedResBorrow hv ht | cyclicResBorrow hv ht
    | activatedResLoan hv ht | cyclicResLoan hv ht | fnPtr hv ht => cases ht
  · intros; rename_i hl hb
    obtain ⟨vl, hl₀, hel⟩ := h.read_inv hl
    obtain ⟨vb, hb₀, heb⟩ := h.read_inv hb
    cases hel with
    | cyclicResLoan hv ht hf hn hts hc =>
        subst vl
        cases ht
        cases heb with
        | cyclicResBorrow hv ht hp hn' hts' hf₀' hf' =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit hv ht | ifThenElse hv ht
        | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
        | deadMutBorrow hv ht | cyclicMutLoan hv ht
        | cyclicMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht | shrLoan hv ht
        | shrBorrow hv ht | deadShrBorrow hv ht
        | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
        | resBorrow hv ht | activatedResBorrow hv ht | resLoan hv ht
        | activatedResLoan hv ht | cyclicResLoan hv ht | fnPtr hv ht => cases ht
    | lit hv ht | ifThenElse hv ht
    | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
    | deadMutBorrow hv ht | cyclicMutLoan hv ht
    | cyclicMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht | shrLoan hv ht
    | shrBorrow hv ht | deadShrBorrow hv ht
    | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
    | resBorrow hv ht | activatedResBorrow hv ht | cyclicResBorrow hv ht
    | resLoan hv ht | activatedResLoan hv ht | fnPtr hv ht => cases ht

theorem Env.EndLifetimes.closedCycles {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (hc : Ω.ClosedCycles) : Ω'.ClosedCycles := by
  constructor
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨A₀, tf₀, ts₀, rfl, rfl, htf⟩ := he₀.mutable_heads_back
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hprefix⟩ := hc.1 h₀
    obtain ⟨vb, hb', heb⟩ := h.read hb
    obtain ⟨tp'₀, tp', tc'₀, tc', vc', rfl, hvc⟩ := heb.mutable_heads
    exact ⟨π_b, β, tp'₀, tp', tc'₀, tc', vc', hb', hprefix⟩
  · intro π ℓ A β₀ β f₀ f p ts hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨A₀, pin₀, f₁, p₀, ts₀, rfl, rfl⟩ := he₀.cyclicReserved_heads_back
    obtain ⟨π_l, vis, β_l, f_l, ts_l, vc, hl, hprefix⟩ := hc.2 h₀
    obtain ⟨vl, hl', hel⟩ := h.read hl
    obtain ⟨f', ts', vc', rfl⟩ := hel.cyclicReserved_heads
    exact ⟨π_l, vis, β_l, f', ts', vc', hl', hprefix⟩

end BorrowCheck.LLBCA

end
