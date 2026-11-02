module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Loop

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Additional evidence about a selected execution, not a changed outcome
simulation contract. Stops carry no residual heap obligation. -/
def OutcomeFrame (Γ₀ : LftCtx) (Ω : Env) (out : Outcome) : Prop :=
  match out with
  | .outOfFuel | .abort => True
  | .state _ _ Ω' =>
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀

/-- One checking map interprets the source outcome family before instantiation;
    `Outcome.Sim` separately supplies the physical result-state map. -/
def SourceResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : LftCtx)
    (f_d : BC.FunDecl) (σ : BC.Subst) (ν₀ : SymbolId → SymbolId)
    (imported protectedSymbols sourceSymbols : Finset SymbolId) (Ω : Env)
    (Out : Set BC.Outcome) (out : Outcome) : Prop :=
  ∃ ρ : SymbolId → SymbolId,
    PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ ∧
    Outcome.Sim D Δ
      {o | SourceOutcomeWithSymbols D Δ.toBC f_d Γ σ ν₀ ρ
        (imported.image ν₀) (protectedSymbols.image ν₀) Out o} out ∧
    Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols)
      {o | SourceOutcomeWithSymbols D Δ.toBC f_d Γ σ ν₀ ρ
        (imported.image ν₀) (protectedSymbols.image ν₀) Out o} out ∧
    OutcomeFrame Γ₀ Ω out

theorem outcome_sim_mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.Sim D Δ Out out) (hs : Out ⊆ Out') :
    Outcome.Sim D Δ Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ Ω =>
      obtain ⟨hseal, hi, ν, hν, hm⟩ := h
      exact ⟨hseal, hi, ν, hν, hs hm⟩

private theorem namespace_result_mono
    {ν₀ : SymbolId → SymbolId} {support : Finset SymbolId}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.NamespaceResult ν₀ support Out out) (hs : Out ⊆ Out') :
    Outcome.NamespaceResult ν₀ support Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ Ω =>
      obtain ⟨ν, hν, ha, hm⟩ := h
      exact ⟨ν, hν, ha, hs hm⟩

private theorem source_outcome_mono {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.Subst} {ν ρ : SymbolId → SymbolId}
    {F K : Finset SymbolId} {Out Out' : Set BC.Outcome} {o : BC.Outcome}
    (h : SourceOutcomeWithSymbols D Δ f_d Γ σ ν ρ F K Out o) (hs : Out ⊆ Out') :
    SourceOutcomeWithSymbols D Δ f_d Γ σ ν ρ F K Out' o := by
  obtain ⟨p, hp, he, hw⟩ := h
  exact ⟨p, hs hp, he, hw⟩

theorem SourceResult.of_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    {ν₀ ρ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    (hρ : PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ)
    (h : Outcome.Sim D Δ Out' out)
    (hs : ∀ o ∈ Out', SourceOutcomeWithSymbols D Δ.toBC f_d Γ σ ν₀ ρ
      (imported.image ν₀) (protectedSymbols.image ν₀) Out o)
    (hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) Out' out)
    (hf : OutcomeFrame Γ₀ Ω out) :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω Out out := by
  exact ⟨ρ, hρ, outcome_sim_mono h hs, namespace_result_mono hn hs, hf⟩

theorem SourceResult.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω Out out)
    (hs : Out ⊆ Out') :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω Out' out := by
  obtain ⟨ρ, hρ, ho, hn, hf⟩ := h
  exact ⟨ρ, hρ, outcome_sim_mono ho (fun _ hm => source_outcome_mono hm hs),
    namespace_result_mono hn (fun _ hm => source_outcome_mono hm hs), hf⟩

theorem OutcomeFrame.prepend {Γ₀ : LftCtx} {Ω Ω' : Env} {out : Outcome}
    (h : OutcomeFrame Γ₀ Ω' out) (hf : FrameTransport Ω.outFrames Ω'.outFrames) :
    OutcomeFrame Γ₀ Ω out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨hf.trans h.1, h.2⟩

theorem SourceResult.prepend {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω Ω' : Env} {Out : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω' Out out)
    (hf : FrameTransport Ω.outFrames Ω'.outFrames) :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω Out out := by
  obtain ⟨ρ, hρ, ho, hn, hframe⟩ := h
  exact ⟨ρ, hρ, ho, hn, hframe.prepend hf⟩

theorem OutcomeFrame.lift {Γ₀ : LftCtx} {Ω : Env} {out out' : Outcome}
    (h : OutcomeFrame Γ₀ Ω out) (hl : out.lift = some out') :
    OutcomeFrame Γ₀ Ω out' := by
  cases out with
  | outOfFuel => cases hl; trivial
  | abort => cases hl; trivial
  | state r Ξ E =>
      cases r with
      | unit => cases hl
      | «return» => cases hl; exact h
      | «break» n =>
          cases n with
          | zero => cases hl; exact h
          | succ n => cases hl; exact h
      | «continue» n =>
          cases n with
          | zero => cases hl
          | succ n => cases hl; exact h

private theorem source_outcome_lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.Subst} {ν ρ : SymbolId → SymbolId}
    {F K : Finset SymbolId} {Out : Set BC.Outcome} {o o' : BC.Outcome}
    (h : SourceOutcomeWithSymbols D Δ f_d Γ σ ν ρ F K Out o)
    (hl : o.lift = some o') :
    SourceOutcomeWithSymbols D Δ f_d Γ σ ν ρ F K
      {q | ∃ p ∈ Out, p.lift = some q} o' := by
  obtain ⟨p, hp, hr, hw⟩ := h
  cases p with
  | state r Ξ Ω =>
      cases o with
      | state r_a Ξ_a E =>
        obtain ⟨hr, hΞ, hE⟩ := hr
        subst r_a
        subst Ξ_a
        have hstate (r' : BC.Result)
            (hr : (BC.Outcome.state r Ξ Ω).lift = some (.state r' Ξ Ω))
            (hE' : BC.Env.LayoutEquivalent D E
              (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
            SourceOutcomeWithSymbols D Δ f_d Γ σ ν ρ F K
              {q | ∃ p ∈ Out, p.lift = some q}
              (.state r' (liftContext Γ Ξ σ.applyLft) E) := by
          refine ⟨.state r' Ξ Ω, ⟨.state r Ξ Ω, hp, hr⟩, ⟨rfl, rfl, .inl hE'⟩, ?_⟩
          intro r'' Ξ' Ω' he
          cases he
          exact hw r Ξ Ω rfl
        cases r with
        | unit => cases hl
        | «return» =>
            cases hl
            exact hstate .return rfl (hE.resolve_right fun h => nomatch h.1)
        | «break» n =>
            cases n with
            | zero =>
                cases hl
                exact hstate .unit rfl (hE.resolve_right fun h => nomatch h.1)
            | succ n =>
                cases hl
                exact hstate (.break n) rfl (hE.resolve_right fun h => nomatch h.1)
        | «continue» n =>
            cases n with
            | zero => cases hl
            | succ n =>
                cases hl
                exact hstate (.continue n) rfl (hE.resolve_right fun h => nomatch h.1)

private theorem namespace_result_lift
    {ν₀ : SymbolId → SymbolId} {support : Finset SymbolId}
    {Out : Set BC.Outcome} {out out' : Outcome}
    (h : Outcome.NamespaceResult ν₀ support Out out) (hl : out.lift = some out') :
    Outcome.NamespaceResult ν₀ support {q | ∃ p ∈ Out, p.lift = some q} out' := by
  cases out with
  | outOfFuel => cases hl; trivial
  | abort => cases hl; trivial
  | state r Ξ Ω =>
      obtain ⟨ν, hν, ha, hm⟩ := h
      cases r with
      | unit => cases hl
      | «return» =>
          cases hl
          exact ⟨ν, hν, ha, _, hm, rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              cases hl
              exact ⟨ν, hν, ha, _, hm, rfl⟩
          | succ n =>
              cases hl
              exact ⟨ν, hν, ha, _, hm, rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases hl
          | succ n =>
              cases hl
              exact ⟨ν, hν, ha, _, hm, rfl⟩

theorem SourceResult.lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out : Set BC.Outcome} {out out' : Outcome}
    {ν₀ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω Out out)
    (hl : out.lift = some out') :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω
      {q | ∃ p ∈ Out, p.lift = some q} out' := by
  obtain ⟨ρ, hρ, ho, hn, hf⟩ := h
  refine ⟨ρ, hρ, outcome_sim_mono (ho.lift hl) ?_,
    namespace_result_mono (namespace_result_lift hn hl) ?_, hf.lift hl⟩
  · intro o ho
    obtain ⟨p, hp, hlift⟩ := ho
    exact source_outcome_lift hp hlift
  · intro o ho
    obtain ⟨p, hp, hlift⟩ := ho
    exact source_outcome_lift hp hlift

/-- The BC view of a lifted callee context is its BC context: the hidden lifetimes of
    the caller are frozen in it. -/
theorem LftCtx.lift_toBC {Γ : LftCtx} (hΓh : Γ.hidden ⊆ Γ.live) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) : (Γ.lift Ξ σ).toBC = liftContext Γ Ξ σ :=
  LftCtx.toBC_eq_of_hidden_frozen fun _ hx => liftContext_caller_frozen Γ Ξ σ (hΓh hx)

/-- The simulation invariant at a lifted callee context forces the caller to have no
    hidden lifetime: they are frozen there, and hidden lifetimes are not frozen. -/
theorem LftCtx.lift_hidden_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {held : List Value} {E : Env}
    (hΓh : Γ.hidden ⊆ Γ.live) (hinv : Env.SimInvariant D Δ (Γ.lift Ξ σ) held E) :
    Γ.hidden = ∅ := by
  rw [← Finset.subset_empty]
  intro x hx
  have hm : x ∈ (Γ.lift Ξ σ).hidden ∩ (Γ.lift Ξ σ).frozen :=
    Finset.mem_inter.mpr ⟨hx, liftContext_caller_frozen Γ Ξ σ (hΓh hx)⟩
  rw [hinv.hiddenCtxWf.2.1] at hm
  exact hm

/-- An unsealed context without hidden lifetimes whose BC view is a lifted callee
    context of a caller without hidden lifetimes is that lifted context. -/
theorem LftCtx.eq_lift_of_toBC {Γ Ξo : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hΓ : Γ.hidden = ∅) (hseal : Ξo.sealed = false) (hH : Ξo.hidden = ∅)
    (h : Ξo.toBC = liftContext Γ Ξ σ) : Ξo = Γ.lift Ξ σ := by
  have hto := (LftCtx.toBC_eq_of_hidden_empty hH).symm.trans h
  obtain ⟨Ξb, H, sl⟩ := Ξo
  simp only at hseal hH hto
  subst hseal hH hto
  simp only [LftCtx.lift, hΓ]

theorem source_state_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Ω_s : BC.Env}
    {ν₀ ν ρ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    {r : BC.Result} {Out : Set BC.Outcome}
    (hρ : PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ)
    (hν : Function.Injective ν)
    (ha : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hp : PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀)
      (Ω_s.substSymbols ρ))
    (hi : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] Ω)
    (hb : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbols ν)
      (instantiateEnvWithSymbols ν₀ σ (Ω_s.substSymbols ρ)))
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hm : BC.Outcome.state r Ξ Ω_s ∈ Out)
    (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hΓh : Γ.hidden ⊆ Γ.live) :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Ω Out
      (.state r (Γ.lift Ξ σ.applyLft) Ω) := by
  have ho : SourceOutcomeWithSymbols D Δ.toBC f_d Γ σ ν₀ ρ
      (imported.image ν₀) (protectedSymbols.image ν₀) Out
      (.state r (liftContext Γ Ξ σ.applyLft) (Ω.toBCWithSymbols ν)) := by
    refine ⟨.state r Ξ Ω_s, hm, ?_, ?_⟩
    · exact ⟨rfl, rfl, .inl hb⟩
    · intro r' Ξ' Ω' hstate
      cases hstate
      exact ⟨hs, hw, hp⟩
  have hto := LftCtx.lift_toBC hΓh Ξ σ.applyLft
  refine ⟨ρ, hρ, ⟨rfl, hi, ν, hν, ?_⟩, ⟨ν, hν, ha, ?_⟩, FrameTransport.refl _, hv⟩
  · rw [hto]
    exact ho
  · rw [hto]
    exact ho

theorem prepareCheckingMap_prepared {F K : Finset SymbolId} (h : Disjoint K F) :
    PreparedCheckingMap F K (prepareCheckingMap F K) := by
  have hbound : ∀ s ∈ F ∪ K, s.id ≤ (F ∪ K).sup (fun a => a.id) := by
    intro s hs
    exact Finset.le_sup (f := fun a => a.id) hs
  refine ⟨?_, ?_, ?_⟩
  · intro s t he
    by_cases hs : s ∈ K
    · by_cases ht : t ∈ K
      · simpa only [prepareCheckingMap, if_pos hs, if_pos ht] using he
      · have hb := hbound s (Finset.mem_union_right F hs)
        have heid := congrArg BC.SymbolId.id he
        simp only [prepareCheckingMap, if_pos hs, if_neg ht] at heid
        omega
    · by_cases ht : t ∈ K
      · have hb := hbound t (Finset.mem_union_right F ht)
        have heid := congrArg BC.SymbolId.id he
        simp only [prepareCheckingMap, if_pos ht, if_neg hs] at heid
        omega
      · have heid := congrArg BC.SymbolId.id he
        simp only [prepareCheckingMap, if_neg hs, if_neg ht] at heid
        have hid : s.id = t.id := by omega
        cases s with
        | mk a =>
          cases t with
          | mk b => exact congrArg BC.SymbolId.mk hid
  · intro s hs
    simp only [prepareCheckingMap, if_pos hs]
  · intro s hs
    by_cases hk : s ∈ K
    · simp only [prepareCheckingMap, if_pos hk] at hs
      exact Finset.disjoint_left.mp h hk hs
    · have hb := hbound (prepareCheckingMap F K s) (Finset.mem_union_left K hs)
      simp only [prepareCheckingMap, if_neg hk] at hb
      omega

theorem preparedCheckingMap_env {F K : Finset SymbolId} {ρ : SymbolId → SymbolId}
    {Ω : BC.Env} (hρ : PreparedCheckingMap F K ρ) (hΩ : Ω.symbols ⊆ K) :
    Ω.substSymbols ρ = Ω := by
  calc
    Ω.substSymbols ρ = Ω.substSymbols id :=
      Ω.substSymbols_congr (fun s hs => hρ.2.1 s (hΩ hs))
    _ = Ω := BC.Env.substSymbols_id Ω

theorem SourceOutcome.sequence_exit {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.Subst} {Out : Set BC.Outcome}
    {cont : BC.Outcome → Set BC.Outcome} {o : BC.Outcome}
    (h : SourceOutcome D f_d Γ σ Out o)
    (hn : ∀ Ξ Ω, o ≠ .state .unit Ξ Ω)
    (hstop : ∀ p ∈ Out, (∀ Ξ Ω, p ≠ .state .unit Ξ Ω) → cont p = {p}) :
    SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out, q ∈ cont p} o := by
  obtain ⟨p, hp, he, hw⟩ := h
  refine ⟨p, ⟨p, hp, ?_⟩, he, hw⟩
  rw [hstop p hp (fun Ξ Ω hp => hn _ _ (by simpa only [hp, substOutcome] using he))]
  rfl

end BorrowCheck.LLBCA.Call
