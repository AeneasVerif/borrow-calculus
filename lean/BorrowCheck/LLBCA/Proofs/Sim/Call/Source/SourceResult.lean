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
      ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀

/-- The frame certificate of a callee statement's outcome, relative to the saved caller
    frames `saved` (proof-only): the outer frames of the reached environment are a frame
    transport of `saved` up to an admissible twist (`SavedFrame`; `B` the caller's visible live
    lifetimes, `Kt` the lifetimes a twist may move). -/
def SourceFrame (Γ₀ : LftCtx) (B : Finset Lifetime) (Kt : Set Lifetime) (saved : Env)
    (out : Outcome) : Prop :=
  match out with
  | .outOfFuel | .abort => True
  | .state _ _ Ω' =>
      SavedFrame B Kt saved Ω'.outFrames ∧
      ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀

/-- An outcome frame relative to an environment whose outer frames are a twisted frame
    transport of `saved` is relative to `saved`. -/
theorem OutcomeFrame.toSource {Γ₀ : LftCtx} {B : Finset Lifetime} {Kt : Set Lifetime}
    {saved Ω : Env} {out : Outcome}
    (h : OutcomeFrame Γ₀ Ω out) (hs : SavedFrame B Kt saved Ω.outFrames) :
    SourceFrame Γ₀ B Kt saved out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E => exact ⟨hs.trans h.1, h.2⟩

/-- The hidden lifetimes of an outcome of a callee statement run over the caller `Γ` are
    hidden lifetimes of `Γ` or in the pool `hidePool`. -/
def OutcomeHidden (Γ : LftCtx) (out : Outcome) : Prop :=
  match out with
  | .outOfFuel | .abort => True
  | .state _ Ξo _ => ∀ x ∈ Ξo.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool

/-- One checking map interprets the source outcome family before instantiation;
    `Outcome.Sim` separately supplies the physical result-state map. -/
def SourceResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : LftCtx)
    (f_d : BC.FunDecl) (σ : BC.Subst) (ν₀ : SymbolId → SymbolId)
    (imported protectedSymbols sourceSymbols : Finset SymbolId) (Kt : Set Lifetime) (Ω : Env)
    (Out : Set BC.Outcome) (out : Outcome) : Prop :=
  ∃ ρ : SymbolId → SymbolId,
    PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ ∧
    Outcome.Sim D Δ
      {o | SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν₀ ρ
        (imported.image ν₀) (protectedSymbols.image ν₀) Out o} out ∧
    Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols)
      {o | SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν₀ ρ
        (imported.image ν₀) (protectedSymbols.image ν₀) Out o} out ∧
    SourceFrame Γ₀ Γ.toBC.live Kt Ω out ∧ OutcomeHidden Γ out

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
    {Kt : Set Lifetime}
    (hρ : PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ)
    (h : Outcome.Sim D Δ Out' out)
    (hs : ∀ o ∈ Out', SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν₀ ρ
      (imported.image ν₀) (protectedSymbols.image ν₀) Out o)
    (hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) Out' out)
    (hf : SourceFrame Γ₀ Γ.toBC.live Kt Ω out) (hh : OutcomeHidden Γ out) :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω Out out := by
  exact ⟨ρ, hρ, outcome_sim_mono h hs, namespace_result_mono hn hs, hf, hh⟩

theorem SourceResult.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out Out' : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    {Kt : Set Lifetime}
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω Out out)
    (hs : Out ⊆ Out') :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω Out' out := by
  obtain ⟨ρ, hρ, ho, hn, hf, hh⟩ := h
  exact ⟨ρ, hρ, outcome_sim_mono ho (fun _ hm => source_outcome_mono hm hs),
    namespace_result_mono hn (fun _ hm => source_outcome_mono hm hs), hf, hh⟩

theorem SourceFrame.lift {Γ₀ : LftCtx} {B : Finset Lifetime} {Kt : Set Lifetime} {Ω : Env}
    {out out' : Outcome} (h : SourceFrame Γ₀ B Kt Ω out) (hl : out.lift = some out') :
    SourceFrame Γ₀ B Kt Ω out' := by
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

theorem OutcomeHidden.lift {Γ : LftCtx} {out out' : Outcome}
    (h : OutcomeHidden Γ out) (hl : out.lift = some out') :
    OutcomeHidden Γ out' := by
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
    {Kt : Set Lifetime}
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω Out out)
    (hl : out.lift = some out') :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω
      {q | ∃ p ∈ Out, p.lift = some q} out' := by
  obtain ⟨ρ, hρ, ho, hn, hf, hh⟩ := h
  refine ⟨ρ, hρ, outcome_sim_mono (ho.lift hl) ?_,
    namespace_result_mono (namespace_result_lift hn hl) ?_, SourceFrame.lift hf hl, hh.lift hl⟩
  · intro o ho
    obtain ⟨p, hp, hlift⟩ := ho
    exact source_outcome_lift hp hlift
  · intro o ho
    obtain ⟨p, hp, hlift⟩ := ho
    exact source_outcome_lift hp hlift

/-- The LLBCα callee context with its own hidden lifetimes `H`: its BC view is the BC
    callee context `liftContext (toBC Γ) Ξ σ`, and `H` is live, hidden, unfrozen and
    unconstrained. The lifted callee context `Γ.lift Ξ σ` is the case `H = Γ.hidden`
    (`LftCtx.lift_eq_liftH`). -/
noncomputable abbrev _root_.BorrowCheck.LLBCA.LftCtx.liftH (Γ : LftCtx) (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime)
    (H : Finset Lifetime) : LftCtx :=
  LftCtx.ofBCHidden (liftContext Γ.toBC Ξ σ) H

theorem LftCtx.lift_eq_liftH {Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hΓ : Γ.HiddenCtxWf) (hσ : ∀ α, σ α ∉ Γ.hidden) :
    Γ.lift Ξ σ = Γ.liftH Ξ σ Γ.hidden := by
  have hw := LftCtx.lift_hiddenCtxWf hΓ hσ Ξ
  have hto := LftCtx.lift_toBC hΓ hσ Ξ
  have hH : ∀ x ∈ Γ.hidden, x ∉ (liftContext Γ.toBC Ξ σ).live := by
    rw [← hto]
    exact hw.hidden_not_toBC_live
  exact LftCtx.eq_of_toBC_eq hw (LftCtx.ofBCHidden_hiddenCtxWf hH) rfl rfl
    (hto.trans (LftCtx.ofBCHidden_toBC hH).symm)

/-- An unsealed context whose BC view is the BC callee context over `toBC(Γ)` is the
    LLBCα callee context with its own hidden lifetimes. -/
theorem LftCtx.eq_liftH_of_toBC {Γ Ξo : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hwo : Ξo.HiddenCtxWf) (hseal : Ξo.sealed = false)
    (h : Ξo.toBC = liftContext Γ.toBC Ξ σ) : Ξo = Γ.liftH Ξ σ Ξo.hidden := by
  have hH : ∀ x ∈ Ξo.hidden, x ∉ (liftContext Γ.toBC Ξ σ).live := by
    rw [← h]
    exact hwo.hidden_not_toBC_live
  exact LftCtx.eq_of_toBC_eq hwo (LftCtx.ofBCHidden_hiddenCtxWf hH) rfl hseal
    (h.trans (LftCtx.ofBCHidden_toBC hH).symm)

/-! ### The callee context with its own hidden lifetimes

Counterparts of the `LftCtx.lift` lemmas of `BodyContext` for `Γ.liftH Ξ σ H`, for the
restatement of the callee machinery over an arbitrary hidden set `H`. -/

theorem LftCtx.liftH_hiddenCtxWf {Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {H : Finset Lifetime} (hH : ∀ x ∈ H, x ∉ (liftContext Γ.toBC Ξ σ).live) :
    (Γ.liftH Ξ σ H).HiddenCtxWf :=
  LftCtx.ofBCHidden_hiddenCtxWf hH

theorem LftCtx.liftH_toBC {Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {H : Finset Lifetime} (hH : ∀ x ∈ H, x ∉ (liftContext Γ.toBC Ξ σ).live) :
    (Γ.liftH Ξ σ H).toBC = liftContext Γ.toBC Ξ σ :=
  LftCtx.ofBCHidden_toBC hH

/-- The caller's constraints hold in the callee context. -/
theorem LftCtx.liftH_caller_constraint {Γ : LftCtx} (hΓ : Γ.HiddenCtxWf) {Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {H : Finset Lifetime} {c : BC.LftConstraint}
    (hc : c ∈ Γ.constraints) : c ∈ (Γ.liftH Ξ σ H).constraints :=
  Finset.mem_union_left _ (by rw [hΓ.toBC_constraints]; exact hc)

/-- The visible live lifetimes of the caller are frozen in the callee context. -/
theorem LftCtx.liftH_caller_frozen {Γ : LftCtx} (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime)
    (H : Finset Lifetime) {α : Lifetime} (hα : α ∈ Γ.live) (hαh : α ∉ Γ.hidden) :
    α ∈ (Γ.liftH Ξ σ H).frozen :=
  Finset.mem_union_left _ (LftCtx.mem_toBC_live hα hαh)

/-- `liftContext (toBC Γ) Ξ σ` is included in the callee context except on `H`. -/
theorem LftCtx.liftH_leExcept (Γ : LftCtx) (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime)
    (H : Finset Lifetime) :
    BC.Ctx.LeExcept H (liftContext Γ.toBC Ξ σ) (Γ.liftH Ξ σ H).toLftCtx := by
  refine ⟨fun c hc => .assum hc, fun x hxH hn => .mem fun hl => hn ?_⟩
  rcases Finset.mem_union.mp hl with hl | hl
  · exact hl
  · exact absurd hl hxH

/-! ### Callee contexts with their own hidden lifetimes as callee contexts of a caller variant

`Γ.liftH Ξ σ H` is the callee context `Γ'.lift Ξ σ` of the caller variant
`Γ' = ofBCHidden (toBC Γ) H` (`CallerVariant`), so the callee machinery stated over
`Γ.lift Ξ σ` for every caller `Γ` applies to callee contexts with their own hidden
lifetimes. -/

theorem LftCtx.liftH_eq_lift {Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {H : Finset Lifetime} (hH : ∀ x ∈ H, x ∉ (liftContext Γ.toBC Ξ σ).live)
    (hσ : ∀ α, σ α ∉ H) :
    Γ.liftH Ξ σ H = (LftCtx.ofBCHidden Γ.toBC H).lift Ξ σ := by
  have hHΓ : ∀ x ∈ H, x ∉ Γ.toBC.live := fun x hx hl => hH x hx (Finset.mem_union_left _ hl)
  have hw' := LftCtx.ofBCHidden_hiddenCtxWf hHΓ
  have hto' := LftCtx.ofBCHidden_toBC hHΓ
  refine LftCtx.eq_of_toBC_eq (LftCtx.liftH_hiddenCtxWf hH)
    (LftCtx.lift_hiddenCtxWf hw' hσ Ξ) rfl rfl ?_
  rw [LftCtx.liftH_toBC hH, LftCtx.lift_toBC hw' hσ Ξ, hto']

/-- An outcome of a callee statement whose hidden lifetimes are hidden in the caller or in
    the pool is admissible for `CallerVariant.of_outcome`: the instantiation avoids them
    (off the signature by the choice of the instantiation, on the signature since signature
    lifetimes are frozen). -/
theorem OutcomeHidden.admissible {Γ Ξo : LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {r : BC.Result} {Eo : Env}
    (hwo : Ξo.HiddenCtxWf) (hΞ : Ξo.toBC = liftContext Γ.toBC Ξ σ.applyLft)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) (hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden)
    (hpool : ∀ β, β ∉ f_d.lifetimes → σ.applyLft β ∉ hidePool)
    (h : OutcomeHidden Γ (.state r Ξo Eo)) :
    ∀ α, σ.applyLft α ∉ Ξo.hidden := by
  intro α hα
  rcases h _ hα with hx | hx
  · exact hσhid α hx
  · by_cases hs : α ∈ f_d.lifetimes
    · have hfr : σ.applyLft α ∈ Ξo.frozen := by
        rw [← hwo.toBC_frozen, hΞ]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsig α hs))
      have hm : σ.applyLft α ∈ Ξo.hidden ∩ Ξo.frozen := Finset.mem_inter.mpr ⟨hα, hfr⟩
      rw [hwo.2.1] at hm
      exact Finset.notMem_empty _ hm
    · exact hpool α hs hx

/-- The hidden lifetimes of an outcome over the lifted callee context, seen from the
    caller. -/
theorem OutcomeHidden.of_lift {Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {out : Outcome} (h : OutcomeHidden (Γ.lift Ξ σ) out) :
    OutcomeHidden Γ out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξo Eo => exact h

/-- A source result only reads the BC view of the caller, and the hidden lifetimes of the
    caller up to the pool. -/
theorem SourceResult.of_variant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {Ω : Env} {Out : Set BC.Outcome} {out : Outcome}
    {ν₀ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    {Kt : Set Lifetime}
    (h : SourceResult D Δ Γ₀ Γ' f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω Out out)
    (hto : Γ'.toBC = Γ.toBC) (hH : ∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt Ω Out out := by
  obtain ⟨ρ, hρ, ho, hn, hf, hh⟩ := h
  rw [hto] at ho hn hf
  refine ⟨ρ, hρ, ho, hn, hf, ?_⟩
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξo E =>
      intro x hx
      rcases hh x hx with hx | hx
      · exact hH x hx
      · exact .inr hx

/-- The lifted callee context keeps the hidden lifetimes of the caller. -/
theorem OutcomeHidden.lift_self {Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {r : BC.Result} {Ω : Env} :
    OutcomeHidden Γ (.state r (Γ.lift Ξ σ) Ω) :=
  fun _ hx => .inl hx

theorem source_state_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved Ω : Env} {Ω_s : BC.Env}
    {ν₀ ν ρ : SymbolId → SymbolId} {imported protectedSymbols sourceSymbols : Finset SymbolId}
    {Kt : Set Lifetime}
    {r : BC.Result} {Out : Set BC.Outcome}
    (hρ : PreparedCheckingMap (imported.image ν₀) (sourceSymbols ∪ protectedSymbols.image ν₀) ρ)
    (hν : Function.Injective ν)
    (ha : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hp : PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀)
      (Ω_s.substSymbols ρ))
    (hi : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] Ω)
    (hb : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbols ν)
      (instantiateEnvWithSymbols ν₀ σ (Ω_s.substSymbols ρ)))
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hm : BC.Outcome.state r Ξ Ω_s ∈ Out)
    (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hΓh : Γ.hidden ⊆ Γ.live) (hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden)
    (hsaved : SavedFrame Γ.toBC.live Kt saved Ω.outFrames) :
    SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols Kt saved Out
      (.state r (Γ.lift Ξ σ.applyLft) Ω) := by
  have ho : SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν₀ ρ
      (imported.image ν₀) (protectedSymbols.image ν₀) Out
      (.state r (liftContext Γ.toBC Ξ σ.applyLft) (Ω.toBCWithSymbols ν)) := by
    refine ⟨.state r Ξ Ω_s, hm, ?_, ?_⟩
    · exact ⟨rfl, rfl, .inl hb⟩
    · intro r' Ξ' Ω' hstate
      cases hstate
      exact ⟨hs, hw, hp⟩
  have hto := LftCtx.lift_toBC (hi.hiddenCtxWf.of_lift hΓh) hσhid Ξ
  refine ⟨ρ, hρ, ⟨rfl, hi, ν, hν, ?_⟩, ⟨ν, hν, ha, ?_⟩, ⟨hsaved, hv⟩,
    OutcomeHidden.lift_self⟩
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
