/-
  Source/caller glue for the symbolic SWITCH simulation (source variant of
  `statement_sim`, case `switchSymbolic`). See doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic, and doc/BC/13-statements.typ, Eval-Switch-Symbolic.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.SymbolicBranch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.expandSymb_frames (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandSymb s c).frames = Ω.frames := by
  cases Ω with
  | mk es =>
      simp only [Env.expandSymb, Env.frames, List.map_map]
      apply List.map_congr_left
      intro e _
      cases e with
      | frame => rfl
      | binding b v => rfl

theorem Env.symbols_of_mem {Ω : Env} {p : Binder × Value} (hp : p ∈ Ω.bindings) :
    p.2.symbols ⊆ Ω.symbols := by
  intro x hx
  exact (mem_foldl_union (fun (q : Binder × Value) => q.2.symbols) Ω.bindings ∅ x).mpr
    (Or.inr ⟨p, hp, hx⟩)

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- A guard absent from the saved frames is absent from the BC image of every
    binding they are transported to. -/
theorem FrameTransport.toBC_symbols_not_mem {saved Ω : Env} {s : SymbolId}
    (h : FrameTransport saved Ω) (hs : s ∉ saved.symbols) :
    ∀ q ∈ Ω.bindings, s ∉ q.2.toBC.symbols := by
  have hsaved : ∀ p ∈ saved.bindings, s ∉ p.2.symbols :=
    fun p hp hm => hs (Env.symbols_of_mem hp hm)
  have key : ∀ {ps qs : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) ps qs →
      (∀ p ∈ ps, s ∉ p.2.symbols) → ∀ q ∈ qs, s ∉ q.2.toBC.symbols := by
    intro ps qs hf
    induction hf with
    | nil => intro _ q hq; cases hq
    | @cons p q ps qs hpq _ ih =>
        intro hps q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · rw [hpq.2.1]
          exact fun hm => hps p (List.mem_cons_self ..) (Value.toBC_symbols_subset p.2 hm)
        · exact ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) q' hq'
  exact key h.bindings hsaved

/-- Expansion along a guard absent from the transported BC images keeps them,
    as long as every guard on it selects the expanded branch. -/
theorem FrameTransport.expandSymb {Ω₀ Ω : Env} {s : SymbolId} {c : Bool}
    (h : FrameTransport Ω₀ Ω) (hs : ∀ p ∈ Ω₀.bindings, s ∉ p.2.toBC.symbols)
    (hg : ∀ p ∈ Ω.bindings, p.2.GuardsAgree s c) :
    FrameTransport Ω₀ (Ω.expandSymb s c) := by
  refine ⟨h.frames.trans (Env.expandSymb_frames s c Ω).symm, ?_⟩
  rw [Env.expandSymb_bindings, List.forall₂_map_right_iff]
  have key : ∀ {ps qs : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) ps qs →
      (∀ p ∈ ps, s ∉ p.2.toBC.symbols) → (∀ q ∈ qs, q.2.GuardsAgree s c) →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ (q.2.expandSymb s c).toBC = p.2.toBC ∧
          ∀ Ξ, p.2.AllValidLifetimes Ξ → (q.2.expandSymb s c).AllValidLifetimes Ξ) ps qs := by
    intro ps qs hf
    induction hf with
    | nil => intros; exact .nil
    | @cons p q ps qs hpq _ ih =>
        intro hps hqs
        refine .cons ⟨hpq.1, ?_, ?_⟩
          (ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp'))
            (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')))
        · rw [Value.toBC_expandSymb s c q.2 (hqs q (List.mem_cons_self ..)), hpq.2.1]
          exact BC.Value.expandSymb_eq_self s c _ (hps p (List.mem_cons_self ..))
        · intro Ξ hv
          exact Value.AllValidLifetimes.expandSymb s c q.2 (hpq.2.2 Ξ hv)
  exact key h.bindings hs hg

/-- Instantiation commutes with expansion along a guard absent from every
    instantiated type variable. -/
theorem instantiateValueWithSymbols_expandSymb {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {ν : SymbolId → SymbolId} {σ : BC.Subst} {s : SymbolId} (b : Bool)
    (havoid : ∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (v : BC.Value) :
    v.WellFormed D Δ →
      instantiateValueWithSymbols ν σ (v.expandSymb s b) =
        (instantiateValueWithSymbols ν σ v).expandSymb s b := by
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormed D Δ →
      instantiateValueWithSymbols ν σ (v.expandSymb s b) =
        (instantiateValueWithSymbols ν σ v).expandSymb s b)
    (motive_2 := fun vs => (∀ v ∈ vs, v.WellFormed D Δ) →
      (vs.map (BC.Value.expandSymb s b)).map (instantiateValueWithSymbols ν σ) =
        (vs.map (instantiateValueWithSymbols ν σ)).map (BC.Value.expandSymb s b))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols]
  case var =>
    intro a hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols]
    exact (BC.Value.expandSymb_eq_self s b _ (havoid a hw)).symm
  case tuple =>
    intro vs ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ih hw]
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ihp hw.2.1, ihc hw.2.2]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ih hw]
  case box =>
    intro v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ih hw]
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ihp hw.2.1, ihf hw.2.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols,
      ihp hw.2.2.1, ihc hw.2.2.2.1, ihf hw.2.2.2.2]
  case adt =>
    intro T αs vs ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ih hw.2]
  case cons =>
    intro T n ts vs iht ihv hw
    have hwv := (BC.Value.WellFormed.cons_iff.mp hw).2.2
    simp only [BC.Value.expandSymb, instantiateValueWithSymbols, ihv hwv]
  case ifThenElse =>
    intro symbol left right ihl ihr hw
    simp only [BC.Value.WellFormed] at hw
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [BC.Value.expandSymb, instantiateValueWithSymbols, ↓reduceIte,
            Bool.false_eq_true] using ihr hw.2.2
      | true =>
          simpa only [BC.Value.expandSymb, instantiateValueWithSymbols, ↓reduceIte] using
            ihl hw.2.1
    · simp only [BC.Value.expandSymb, instantiateValueWithSymbols, hs, ↓reduceIte,
        ihl hw.2.1, ihr hw.2.2]
  case nil => intro hw; rfl
  case cons =>
    intro v vs ih iht hw
    have hv := hw v (List.mem_cons_self ..)
    have hvs := fun u hu => hw u (List.mem_cons_of_mem v hu)
    simp only [List.map_cons, ih hv, iht hvs]

theorem instantiateEnvWithSymbols_expandSymb {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {ν : SymbolId → SymbolId} {σ : BC.Subst} {s : SymbolId} (b : Bool)
    (havoid : ∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    {Ω : BC.Env} (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    instantiateEnvWithSymbols ν σ (Ω.expandSymb s b) =
      (instantiateEnvWithSymbols ν σ Ω).expandSymb s b := by
  simp only [instantiateEnvWithSymbols, BC.Env.expandSymb, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1)
    (instantiateValueWithSymbols_expandSymb b havoid p.2 (hw p hp))

/-- The source write of the selected singleton at a symbolic Boolean place
    is realized on any layout-equivalent actual image. -/
theorem source_literal_write
    {D : BC.DeclCtx} {Δ_s : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω' Ω_a : BC.Env} {p : BC.Place} {π : BC.Path} {s : SymbolId} {c : Bool}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (ha : BC.EnvAccess Ξ Ω p .immut (.symbolic s .bool) π)
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω))
    (he : BC.EnvWrite Ω π (.lit (.val (.bool c))) Ω') :
    ∃ Ω_a', BC.EnvWrite Ω_a π (.lit (.val (.bool c))) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbols ν σ Ω') ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_s) := by
  have hcompat : BC.Compat D (.lit (.val (.bool c))) (.symbolic s .bool) :=
    .symm (.symbolic rfl (.symm (.literalValue rfl rfl)))
  have hwout := envWrite_wellFormed hD he (envAccess_read ha) hw hcompat
  have hwnew : (BC.Value.lit (.val (.bool c))).WellFormed D Δ_s :=
    (hcompat.wellFormed_iff hD).mpr (envAccess_wellFormed hw ha)
  have hwrite := source_env_write ν σ η hη hw hwout hwnew he
  simp only [instantiateValueWithSymbols] at hwrite
  obtain ⟨Ω_a', hwrite', hlayout⟩ := hb.write (.refl rfl) hwrite
  exact ⟨Ω_a', hwrite', hlayout, hwout⟩

end BorrowCheck.LLBCA.Call

end
