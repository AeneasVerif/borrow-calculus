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

theorem Env.expand_frames (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).frames = Ω.frames := by
  cases Ω with
  | mk es =>
      simp only [Env.expandFn, Env.frames, List.map_map]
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
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
            q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) ps qs →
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
theorem FrameTransport.expandFn {Ω₀ Ω : Env} {s : SymbolId} {c : Bool}
    (h : FrameTransport Ω₀ Ω) (hs : ∀ p ∈ Ω₀.bindings, s ∉ p.2.toBC.symbols)
    (hg : ∀ p ∈ Ω.bindings, p.2.GuardsAgree s c) :
    FrameTransport Ω₀ (Ω.expandFn s c) := by
  refine ⟨h.frames.trans (Env.expand_frames s c Ω).symm, ?_⟩
  rw [Env.expand_bindings, List.forall₂_map_right_iff]
  have key : ∀ {ps qs : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
            q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) ps qs →
      (∀ p ∈ ps, s ∉ p.2.toBC.symbols) → (∀ q ∈ qs, q.2.GuardsAgree s c) →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ (q.2.expandFn s c).toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
            (q.2.expandFn s c).eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
          ps qs := by
    intro ps qs hf
    induction hf with
    | nil => intros; exact .nil
    | @cons p q ps qs hpq _ ih =>
        intro hps hqs
        refine .cons ⟨hpq.1, ?_, ?_⟩
          (ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp'))
            (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')))
        · rw [Value.toBC_expand s c q.2 (hqs q (List.mem_cons_self ..)), hpq.2.1]
          exact BC.Value.expand_eq_self s c _ (hps p (List.mem_cons_self ..))
        · intro Ξ hv
          rw [Value.eraseHidden_expand, Value.eraseCyclicSets_expand]
          exact Value.AllValidLifetimes.expandFn s c _ (hpq.2.2 Ξ hv)
  exact key h.bindings hs hg

/-- Instantiation commutes with expansion along a guard absent from every
    instantiated type variable. -/
theorem instantiateValueWithSymbols_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {ν : SymbolId → SymbolId} {σ : BC.Subst} {s : SymbolId} (b : Bool)
    (havoid : ∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (v : BC.Value) :
    v.WellFormedL D Δ →
      instantiateValueWithSymbols ν σ (v.expandFn s b) =
        (instantiateValueWithSymbols ν σ v).expandFn s b := by
  intro hrec
  revert σ
  revert hrec
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormedL D Δ → ∀ σ : BC.Subst,
      (∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      instantiateValueWithSymbols ν σ (v.expandFn s b) =
        (instantiateValueWithSymbols ν σ v).expandFn s b)
    (motive_2 := fun vs => (∀ v ∈ vs, v.WellFormedL D Δ) → ∀ σ : BC.Subst,
      (∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      (vs.map (BC.Value.expandFn s b)).map (instantiateValueWithSymbols ν σ) =
        (vs.map (instantiateValueWithSymbols ν σ)).map (BC.Value.expandFn s b))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Value.expandFn, instantiateValueWithSymbols]
  case var =>
    intro a hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols]
    exact (BC.Value.expand_eq_self s b _
      (havoid a (BC.Value.WellFormedL.var_iff.mp hw))).symm
  case tuple =>
    intro vs ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (BC.Value.WellFormedL.tuple_iff.mp hw) σ havoid]
  case fnPtr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case mutBorrow =>
    intro α p c ihp ihc hw σ havoid
    obtain ⟨-, hp, hc⟩ := BC.Value.WellFormedL.mutBorrow_iff.mp hw
    simp only [BC.Value.expandFn, instantiateValueWithSymbols, ihp hp σ havoid, ihc hc σ havoid]
  case shrBorrow =>
    intro α v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (BC.Value.WellFormedL.shrBorrow_iff.mp hw) σ havoid]
  case mutLoan =>
    intro α v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (BC.Value.WellFormedL.mutLoan_iff.mp hw) σ havoid]
  case shrLoan =>
    intro α v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (BC.Value.WellFormedL.shrLoan_iff.mp hw) σ havoid]
  case box =>
    intro v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (BC.Value.WellFormedL.box_iff.mp hw) σ havoid]
  case resBorrow =>
    intro α p β f ihp ihf hw σ havoid
    obtain ⟨-, hp, hf⟩ := BC.Value.WellFormedL.resBorrow_iff.mp hw
    simp only [BC.Value.expandFn, instantiateValueWithSymbols, ihp hp σ havoid, ihf hf σ havoid]
  case resLoan =>
    intro α p c β f ihp ihc ihf hw σ havoid
    obtain ⟨-, -, hp, hc, hf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ihp hp σ havoid, ihc hc σ havoid, ihf hf σ havoid]
  case adt =>
    intro T αs vs ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (BC.Value.WellFormedL.adt_iff.mp hw).2 σ havoid]
  case cons =>
    intro T n ts vs iht ihv hw σ havoid
    have hwv := (BC.Value.WellFormedL.cons_iff.mp hw).2.2
    simp only [BC.Value.expandFn, instantiateValueWithSymbols, ihv hwv σ havoid]
  case ifThenElse =>
    intro symbol left right ihl ihr hw σ havoid
    obtain ⟨-, hl, hr⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hw
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [BC.Value.expandFn, instantiateValueWithSymbols, ↓reduceIte,
            Bool.false_eq_true] using ihr hr σ havoid
      | true =>
          simpa only [BC.Value.expandFn, instantiateValueWithSymbols, ↓reduceIte] using
            ihl hl σ havoid
    · simp only [BC.Value.expandFn, instantiateValueWithSymbols, hs, ↓reduceIte,
        ihl hl σ havoid, ihr hr σ havoid]
  case nil => intros; rfl
  case cons =>
    intro v vs ih iht hw σ havoid
    have hv := hw v (List.mem_cons_self ..)
    have hvs := fun u hu => hw u (List.mem_cons_of_mem v hu)
    simp only [List.map_cons, ih hv σ havoid, iht hvs σ havoid]

theorem instantiateEnvWithSymbols_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {ν : SymbolId → SymbolId} {σ : BC.Subst} {s : SymbolId} (b : Bool)
    (havoid : ∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    {Ω : BC.Env} (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    instantiateEnvWithSymbols ν σ (Ω.expandFn s b) =
      (instantiateEnvWithSymbols ν σ Ω).expandFn s b := by
  simp only [instantiateEnvWithSymbols, BC.Env.expandFn, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1)
    (instantiateValueWithSymbols_expand b havoid p.2 (hw p hp).toL)

end BorrowCheck.LLBCA.Call

end
