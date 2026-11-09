/-
  Source/caller glue for the symbolic SWITCH simulation (source variant of
  `statement_sim`, case `switchSymbolic`). See doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic, and doc/BC/14-statements.typ, Eval-Switch-Symbolic.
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
    named binding they are transported to. -/
theorem FrameTransportOn.toBC_symbols_not_mem {F : Finset Lifetime} {saved Ω : Env}
    {s : SymbolId} (h : FrameTransportOn F saved Ω) (hs : s ∉ saved.symbols) :
    ∀ q ∈ Ω.bindings, q.1 ≠ .anon → s ∉ q.2.toBC.symbols := by
  have hsaved : ∀ p ∈ saved.bindings, s ∉ p.2.symbols :=
    fun p hp hm => hs (Env.symbols_of_mem hp hm)
  obtain ⟨ρ, -, hb⟩ := h.bindings
  have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ (NamedImageR ρ) ps qs →
      (∀ p ∈ ps, s ∉ p.2.symbols) → ∀ q ∈ qs, q.1 ≠ .anon → s ∉ q.2.toBC.symbols := by
    intro ps qs hf
    induction hf with
    | nil => intro _ q hq; cases hq
    | @cons p q ps qs hpq _ ih =>
        intro hps q' hq' hn
        rcases List.mem_cons.mp hq' with rfl | hq'
        · rw [BC.Value.symbols_eq_of_skel (hpq.2 (hpq.1 ▸ hn)).1.skel]
          exact fun hm => hps p (List.mem_cons_self ..) (Value.toBC_symbols_subset p.2 hm)
        · exact ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) q' hq' hn
  exact key hb hsaved

/-- Expansion along a guard absent from the transported BC images keeps them,
    as long as every guard on it selects the expanded branch. -/
theorem FrameTransportOn.expandFn {F : Finset Lifetime} {Ω₀ Ω : Env} {s : SymbolId} {c : Bool}
    (h : FrameTransportOn F Ω₀ Ω)
    (hs : ∀ p ∈ Ω₀.bindings, p.1 ≠ .anon → s ∉ p.2.toBC.symbols)
    (hg : ∀ p ∈ Ω.bindings, p.2.GuardsAgree s c) :
    FrameTransportOn F Ω₀ (Ω.expandFn s c) := by
  obtain ⟨ρ, hρ, hb⟩ := h.bindings
  refine ⟨h.frames.trans (Env.expand_frames s c Ω).symm, ρ, hρ, ?_⟩
  rw [Env.expand_bindings, List.forall₂_map_right_iff]
  have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ (NamedImageR ρ) ps qs →
      (∀ p ∈ ps, p.1 ≠ .anon → s ∉ p.2.toBC.symbols) → (∀ q ∈ qs, q.2.GuardsAgree s c) →
      List.Forall₂ (fun p q : Binder × Value => NamedImageR ρ p (q.1, q.2.expandFn s c))
          ps qs := by
    intro ps qs hf
    induction hf with
    | nil => intros; exact .nil
    | @cons p q ps qs hpq _ ih =>
        intro hps hqs
        refine .cons ⟨hpq.1, fun hn => ⟨?_, ?_⟩⟩
          (ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp'))
            (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')))
        · change ViewImage p.2.toBC (q.2.expandFn s c).toBC
          have hsk := (hpq.2 hn).1
          rw [Value.toBC_expand s c q.2 (hqs q (List.mem_cons_self ..)),
            BC.Value.expand_eq_self s c _ (by
              rw [BC.Value.symbols_eq_of_skel hsk.skel]
              exact hps p (List.mem_cons_self ..) hn)]
          exact hsk
        · change (q.2.expandFn s c).initLfts = p.2.initLfts.image ρ
          rw [Value.initLfts_expandFn]
          exact (hpq.2 hn).2
  exact key hb hs hg

/-- Instantiation commutes with expansion along a guard absent from every
    instantiated type variable. -/
theorem instantiateValueWithSymbols_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {ν : SymbolId → SymbolId} {σ : BC.Subst} {s : SymbolId} (b : Bool)
    (havoid : ∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (v : BC.Value) :
    v.WellFormedL D Δ →
      instantiateValueWithSymbols ν σ (v.expandFn s b) =
        (instantiateValueWithSymbols ν σ v).expandFn s b := by
  intro hrec0
  have hTV : ∀ {xs : List BC.Value} {x : BC.Value}, x ∈ xs → ∀ a ∈ x.typeVars,
      a ∈ xs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ := by
    intro xs x hx a ha
    exact ((forall_foldl_union (fun b => b ∈ xs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅)
      BC.Value.typeVars xs ∅).mp (fun b hb => hb)).2 x hx a ha
  have hrec := typeVars_mem_names hrec0
  clear hrec0
  revert σ
  revert hrec
  apply BC.Value.rec
    (motive_1 := fun v => (∀ a ∈ v.typeVars, a ∈ Δ.names) → ∀ σ : BC.Subst,
      (∀ a ∈ Δ.names, s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      instantiateValueWithSymbols ν σ (v.expandFn s b) =
        (instantiateValueWithSymbols ν σ v).expandFn s b)
    (motive_2 := fun vs => (∀ v ∈ vs, ∀ a ∈ v.typeVars, a ∈ Δ.names) → ∀ σ : BC.Subst,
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
      (havoid a (hw a (by simp [BC.Value.typeVars])))).symm
  case tuple =>
    intro vs ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (fun v hv a ha => hw a (by simp only [BC.Value.typeVars]; exact hTV hv a ha)) σ havoid]
  case fnPtr =>
    intro n C τs τ ihs ih hw σ havoid
    have havoid' : ∀ a ∈ Δ.names, s ∉ ((σ.shift.applyTy a).substSymbols ν).symbols := by
      intro a ha
      simpa only [BC.Subst.shift, BC.Subst.applyTy, BC.Value.substSymbols_shiftLft,
        BC.Value.symbols_shiftLft] using havoid a ha
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ihs (fun v hv a ha => hw a (by
        simp only [BC.Value.typeVars, Finset.mem_union]; exact Or.inl (hTV hv a ha))) σ.shift havoid',
      ih (fun a ha => hw a (by
        simp only [BC.Value.typeVars, Finset.mem_union]; exact Or.inr ha)) σ.shift havoid']
  case mutBorrow =>
    intro α p c ihp ihc hw σ havoid
    have hp : ∀ a ∈ p.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    have hc : ∀ a ∈ c.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    simp only [BC.Value.expandFn, instantiateValueWithSymbols, ihp hp σ havoid, ihc hc σ havoid]
  case shrBorrow =>
    intro α v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (fun a ha => hw a (by simpa [BC.Value.typeVars] using ha)) σ havoid]
  case mutLoan =>
    intro α v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (fun a ha => hw a (by simpa [BC.Value.typeVars] using ha)) σ havoid]
  case shrLoan =>
    intro α v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (fun a ha => hw a (by simpa [BC.Value.typeVars] using ha)) σ havoid]
  case box =>
    intro v ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (fun a ha => hw a (by simpa [BC.Value.typeVars] using ha)) σ havoid]
  case resBorrow =>
    intro α p β f ihp ihf hw σ havoid
    have hp : ∀ a ∈ p.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    have hf : ∀ a ∈ f.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    simp only [BC.Value.expandFn, instantiateValueWithSymbols, ihp hp σ havoid, ihf hf σ havoid]
  case resLoan =>
    intro α p c β f ihp ihc ihf hw σ havoid
    have hp : ∀ a ∈ p.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    have hc : ∀ a ∈ c.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    have hf : ∀ a ∈ f.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ihp hp σ havoid, ihc hc σ havoid, ihf hf σ havoid]
  case adt =>
    intro T αs vs ih hw σ havoid
    simp only [BC.Value.expandFn, instantiateValueWithSymbols,
      ih (fun v hv a ha => hw a (by simp only [BC.Value.typeVars]; exact hTV hv a ha)) σ havoid]
  case cons =>
    intro T n ts vs iht ihv hw σ havoid
    have hwv : ∀ v ∈ vs, ∀ a ∈ v.typeVars, a ∈ Δ.names := fun v hv a ha => hw a (by
      simp only [BC.Value.typeVars, Finset.mem_union]; exact Or.inr (hTV hv a ha))
    simp only [BC.Value.expandFn, instantiateValueWithSymbols, ihv hwv σ havoid]
  case ifThenElse =>
    intro symbol left right ihl ihr hw σ havoid
    have hl : ∀ a ∈ left.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
    have hr : ∀ a ∈ right.typeVars, a ∈ Δ.names := (fun a ha => hw a (by simp [BC.Value.typeVars, ha]))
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
