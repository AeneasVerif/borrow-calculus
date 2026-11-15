/-
  Source/caller glue for the symbolic SWITCH simulation (source variant of
  `statement_sim`, case `switchSymbolic`). See doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic, and doc/BC/14-statements.typ, Eval-Switch-Symbolic.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.SymbolicBranch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTwist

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

private theorem keptHeads_child' {S : Set Lifetime} {v c : Value} {e : PathElem}
    (hk : v.KeptHeadsIn S) (hp : Value.KeptPath v [e] c) : c.KeptHeadsIn S :=
  fun P w hk' => hk (e :: P) w (by simpa using hp.append hk')

private theorem expandFn_node (s : SymbolId) (b : Bool) (v : Value)
    (hv : ∀ b' w τ_i_0 τ, v ≠ .ifThenElse s b' w τ_i_0 τ) :
    (v.expandFn s b).headLifetimes = v.headLifetimes ∧
      (v.expandFn s b).unkeptEdge = v.unkeptEdge ∧
      ∀ e, (v.expandFn s b).childAt e = (v.childAt e).map (Value.expandFn s b) := by
  cases v with
  | ifThenElse s' b' w τ_i_0 τ =>
      by_cases hs : s = s'
      · subst hs
        exact absurd rfl (hv b' w τ_i_0 τ)
      · refine ⟨by simp [Value.expandFn, hs, Value.headLifetimes],
          by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, hs, Value.unkeptEdge],
          fun e => ?_⟩
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, hs, Value.childAt]
  | bot w τ =>
      cases w with
      | none =>
          refine ⟨by simp [Value.expandFn, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.unkeptEdge], fun e => ?_⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.childAt]
      | some w =>
          refine ⟨by simp [Value.expandFn, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.unkeptEdge], fun e => ?_⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.childAt]
  | adt T n cons αs τs vs ηs τ_h_0? =>
      refine ⟨by simp [Value.expandFn, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.unkeptEdge], fun e => ?_⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.childAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | fnPtr =>
      refine ⟨by simp [Value.expandFn, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.unkeptEdge], fun e => ?_⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.expandFn, Value.childAt]

/-- Expansion keeps every bound on the kept heads: a collapsed conditional has no head
    lifetime, and its branch is reached along a kept edge. -/
theorem _root_.BorrowCheck.LLBCA.Value.KeptHeadsIn.expandFn {S : Set Lifetime} (s : SymbolId)
    (b : Bool) : ∀ {v : Value}, v.KeptHeadsIn S → (v.expandFn s b).KeptHeadsIn S := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro hk
      by_cases hv : ∃ b' w τ_i_0 τ, v = .ifThenElse s b' w τ_i_0 τ
      · obtain ⟨b', w, τ_i_0, τ, rfl⟩ := hv
        simp only [Value.expandFn, if_pos]
        exact ih (sizeOf w) (by subst hsize; simp only [Value.ifThenElse.sizeOf_spec]; omega) rfl
          (keptHeads_child' hk (.ifThenElse rfl rfl (.base rfl rfl)))
      · have hv' : ∀ b' w τ_i_0 τ, v ≠ .ifThenElse s b' w τ_i_0 τ :=
          fun b' w τ_i_0 τ he => hv ⟨b', w, τ_i_0, τ, he⟩
        obtain ⟨hhead, hedge, hch⟩ := expandFn_node s b v hv'
        refine Value.KeptHeadsIn.of_children (v := v)
          (fun x hx => hk [] v (.base rfl rfl) x (hhead ▸ hx)) hedge (fun e c' hc' _ => ?_)
        rw [hch e] at hc'
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
        exact ⟨c, hc, fun hp => ih (sizeOf c) (hsize ▸ Value.sizeOf_childAt hc) rfl
          (keptHeads_child' hk hp)⟩

/-- A guard absent from the saved frames is absent from the BC image of every named
    binding they are transported to. -/
theorem FrameTransport.toBC_symbols_not_mem {saved Ω : Env} {s : SymbolId}
    (h : FrameTransport saved Ω) (hs : s ∉ saved.symbols) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings → s ∉ v.toBC.symbols := by
  have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ BindingTransport ps qs →
      (∀ p ∈ ps, s ∉ p.2.symbols) →
      ∀ (x : String) (v : Value), (.named x, v) ∈ qs → s ∉ v.toBC.symbols := by
    intro ps qs hf
    induction hf with
    | nil => intro _ x v hq; cases hq
    | @cons p q ps qs hpq _ ih =>
        intro hps x v hq'
        rcases List.mem_cons.mp hq' with he | hq'
        · subst he
          obtain ⟨hb, hn⟩ := hpq
          have hto := (hn x hb).1
          simp only at hto
          rw [hto]
          exact fun hm => hps p (List.mem_cons_self ..) (Value.toBC_symbols_subset p.2 hm)
        · exact ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) x v hq'
  exact key h.bindings (fun p hp hm => hs (Env.symbols_of_mem hp hm))

/-- Renaming lifetimes keeps the symbols of a BC value. -/
theorem _root_.BorrowCheck.BC.Value.symbols_substLifetimes (f : Lifetime → Lifetime)
    (v : BC.Value) : (v.substLifetimes f).symbols = v.symbols := by
  apply BC.Value.rec
    (motive_1 := fun v => (v.substLifetimes f).symbols = v.symbols)
    (motive_2 := fun vs =>
      (vs.map (BC.Value.substLifetimes f)).foldl (fun acc v => acc ∪ v.symbols) ∅ =
        vs.foldl (fun acc v => acc ∪ v.symbols) ∅)
    (t := v)
  case lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
      | resBorrow | resLoan | box | adt | bot | symbolic | ifThenElse | fnPtr =>
      intros
      simp_all only [BC.Value.substLifetimes, BC.Value.symbols]
  case cons =>
      intros
      simp_all only [BC.Value.substLifetimes, BC.Value.symbols]
  case nil => rfl
  case cons =>
      intros
      simp_all only [List.map_cons, foldl_union_cons]

/-- A guard absent from the saved frames is absent from the BC image of every named
    binding of a twisted frame transport of them. -/
theorem SavedFrame.toBC_symbols_not_mem {B : Finset Lifetime} {Kt : Set Lifetime}
    {saved Ω : Env} {s : SymbolId}
    (h : SavedFrame B Kt saved Ω) (hs : s ∉ saved.symbols) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings → s ∉ v.toBC.symbols := by
  obtain ⟨ρ, -, ht⟩ := h
  have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ BindingTransport ps qs →
      (∀ p ∈ ps, s ∉ p.2.toBC.symbols) →
      ∀ (x : String) (v : Value), (.named x, v) ∈ qs → s ∉ v.toBC.symbols := by
    intro ps qs hf
    induction hf with
    | nil => intro _ x v hq; cases hq
    | @cons p q ps qs hpq _ ih =>
        intro hps x v hq'
        rcases List.mem_cons.mp hq' with he | hq'
        · subst he
          obtain ⟨hb, hn⟩ := hpq
          have hto := (hn x hb).1
          simp only at hto
          rw [hto]
          exact hps p (List.mem_cons_self ..)
        · exact ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) x v hq'
  refine key ht.bindings fun p hp hm => ?_
  rw [rename_bindings] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simp only [Value.toBC_renameLifetimes, BC.Value.symbols_substLifetimes] at hm
  exact hs (Env.symbols_of_mem hq (Value.toBC_symbols_subset q.2 hm))

/-- Expansion along a guard absent from the transported named BC images keeps them,
    as long as every guard on it selects the expanded branch. -/
theorem FrameTransport.expandFn {Ω₀ Ω : Env} {s : SymbolId} {c : Bool}
    (h : FrameTransport Ω₀ Ω)
    (hs : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω₀.bindings → s ∉ v.toBC.symbols)
    (hg : ∀ p ∈ Ω.bindings, p.2.GuardsAgree s c) :
    FrameTransport Ω₀ (Ω.expandFn s c) := by
  refine ⟨h.frames.trans (Env.expand_frames s c Ω).symm, ?_⟩
  rw [Env.expand_bindings, List.forall₂_map_right_iff]
  have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ BindingTransport ps qs →
      (∀ (x : String) (v : Value), (.named x, v) ∈ ps → s ∉ v.toBC.symbols) →
      (∀ q ∈ qs, q.2.GuardsAgree s c) →
      List.Forall₂ (fun p q : Binder × Value => BindingTransport p (q.1, q.2.expandFn s c))
        ps qs := by
    intro ps qs hf
    induction hf with
    | nil => intros; exact .nil
    | @cons p q ps qs hpq _ ih =>
        intro hps hqs
        refine .cons ⟨hpq.1, fun x hx => ?_⟩
          (ih (fun x' v' hp' => hps x' v' (List.mem_cons_of_mem _ hp'))
            (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')))
        obtain ⟨hto, hin⟩ := hpq.2 x hx
        refine ⟨?_, hin.trans ⟨fun _ _ => ⟨fun hi => hi.expandFn s c, fun hi => hi.expandFn s c⟩,
          fun _ hk => Value.KeptHeadsIn.expandFn s c hk⟩⟩
        rw [Value.toBC_expand s c q.2 (hqs q (List.mem_cons_self ..)), hto]
        refine BC.Value.expand_eq_self s c _ (hps x p.2 ?_)
        obtain ⟨b, w⟩ := p
        simp only at hx
        subst hx
        exact List.mem_cons_self ..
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
