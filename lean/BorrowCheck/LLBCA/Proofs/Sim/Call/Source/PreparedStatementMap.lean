module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementBranches
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RenamedStatements
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.InstantiatedStatements

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- **The checking map of a callee body under a symbol renaming.** The source evaluation
    is replayed in any environment layout-equivalent to the renamed one; statements are
    renamed (for a symbol-free body, they are unchanged). -/
theorem renamedCheckingBodyMap
    {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) (hρ : Function.Injective ρ) :
    CheckingBodyMap D f_d.tyVarCtx f_d id
      (fun Ω => Ω.substSymbols ρ) (statementWithSymbols ρ) (blockWithSymbols ρ) := by
  let Φ := fun Ω : BC.Env => Ω.substSymbols ρ
  change CheckingBodyMap D f_d.tyVarCtx f_d id Φ (statementWithSymbols ρ) (blockWithSymbols ρ)
  have hΦwf (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
      ∀ p ∈ (Φ Ω).bindings, p.2.WellFormedV D f_d.tyVarCtx :=
    env_wellFormed_substSymbols ρ hw
  refine {
    block_nil := by simp only [blockWithSymbols]
    block_cons := by
      intros
      simp only [blockWithSymbols]
    switch_eq := ?_
    match_eq := ?_
    loop_eq := by
      intros
      simp only [statementWithSymbols]
    wellFormed := hΦwf
    atomic := ?_
    reorg := ?_
    subtype := ?_
    context := fun _ _ _ h => h
    frozenOrder := fun _ _ _ _ h => h
    valid := fun _ _ h => env_allValid_substSymbols ρ h
    literal := ?_
    constructor := ?_
    folded := ?_
    symbolic := ?_ }
  · intro p bs fallback
    cases bs with
    | mk dom get =>
        cases fallback with
        | none => rfl
        | some b => rfl
  · intro p bs
    cases bs with
    | mk dom get => rfl
  · intro Ξ Ω Ω_a s Out hatomic hsymS he hsig hw hwa hr
    have hsource := he
    have single (r : BC.Result) (E E_a : BC.Env)
        (hOut : Out = {.state r Ξ E})
        (heval : BC.EvalStmt D f_d.tyVarCtx Ξ Ω_a (statementWithSymbols ρ s) {.state r Ξ E_a})
        (hrel : BC.Env.LayoutEquivalent D E_a (Φ E))
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hwE_a : ∀ p ∈ E_a.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
        ∃ C, BC.EvalStmt D f_d.tyVarCtx (id Ξ) Ω_a (statementWithSymbols ρ s) C ∧
          ∀ o ∈ C, MappedSourceOutcome D f_d.tyVarCtx f_d id Φ Out o := by
      refine ⟨_, heval, ?_⟩
      intro o ho
      obtain rfl := Set.mem_singleton_iff.mp ho
      exact .state (hOut ▸ Set.mem_singleton _) hrel hsig hwE hwE_a
    have pair (E E_a : BC.Env)
        (hOut : Out = {.abort, .state .unit Ξ E})
        (heval : BC.EvalStmt D f_d.tyVarCtx Ξ Ω_a (statementWithSymbols ρ s)
          {.abort, .state .unit Ξ E_a})
        (hrel : BC.Env.LayoutEquivalent D E_a (Φ E))
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hwE_a : ∀ p ∈ E_a.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
        ∃ C, BC.EvalStmt D f_d.tyVarCtx (id Ξ) Ω_a (statementWithSymbols ρ s) C ∧
          ∀ o ∈ C, MappedSourceOutcome D f_d.tyVarCtx f_d id Φ Out o := by
      refine ⟨_, heval, ?_⟩
      intro o ho
      rcases Set.mem_insert_iff.mp ho with rfl | ho
      · exact .abort (hOut ▸ Set.mem_insert _ _)
      · obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (hOut ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)) hrel hsig hwE hwE_a
    cases he with
    | assign hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalAssign_renameSymbols_layout ρ hD hsource
            (RvalueFnArgsSymbolFree.of_symbols (by simpa only [statementSymbols] using hsymS))
            hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | free hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalFree_renameSymbols_layout ρ hD hsource hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | call hs =>
        subst s
        simp only [statementSymbols, Finset.union_eq_empty] at hsymS
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCall_renameSymbols_layout ρ hD hsource
            ((BC.Values.foldl_symbols_eq_empty _ ∅).mp hsymS.1).2 hw Ω_a hwa hr
        exact pair E E_a hOut he hrel hwE hwE_a
    | callPtr hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCallPtr_renameSymbols_layout ρ hD hsource hw Ω_a hwa hr
        exact pair E E_a hOut he hrel hwE hwE_a
    | abort hs hOut =>
        subst s; subst Out
        refine ⟨{.abort}, ?_, ?_⟩
        · simp only [statementWithSymbols]
          exact .abort rfl rfl
        · intro o ho
          obtain rfl := Set.mem_singleton_iff.mp ho
          exact .abort (Set.mem_singleton _)
    | nop hs hOut =>
        subst s
        apply single .unit Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbols]
        exact .nop rfl rfl
    | «return» hs hOut =>
        subst s
        apply single .return Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbols]
        exact .return rfl rfl
    | «break» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbols]
        exact .break rfl rfl
    | «continue» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbols]
        exact .continue rfl rfl
    | switch hs | matchCons hs | matchAdt hs | loop hs | switchSymbolic hs =>
        subst s
        cases hatomic
  · intro Ξ Ξ' Ω Ω' Ω_a he hsig hw hwa hr
    obtain ⟨hrenamed, hfrozen, hw'⟩ := reorg_renameSymbols hρ hD hw he
    obtain ⟨E, he_a, hr_a, hw_a⟩ := hrenamed.layoutEquivalent hD (hΦwf Ω hw) hwa hr
    refine ⟨E, he_a, hr_a, hw_a, ?_, hw'⟩
    intro α ha
    rw [hfrozen]
    exact hsig α ha
  · intro Ξ Ω Ω' Ω_a he hv' hsig hw hwa hr
    exact hr.subtype_leftV hD (fun p hp => (hwa p hp).toL) (hΦwf Ω hw)
      (envSubtype_renameSymbols ρ hD hw he)
  · intro Ξ Ω Ω_a p π τ ha hlit hsig hw hwa hr
    cases τ with
    | lit l =>
        have ha_i := ha.substSymbols ρ
        simp only [BC.Value.substSymbols] at ha_i
        obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
        obtain rfl := hv.eq_of_lit_right
        exact ha_a
    | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resLoan | box | adt | cons | bot | symbolic | ifThenElse | fnPtr => cases hlit
  · intro Ξ Ω Ω_a p π T n ts vs ha hsig hw hwa hr
    have ha_i := ha.substSymbols ρ
    simp only [BC.Value.substSymbols] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain ⟨us, ws, rfl⟩ := hv.cons_head
    exact ⟨us, ws, ha_a⟩
  · intro Ξ Ω Ω_a p π T αs ts T_d branches Ωs ha hd hbounds hwrites hsig hw hwa hr
    have ha_i := ha.substSymbols ρ
    simp only [BC.Value.substSymbols] at ha_i
    have hwroot := envAccess_wellFormed hw ha
    let V := fun n => (BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ
    have hbridge (n : Nat) (hn : n < T_d.constructors.length) :
        BC.Value.LayoutEquivalent D
          (.cons T n (ts.map (BC.Value.substSymbols ρ))
            (T_d.fieldTypes n αs (ts.map (BC.Value.substSymbols ρ)))) (V n) :=
      unfold_cons_rename_layout ρ hD hd hn hwroot.toL hwroot.closed
    have hwrite_i (k : Nat) (b : BC.Block) (hget : branches[k]? = some b) :
        BC.EnvWrite (Φ Ω) π (V k) (Φ (Ωs k)) :=
      (hwrites k b hget).substSymbols ρ
    obtain ⟨us, Es, ha_a, hEs⟩ := folded_layout_front Φ V hD hd ha ha_i hbounds
      hwrites hwrite_i hbridge hw (hΦwf Ω hw) hwa hr
    exact ⟨_, us, Es, ha_a, hEs⟩
  · intro Ξ Ω Ω_a p π symbol ha hsig hw hwa hr
    have ha_i := ha.substSymbols ρ
    simp only [BC.Value.substSymbols] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain rfl := hv.eq_of_symbolic_right
    refine ⟨ρ symbol, ha_a, fun b => ⟨?_,
      BC.Env.expand_wellFormed hD _ _ hwa,
      BC.Env.expand_wellFormed hD _ _ hw⟩⟩
    rw [show Φ (Ω.expandFn symbol b) = (Φ Ω).expandFn (ρ symbol) b from
      BC.Env.substSymbols_expand ρ hρ symbol b Ω]
    exact hr.expandFn (ρ symbol) b

theorem envSubtype_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} (ν ρ : SymbolId → SymbolId) (σ : BC.Subst)
    (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ E E', (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EnvSubtype D Δ_s Ξ E E' → BC.EnvSubtype D Δ Γ (substEnv σ E) (substEnv σ E'))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (he : BC.EnvSubtype D Δ_s Ξ Ω Ω') :
    BC.EnvSubtype D Δ Γ (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hwθ := env_wellFormed_substSymbols θ hw
  have hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s := envSubtype_wellFormed hD he hw
  have heθ := envSubtype_renameSymbols θ hD hw he
  have heσ := hraw _ _ hwθ heθ
  have heη := envSubtype_renameSymbols η hD (env_wellFormed_subst hD hσ hwθ) heσ
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using heη

theorem fieldTypes_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    BC.Value.LayoutEquivalent D
      (instantiateValueWithSymbols ν σ ((T_d.fieldTypes n αs ts)[k].substSymbols ρ))
      ((T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
        (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ))))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  let tsθ := ts.map (BC.Value.substSymbols θ)
  let tsσ := tsθ.map (BC.Value.subst σ)
  let αsσ := αs.map (Option.map σ.lft)
  have hσc := substClosed_of_wellFormed hσ
  obtain ⟨⟨U_d, hu, -, hτ⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hw.toL
  have hU := hd.unique hu
  subst U_d
  have hcl := hw.closed
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hcl
  have hwargs : ∀ v ∈ ts, v.WellFormedV D Δ_s := fun v hv => ⟨hcl.2 v hv, hargs v hv⟩
  have hargsθ : ∀ v ∈ tsθ, v.WellFormedV D Δ_s := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hwargs u hu).substSymbols θ
  have hargsσ : ∀ v ∈ tsσ, v.WellFormedV D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact subst_wellFormedV_of_full hσ _ (hargsθ u hu)
  have hwθ : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) tsθ).WellFormedV D Δ_s := by
    simpa only [BC.Value.substSymbols, tsθ, BC.LftVar.map_rename_ofOpt] using hw.substSymbols θ
  have hkθ : k < (T_d.fieldTypes n αs tsθ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hkσ : k < (T_d.fieldTypes n αsσ tsσ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hd hw.toWF k hk
  have hfieldθ := BC.TypeDecl.fieldTypes_wellFormed hD hd hwθ.toWF k hkθ
  have hrelθ := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    θ (substSymbols_wf_okRec θ hD hτ hargs hcl.2) hd hn k hk
  have hrelσ := hrelθ.substRec hD (σ := σ) hσc (hfield.toV.substSymbols θ).toL hfieldθ.toL
  have hrelη := hrelσ.substSymbols η
  have hraw : (T_d.fieldTypes n αs tsθ).map (BC.Value.subst σ) =
      T_d.fieldTypes n αsσ tsσ :=
    fieldTypes_subst hD hd (by simpa only [tsθ, List.length_map] using Nat.le_of_eq hτ)
  have hrawAt : (T_d.fieldTypes n αs tsθ)[k].subst σ =
      (T_d.fieldTypes n αsσ tsσ)[k] := by
    have he := congrArg (fun vs : List BC.Value => vs[k]?) hraw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hkθ,
      List.getElem?_eq_getElem hkσ, Option.map_some, Option.some.injEq] using he
  have hconj (v : BC.Value) :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  change BC.Value.LayoutEquivalent D
    (((T_d.fieldTypes n αs ts)[k].substSymbols θ).subst σ |>.substSymbols η)
    (((T_d.fieldTypes n αs tsθ)[k].subst σ).substSymbols η) at hrelη
  rw [hrawAt, hconj] at hrelη
  have hrel_last := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    η (substSymbols_wf_okRec η hD (by simpa only [tsσ, tsθ, List.length_map] using hτ)
      (fun v hv => (hargsσ v hv).toL) (fun v hv => (hargsσ v hv).closed))
    hd hn k hkσ
  have happ : σ.applyLft = σ.lft := rfl
  simpa only [tsσ, tsθ, αsσ, List.map_map, Function.comp_def, hconj, happ] using
    hrelη.trans hrel_last

theorem unfold_cons_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))
        (T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
          (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))))
      (instantiateValueWithSymbols ν σ
        ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ)) := by
  have hargs := (BC.Value.WellFormedL.adt_iff.mp hw.toL).2
  have hcl := hw.closed
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hcl
  simp only [BC.Value.substSymbols, instantiateValueWithSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    have hwv : ts[i].WellFormedV D Δ_s := ⟨hcl.2 _ (List.getElem_mem hi), hargs _ (List.getElem_mem hi)⟩
    have h₀ := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ) hwv.toL
      (hwv.substSymbols ρ).toL (hwv.compat_substSymbols ρ)
    have h₁ := instantiateValueWithSymbols_compat ν σ η hη hD hσ (hwv.substSymbols ρ)
    simpa only [List.getElem_map] using (h₀.trans h₁).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (fieldTypes_instantiateRenamed_layout ν ρ σ η hη hD hσ hd hn hw k hk').symm

theorem instantiatedCheckingBodyMap
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    (κ : BC.LftCtx → BC.LftCtx) (ν ρ : SymbolId → SymbolId)
    (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hD : D.WellFormed) (hρ : Function.Injective ρ)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (hσsym : ∀ a, (σ.applyTy a).symbols = ∅)
    (hσ : ∀ v : BC.Value, v.WellFormed D f_d.tyVarCtx → (v.subst σ).WellFormed D Δ)
    (hm : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (κ Ξ))
    (hlive : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ α, BC.LftLive Ξ α → BC.LftLive (κ Ξ) (σ.applyLft α))
    (hrv : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ E rv τ E' →
      BC.EvalRv D Δ (κ Ξ) (substEnv σ E) (rv.subst σ) (τ.subst σ) (substEnv σ E'))
    (hcall : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {p : BC.Place} {f : String}
        {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ E (.call p f αs τs ops) {.abort, .state .unit Ξ E'} →
      BC.EvalStmt D Δ (κ Ξ) (substEnv σ E)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (κ Ξ) (substEnv σ E')})
    (hcallPtr : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
        {ops : List BC.Operand},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ E (.callPtr p op αs ops) {.abort, .state .unit Ξ E'} →
      BC.EvalStmt D Δ (κ Ξ) (substEnv σ E)
        (.callPtr p (op.subst σ) (αs.map σ.applyLft)
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (κ Ξ) (substEnv σ E')})
    (hforget : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ v : BC.Value, ∀ inside, v.WellFormedV D f_d.tyVarCtx →
      BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside v →
      BC.Forgettable D Δ (κ Ξ) ∅ inside (v.subst σ))
    (hreorg : ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
      BC.Reorg D Δ (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (κ Ξ') (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)))
    (hsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' → (∀ p ∈ Ω'.bindings, p.2.LCv []) →
      BC.EnvSubtype D Δ (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)))
    (hle : ∀ Ξ Ξ', (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      Ξ.Le Ξ' → (κ Ξ).Le (κ Ξ'))
    (hfrozenκ : ∀ Ξ Ξ', (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
      (∀ γ ∈ Ξ.frozen, ∀ γ' ∈ Ξ.frozen, BC.LftLe Ξ' (some γ) (some γ') →
        BC.LftLe Ξ (some γ) (some γ')) →
      ∀ γ ∈ (κ Ξ).frozen, ∀ γ' ∈ (κ Ξ).frozen, BC.LftLe (κ Ξ') (some γ) (some γ') →
        BC.LftLe (κ Ξ) (some γ) (some γ'))
    (hvalid : ∀ Ξ Ω, BC.Env.AllValidLifetimes Ξ Ω →
      BC.Env.AllValidLifetimes (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    CheckingBodyMap D Δ f_d κ
      (fun Ω => instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (fun s => instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s))
      (fun b => instantiateBlockWithSymbols ν σ (blockWithSymbols ρ b)) := by
  let Φ := fun Ω : BC.Env => instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)
  let S := fun s => instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s)
  let B := fun b => instantiateBlockWithSymbols ν σ (blockWithSymbols ρ b)
  change CheckingBodyMap D Δ f_d κ Φ S B
  have hΦwf (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
      ∀ p ∈ (Φ Ω).bindings, p.2.WellFormedV D Δ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact instantiateValueWithSymbols_wellFormed ν σ η hη hσ hD ((hw r hr).substSymbols ρ)
  have hLit (bs : BC.PartialMap BC.Literal.Val BC.Block) :
      instantiateLiteralBranchesWithSymbols ν σ (literalBranchesWithSymbols ρ bs) =
        bs.map B := by
    cases bs
    rfl
  have hCtor (bs : BC.PartialMap Nat BC.Block) :
      instantiateConstructorBranchesWithSymbols ν σ (constructorBranchesWithSymbols ρ bs) =
        bs.map B := by
    cases bs
    rfl
  refine {
    block_nil := by simp only [B, blockWithSymbols, instantiateBlockWithSymbols]
    block_cons := by
      intros
      simp only [B, S, blockWithSymbols, instantiateBlockWithSymbols]
    switch_eq := ?_
    match_eq := ?_
    loop_eq := by
      intros
      simp only [S, B, statementWithSymbols, instantiateStatementWithSymbols]
    wellFormed := hΦwf
    atomic := ?_
    reorg := ?_
    subtype := ?_
    context := hle
    frozenOrder := hfrozenκ
    valid := hvalid
    literal := ?_
    constructor := ?_
    folded := ?_
    symbolic := ?_ }
  · intro p bs fallback
    simp only [S, statementWithSymbols, instantiateStatementWithSymbols, hLit]
    cases fallback with
    | none => rfl
    | some b => rfl
  · intro p bs
    simp only [S, statementWithSymbols, instantiateStatementWithSymbols, hCtor]
  · intro Ξ Ω Ω_a s Out hatomic hsymS he hsig hw hwa hr
    have hsource := he
    have single (r : BC.Result) (E E_a : BC.Env)
        (hOut : Out = {.state r Ξ E})
        (heval : BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) {.state r (κ Ξ) E_a})
        (hrel : BC.Env.LayoutEquivalent D E_a (Φ E))
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hwE_a : ∀ p ∈ E_a.bindings, p.2.WellFormedV D Δ) :
        ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
          ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
      refine ⟨_, heval, ?_⟩
      intro o ho
      obtain rfl := Set.mem_singleton_iff.mp ho
      exact .state (hOut ▸ Set.mem_singleton _) hrel hsig hwE hwE_a
    cases he with
    | assign hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalAssign_instantiateRenamed_layout ν ρ σ η hη hD (hm Ξ hsig)
            (hlive Ξ hsig) hσ (hrv Ξ hsig) (hforget Ξ hsig) hsource
            (RvalueFnArgsSymbolFree.of_symbols (by simpa only [statementSymbols] using hsymS))
            hσsym hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | free hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalFree_instantiateRenamed_layout ν ρ σ η hη hD (hm Ξ hsig)
            (hlive Ξ hsig) hσ (hforget Ξ hsig) hsource hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | call hs =>
        subst s
        simp only [statementSymbols, Finset.union_eq_empty] at hsymS
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCall_instantiateRenamed_layout ν ρ σ η hη hD hσ (hcall Ξ hsig)
            hsource ((BC.Values.foldl_symbols_eq_empty _ ∅).mp hsymS.1).2 hσsym hw Ω_a hwa hr
        refine ⟨_, he, ?_⟩
        intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (hOut ▸ Set.mem_insert _ _)
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (hOut ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            hrel hsig hwE hwE_a
    | abort hs hOut =>
        subst s; subst Out
        refine ⟨{.abort}, ?_, ?_⟩
        · simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
          exact .abort rfl rfl
        · intro o ho
          obtain rfl := Set.mem_singleton_iff.mp ho
          exact .abort (Set.mem_singleton _)
    | nop hs hOut =>
        subst s
        apply single .unit Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .nop rfl rfl
    | «return» hs hOut =>
        subst s
        apply single .return Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .return rfl rfl
    | «break» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .break rfl rfl
    | «continue» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .continue rfl rfl
    | callPtr hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCallPtr_instantiateRenamed_layout ν ρ σ η hη hD hσ (hcallPtr Ξ hsig)
            hsource hw Ω_a hwa hr
        refine ⟨_, he, ?_⟩
        intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (hOut ▸ Set.mem_insert _ _)
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (hOut ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            hrel hsig hwE hwE_a
    | switch hs | matchCons hs | matchAdt hs | loop hs | switchSymbolic hs =>
        subst s
        cases hatomic
  · intro Ξ Ξ' Ω Ω' Ω_a he hsig hw hwa hr
    have hcanonical := hreorg Ξ Ξ' Ω Ω' hsig hw he
    obtain ⟨E, he_a, hr_a, hw_a⟩ := hcanonical.layoutEquivalent hD (hΦwf Ω hw) hwa hr
    obtain ⟨hrenamed, hfrozen, hw'⟩ :=
      reorg_renameSymbols (ρ := id) (fun _ _ h => h) hD hw he
    refine ⟨E, he_a, hr_a, hw_a, ?_, hw'⟩
    intro α ha
    rw [hfrozen]
    exact hsig α ha
  · intro Ξ Ω Ω' Ω_a he hv' hsig hw hwa hr
    exact hr.subtype_leftV hD (fun p hp => (hwa p hp).toL) (hΦwf Ω hw)
      (hsub Ξ Ω Ω' hsig hw he hv')
  · intro Ξ Ω Ω_a p π τ ha hlit hsig hw hwa hr
    cases τ with
    | lit l =>
        have ha_i := envAccess_instantiateWithSymbols ν σ η hη
          (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
        simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
        obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
        obtain rfl := hv.eq_of_lit_right
        exact ha_a
    | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resLoan | box | adt | cons | bot | symbolic | ifThenElse | fnPtr => cases hlit
  · intro Ξ Ω Ω_a p π T n ts vs ha hsig hw hwa hr
    have ha_i := envAccess_instantiateWithSymbols ν σ η hη
      (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
    simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain ⟨us, ws, rfl⟩ := hv.cons_head
    exact ⟨us, ws, ha_a⟩
  · intro Ξ Ω Ω_a p π T αs ts T_d branches Ωs ha hd hbounds hwrites hsig hw hwa hr
    have ha_i := envAccess_instantiateWithSymbols ν σ η hη
      (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
    simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
    have ha_i' : BC.EnvAccess (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)) p .immut
        (.adt T ((αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt)
          (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))) π := by
      simpa only [List.map_map, Function.comp_def, BC.LftVar.map_rename_ofOpt] using ha_i
    let V := fun n => instantiateValueWithSymbols ν σ
      ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ)
    have hbridge (n : Nat) (hn : n < T_d.constructors.length) :
        BC.Value.LayoutEquivalent D
          (.cons T n (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))
            (T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
              (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))))
          (V n) :=
      unfold_cons_instantiateRenamed_layout ν ρ σ η hη hD hσ hd hn
        (envAccess_wellFormed hw ha)
    have hwrite_i (k : Nat) (b : BC.Block) (hget : branches[k]? = some b) :
        BC.EnvWrite (Φ Ω) π (V k) (Φ (Ωs k)) :=
      envWrite_instantiateWithSymbols ν σ η hη ((hwrites k b hget).substSymbols ρ)
    obtain ⟨us, Es, ha_a, hEs⟩ := folded_layout_front Φ V hD hd ha ha_i' hbounds
      hwrites hwrite_i hbridge hw (hΦwf Ω hw) hwa hr
    exact ⟨_, us, Es, ha_a, hEs⟩
  · intro Ξ Ω Ω_a p π symbol ha hsig hw hwa hr
    have ha_i := envAccess_instantiateWithSymbols ν σ η hη
      (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
    simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain rfl := hv.eq_of_symbolic_right
    refine ⟨ρ symbol, ha_a, fun b => ⟨?_,
      BC.Env.expand_wellFormed hD _ _ hwa,
      BC.Env.expand_wellFormed hD _ _ hw⟩⟩
    simpa only [Φ, instantiateRenamedEnv_expand ν ρ σ hρ havoid] using
      hr.expandFn (ρ symbol) b

theorem callee_reorg_instantiateRenamed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LLBCA.LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env}
    (ν ρ : SymbolId → SymbolId) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D f_d.tyVarCtx → (v.subst σ).WellFormed D Δ)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (liftContext Γ Ξ' σ.applyLft)
      (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hθ : Function.Injective θ := η.symm.injective.comp hρ
  have havoidθ : ∀ s a, θ s ∉ (σ.applyTy a).symbols := by
    intro s a hs
    have hmem : ρ s ∈ ((σ.applyTy a).substSymbols η).symbols := by
      rw [BC.Value.symbols_substSymbols]
      exact Finset.mem_image.mpr ⟨θ s, hs, η.apply_symm_apply (ρ s)⟩
    rw [hη a] at hmem
    exact havoid s a hmem
  have hraw := callee_reorg_checking hD hσlft hσty hfallback hfresh hsig
    hw hl heargs hf hθ havoidθ hwΩ he
  have hwraw := env_wellFormed_subst hD hσ (env_wellFormed_substSymbols θ hwΩ)
  have hinst := (reorg_renameSymbols η.injective hD hwraw hraw).1
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using hinst


mutual
theorem checking_statement_fixed (ρ : SymbolId → SymbolId) (s : BC.Statement)
    (h : ∀ a ∈ statementSymbols s, ρ a = a) : statementWithSymbols ρ s = s := by
  cases s with
  | assign p rv =>
      simp only [statementWithSymbols, rvalueWithSymbols_eq_self]
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs ts ops =>
      have hv : ∀ v ∈ ts, v.substSymbols ρ = v := by
        intro v hv
        calc
          v.substSymbols ρ = v.substSymbols id := v.substSymbols_congr (fun a ha => h a
            (Finset.mem_union_left _ ((mem_foldl_union BC.Value.symbols ts ∅ a).mpr
              (Or.inr ⟨v, hv, ha⟩))))
          _ = v := BC.Value.substSymbols_id v
      have hvs : ts.map (BC.Value.substSymbols ρ) = ts := by
        calc
          ts.map (BC.Value.substSymbols ρ) = ts.map id := List.map_congr_left hv
          _ = ts := List.map_id ts
      have ho : operandWithSymbols ρ = id := funext (operandWithSymbols_eq_self ρ)
      simp only [statementWithSymbols, hvs, ho, List.map_id]
  | callPtr p op αs ops =>
      have ho : operandWithSymbols ρ = id := funext (operandWithSymbols_eq_self ρ)
      simp only [statementWithSymbols, ho, List.map_id, id_eq]
  | switch p bs fallback =>
      have hb := checking_literalBranches_fixed ρ bs
        (fun a ha => h a (Finset.mem_union_left _ ha))
      have hf := checking_fallback_fixed ρ fallback
        (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [statementWithSymbols, hb, hf]
  | «match» p bs =>
      simp only [statementWithSymbols, checking_constructorBranches_fixed ρ bs h]
  | loop b => simp only [statementWithSymbols, checking_block_fixed ρ b h]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem checking_block_fixed (ρ : SymbolId → SymbolId) (b : BC.Block)
    (h : ∀ a ∈ blockSymbols b, ρ a = a) : blockWithSymbols ρ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      have hs := checking_statement_fixed ρ s (fun a ha => h a (Finset.mem_union_left _ ha))
      have hb := checking_block_fixed ρ b (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [blockWithSymbols, hs, hb]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem checking_literalBranches_fixed (ρ : SymbolId → SymbolId)
    (bs : BC.PartialMap BC.Literal.Val BC.Block)
    (h : ∀ a ∈ literalBranchSymbols bs, ρ a = a) : literalBranchesWithSymbols ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbols] at h
      rw [literalBranchesWithSymbols]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_constructorBranches_fixed (ρ : SymbolId → SymbolId)
    (bs : BC.PartialMap Nat BC.Block)
    (h : ∀ a ∈ constructorBranchSymbols bs, ρ a = a) :
    constructorBranchesWithSymbols ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbols] at h
      rw [constructorBranchesWithSymbols]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_fallback_fixed (ρ : SymbolId → SymbolId) (b : Option BC.Block)
    (h : ∀ a ∈ fallbackSymbols b, ρ a = a) : fallbackWithSymbols ρ b = b := by
  cases b with
  | none => rfl
  | some b => simp only [fallbackWithSymbols, checking_block_fixed ρ b h]
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing
end

end BorrowCheck.LLBCA.Call
