module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementBranches
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RenamedStatements
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RenamedReorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.InstantiatedStatements
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- Inversion of layout equivalence towards a set of variants. -/
theorem _root_.BorrowCheck.BC.Ty.LayoutEquivalent.variants_right {D : BC.DeclCtx} {v : BC.Ty}
    {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (h : BC.Ty.LayoutEquivalent D v (.variants T τs V)) :
    ∃ τs' V', v = .variants T τs' V' ∧ ∃ _ : τs'.length = τs.length,
      (∀ i (hi : i < τs'.length) (hi' : i < τs.length), BC.Compat D τs'[i] τs[i]) ∧
      V'.length = V.length ∧
      (∀ n, BC.Variants.lookup V' n = none ↔ BC.Variants.lookup V n = none) ∧
      (∀ n υs υs', BC.Variants.lookup V' n = some υs → BC.Variants.lookup V n = some υs' →
        υs.length = υs'.length) ∧
      (∀ n υs υs', BC.Variants.lookup V' n = some υs → BC.Variants.lookup V n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
          BC.Ty.LayoutEquivalent D υs[k] υs'[k]) := by
  cases h with
  | refl he =>
      refine ⟨τs, V, he, rfl, fun _ _ _ => .refl, rfl, fun _ => Iff.rfl, ?_, ?_⟩
      · intro n υs υs' h h'
        rw [h] at h'
        cases h'
        rfl
      · intro n υs υs' h h' k hk hk'
        rw [h] at h'
        cases h'
        exact .refl rfl
  | variants hv hw hlenτ hτ hV hnone hlenυ hs =>
      cases hw
      exact ⟨_, _, hv, hlenτ, fun i hi _ => hτ i hi, hV, hnone, hlenυ, hs⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

/-- A constructor application of a present variant of a well-formed set of variants is
    compatible with the set. -/
theorem cons_variants_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String}
    {T_d : BC.TypeDecl} {τs υs : List BC.Ty} {V : List (Option (List BC.Ty))} {k : Nat}
    (hd : D.HasTypeDecl T T_d) (hw : (BC.Ty.variants T τs V).WellFormedV D Δ)
    (hk : BC.Variants.lookup V k = some υs) :
    BC.Compat D (.cons T k τs υs) (.variants T τs V) := by
  obtain ⟨-, ⟨T_d', hd', hτlen, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd.unique hd'
  obtain ⟨hlenF, hcF⟩ := hw.toL.variants_fields hd hk
  have hn : k < T_d.constructors.length := hVlen ▸ BC.Variants.lt_length_of_lookup hk
  have hcons : BC.Compat D (.cons T k τs υs)
      (.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs) :=
    .consAdtOld rfl rfl hd (by simp [BC.TypeDecl.emptyLftArgs]) rfl (fun _ _ => .refl) hn rfl
      hlenF.symm (fun i hi => hcF i hi) hτlen.symm
  exact hcons.trans (BC.Compat.variants_fold hw.toL hd).symm

/-- **The checking map of a callee body under a symbol renaming.** The source evaluation
    is replayed in any environment layout-equivalent to the renamed one; statements are
    renamed (for a symbol-free body, they are unchanged). -/
theorem renamedCheckingBodyMap
    {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed) (hρ : Function.Injective ρ) :
    CheckingBodyMap D f_d.tyVarCtx f_d id
      (fun Ω => Ω.substSymbolicIds ρ) (statementWithSymbolicIds ρ) (blockWithSymbolicIds ρ) := by
  let Φ := fun Ω : BC.Env => Ω.substSymbolicIds ρ
  change CheckingBodyMap D f_d.tyVarCtx f_d id Φ (statementWithSymbolicIds ρ) (blockWithSymbolicIds ρ)
  have hΦwf (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
      ∀ p ∈ (Φ Ω).bindings, p.2.WellFormedV D f_d.tyVarCtx :=
    env_wellFormed_substSymbolicIds ρ hw
  refine {
    block_nil := by simp only [blockWithSymbolicIds]
    block_cons := by
      intros
      simp only [blockWithSymbolicIds]
    switch_eq := ?_
    match_eq := ?_
    loop_eq := by
      intros
      simp only [statementWithSymbolicIds]
    wellFormed := hΦwf
    layout := fun _ _ h => env_layout_substSymbolicIds h ρ
    atomic := ?_
    reorg := ?_
    subtype := ?_
    context := fun _ _ _ h => h
    extend := fun _ _ => rfl
    fresh := fun _ _ _ h => h
    valid := fun _ _ h => env_allValid_substSymbolicIds ρ h
    literal := ?_
    constructor := ?_
    folded := ?_
    variants := ?_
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
        (heval : BC.EvalStmt D f_d.tyVarCtx Ξ Ω_a (statementWithSymbolicIds ρ s) {.state r Ξ E_a})
        (hrel : BC.Env.LayoutEquivalent D E_a (Φ E))
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hwE_a : ∀ p ∈ E_a.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
        ∃ C, BC.EvalStmt D f_d.tyVarCtx (id Ξ) Ω_a (statementWithSymbolicIds ρ s) C ∧
          ∀ o ∈ C, MappedSourceOutcome D f_d.tyVarCtx f_d id Φ Out o := by
      refine ⟨_, heval, ?_⟩
      intro o ho
      obtain rfl := Set.mem_singleton_iff.mp ho
      exact .state (hOut ▸ Set.mem_singleton _) hrel hsig hwE hwE_a
    cases he with
    | assign hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalAssign_renameSymbolicIds_layout ρ hD hsource
            (RvalueFnArgsSymbolFree.of_symbolicIds (by simpa only [statementSymbolicIds] using hsymS))
            hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | free hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalFree_renameSymbolicIds_layout ρ hD hsource hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | call hs =>
        subst s
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hsymS
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCall_renameSymbolicIds_layout ρ hD hsource
            ((BC.Tys.foldl_symbolicIds_eq_empty _ ∅).mp hsymS.1).2 hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | callPtr hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCallPtr_renameSymbolicIds_layout ρ hD hsource hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | abort hs hOut =>
        subst s; subst Out
        refine ⟨∅, ?_, ?_⟩
        · simp only [statementWithSymbolicIds]
          exact .abort rfl rfl
        · intro o ho
          exact ho.elim
    | nop hs hOut =>
        subst s
        apply single .unit Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbolicIds]
        exact .nop rfl rfl
    | «return» hs hOut =>
        subst s
        apply single .return Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbolicIds]
        exact .return rfl rfl
    | «break» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbolicIds]
        exact .break rfl rfl
    | «continue» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [statementWithSymbolicIds]
        exact .continue rfl rfl
    | switch hs | matchCons hs | matchAdt hs | matchVariants hs | loop hs | switchSymbolic hs =>
        subst s
        cases hatomic
  · intro Ξ Ξ' Ω Ω' Ω_a he hsig hw hwa hr
    obtain ⟨⟨Ω_r, hrenamed, hrel, hwr⟩, hfrozen, hw'⟩ := reorg_renameSymbolicIds hρ hD hw he
    obtain ⟨E, he_a, hr_a, hw_a⟩ := hrenamed.layoutEquivalent hD (hΦwf Ω hw) hwa hr
    refine ⟨E, he_a, hr_a.trans hrel, hw_a, ?_, hw'⟩
    intro α ha
    rw [hfrozen]
    exact hsig α ha
  · intro Ξ Ω Ω' Ω_a he hv' hsig hw hwa hr
    exact hr.subtype_leftV hD hwa (hΦwf Ω hw)
      (envSubtype_renameSymbolicIds ρ hD hw he)
  · intro Ξ Ω Ω_a p π τ ha hlit hsig hw hwa hr
    cases τ with
    | lit l =>
        have ha_i := ha.substSymbolicIds ρ
        simp only [BC.Ty.substSymbolicIds] at ha_i
        obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
        obtain rfl := hv.eq_of_lit_right
        exact ha_a
    | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resLoan | box | adt | cons | bot | symbolic | ifThenElse | fnPtr | variants => cases hlit
  · intro Ξ Ω Ω_a p π T n ts vs ha hsig hw hwa hr
    have ha_i := ha.substSymbolicIds ρ
    simp only [BC.Ty.substSymbolicIds] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain ⟨us, ws, rfl⟩ := hv.cons_head
    exact ⟨us, ws, ha_a⟩
  · intro Ξ Ω Ω_a p π T αs ts T_d branches γs Ωs ha hd hbounds hnoshared hwrites hsig hw hwa
      hr
    have ha_i := ha.substSymbolicIds ρ
    simp only [BC.Ty.substSymbolicIds] at ha_i
    have hwroot := envAccess_wellFormed hw ha
    let V := fun n =>
      (BC.Ty.cons T n ts (T_d.fieldTypesExists n αs ts ((γs n).map some))).substSymbolicIds ρ
    have hbridge (n : Nat) (hn : n < T_d.constructors.length) :
        BC.Ty.LayoutEquivalent D
          (.cons T n (ts.map (BC.Ty.substSymbolicIds ρ))
            (T_d.fieldTypesExists n αs (ts.map (BC.Ty.substSymbolicIds ρ)) ((γs n).map some))) (V n) :=
      unfold_cons_rename_layout ρ hD hd hn hwroot.toL hwroot.closed
    have hwrite_i (k : Nat) (b : BC.Block) (hget : branches[k]? = some b) :
        BC.Env.Write (Φ Ω) π (V k) (Φ (Ωs k)) :=
      (hwrites k b hget).substSymbolicIds ρ
    obtain ⟨us, Es, ha_a, hEs⟩ := folded_layout_front (γs := fun k => (γs k).map some) Φ V hD
      hd ha ha_i hbounds hwrites hwrite_i hbridge hw (hΦwf Ω hw) hwa hr
    refine ⟨_, us, Es, ha_a, fun k b hget => ⟨fun hne => ?_, hEs k b hget⟩⟩
    exact envNoShared_renamed_layout ρ (hnoshared k b hget hne) hr
  · classical
    intro Ξ Ω Ω_a p π T ts T_d V branches Ωs ha hd hbounds hwrites hsig hw hwa hr
    have ha_i := ha.substSymbolicIds ρ
    rw [BC.Ty.substSymbolicIds_variants] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain ⟨ts_a, V_a, rfl, hlenτ, hτ, -, hnoneV, hlensV, hfieldsV⟩ := hv.variants_right
    have hnone : ∀ k, BC.Variants.lookup V k = none ↔ BC.Variants.lookup V_a k = none := by
      intro k
      rw [hnoneV k, BC.Variants.lookup_map_optMap_eq_none]
    have hwroot := envAccess_wellFormed hw ha
    have hwroot_a := envAccess_wellFormed hwa ha_a
    have hsteps : ∀ k : Nat, ∃ E, ∀ b υs_a, branches[k]? = some b →
        BC.Variants.lookup V_a k = some υs_a →
        BC.Env.Write Ω_a π (.cons T k ts_a υs_a) E ∧
        BC.Env.LayoutEquivalent D E (Φ (Ωs k)) ∧
        (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
      intro k
      cases hget : branches[k]? with
      | none => exact ⟨Ω_a, fun b υs_a hb => by cases hb⟩
      | some b =>
          cases hυa : BC.Variants.lookup V_a k with
          | none => exact ⟨Ω_a, fun b' υs_a _ h => by cases h⟩
          | some υs_a =>
              obtain ⟨υs, hυ⟩ : ∃ υs, BC.Variants.lookup V k = some υs := by
                cases h' : BC.Variants.lookup V k with
                | none =>
                    rw [(hnone k).mp h'] at hυa
                    cases hυa
                | some υs => exact ⟨υs, rfl⟩
              have hυρ : BC.Variants.lookup (V.map (Option.map (List.map
                  (BC.Ty.substSymbolicIds ρ)))) k = some (υs.map (BC.Ty.substSymbolicIds ρ)) := by
                rw [BC.Variants.lookup_map_optMap, hυ]
                rfl
              have hwk : BC.Env.Write (Φ Ω) π
                  (.cons T k ts (υs.map (BC.Ty.substSymbolicIds ρ))) (Φ (Ωs k)) := by
                simpa only [BC.Ty.substSymbolicIds] using
                  (hwrites k b υs hget hυ).substSymbolicIds ρ
              have hl := hlensV k υs_a _ hυa hυρ
              have hnew : BC.Ty.LayoutEquivalent D (.cons T k ts_a υs_a)
                  (.cons T k ts (υs.map (BC.Ty.substSymbolicIds ρ))) :=
                .cons rfl rfl hlenτ (fun i hi => hτ i hi (by omega)) hl
                  (fun i hi => hfieldsV k υs_a _ hυa hυρ i hi (by omega))
              obtain ⟨E, he, hrE⟩ := hr.write hnew hwk
              refine ⟨E, fun b' υs' _ h => ?_⟩
              cases h
              exact ⟨he, hrE,
                envWrite_wellFormed hD he (envAccess_read ha_a) hwa
                  (cons_variants_compat hd hwroot_a hυa),
                envWrite_wellFormed hD (hwrites k b υs hget hυ) (envAccess_read ha) hw
                  (cons_variants_compat hd hwroot hυ)⟩
    choose Es hEs using hsteps
    exact ⟨ts_a, V_a, Es, ha_a, hnone, fun k b υs_a hget hυa => hEs k b υs_a hget hυa⟩
  · intro Ξ Ω Ω_a p π symbol ha hsig hw hwa hr
    have ha_i := ha.substSymbolicIds ρ
    simp only [BC.Ty.substSymbolicIds] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain rfl := hv.eq_of_symbolic_right
    refine ⟨ρ symbol, ha_a, fun b => ⟨?_,
      BC.Env.expand_wellFormed hD _ _ hwa,
      BC.Env.expand_wellFormed hD _ _ hw⟩⟩
    rw [show Φ (Ω.expandFn symbol b) = (Φ Ω).expandFn (ρ symbol) b from
      BC.Env.substSymbolicIds_expand ρ hρ symbol b Ω]
    exact hr.expandFn (ρ symbol) b

theorem fieldTypes_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Ty} {n : Nat}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    BC.Ty.LayoutEquivalent D
      (instantiateValueWithSymbolicIds ν σ ((T_d.fieldTypes n αs ts)[k].substSymbolicIds ρ))
      ((T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
        (ts.map (fun v => instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ))))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  let tsθ := ts.map (BC.Ty.substSymbolicIds θ)
  let tsσ := tsθ.map (BC.Ty.subst σ)
  let αsσ := αs.map (Option.map σ.lft)
  have hσc := substClosed_of_wellFormed hσ
  obtain ⟨⟨U_d, hu, -, hτ⟩, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hw.toL
  have hU := hd.unique hu
  subst U_d
  have hcl := hw.closed
  simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hcl
  have hwargs : ∀ v ∈ ts, v.WellFormedV D Δ_s := (BC.Ty.WellFormedV.adt_iff.mp hw).2.1
  have hargsθ : ∀ v ∈ tsθ, v.WellFormedV D Δ_s := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hwargs u hu).substSymbolicIds θ
  have hargsσ : ∀ v ∈ tsσ, v.WellFormedV D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact subst_wellFormedV_of_full hσ _ (hargsθ u hu)
  have hwθ : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) tsθ).WellFormedV D Δ_s := by
    simpa only [BC.Ty.substSymbolicIds, tsθ, BC.LftVar.map_rename_ofOpt] using hw.substSymbolicIds θ
  have hkθ : k < (T_d.fieldTypes n αs tsθ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hkσ : k < (T_d.fieldTypes n αsσ tsσ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := BC.TypeDecl.fieldTypes_wellFormedLayout hD hd hw.toLayout k hk
  have hfieldθ := BC.TypeDecl.fieldTypes_wellFormedLayout hD hd hwθ.toLayout k hkθ
  have hrelθ := BC.TypeDecl.fieldTypes_substSymbolicIds_layoutEquivalent
    θ (substSymbolicIds_wf_okRec θ hD hτ hargs hcl.2) hd hn k hk
  have hrelσ := hrelθ.substRec hD (σ := σ) hσc
    ((BC.TypeDecl.fieldTypes_wellFormed hD hd hw.toWF k hk).toV.substSymbolicIds θ).toL hfieldθ.toL
  have hrelη := hrelσ.substSymbolicIds η
  have hraw : (T_d.fieldTypes n αs tsθ).map (BC.Ty.subst σ) =
      T_d.fieldTypes n αsσ tsσ :=
    fieldTypes_subst hD hd (by simpa only [tsθ, List.length_map] using Nat.le_of_eq hτ)
  have hrawAt : (T_d.fieldTypes n αs tsθ)[k].subst σ =
      (T_d.fieldTypes n αsσ tsσ)[k] := by
    have he := congrArg (fun vs : List BC.Ty => vs[k]?) hraw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hkθ,
      List.getElem?_eq_getElem hkσ, Option.map_some, Option.some.injEq] using he
  have hconj (v : BC.Ty) :
      ((v.substSymbolicIds θ).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ) := by
    rw [← BC.Ty.substSymbolicIds_comp]
    exact instantiateValueWithSymbolicIds_conjugate ν σ η hη (v.substSymbolicIds ρ)
  change BC.Ty.LayoutEquivalent D
    (((T_d.fieldTypes n αs ts)[k].substSymbolicIds θ).subst σ |>.substSymbolicIds η)
    (((T_d.fieldTypes n αs tsθ)[k].subst σ).substSymbolicIds η) at hrelη
  rw [hrawAt, hconj] at hrelη
  have hrel_last := BC.TypeDecl.fieldTypes_substSymbolicIds_layoutEquivalent
    η (substSymbolicIds_wf_okRec η hD (by simpa only [tsσ, tsθ, List.length_map] using hτ)
      (fun v hv => (hargsσ v hv).toL) (fun v hv => (hargsσ v hv).closed))
    hd hn k hkσ
  have happ : σ.applyLft = σ.lft := rfl
  simpa only [tsσ, tsθ, αsσ, List.map_map, Function.comp_def, hconj, happ] using
    hrelη.trans hrel_last

theorem unfold_cons_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Ty} {n : Nat}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s) :
    BC.Ty.LayoutEquivalent D
      (.cons T n (ts.map (fun v => instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)))
        (T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
          (ts.map (fun v => instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)))))
      (instantiateValueWithSymbolicIds ν σ
        ((BC.Ty.cons T n ts (T_d.fieldTypes n αs ts)).substSymbolicIds ρ)) := by
  have hargs := (BC.Ty.WellFormedL.adt_iff.mp hw.toL).2
  have hcl := hw.closed
  simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hcl
  simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    have hwv : ts[i].WellFormedV D Δ_s :=
      (BC.Ty.WellFormedV.adt_iff.mp hw).2.1 _ (List.getElem_mem hi)
    have h₀ := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ) hwv.toL
      (hwv.substSymbolicIds ρ).toL (hwv.compat_substSymbolicIds ρ)
    have h₁ := instantiateValueWithSymbolicIds_compat ν σ η hη hD hσ (hwv.substSymbolicIds ρ)
    simpa only [List.getElem_map] using (h₀.trans h₁).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (fieldTypes_instantiateRenamed_layout ν ρ σ η hη hD hσ hd hn hw k hk').symm

/-- **The instantiated evaluation of an atomic callee statement.** The source evaluation
    of an atomic statement is replayed, instantiated, in any environment layout
    equivalent to the instantiated one. The outcomes are related to the instantiated
    source outcomes by `OutcomeLayout`: an assignment may leave a pending subtyping, as
    the instantiated copy of a value of a copy-selected type variable may have lost
    shared loans. -/
theorem instantiated_atomic_statement
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    (κ : BC.LftCtx → BC.LftCtx) (ν ρ : SymbolicId → SymbolicId)
    (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hD : D.WellFormed)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hσsym : ∀ a, (σ.applyTy a).symbolicIds = ∅)
    (hσ : ∀ v : BC.Ty, v.WellFormed D f_d.tyVarCtx → (v.subst σ).WellFormed D Δ)
    (hm : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (κ Ξ))
    (hlive : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ α, BC.LftLive Ξ α → BC.LftLive (κ Ξ) (σ.applyLft α))
    (hrv : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {rv : BC.Rvalue} {τ : BC.Ty},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ E rv τ E' →
      ∃ τ_a, BC.EvalRv D Δ (κ Ξ) (substEnv σ E) (rv.subst σ) τ_a (substEnv σ E') ∧
        CopyApprox D Δ (κ Ξ) τ_a (τ.subst σ))
    (hcall : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {p : BC.Place} {f : String}
        {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ E (.call p f αs τs ops) {.state .unit Ξ E'} →
      BC.EvalStmt D Δ (κ Ξ) (substEnv σ E)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Ty.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.state .unit (κ Ξ) (substEnv σ E')})
    (hcallPtr : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
        {ops : List BC.Operand},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ E (.callPtr p op αs ops) {.state .unit Ξ E'} →
      BC.EvalStmt D Δ (κ Ξ) (substEnv σ E)
        (.callPtr p (op.subst σ) (αs.map σ.applyLft)
          (ops.map (BC.Operand.subst σ)))
        {.state .unit (κ Ξ) (substEnv σ E')})
    (hforget : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ v : BC.Ty, ∀ inside, v.WellFormedV D f_d.tyVarCtx →
      BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside v →
      BC.Forgettable D Δ (κ Ξ) ∅ inside (v.subst σ))
    {Ξ : BC.LftCtx} {Ω Ω_a : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome}
    (hatomic : compoundSourceStatement s = false)
    (hsymS : statementSymbolicIds s = ∅)
    (he : BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a
      (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
    ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a
        (instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ s)) C ∧
      ∀ o ∈ C, ∃ o_s ∈ Out,
        OutcomeLayout D Δ o (mappedCheckingOutcome κ
          (fun Ω => instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)) o_s) ∧
        ∀ r Ξ' E, o_s = .state r Ξ' E →
          (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
          (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  let Φ := fun Ω : BC.Env => instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)
  let S := fun s => instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ s)
  change ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
    ∀ o ∈ C, ∃ o_s ∈ Out, OutcomeLayout D Δ o (mappedCheckingOutcome κ Φ o_s) ∧
      ∀ r Ξ' E, o_s = .state r Ξ' E →
        (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
        (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  have hsource := he
  have single (r : BC.Result) (E E_a : BC.Env)
      (hOut : Out = {.state r Ξ E})
      (heval : BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) {.state r (κ Ξ) E_a})
      (hrel : BC.Env.LayoutEquivalent D E_a (Φ E) ∨
        (r = .unit ∧ EnvPendingLayout D Δ (κ Ξ) E_a (Φ E)))
      (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
      ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
        ∀ o ∈ C, ∃ o_s ∈ Out, OutcomeLayout D Δ o (mappedCheckingOutcome κ Φ o_s) ∧
          ∀ r Ξ' E, o_s = .state r Ξ' E →
            (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
            (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    refine ⟨_, heval, ?_⟩
    intro o ho
    obtain rfl := Set.mem_singleton_iff.mp ho
    refine ⟨.state r Ξ E, hOut ▸ Set.mem_singleton _, ⟨rfl, rfl, hrel⟩, ?_⟩
    intro r' Ξ' E' heq
    cases heq
    exact ⟨hsig, hwE⟩
  cases he with
  | assign hs =>
      subst s
      obtain ⟨E, E_a, hOut, he, hrel, hwE, -⟩ :=
        evalAssign_instantiateRenamed_layout ν ρ σ η hη hD (hm Ξ hsig)
          (hlive Ξ hsig) hσ (hrv Ξ hsig) (hforget Ξ hsig) hsource
          (RvalueFnArgsSymbolFree.of_symbolicIds (by simpa only [statementSymbolicIds] using hsymS))
          hσsym hw Ω_a hwa hr
      exact single .unit E E_a hOut he (.inr ⟨rfl, hrel⟩) hwE
  | free hs =>
      subst s
      obtain ⟨E, E_a, hOut, he, hrel, hwE, -⟩ :=
        evalFree_instantiateRenamed_layout ν ρ σ η hη hD (hm Ξ hsig)
          (hlive Ξ hsig) hσ (hforget Ξ hsig) hsource hw Ω_a hwa hr
      exact single .unit E E_a hOut he (.inl hrel) hwE
  | call hs =>
      subst s
      simp only [statementSymbolicIds, Finset.union_eq_empty] at hsymS
      obtain ⟨E, E_a, hOut, he, hrel, hwE, -⟩ :=
        evalCall_instantiateRenamed_layout ν ρ σ η hη hD hσ (hcall Ξ hsig)
          hsource ((BC.Tys.foldl_symbolicIds_eq_empty _ ∅).mp hsymS.1).2 hσsym hw Ω_a hwa hr
      exact single .unit E E_a hOut he (.inl hrel) hwE
  | abort hs hOut =>
      subst s; subst Out
      refine ⟨∅, ?_, ?_⟩
      · simp only [S, statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
        exact .abort rfl rfl
      · intro o ho
        exact ho.elim
  | nop hs hOut =>
      subst s
      apply single .unit Ω Ω_a hOut ?_ (.inl hr) hw
      simp only [S, statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
      exact .nop rfl rfl
  | «return» hs hOut =>
      subst s
      apply single .return Ω Ω_a hOut ?_ (.inl hr) hw
      simp only [S, statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
      exact .return rfl rfl
  | «break» hs hOut =>
      subst s
      apply single _ Ω Ω_a hOut ?_ (.inl hr) hw
      simp only [S, statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
      exact .break rfl rfl
  | «continue» hs hOut =>
      subst s
      apply single _ Ω Ω_a hOut ?_ (.inl hr) hw
      simp only [S, statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
      exact .continue rfl rfl
  | callPtr hs =>
      subst s
      obtain ⟨E, E_a, hOut, he, hrel, hwE, -⟩ :=
        evalCallPtr_instantiateRenamed_layout ν ρ σ η hη hD hσ (hcallPtr Ξ hsig)
          hsource hw Ω_a hwa hr
      exact single .unit E E_a hOut he (.inl hrel) hwE
  | switch hs | matchCons hs | matchAdt hs | matchVariants hs | loop hs | switchSymbolic hs =>
      subst s
      cases hatomic

mutual
theorem checking_statement_fixed (ρ : SymbolicId → SymbolicId) (s : BC.Statement)
    (h : ∀ a ∈ statementSymbolicIds s, ρ a = a) : statementWithSymbolicIds ρ s = s := by
  cases s with
  | assign p rv =>
      simp only [statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self]
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs ts ops =>
      have hv : ∀ v ∈ ts, v.substSymbolicIds ρ = v := by
        intro v hv
        calc
          v.substSymbolicIds ρ = v.substSymbolicIds id := v.substSymbolicIds_congr (fun a ha => h a
            (Finset.mem_union_left _ ((mem_foldl_union BC.Ty.symbolicIds ts ∅ a).mpr
              (Or.inr ⟨v, hv, ha⟩))))
          _ = v := BC.Ty.substSymbolicIds_id v
      have hvs : ts.map (BC.Ty.substSymbolicIds ρ) = ts := by
        calc
          ts.map (BC.Ty.substSymbolicIds ρ) = ts.map id := List.map_congr_left hv
          _ = ts := List.map_id ts
      have ho : operandWithSymbolicIds ρ = id := funext (operandWithSymbolicIds_eq_self ρ)
      simp only [statementWithSymbolicIds, hvs, ho, List.map_id]
  | callPtr p op αs ops =>
      have ho : operandWithSymbolicIds ρ = id := funext (operandWithSymbolicIds_eq_self ρ)
      simp only [statementWithSymbolicIds, ho, List.map_id, id_eq]
  | switch p bs fallback =>
      have hb := checking_literalBranches_fixed ρ bs
        (fun a ha => h a (Finset.mem_union_left _ ha))
      have hf := checking_fallback_fixed ρ fallback
        (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [statementWithSymbolicIds, hb, hf]
  | «match» p bs =>
      simp only [statementWithSymbolicIds, checking_constructorBranches_fixed ρ bs h]
  | loop b => simp only [statementWithSymbolicIds, checking_block_fixed ρ b h]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem checking_block_fixed (ρ : SymbolicId → SymbolicId) (b : BC.Block)
    (h : ∀ a ∈ blockSymbolicIds b, ρ a = a) : blockWithSymbolicIds ρ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      have hs := checking_statement_fixed ρ s (fun a ha => h a (Finset.mem_union_left _ ha))
      have hb := checking_block_fixed ρ b (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [blockWithSymbolicIds, hs, hb]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem checking_literalBranches_fixed (ρ : SymbolicId → SymbolicId)
    (bs : BC.PartialMap BC.Literal.Val BC.Block)
    (h : ∀ a ∈ literalBranchSymbolicIds bs, ρ a = a) : literalBranchesWithSymbolicIds ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbolicIds] at h
      rw [literalBranchesWithSymbolicIds]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_constructorBranches_fixed (ρ : SymbolicId → SymbolicId)
    (bs : BC.PartialMap Nat BC.Block)
    (h : ∀ a ∈ constructorBranchSymbolicIds bs, ρ a = a) :
    constructorBranchesWithSymbolicIds ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbolicIds] at h
      rw [constructorBranchesWithSymbolicIds]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_fallback_fixed (ρ : SymbolicId → SymbolicId) (b : Option BC.Block)
    (h : ∀ a ∈ fallbackSymbolicIds b, ρ a = a) : fallbackWithSymbolicIds ρ b = b := by
  cases b with
  | none => rfl
  | some b => simp only [fallbackWithSymbolicIds, checking_block_fixed ρ b h]
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing
end

end BorrowCheck.LLBCA.Call
