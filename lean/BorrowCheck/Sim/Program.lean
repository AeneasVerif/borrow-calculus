module

public import BorrowCheck.Sim.Wrapper
public import BorrowCheck.Sim.Extract
public import BorrowCheck.BC.Proofs.SubstId

@[expose] public section

namespace BorrowCheck.PL.Sim

/-- An operand giving a literal is matched by the PL operand, which yields the
    same literal. -/
theorem EvalOp.sim_lit {D : BC.DeclCtx} {S : State} {Ω Ω₀ : LLBC.Env} {op : BC.Operand}
    {lv : BC.Literal.Val} (hinv : SimInv D S Ω)
    (hop : LLBC.EvalOp D Ω op (.lit lv) Ω₀) : PL.EvalOp D S op (.lit lv) := by
  obtain ⟨tmp, htmp⟩ := fresh_string (opVars op)
  obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hop (m := 0) (VInv.init (tmp := tmp) hinv) htmp
  have hvl := hvi.rootLit
  subst hvl
  exact hev

end BorrowCheck.PL.Sim

namespace BorrowCheck.Sim

/-! ### From the wrapper call to program evaluation

The LLBC and PL calls instantiate the callee with
`σ = {f_d.lifetimes[i] ↦ α_i, f_d.typeVars[j] ↦ τ_j}`, which maps the lifetimes
`f_d` does not bind to `∅`: the wrapper call `x := f(v)` runs the body of `f`
with the lifetimes of its types erased, whereas `Program-Init` runs the body
itself. The LLBCα → LLBC simulation of a body is parametric in the LLBC code up
to lifetimes (`LLBCA.BlockCodeSimulation`), so the LLBCα run of the callee body
inside the wrapper call is simulated by an LLBC run of the body of `f` itself,
from the callee frame instantiated by the identity substitution; the LLBC → PL
simulation then gives the PL run of `Program-Init`. -/

open LLBCA in
/-- Reading into a literal only reaches the literal itself. -/
theorem read_lit {tag : Option (SymbolicId × Bool)} {lv : LLBCA.Literal} {P : PathElems}
    {r : Value} (h : Read (.lit tag lv) P r) : r = .lit tag lv := by
  cases P with
  | nil => exact Read.det h (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      simp [Value.childAt] at hc

open LLBCA in
/-- Place evaluation without projections from a literal stays at the literal. -/
theorem placeEval_lit_nil {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {tag : Option (SymbolicId × Bool)} {lv : LLBCA.Literal} {v' : Value} {k : Capa}
    (h : PlaceEval Γ Ω π (.lit tag lv) [] k v' π') : π' = π := by
  cases h with
  | base _ _ => rfl
  | ifThenElse hv _ => cases hv
  | derefBox hv _ _ => cases hv
  | derefMutBorrow hv _ _ _ => cases hv
  | derefMutBorrowDerefCapa hv _ _ _ _ => cases hv
  | derefPinnedMutBorrow hv _ _ _ => cases hv
  | enterSharedLoan hv _ _ => cases hv
  | enterVirtualMutLoan hv _ _ => cases hv
  | enterFakeMutLoan hv _ => cases hv
  | cyclicMutLoan hv _ _ => cases hv
  | enterVirtualBottom hv _ => cases hv
  | enterDeadMutBorrow hv _ => cases hv
  | enterDeadShrBorrow hv _ => cases hv
  | enterActivatedResBorrow hv _ => cases hv
  | cyclicResBorrow hv _ _ _ _ => cases hv
  | enterReservedLoan hv _ _ => cases hv
  | enterActivatedResLoan hv _ => cases hv
  | fieldTuple hv _ _ _ => cases hv
  | fieldAdt hv _ _ _ => cases hv
  | fieldVariants hv _ _ _ => cases hv

open LLBCA in
/-- `x ↦ v` surrounded by anonymous bindings resolves `x` to the position of `v`. -/
theorem single_findVarPos {pre post : List EnvElem} {x : String} {v : Value}
    {U : Finset BC.LftConstraint} (hpre : AllAnonA pre) :
    Env.findVarPos ⟨pre ++ .binding (.named x) v :: post, U⟩ x = some pre.length := by
  induction pre with
  | nil =>
      have h := Call.findVarPos_cons (.named x) v ⟨post, U⟩ x
      simpa using h
  | cons e pre ih =>
      obtain ⟨u, rfl⟩ := hpre e (List.mem_cons_self ..)
      have ih' := ih (fun e' he' => hpre e' (List.mem_cons_of_mem _ he'))
      have h := Call.findVarPos_cons .anon u ⟨pre ++ .binding (.named x) v :: post, U⟩ x
      simp only [List.cons_append] at h ⊢
      rw [h, ih']
      simp

open LLBCA in
/-- When the environment obtained by writing `v_out` at the variable `x` (without
    projections), pushed with an anonymous binding, is `x ↦ lit` surrounded by
    anonymous bindings, the written value is that literal. -/
theorem written_var_lit {Γ : BC.LftCtx} {Ω₄ Ω₅ : Env} {π : Path}
    {v_dest v_out : Value} {tag : Option (SymbolicId × Bool)} {lv : LLBCA.Literal}
    {pre post : List EnvElem} {x : String}
    (hp : Place Γ Ω₄ ⟨x, []⟩ .mut v_dest π) (hw : EnvWrite Ω₄ π v_out Ω₅)
    (he : (Ω₅.pushAnon v_dest).elems = pre ++ .binding (.named x) (.lit tag lv) :: post)
    (hpre : AllAnonA pre) : v_out = .lit tag lv := by
  obtain ⟨hi, hl, hpe⟩ := hp
  rename_i i v₀
  obtain ⟨hl', hW, hΩ₅⟩ := hw
  rename_i v₁ v'
  subst hΩ₅
  have hfind : (Env.mk (.binding .anon v_dest ::
      (Ω₄.update π.pos v').elems) (Ω₄.update π.pos v').upConstraints).findVarPos x =
      some (i + 1) := by
    rw [Call.findVarPos_cons, Call.findVarPos_update, hi]
    simp
  have he' : Env.mk (.binding .anon v_dest :: (Ω₄.update π.pos v').elems)
      (Ω₄.update π.pos v').upConstraints =
      ⟨pre ++ .binding (.named x) (.lit tag lv) :: post, (Ω₄.update π.pos v').upConstraints⟩ := by
    rw [← he]
    rfl
  rw [he', single_findVarPos hpre] at hfind
  have hlen : pre.length = i + 1 := Option.some.inj hfind
  have hv := single_lookup (post := post) (x := x) (v := .lit tag lv)
    (U := (Ω₄.update π.pos v').upConstraints) hpre
  rw [← he', hlen] at hv
  have hv' : (Ω₄.update π.pos v').lookup i = some (.lit tag lv) := by
    simpa [Env.lookup, Env.bindings] using hv
  by_cases hpos : π.pos = i
  · rw [← hpos, Env.lookup_update_self hl'] at hv'
    cases hv'
    exact read_lit (Write.readback hW)
  · rw [Env.lookup_update_ne hpos, hl] at hv'
    cases hv'
    exact absurd (by rw [placeEval_lit_nil hpe]) hpos


/-- The callee body of the LLBCα wrapper call is simulated by an LLBC run of the
    body of `f` itself, from the callee frame of `Program-Init`. -/
theorem callee_program_init {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    {v_u32 : UInt32} {n m : Nat} {σ : BC.RenSubst} {Γ₁ : BC.LftCtx} {Ω_e : LLBCA.Env}
    {τs : List BC.Ty} {ops : List BC.Operand}
    {Ωs : Nat → LLBCA.Env} {υs : Nat → LLBCA.Value} {o_b : LLBCA.Outcome}
    (hopsEq : ops = [.lit (.int .u32 v_u32.toBitVec)])
    (hτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Ty.WellFormed D LLBCA.TyVarCtx.empty.toBC τ)
    (hm : m = ops.length) (hi : m = f_d.inputs.length)
    (hst : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hz : Ωs 0 = wrapperLLBCAEnv)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      LLBCA.EvalOp D LLBCA.TyVarCtx.empty BC.LftCtx.empty
        (LLBCA.Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (LLBCA.Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hinputs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      LLBCA.HasType D LLBCA.TyVarCtx.empty BC.LftCtx.empty ∅ (υs k) (τ.subst σ))
    (hΓ : Γ₁ = BC.LftCtx.empty.freeze)
    (hsub : LLBCA.EnvSubtype D LLBCA.TyVarCtx.empty Γ₁
      ((LLBCA.FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) Ω_e)
    (hbody : LLBCA.EvalBlock D LLBCA.TyVarCtx.empty Γ₁ Ω_e n
      (BC.Block.subst σ f_d.body) o_b) :
    ∃ S'_e Ω_init_l o_b_l, PL.ProgramInit D f v_u32 S'_e f_d.body ∧
      LLBC.EvalBlock D Ω_init_l n f_d.body o_b_l ∧
      LLBCA.OutcomeToLLBC D LLBCA.TyVarCtx.empty o_b o_b_l ∧
      o_b.ExecutionState D LLBCA.TyVarCtx.empty ∧
      PL.Sim.SimInv D (S'_e.attach wrapperBlock wrapperBlockValue wrapperVar) Ω_init_l ∧
      PL.Detached wrapperBlock S'_e ∧ PL.EnvElem.frame ∈ S'_e.env := by
  obtain ⟨hinvL, henvL⟩ := wrapper_llbc_inv hD
  have hs := LLBCA.ExecutionState.of_simInv hinvL
  have hwf : f_d.WellFormed D := hD.funDecl hf
  -- the LLBC instantiation of the callee by the identity
  have hcode : LLBCA.Program.eraseBlock (BC.Block.subst LLBCA.TyVarCtx.empty.layoutSubst
        (BC.Block.subst (σ : BC.Subst) f_d.body)) =
      LLBCA.Program.eraseBlock (BC.Block.subst ⟨some, BC.Ty.var⟩ f_d.body) := by
    apply LLBCA.Program.observe_block
    intro a ha
    have hmem := List.mem_toFinset.mp (BC.FunDecl.WellFormed.bodyTypeVars hwf ha)
    rw [hty] at hmem
    cases hmem
  have htypes : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      BC.Compat D ((τ.subst σ).subst LLBCA.TyVarCtx.empty.layoutSubst)
        (τ.subst ⟨some, BC.Ty.var⟩) := by
    intro τ hτ'
    have ht := LLBCA.Call.declared_types_subst_wellFormedLayout hD hwf hτ hst
      (fun τ hτ => (hwargs τ hτ).toLayout) τ hτ'
    apply LLBCA.Program.value_compat_of_erasureLayout hD (hs.1.tyVarsWf.layout_typeLayout hD ht)
    apply LLBCA.Program.observe_value
    intro a ha
    have hmem := List.mem_toFinset.mp (LLBCA.Program.declared_type_scope hwf τ hτ' ha)
    rw [hty] at hmem
    cases hmem
  obtain ⟨ws, Ω_m_l, o_b_l, hlength, hop_l, hinputCompat, hbody_l, hrel, hstate⟩ :=
    LLBCA.Call.initialized_body_inst (ρ := ⟨some, BC.Ty.var⟩)
      (ops_l := ops.map (BC.Operand.subst LLBCA.TyVarCtx.empty.layoutSubst))
      hf hτ hwargs hm hi hst hz hops hinputs hΓ hsub hbody (fun h => h.simulation_with_code)
      htypes hcode rfl hs henvL
  obtain ⟨S_e, vs_l, hops_l, hinputs_l, hev, -, hal, hinv_e⟩ :=
    PL.Sim.CallInit.simInst (S := wrapperState) wrapper_pl_inv hop_l (.refl rfl) hlength
      hinputCompat
  subst hopsEq
  have hv0 : vs_l = [.lit (.int .u32 v_u32.toBitVec)] := by
    rw [hin] at hinputs_l
    match vs_l, hinputs_l with
    | [w], _ =>
      have h0 := hev 0 (by simp)
      cases h0 with
      | literal hop hv =>
        simp only [List.map_cons, List.map_nil, BC.Operand.subst, List.getElem_cons_zero,
          BC.Operand.lit.injEq] at hop hv
        subst hop
        simp only [hv]
      | move hop => simp [BC.Operand.subst] at hop
      | copy hop => simp [BC.Operand.subst] at hop
      | tuple hop => simp [BC.Operand.subst] at hop
      | cons hop => simp [BC.Operand.subst] at hop
  subst hv0
  simp only [BC.Ty.subst_id, hin, hout, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append] at hal
  rw [wrapperState_eq] at hal
  have hv : ∀ p ∈ ((BC.outVar, PL.Value.bot (.lit (.int .u32))) ::
      (x_input, PL.Value.lit (.int .u32 v_u32.toBitVec)) ::
        f_d.locals.map (fun p => (p.1, PL.Value.bot p.2))).reverse,
      wrapperBlock ∉ p.2.ids := by
    intro p hp
    simp only [List.mem_reverse, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨q, _, rfl⟩
    · simp [PL.Value.ids]
    · simp [PL.Value.ids]
    · simp [PL.Value.ids]
  obtain ⟨S'_e, halloc', hSe, hd, hfr⟩ := PL.AllocFrame.erase hal detached_empty hv
  rw [BC.Block.subst_id] at hbody_l
  refine ⟨S'_e, _, o_b_l, .init hf hlft hty hin hout rfl rfl halloc' rfl, hbody_l, hrel, hstate,
    ?_, hd, hfr⟩
  rw [← hSe]
  exact hinv_e

/-- **Program evaluation**: at every fuel, the program `f(v_u32)` has an
    evaluation. -/
theorem program_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v_u32 : UInt32) (n : Nat) :
    ∃ o_p, PL.EvalProgram D n f v_u32 o_p := by
  obtain ⟨out, hevalA, hfinal⟩ := wrapper_llbca_eval hD hbchk hf hlft hty hin hout v_u32 (n + 1)
  cases hevalA with
  | abort hs => cases hs
  | nop hs => cases hs
  | «return» hs => cases hs
  | «break» hs => cases hs
  | «continue» hs => cases hs
  | assign hs => cases hs
  | assignAbort hs => cases hs
  | free hs => cases hs
  | switchBranch hs => cases hs
  | switchFallback hs => cases hs
  | «match» hs => cases hs
  | matchVariants hs => cases hs
  | loopOutOfFuel hs => cases hs
  | loopContinue hs => cases hs
  | loopExit hs => cases hs
  | callOutOfFuel _ hn => cases hn
  | callPtrOutOfFuel hs => cases hs
  | callPtrBodyReturn hs => cases hs
  | callPtrBodyStop hs => cases hs
  | switchSymbolic hs => cases hs
  | callBodyReturn hs hn hd hα hτ hwargs hm hi hσ hsl hst hz hops hinputs hfresh hΓ hsub hframe
      hbody hΓlive hΓfrz hΓmono hΓout hp hsubout hwout hoverFrame hmove hdrop hpop hpDest hcDest
      hfDest hOverwriteDest hwDest hfinal' ho =>
    simp only [wrapperStmt, BC.Statement.call.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    obtain rfl : n = _ := Nat.succ.inj hn
    obtain rfl := hf.unique hd
    subst hσ
    obtain ⟨S'_e, Ω_init_l, o_b_l, hpi, hbody_l, hrel, hstate, hinv_e, hdet, hfr⟩ :=
      callee_program_init (σ := ⟨_, _⟩) hD hf hlft hty hin hout rfl hτ hwargs hm hi hst hz hops
        hinputs hΓ hsub hbody
    obtain ⟨Ω_b_l, rfl, hEnv_b⟩ := hrel.state_inv
    simp only [LLBCA.Outcome.ExecutionState] at hstate
    obtain ⟨Ω_p_l, hprepare, hEnv_p, hstate_p⟩ :=
      hsubout.mutable_write_transfer (LLBCA.TyVarCtx.WellFormed.empty D _) hp hwout hstate hEnv_b
    have hbody_p := hbody_l.reorg_suffix .return Ω_b_l Ω_p_l rfl hprepare
    obtain ⟨w_out, Ω_m_l, hmove_l, hOut, -⟩ := LLBCA.EvalOp.toLLBC hstate_p hEnv_p hmove
    simp only [BC.Operand.subst] at hmove_l
    obtain ⟨pre', post', tag, k, he, hpre', -⟩ := hfinal _ _ ho
    rw [hfinal'] at he
    have hlit := written_var_lit hpDest hwDest he hpre'
    subst hlit
    have hw := toLLBC_lit_inv hOut
    subst hw
    obtain ⟨o_P, hblockP, houtP⟩ := PL.Sim.EvalBlock.simulation hinv_e hbody_p
    obtain ⟨S₁, rfl, hinv₁⟩ := houtP
    have hmoveP := PL.Sim.EvalOp.sim_lit hinv₁ hmove_l
    obtain ⟨o', hbody', hrelE⟩ := PL.EvalBlock.erase hblockP hdet hfr
    obtain ⟨S'₁, rfl, rfl, hd₁, hf₁⟩ := hrelE
    have hmove' := PL.EvalOp.erase hmoveP hd₁ hf₁
    exact ⟨.value (UInt32.ofBitVec k), .return hpi hbody' hmove' rfl⟩
  | callBodyStop hs hn hd hα hτ hwargs hm hi hσ hsl hst hz hops hinputs hfresh hΓ hsub hframe
      hbody hstop =>
    simp only [wrapperStmt, BC.Statement.call.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    obtain rfl : n = _ := Nat.succ.inj hn
    obtain rfl := hf.unique hd
    subst hσ
    obtain ⟨S'_e, Ω_init_l, o_b_l, hpi, hbody_l, hrel, -, hinv_e, hdet, hfr⟩ :=
      callee_program_init (σ := ⟨_, _⟩) hD hf hlft hty hin hout rfl hτ hwargs hm hi hst hz hops
        hinputs hΓ hsub hbody
    obtain ⟨o_P, hblockP, houtP⟩ := PL.Sim.EvalBlock.simulation hinv_e hbody_l
    obtain ⟨o', hbody', hrelE⟩ := PL.EvalBlock.erase hblockP hdet hfr
    rcases hstop with hab | hoof
    · cases hrel with
      | abort _ hl =>
          subst hl
          subst houtP
          exact ⟨_, .stop hpi hbody' (Or.inl hrelE) rfl⟩
      | outOfFuel ho _ => cases hab.symm.trans ho
      | state ho _ _ => cases hab.symm.trans ho
    · cases hrel with
      | abort ho _ => cases hoof.symm.trans ho
      | outOfFuel _ hl =>
          subst hl
          subst houtP
          exact ⟨_, .stop hpi hbody' (Or.inr hrelE) rfl⟩
      | state ho _ _ => cases hoof.symm.trans ho

end BorrowCheck.Sim

end
