module

public import BorrowCheck.Sim.WrapperDefs
public import BorrowCheck.PL.Proofs.Erasure
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PLEnv
public import BorrowCheck.PL.EvalProgram
public import BorrowCheck.BC.Proofs.SubstId

@[expose] public section

namespace BorrowCheck.Sim

/-! ### From the wrapper call to program evaluation -/

/-- The wrapper state is the empty state with the outer binding `x ↦ b₀`. -/
theorem wrapperState_eq :
    wrapperState = (⟨∅, []⟩ : PL.State).attach wrapperBlock wrapperBlockValue wrapperVar :=
  rfl

theorem detached_empty : PL.Detached wrapperBlock ⟨∅, []⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PL.Heap.dom]
  · intro id_block v h
    simp [PL.Heap.lookup] at h
  · intro y h
    cases h

/-- Initializing the wrapper call of a function of type `fn(u32) -> u32` is
    `Program-Init` from the empty state, with the outer binding attached. -/
theorem CallInit.toProgramInit {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} {v_u32 : UInt32} {S_e : PL.State} {b : BC.Block}
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (h : PL.CallInit D wrapperState f [] [] [.lit (.int .u32 v_u32.toBitVec)] S_e b) :
    ∃ S'_e, PL.ProgramInit D f v_u32 S'_e b ∧
      S_e = S'_e.attach wrapperBlock wrapperBlockValue wrapperVar ∧
      PL.Detached wrapperBlock S'_e ∧ PL.EnvElem.frame ∈ S'_e.env := by
  cases h with
  | init hf' hinputs hlocals hαs hτs hops hvs heval hσ hcompat hvars halloc hb =>
    rename_i f_d' inputs locals vs σ vars
    obtain rfl := hf.unique hf'
    subst hinputs hlocals hσ hb hvars
    simp only [BC.FunDecl.substParams, hlft, hty, List.map_nil, BC.Subst.ofParams_nil] at halloc ⊢
    have hv0 : vs = [.lit (.int .u32 v_u32.toBitVec)] := by
      rw [hin] at hvs
      match vs, hvs with
      | [w], _ =>
        have h0 := heval 0 (by simp)
        cases h0 with
        | lit hop hv =>
          simp only [List.getElem_cons_zero, BC.Operand.lit.injEq] at hop hv
          subst hop
          simp only [hv]
        | move hop => simp at hop
        | copy hop => simp at hop
        | tuple hop => simp at hop
        | cons hop => simp at hop
    subst hv0
    rw [BC.Block.subst_id]
    simp only [BC.Value.subst_id, hin, hout, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at halloc
    rw [wrapperState_eq] at halloc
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
    obtain ⟨S'_e, halloc', hSe, hd, hfr⟩ := PL.AllocFrame.erase halloc detached_empty hv
    exact ⟨S'_e, .init hf hlft hty hin hout rfl rfl halloc' rfl, hSe, hd, hfr⟩

/-- The value written into `x` by a returning wrapper call is the value moved
    out of the callee's output variable. -/
theorem wrapper_return_value {D : BC.DeclCtx} {S'_e S'₁ S₂ S₃ : PL.State}
    {v_out v_dest : PL.Value} {π : PL.Path} {k : UInt32}
    (henv_e : ∃ bs : PL.Env, (∀ e ∈ bs, e ≠ .frame) ∧ S'_e.env = bs ++ [.frame])
    (henv₁ : S'₁.env = S'_e.env)
    (hpop : PL.PopFrame (S'₁.attach wrapperBlock wrapperBlockValue wrapperVar) S₂)
    (hplace : PL.Place D S₂ ⟨wrapperVar, []⟩ v_dest π)
    (hwrite : PL.StateWrite D S₂ π v_out S₃)
    (hread : PL.StateRead S₃ ⟨wrapperBlock, []⟩ (.lit (.int .u32 k.toBitVec))) :
    v_out = .lit (.int .u32 k.toBitVec) := by
  obtain ⟨bs, hbs, he⟩ := henv_e
  have henv₂ : S₂.env = [.binding wrapperVar wrapperBlock] :=
    PL.Sim.PopFrame.env hpop bs [.binding wrapperVar wrapperBlock]
      (by simp only [PL.State.attach_env, henv₁, he, List.append_assoc, List.cons_append,
        List.nil_append]) hbs
  have hπ : π = ⟨wrapperBlock, []⟩ := by
    cases hplace with
    | base hlookup _ hpe =>
      rw [henv₂] at hlookup
      simp only [PL.Env.lookup, if_true, Option.some.injEq] at hlookup
      subst hlookup
      cases hpe with
      | base _ _ hπ' => exact hπ'
      | deref _ hP => cases hP
      | fieldTuple _ _ hP => cases hP
      | fieldAdt _ _ hP => cases hP
  subst hπ
  obtain ⟨hhw, _⟩ := hwrite
  cases hhw with
  | base hπ' _ hw hH' =>
    cases hπ'
    cases hw with
    | empty _ hv' =>
      subst hv'
      cases hread with
      | base hπ'' hl hr =>
        cases hπ''
        rw [hH', PL.Heap.lookup, PL.Heap.update, Finmap.lookup_insert] at hl
        cases hl
        cases hr with
        | empty _ hw' => exact hw'.symm
        | fieldTuple _ _ hP => cases hP
        | fieldAdt _ _ hP => cases hP
    | fieldTuple _ _ hP => cases hP
    | fieldAdt _ _ hP => cases hP

/-- **From the wrapper call to program evaluation**: a PL wrapper call at fuel
    `n + 1` that aborts, runs out of fuel, or writes a `u32` literal into `x`
    yields an evaluation of the program `f(v_u32)` from the empty state at
    fuel `n`. -/
theorem program_of_wrapper {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} {v_u32 : UInt32} {n : Nat} {o_l : PL.Outcome}
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (he : PL.EvalStmt D wrapperState (n + 1) (wrapperStmt f v_u32) o_l)
    (ho : o_l = .abort ∨ o_l = .outOfFuel ∨
      ∃ (S₃ : PL.State) (k : UInt32), o_l = .state .unit S₃ ∧
        PL.StateRead S₃ ⟨wrapperBlock, []⟩ (.lit (.int .u32 k.toBitVec))) :
    ∃ o_p, PL.EvalProgram D n f v_u32 o_p := by
  cases he with
  | abort hs => cases hs
  | «return» hs => cases hs
  | «break» hs => cases hs
  | «continue» hs => cases hs
  | assign hs => cases hs
  | assignAbort hs => cases hs
  | free hs => cases hs
  | nop hs => cases hs
  | switchBranch hs => cases hs
  | switchFallback hs => cases hs
  | «match» hs => cases hs
  | loopOutOfFuel hs => cases hs
  | loopExit hs => cases hs
  | loopContinue hs => cases hs
  | callPtrOutOfFuel hs => cases hs
  | callPtrBodyReturn hs => cases hs
  | callPtrBodyStop hs => cases hs
  | callOutOfFuel _ hn => cases hn
  | callBodyReturn hs hn hinit hbody hmove hpop hplace _ hwrite ho_l =>
    simp only [wrapperStmt, BC.Statement.call.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    obtain rfl : n = _ := Nat.succ.inj hn
    obtain ⟨S'_e, hpi, rfl, hd, hfr⟩ := CallInit.toProgramInit hf hlft hty hin hout hinit
    obtain ⟨o', hbody', hrel⟩ := PL.EvalBlock.erase hbody hd hfr
    obtain ⟨S'₁, rfl, rfl, hd₁, hf₁⟩ := hrel
    have hmove' := PL.EvalOp.erase hmove hd₁ hf₁
    have henv_e : ∃ bs : PL.Env, (∀ e ∈ bs, e ≠ .frame) ∧ S'_e.env = bs ++ [.frame] := by
      cases hpi with
      | init _ _ _ _ _ _ _ halloc _ =>
        obtain ⟨bs, hbs, he⟩ := PL.Sim.AllocFrame.env halloc
        exact ⟨bs, hbs, he⟩
    have henv₁ := PL.Sim.EvalBlock.env_eq hbody' .return S'₁ rfl
    rcases ho with ho | ho | ⟨S₃, k, ho, hread⟩
    · rw [ho_l] at ho
      cases ho
    · rw [ho_l] at ho
      cases ho
    · rw [ho_l] at ho
      cases ho
      have hv := wrapper_return_value henv_e henv₁ hpop hplace hwrite hread
      subst hv
      exact ⟨.value k, .return hpi hbody' hmove' rfl⟩
  | callBodyStop hs hn hinit hbody hstop =>
    simp only [wrapperStmt, BC.Statement.call.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    obtain rfl : n = _ := Nat.succ.inj hn
    obtain ⟨S'_e, hpi, rfl, hd, hfr⟩ := CallInit.toProgramInit hf hlft hty hin hout hinit
    obtain ⟨o', hbody', hrel⟩ := PL.EvalBlock.erase hbody hd hfr
    rcases hstop with rfl | rfl
    · exact ⟨_, .stop hpi hbody' (Or.inl hrel) rfl⟩
    · exact ⟨_, .stop hpi hbody' (Or.inr hrel) rfl⟩

end BorrowCheck.Sim

end
