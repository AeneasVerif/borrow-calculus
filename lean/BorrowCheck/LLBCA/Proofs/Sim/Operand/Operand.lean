module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.BC.Proofs.ScalarView
public import BorrowCheck.BC.Proofs.SymbolsAccess
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SymbolsMoveable
public import BorrowCheck.LLBCA.Proofs.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Realization
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem List.mem_of_mem_set_named
    {bindings : List (Binder × Value)}
    {i : Nat} {b b' : Binder} {old new v' : Value}
    {x : String}
    (hget : bindings[i]? = some (b, old))
    (hb : b = .named x)
    (hmem : (b', v') ∈ bindings.set i (b, new))
    (hanon : b' = .anon) :
    (b', v') ∈ bindings := by
  induction bindings generalizing i with
  | nil => simp at hget
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst head
          simp only [List.set_cons_zero,
            List.mem_cons] at hmem ⊢
          rcases hmem with heq | hmem
          · injection heq with hb'
            have hbad : (.anon : Binder) = .named x :=
              hanon.symm.trans (hb'.trans hb)
            cases hbad
          · exact Or.inr hmem
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ,
            List.mem_cons] at hmem ⊢
          rcases hmem with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (ih hget hmem)

theorem Env.AnonDroppable.write_place {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
  have hfindOut := hpl.findVarPos_of_closed hclosed
  cases hpl with
  | @base pos v_root hfind hlook hpe =>
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          have hpos : π.pos = pos := Option.some.inj (hfindOut.symm.trans hfind)
          rw [hpos]
          obtain ⟨⟨b, old⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hb : b = .named p.var := by
            have hf := hfind
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hf
            obtain ⟨hlt, hp, _⟩ := hf
            have hget_c : Ω.curFrame.bindings[pos]? = some (b, old) := by
              rw [Env.curFrame_bindings_getElem? hlt]
              exact hget
            have hentry := Option.some.inj
              ((List.getElem?_eq_getElem hlt).symm.trans hget_c)
            rw [hentry] at hp
            simpa using hp
          intro b' v' hmem hanon
          apply hdrop
          · rw [Env.bindings_update Ω pos out hget] at hmem
            exact List.mem_of_mem_set_named
              hget hb hmem hanon
          · exact hanon

/-- **The *outer frames are frozen* invariant survives a write through a place.**

    A place evaluated from a source-level variable resolves its base with
    `Env.findVarPos`, which stops at the first `Frame` (`Place-Base`,
    `doc/Proofs/llbca.typ`, § Environments), so the written position addresses a
    binding of the current frame and the outer frames are left untouched. The
    frozen two-family cycle closure prevents mutable evaluation from escaping
    its root through either cyclic representation. -/
theorem Env.OuterFramesFrozen.write_place {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.OuterFramesFrozen Γ Ω' := by
  have hfindOut := hpl.findVarPos_of_closed hclosed
  cases hpl with
  | @base pos v_root hfind hlook hpe =>
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          have hpos : π.pos = pos := Option.some.inj (hfindOut.symm.trans hfind)
          rw [hpos]
          exact hfrozen.update_of_lt
            (Env.lt_curFrame_length_of_findVarPos hfind)

private theorem wf_consAnon_scalar {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {head : Value} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hscalar : (∃ lv, head = .lit none lv) ∨
      ∃ q lv ρ, head = .lit q lv ∧ EnvRead Ω ρ (.lit q lv)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon head Ω) := by
  have leaf : ∀ {Q r}, Read head Q r → r = head := by
    intro Q r hr
    cases Q with
    | nil => exact hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
        rcases hscalar with ⟨lv, rfl⟩ | ⟨s, lv, ρ, rfl, hs⟩
        · simp [Value.childAt] at hc
        · simp [Value.childAt] at hc
  have hlf : head.loans = [] := by
    rcases hscalar with ⟨lv, rfl⟩ | ⟨s, lv, ρ, rfl, hs⟩
    · rfl
    · rfl
  have hwt : Value.WellFormed D Δ Γ ∅ head := by
    rcases hscalar with ⟨lv, rfl⟩ | ⟨s, lv, ρ, rfl, hs⟩
    · trivial
    · trivial
  have hal : Value.AllValidLifetimes Γ head := by
    rcases hscalar with ⟨lv, rfl⟩ | ⟨s, lv, ρ, rfl, hs⟩
    · trivial
    · trivial
  have symbols : ∀ {Q s vis lv}, Read head Q (.lit (some (s, vis)) lv) →
      ∃ ρ, EnvRead Ω ρ (.lit (some (s, vis)) lv) := by
    intro Q s vis lv hr
    have he := leaf hr
    rcases hscalar with ⟨lv', hh⟩ | ⟨s', lv', ρ, hh, hs⟩
    · rw [hh] at he
      cases he
    · rw [hh] at he
      cases he
      exact ⟨ρ, hs⟩
  have conditionals : ∀ {Q s b v τ_i_0 τ}, Read head Q (.ifThenElse s b v τ_i_0 τ) →
      ∃ ρ v' τ'_i_0 τ', EnvRead Ω ρ (.ifThenElse s b v' τ'_i_0 τ') := by
    intro Q s b v τ_i_0 τ hr
    have he := leaf hr
    rcases hscalar with ⟨lv, hh⟩ | ⟨s, lv, ρ, hh, hs⟩
    · rw [hh] at he
      cases he
    · rw [hh] at he
      cases he

  exact wf_consAnon_loanFree hwf hlf hwt hal symbols conditionals

private theorem wf_consAnon_scalar_metadata {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {q q' : Option (SymbolicId × Bool)} {lv lv' : Literal}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω ρ (.lit q lv)) (hlit : lv'.lit = lv.lit)
    (hids : ∀ s vis, q' = some (s, vis) → ∃ vis', q = some (s, vis')) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.lit q' lv') Ω) := by
  have leaf : ∀ {P r}, Read (.lit q' lv') P r → r = .lit q' lv' := by
    intro P r h
    cases P with
    | nil => exact h.det (.base rfl rfl)
    | cons e P =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp h
        simp only [Value.childAt] at hc
        cases hc
  apply wf_consAnon_loanFree_literalValues (v0 := .lit q' lv') hwf rfl trivial trivial
  · intro P s vis actual h
    have he := leaf h
    have hq := (Value.lit.inj he).1.symm
    have hlv := (Value.lit.inj he).2
    obtain ⟨vis', hsource⟩ := hids s vis hq
    exact ⟨ρ, vis', lv, (congrArg Literal.lit hlv).trans hlit, hsource ▸ hr⟩
  · intro P s b v τ_i_0 τ h
    have he := leaf h
    cases he

theorem opLit_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val} (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = lv.toType := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  refine ⟨Ω, .lit none ⟨false, lv⟩, EvalOp.lit rfl rfl rfl, ?_, rfl,
    (by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.toType, BC.Ty.substSymbolicIds])⟩
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)
  · exact Env.ClosedCycles.consAnon (w := .lit none ⟨false, lv⟩) hclosed Value.ClosedCycles.lit

theorem opLit_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  simpa only [OpSimHeld, Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] using
    opLit_sim_held_of_namespace (lv := lv) id hinv

theorem opLiteralValue_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {lv : BC.Literal.Val} (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = .lit (.val lv) := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  refine ⟨Ω, .lit none ⟨true, lv⟩, EvalOp.literalValue rfl rfl rfl, ?_, rfl,
    (by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Ty.substSymbolicIds])⟩
  exact ⟨⟨by simpa [Env.consAnonList] using
    wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩), hanon, hfrozen⟩,
    hclosed.consAnon Value.ClosedCycles.lit,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit⟩

theorem opLiteralValue_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) (.lit (.val lv)) Ω.toBC := by
  simpa only [OpSimHeld, Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] using
    opLiteralValue_sim_held_of_namespace (lv := lv) id hinv

theorem opMove_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Ty}
    {π : BC.Path} {Ω_r' : BC.Env} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ π)
    (hmv : τ.Moveable D Δ.toBC)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ) Ω_r') :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.move p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ.substSymbolicIds ρ) π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hacc.substSymbolicIds ρ
  have hwr₀ : BC.Env.Write Ω.toBC π (.bot τ) (Ω_r'.substSymbolicIds ρ) := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] using hwr.substSymbolicIds ρ
  have hback : (τ.substSymbolicIds ρ).substSymbolicIds ν = τ :=
    (hacc₀.substSymbolicIds ν).det hacc
  have henvBack : (Ω_r'.substSymbolicIds ρ).substSymbolicIds ν = Ω_r' := by
    have hw : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ)
        ((Ω_r'.substSymbolicIds ρ).substSymbolicIds ν) := by
      simpa only [Env.toBCWithSymbolicIds, BC.Ty.substSymbolicIds] using hwr₀.substSymbolicIds ν
    exact hw.det hwr
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_held_supported hwf hclosed.tail_consAnonList hacc₀
  have hpl := place_mut_lift (held := held) hpl_base
  have hwf_v : v.WellFormed D Δ Γ ∅ true :=
    place_wellFormed (hD := hwf.declsWf) hwf.bindingsWf hclosed hpl
  have htoν : v.toBCWithSymbolicIds ν = τ := by
    simpa only [Value.toBCWithSymbolicIds, hto] using hback
  have hwτ : τ.WellFormed D Δ.toBC := by
    rw [← htoν]
    simpa only [Value.toBCWithSymbolicIds] using
      (hwf_v.weak hwf.declsWf).toBCWF.substSymbolicIds ν
  have hcompat : BC.Compat D v.toBC τ := by
    simpa only [← htoν, Value.toBCWithSymbolicIds] using hwf_v.toBC.compat_substSymbolicIds
      (BC.Ty.ClosedIn.toLCv (hwf_v.weak hwf.declsWf).toBC_closed) ν
  have hmv_v : Moveable D Δ (Env.consAnonList held Ω) v :=
    toBC_moveable hwf hwf.tyVarsWf.move hclosed (place_outsideCycleContent hclosed hpl)
      (place_envRead hpl) hwf_v hal hto
      ((τ.isMoveable_substSymbolicIds ρ).mpr hmv)
  obtain ⟨Ω_full', hwl⟩ :=
    writeExists_of_place hpl (.bot none τ)
  obtain ⟨Ω', hΩ', hwl_base⟩ := envWrite_consAnonList_inv hwl
  subst hΩ'
  have hacc_full :
      BC.Env.PlaceProj Γ (Env.consAnonList held Ω).toBC
        p .mut (τ.substSymbolicIds ρ) ⟨i_r, Pi⟩ := by
    simpa using hacc₀
  have hwr_full :
      BC.Env.Write (Env.consAnonList held Ω).toBC
        ⟨i_r, Pi⟩ (.bot τ) (Ω_r'.substSymbolicIds ρ) := by
    simpa using hwr₀
  have hto_env :=
    envWrite_toBC hpl hacc_full hwl hwr_full (by simp only [Value.toBC])
      hclosed (hmut.consAnonList (held := held)) (hup.consAnonList (held := held))
  refine ⟨Ω', v,
    EvalOp.move rfl hpl hmv_v hcompat hwl, ?_, ?_, htoν⟩
  · refine ⟨⟨wf_move_relocate hwf rfl hcompat.symm hwτ hwl
      (Env.UnfoldedPath.consAnonList (held := held) hup)
      (hmut.consAnonList (held := held)) (BC.PathElems.bot_not_mem_toLLBCA Pi),
      hanon.write_place hpl_base hclosed.tail_consAnonList hwl_base,
      hfrozen.write_place hpl_base hclosed.tail_consAnonList hwl_base⟩, ?_,
      hacyc.move_relocate (hmut.consAnonList (held := held)) hwl⟩
    exact Env.ClosedCycles.movePlace hclosed hpl hwl
      (Value.ClosedCycles.bot (by simp))
  · change Ω'.toBC.substSymbolicIds ν = Ω_r'
    have hto_env₀ : Ω'.toBC = Ω_r'.substSymbolicIds ρ := by
      simpa using hto_env
    rw [hto_env₀, henvBack]

theorem opMove_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Ty}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    (hmv : τ.Moveable D Δ.toBC)
    (hwr : BC.Env.Write Ω.toBC π (.bot τ) Ω_r') :
    OpSimHeld D Δ Γ held Ω (.move p) τ Ω_r' := by
  have haccν : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds id) p .mut τ π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id] using hacc
  have hwrν : BC.Env.Write (Ω.toBCWithSymbolicIds id) π (.bot τ) Ω_r' := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id] using hwr
  simpa only [OpSimHeld, Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] using
    opMove_sim_held_of_namespace Function.injective_id hinv haccν hmv hwrν

private theorem consAnon_shrBorrow_read
    {Ω : Env} {head r : Value} {π : Path}
    (hread : EnvRead (Env.consAnon head Ω) π r) :
    (π.pos = 0 ∧ Read head π.projs r) ∨
    ∃ ρ : Path,
      π = ⟨ρ.pos + 1, ρ.projs⟩ ∧ EnvRead Ω ρ r := by
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      exact Or.inl ⟨rfl, hread⟩
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact Or.inr ⟨⟨i, Q⟩, rfl, hread⟩

/-- A shared borrow is a *leaf*: no path projection enters it, so the only value
    read from one is the borrow itself. Used to discharge the head branch of
    every `Env.WellFormed` obligation of `wf_consAnon_shrBorrow_existing`. -/
private theorem read_shrBorrow_self {v u : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    {Q : PathElems}
    (hv : v = .shrBorrow ℓ α₀ τ₀ α τ)
    (hread : Read v Q u) :
    u = .shrBorrow ℓ α₀ τ₀ α τ := by
  subst hv
  cases hread with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | base _ hu => exact hu
  | var hu _ _ => simp at hu
  | derefBox hu _ _ => simp at hu
  | derefMutBorrow hu _ _ => simp at hu
  | cyclicMutBorrow hu _ _ => simp at hu
  | virtualMutLoan hu _ _ => simp at hu
  | fakeMutLoan hu _ _ => simp at hu
  | bot hu _ _ => simp at hu
  | deadMutBorrow hu _ _ | deadShrBorrow hu _ _ => simp at hu
  | shrLoan hu _ _ => simp at hu
  | fieldTuple hu _ _ _ => simp at hu
  | fieldAdt hu _ _ _ => simp at hu
  | fieldVariants hu _ _ _ => simp at hu

theorem wf_consAnon_shrBorrow_existing {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwt : Value.WellFormed D Δ Γ ∅
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hal : Value.AllValidLifetimes Γ
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hmatch : ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime)
      (v_l : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      SharedSubtypeVT D Δ Γ v_l τ₀) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.shrBorrow ℓ α₀ τ₀ α τ) Ω) := by
  let head := Value.shrBorrow ℓ α₀ τ₀ α τ
  have backNotHead : ∀ {π r}, r ≠ head →
      EnvRead (Env.consAnon head Ω) π r → ∃ ρ, EnvRead Ω ρ r := by
    intro π r hn hr
    rcases consAnon_shrBorrow_read hr with hzero | ⟨ρ, _, hs⟩
    · exact (hn (read_shrBorrow_self rfl hzero.2)).elim
    · exact ⟨ρ, hs⟩
  have hreserved : (Env.consAnon head Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π v hid hr
      rcases consAnon_shrBorrow_read hr with hzero | ⟨ρ, hp, hsource⟩
      · have he := read_shrBorrow_self rfl hzero.2
        rw [he] at hid
        simp [Value.loanId, Value.mutBorrowId] at hid
      · exact ⟨ρ, hsource⟩
    · intro π v hid hr
      exact ⟨⟨π.pos + 1, π.projs⟩, (consAnon_envRead_succ (v := head)).mpr hr⟩
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, hs⟩ := backNotHead (by simp [head]) hr
      obtain ⟨ρ', hs'⟩ := backNotHead (by simp [head]) hr'
      exact hwf.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, hs⟩ := backNotHead (by simp [head]) hr
      obtain ⟨ρ', hs'⟩ := backNotHead (by simp [head]) hr'
      exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, hs⟩ := backNotHead (by simp [head]) hr
      obtain ⟨ρ', hs'⟩ := backNotHead (by simp [head]) hr'
      exact hwf.conditionalAgreement hs hs'
    allLive := ?_
  }
  · intro binding hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwt
    · exact hwf.bindingsWf binding hmem
  · intro π_l vis k α_l₀ α_l τ_f τs hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_l
      obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
          hborrow, hrelated⟩ :=
        hwf.mlToMb hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩,
        α_b₀, α_b, τ_p_0, τ_p, v_cur,
        (consAnon_envRead_succ (v := head)).mpr hborrow,
        hrelated⟩
  · intro π_b k α_b₀ α_b τ_p_0 τ_p v_cur hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_b
      obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
          hloan, hrelated⟩ :=
        hwf.mbToMl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
        vis, α_l₀, α_l, τ_f, τs,
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hrelated⟩
  · intro π_l vis k A α τ_f τs hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_l
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ :=
        hwf.cmlToCmb hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
        (consAnon_envRead_succ (v := head)).mpr hborrow, htype⟩
  · intro π_b k A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_b
      obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ :=
        hwf.cmbToCml hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, vis, α, τ_f, τs,
        (consAnon_envRead_succ (v := head)).mpr hloan, htype⟩
  · intro π π' k u u' hread hread' hid hid'
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · rw [read_shrBorrow_self rfl hzero.2] at hid
      simp [Value.loanId] at hid
    · rcases consAnon_shrBorrow_read hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · rw [read_shrBorrow_self rfl hzero'.2] at hid'
        simp [Value.loanId] at hid'
      · subst π
        subst π'
        have heq := hwf.loanUnique hsource hsource' hid hid'
        subst ρ'
        rfl
  · intro π π' k u u' hread hread' hid hid'
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · rw [read_shrBorrow_self rfl hzero.2] at hid
      simp [Value.mutBorrowId] at hid
    · rcases consAnon_shrBorrow_read hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · rw [read_shrBorrow_self rfl hzero'.2] at hid'
        simp [Value.mutBorrowId] at hid'
      · subst π
        subst π'
        have heq := hwf.borrowUnique hsource hsource' hid hid'
        subst ρ'
        rfl
  · intro π_b k β₀ σ₀ β σ hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 with
      | ifThenElse hv => cases hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
      | base hQ hvalue =>
          injection hvalue with hk hβ₀ hσ₀ hβ hσ
          subst_vars
          obtain ⟨π_l, visL, γ, v_l, hloan, hle, hshared⟩ := hmatch
          exact ⟨⟨π_l.pos + 1, π_l.projs⟩, visL, γ, v_l,
            (consAnon_envRead_succ
              (v := Value.shrBorrow k β₀ σ₀ β σ)).mpr hloan,
            hle, hshared⟩
      | var hv _ _ => simp at hv
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | fieldAdt hv _ _ _ => simp at hv
      | fieldVariants hv _ _ _ => simp at hv
    · subst π_b
      obtain ⟨π_l, visL, γ, v_l, hloan, hle, hshared⟩ :=
        hwf.sbToSl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, visL, γ, v_l,
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hle, hshared⟩
  · intro binding hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hal
    · exact hwf.allLive binding hmem

/-- A copied value never contains a cyclic mutable loan: `Copy` only ever builds
    literal/symbolic leaves, type-variable wrappers, shared borrows, tuples and
    conditionals with copied actual children, none of which
    is (or contains) a `CML`. This is what keeps the `Env.ClosedCycles`
    bookkeeping of `Value.exactCopy` / `Value.sharedCopy` trivial when a partial
    tuple of copies is pushed onto the environment. -/
theorem Copy.noCyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      ¬ Read v' Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q vis ℓ A α τ_f τs hr
      cases hr with
      | base hp he => cases he
      | ifThenElse hv hp hi => cases hv; exact ih hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv
        | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | adt _ hv' hlen _ _ _ _ _ _ ih =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldAdt _ _ υ_f _ _ _ _ _ υs' f _ _ hv hlookup hQ hinner =>
          injection hv with _ _ _ _ _ hυs
          subst hυs
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih f (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldVariants _ _ υ_f _ _ _ υs' _ f _ _ hv hlookup hQ hinner =>
          injection hv with _ _ _ hυs _
          subst hυs
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih f (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | variantsSkip _ _ ih
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih =>
      exact ih

theorem Copy.closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : Value.ClosedCycles v' := by
  apply Value.ClosedCycles.of_noCyclicMutLoan h.noCyclicMutLoan
  have hno : ∀ {Q ℓ Α_c β₀ β f₀ f p ts},
      ¬ Read v' Q (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) := by
    induction h with
    | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
    | shrLoan hv hi ih | virtualMutLoanSkip hv hi ih | fakeMutLoanSkip hv hi ih
    | botSkip hv hi ih | deadMutBorrowSkip hv hi ih | deadShrBorrowSkip hv hi ih
    | ifThenElseSkip hv hi ih | variantsSkip hv hi ih => exact ih
    | lit hv ho | shrBorrow hv ho | literalValue hv ho | symbolicElim hv ho | fnPtr hv ho =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | ifThenElse hv ho hc hcompat hvalid ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | base hp he => cases he
        | ifThenElse hv hp hi => cases hv; exact ih hi
        | var hv | derefBox hv | derefMutBorrow hv
        | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
        | cyclicResLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv
        | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
    | var hv ho ht hc ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | var hv hp hi => cases hv; exact ih hi
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | tuple hv ho hl hc ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | fieldTuple hv hg hp hi =>
            cases hv
            obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
            exact ih _ (by omega) (he ▸ hi)
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | adt hv ho hl hc _ _ _ _ _ ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | fieldAdt hv hg hp hi =>
            cases hv
            obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
            exact ih _ (by omega) (he ▸ hi)
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | adtVariants hv ho hl hc _ _ _ _ _ _ _ _ _ ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | fieldVariants hv hg hp hi =>
            cases hv
            obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
            exact ih _ (by omega) (he ▸ hi)
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
  exact @hno

theorem Env.ClosedCycles.mem_consAnonList {Ω : Env} :
    ∀ {held : List Value} {w : Value},
      Env.ClosedCycles (Env.consAnonList held Ω) → w ∈ held →
      Value.ClosedCycles w
  | [], _, _, hw => absurd hw (by simp)
  | _ :: us, _, h, hw => by
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact h.head_consAnon
      · exact Env.ClosedCycles.mem_consAnonList (held := us)
          h.tail_consAnon hw'

def Value.ExactCopyResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Ty) : Prop :=
  ∃ target : Value,
    Copy D Δ Γ source target ∧
    target.toBC = targetTy ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

def Value.ExactCopyFrozenResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Ty) : Prop :=
  ∃ target : Value,
    Copy D Δ Γ source target ∧
    target.toBC = targetTy ∧
    (source.Frozen Γ → target.Frozen Γ) ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

/-- The result of copying `source` through its shared view `viewTy`: the copy
    is frozen as soon as the source is and the view is deep frozen. -/
def Value.SharedCopyFrozenResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (viewTy targetTy : BC.Ty) : Prop :=
  ∃ target : Value,
    Copy D Δ Γ source target ∧
    target.toBC = targetTy ∧
    (source.Frozen Γ → BCValueAllFrozenDeep Γ viewTy → target.Frozen Γ) ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

private theorem Values.Frozen.of_get
    {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].Frozen Γ) :
    Values.Frozen Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        have hs := h (i + 1) (by simpa using Nat.succ_lt_succ hi)
        rw [List.getElem_cons_succ] at hs
        exact hs)⟩

private theorem latestFuture_allFrozenDeep
    {Γ : LftCtx} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

private theorem BC.Copyable.copyResult {Δ : TyVarCtx} {Δc Δw : BC.TyVarCtx}
    {Γ : LftCtx} {τ : BC.Ty}
    (hcopy : BC.Copyable D Δc τ) (hw : τ.WellFormedL D Δw) :
    ∃ τ', BC.Copy D Δc τ τ' ∧
      BC.Subtype D Δ.toBC Γ ∅ τ' τ := by
  revert hw
  induction hcopy with
  | symbolic hv =>
      intro _
      subst hv
      exact ⟨_, .symbolic rfl rfl, .refl⟩
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      intro hw
      subst hv
      simp only [BC.Ty.WellFormedL] at hw
      obtain ⟨τ'₀, hc₀, hs₀⟩ := ih₀ hw.2.1
      obtain ⟨τ'₁, hc₁, hs₁⟩ := ih₁ hw.2.2
      exact ⟨_, .ifThenElse rfl rfl hc₀ hc₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  | lit hτ =>
      intro _
      subst_vars
      exact ⟨_, .lit rfl rfl, .refl⟩
  | var hτ hconstraint =>
      intro _
      subst_vars
      exact ⟨_, .var rfl rfl hconstraint, .refl⟩
  | shrBorrow hτ =>
      intro _
      subst_vars
      exact ⟨_, .shrBorrow rfl rfl, .refl⟩
  | tuple hτ hcomponents ih =>
      intro hw
      subst_vars
      rename_i τs
      have hw' := BC.Ty.WellFormedL.tuple_iff.mp hw
      classical
      let τs' : List BC.Ty :=
        List.ofFn (fun i : Fin τs.length =>
          (ih i.val i.isLt (hw' _ (List.getElem_mem i.isLt))).choose)
      have hlen : τs.length = τs'.length := by
        simp [τs']
      exact ⟨.tuple τs',
        .tuple rfl rfl hlen (fun i hi => by
          simpa [τs'] using (ih i hi (hw' _ (List.getElem_mem hi))).choose_spec.1),
        .tuple rfl rfl hlen.symm (fun i hi => by
          have hiSource : i < τs.length := by omega
          simpa [τs'] using
            (ih i hiSource (hw' _ (List.getElem_mem hiSource))).choose_spec.2)⟩
  | shrLoan hτ hinner ih =>
      intro hw
      subst_vars
      obtain ⟨τ', hcopy, hsub⟩ := ih (BC.Ty.WellFormedL.shrLoan_iff.mp hw)
      exact ⟨τ', .shrLoan rfl hcopy,
        .shrLoanRightOld rfl rfl hsub.of_empty_alpha⟩
  | fnPtr hv =>
      intro _
      subst hv
      exact ⟨_, .fnPtr rfl rfl, .refl⟩
  | adt hv hd hC hlen hargs =>
      intro _
      subst hv
      exact ⟨_, .adt rfl rfl hd hC hlen hargs, .refl⟩
  | cons hτ hcomponents ih =>
      intro hw
      subst_vars
      rename_i υs
      have hw' := (BC.Ty.WellFormedL.cons_iff.mp hw).2.2
      classical
      let υs' : List BC.Ty :=
        List.ofFn (fun i : Fin υs.length =>
          (ih i.val i.isLt (hw' _ (List.getElem_mem i.isLt))).choose)
      have hlen : υs.length = υs'.length := by
        simp [υs']
      exact ⟨.cons _ _ _ υs',
        .cons rfl rfl hlen (fun i hi => by
          simpa [υs'] using (ih i hi (hw' _ (List.getElem_mem hi))).choose_spec.1),
        .cons rfl rfl rfl (fun j _ => BC.Compat.reflOld rfl) hlen.symm (fun i hi => by
          have hiSource : i < υs.length := by omega
          simpa [υs'] using
            (ih i hiSource (hw' _ (List.getElem_mem hiSource))).choose_spec.2)⟩
  | variants hτ hfields ih =>
      intro hw
      subst_vars
      rename_i T τs V
      obtain ⟨-, ⟨T_d, hd, hτlen, hlenV, -⟩, hυs⟩ := BC.Ty.WellFormedL.variants_iff.mp hw
      obtain ⟨W, hWlen, hnone, hP⟩ := BC.Variants.exists_pointwise_choice
        (P := fun n k y => ∀ υs, BC.Variants.lookup V n = some υs → ∀ (hk : k < υs.length),
          BC.Copy D Δc υs[k] y ∧ BC.Subtype D Δ.toBC Γ ∅ y υs[k])
        (fun n υs hn k hk => by
          obtain ⟨y, hc, hs⟩ := ih n υs hn k hk
            (hυs υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))
          exact ⟨y, fun υs' hn' hk' => by
            rw [hn] at hn'
            cases hn'
            exact ⟨hc, hs⟩⟩)
      refine ⟨.variants T τs W, .variants rfl rfl hWlen.symm hnone
        (fun n υs ws ⟨h₁, h₂⟩ => (hP n υs ws h₁ h₂).1.symm)
        (fun n υs ws ⟨h₁, h₂⟩ k hk hk' => ((hP n υs ws h₁ h₂).2 k hk' υs h₁ hk).1), ?_⟩
      by_cases hneW : ∃ n, BC.Variants.lookup W n ≠ none
      case neg =>
        obtain rfl := BC.Variants.eq_of_empty hWlen (fun n => (hnone n).symm) hneW
        exact .refl
      refine .variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl) hWlen hlenV.symm hneW
        (fun n hn => fun h => hn ((hnone n).mp h)) (fun n ws υs ⟨h₁, h₂⟩ => (hP n υs ws h₂ h₁).1)
        (fun n ws υs ⟨h₁, h₂⟩ k hk hk' => ((hP n υs ws h₂ h₁).2 k hk υs h₂ hk').2) rfl
        (fun n υs ⟨h₁, h₂⟩ => absurd ((hnone n).mpr h₁) (by rw [h₂]; exact Option.some_ne_none _))
        (fun n υs ⟨h₁, h₂⟩ => absurd ((hnone n).mpr h₁) (by rw [h₂]; exact Option.some_ne_none _))

/-- Opening keeps the free lifetimes of constraints. -/
private theorem LftVarConstraint.mem_lifetimes_openLft_of_mem {k : Nat}
    {a : List (Option Lifetime)} {C : List BC.LftVarConstraint} {α : Lifetime}
    (h : α ∈ BC.LftVarConstraint.lifetimes C) :
    α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.open a k C) := by
  obtain ⟨c, hc, hα⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp h
  refine BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
  exact hα.imp BC.LftVar.mem_freeLifetimes_openLft_of_mem
    BC.LftVar.mem_freeLifetimes_openLft_of_mem

/-- A lifetime frozen in `Γ'` which is not one of the opening lifetimes `βs`
    is frozen in `Γ`: the frozen part of an opened lifetime is frozen in `Γ`, a
    lifetime bound by the binder being frozen or bound by definition. -/
private theorem LftFrozenOptOrBound.of_openLft {Γ Γ' : LftCtx} {βs : List Lifetime}
    (hΓ : ∀ a ∈ Γ'.frozen, a ∉ βs → a ∈ Γ.frozen) {k : Nat} {α : Option BC.LftVar}
    (hβ : ∀ β ∈ βs, β ∉ BC.LftVar.freeLifetimes α)
    (h : BC.LftFrozenOptOrBound Γ' (α.bind (BC.LftVar.open (βs.map some) k))) :
    BC.LftFrozenOptOrBound Γ α := by
  rcases α with _ | ⟨a⟩ | b
  · exact h
  · have ha : a ∉ βs := fun hm => hβ a hm (by
      simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    exact hΓ a h ha
  · trivial

/-- Freshness for a type passes to its components. -/
private theorem fresh_of_subset {βs : List Lifetime} {X Y : Finset Lifetime}
    (h : ∀ β ∈ βs, β ∉ Y) (hXY : ∀ x ∈ X, x ∈ Y) : ∀ β ∈ βs, β ∉ X :=
  fun β hβ hX => h β hβ (hXY β hX)

/-- **Frozenness of an opened type.** If the opening of `τ` with `βs` (fresh for
    `τ`) is frozen in `Γ'`, whose frozen lifetimes other than `βs` are frozen in
    `Γ`, then `τ` is frozen in `Γ`. -/
private theorem BC.Ty.AllFrozen.of_openLft {Γ Γ' : LftCtx} {βs : List Lifetime}
    (hΓ : ∀ a ∈ Γ'.frozen, a ∉ βs → a ∈ Γ.frozen) :
    ∀ (τ : BC.Ty) (k : Nat), (∀ β ∈ βs, β ∉ τ.lifetimes) →
      (τ.open (βs.map some) k).AllFrozen Γ' → τ.AllFrozen Γ := by
  intro τ
  induction τ using BC.Ty.induct with
  | symbolic s l => intro _ _ _; simp only [BC.Ty.AllFrozen]
  | lit _ => intro _ _ _; simp only [BC.Ty.AllFrozen]
  | var _ => intro _ _ _; simp only [BC.Ty.AllFrozen]
  | bot _ _ => intro _ _ _; simp only [BC.Ty.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      refine ⟨ih₀ k (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih₁ k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inr hx
  | resLoan α p c β f ihp ihc ihf =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      have hsub : ∀ x, (x ∈ BC.LftVar.freeLifetimes α → x ∈ (BC.Ty.resLoan α p c β f).lifetimes) ∧
          (x ∈ p.lifetimes → x ∈ (BC.Ty.resLoan α p c β f).lifetimes) ∧
          (x ∈ c.lifetimes → x ∈ (BC.Ty.resLoan α p c β f).lifetimes) ∧
          (x ∈ BC.LftVar.freeLifetimes β → x ∈ (BC.Ty.resLoan α p c β f).lifetimes) ∧
          (x ∈ f.lifetimes → x ∈ (BC.Ty.resLoan α p c β f).lifetimes) := by
        intro x
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact ⟨fun hx => Or.inl (Or.inl (Or.inl (Or.inl hx))),
          fun hx => Or.inl (Or.inl (Or.inl (Or.inr hx))),
          fun hx => Or.inl (Or.inl (Or.inr hx)), fun hx => Or.inl (Or.inr hx), Or.inr⟩
      exact ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x => (hsub x).1) h.1,
        LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x => (hsub x).2.2.2.1) h.2.1,
        ihp k (fresh_of_subset hβ fun x => (hsub x).2.1) h.2.2.1,
        ihc k (fresh_of_subset hβ fun x => (hsub x).2.2.1) h.2.2.2.1,
        ihf k (fresh_of_subset hβ fun x => (hsub x).2.2.2.2) h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      have hsub : ∀ x, (x ∈ BC.LftVar.freeLifetimes α → x ∈ (BC.Ty.resBorrow α p β f).lifetimes) ∧
          (x ∈ p.lifetimes → x ∈ (BC.Ty.resBorrow α p β f).lifetimes) ∧
          (x ∈ BC.LftVar.freeLifetimes β → x ∈ (BC.Ty.resBorrow α p β f).lifetimes) ∧
          (x ∈ f.lifetimes → x ∈ (BC.Ty.resBorrow α p β f).lifetimes) := by
        intro x
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact ⟨fun hx => Or.inl (Or.inl (Or.inl hx)), fun hx => Or.inl (Or.inl (Or.inr hx)),
          fun hx => Or.inl (Or.inr hx), Or.inr⟩
      exact ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x => (hsub x).1) h.1,
        LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x => (hsub x).2.2.1) h.2.1,
        ihp k (fresh_of_subset hβ fun x => (hsub x).2.1) h.2.2.1,
        ihf k (fresh_of_subset hβ fun x => (hsub x).2.2.2) h.2.2.2⟩
  | tuple τs ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      exact fun τ' hτ' => ih τ' hτ' k (fresh_of_subset hβ fun x hx => by
        simp only [BC.Ty.lifetimes]
        exact BC.Tys.mem_foldl_lifetimes hτ' hx) (h τ' hτ')
  | mutBorrow α p c ihp ihc =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ihp k (fresh_of_subset hβ fun x hx => ?_) h.2.1,
        ihc k (fresh_of_subset hβ fun x hx => ?_) h.2.2⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inr hx)
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inr hx
  | shrBorrow α τ ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inr hx
  | mutLoan α τ ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inr hx
  | shrLoan α τ ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inr hx
  | box τ ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ih k (fresh_of_subset hβ fun x hx => by
        simpa only [BC.Ty.lifetimes] using hx) h
  | adt T αs τs ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      refine ⟨fun α hα => LftFrozenOptOrBound.of_openLft hΓ
          (fresh_of_subset hβ fun x hx => ?_) (h.1 α hα),
        fun τ' hτ' => ih τ' hτ' k (fresh_of_subset hβ fun x hx => ?_) (h.2 τ' hτ')⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine Or.inl ⟨α, hα, ?_⟩
        simpa only [BC.LftVar.freeLifetimes, List.mem_toFinset] using hx
      · simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact Or.inr (BC.Tys.mem_foldl_lifetimes hτ' hx)
  | cons T n τs υs ihτ ihυ =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      exact fun υ hυ => ihυ υ hυ k (fresh_of_subset hβ fun x hx => by
        simp only [BC.Ty.lifetimes]
        exact BC.Tys.mem_foldl_lifetimes hυ hx) (h υ hυ)
  | variants T τs V _ ihV =>
      intro k hβ h
      rw [BC.Ty.open_variants] at h
      simp only [BC.Ty.AllFrozen] at h ⊢
      rw [BC.Variants.forall_mem_map_optMap] at h
      intro υs hυs υ hυ
      exact ihV υs hυs υ hυ k (fresh_of_subset hβ fun x hx =>
        BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩) (h υs hυs υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro k hβ h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      obtain ⟨hC, hτs, hτ⟩ := h
      obtain ⟨hcompC, hcompτs, hcompτ⟩ :=
        BC.Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      refine ⟨fun α hα => hΓ α (hC α (LftVarConstraint.mem_lifetimes_openLft_of_mem hα))
          (fun hm => hβ α hm (hcompC α hα)),
        fun τ' hτ' => ihs τ' hτ' (k + 1) (fresh_of_subset hβ (hcompτs τ' hτ')) (hτs τ' hτ'),
        ih (k + 1) (fresh_of_subset hβ hcompτ) hτ⟩

private theorem frozenOptOrBound_of_toFree {Γ : LftCtx} {α : Option BC.LftVar}
    (h : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) : BC.LftFrozenOptOrBound Γ α := by
  rcases α with _ | ⟨a⟩ | b
  · exact h
  · exact h
  · trivial

/-- `BCValueAllFrozenDeep` implies `BC.Ty.AllFrozen`: the two definitions agree
    clause for clause, except under a function-pointer binder, which
    `BCValueAllFrozenDeep` opens with fresh frozen lifetimes and `BC.Ty.AllFrozen`
    leaves closed. -/
private theorem BCValueAllFrozenDeep.allFrozen :
    ∀ (τ : BC.Ty) {Γ : LftCtx}, BCValueAllFrozenDeep Γ τ → τ.AllFrozen Γ := by
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : LftCtx},
      BCValueAllFrozenDeep Γ τ → τ.AllFrozen Γ) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow
    ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
    ?variants
  case variants =>
    intro T τs V _ ihV Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact fun υs hυs υ hυ => ihV υs hυs υ hυ (h υs hυs υ hυ)
  case lit => intros; simp only [BC.Ty.AllFrozen]
  case var => intros; simp only [BC.Ty.AllFrozen]
  case bot => intros; simp only [BC.Ty.AllFrozen]
  case symbolic => intros; simp only [BC.Ty.AllFrozen]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, frozenOptOrBound_of_toFree h.2.1,
      ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, frozenOptOrBound_of_toFree h.2.1,
      ihp h.2.2.1, ihf h.2.2.2⟩
  case tuple =>
    intro τs ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact fun τ' hτ' => ih τ' hτ' (h τ' hτ')
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ih h.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact ⟨fun α hα => frozenOptOrBound_of_toFree (h.1 α hα),
      fun τ' hτ' => ih τ' hτ' (h.2 τ' hτ')⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BCValueAllFrozenDeep, BC.Ty.AllFrozen] at h ⊢
    exact fun υ' hυ' => ihυ υ' hυ' (h υ' hυ')
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.AllFrozen]
    obtain ⟨βs, _, ⟨_, _, hdisj⟩, _, hfz, hτs, hτ⟩ := h
    have hfresh : ∀ β ∈ βs, β ∉ (BC.Ty.fnPtr n C τs τ).lifetimes := by
      intro β hβ hmem
      have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, Finset.mem_union_right _ hmem⟩
      rw [hdisj] at this
      exact Finset.notMem_empty _ this
    have hΓ : ∀ a ∈ (Γ.addFrozen βs).frozen, a ∉ βs → a ∈ Γ.frozen := by
      intro a ha hn
      simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at ha
      exact ha.resolve_right hn
    obtain ⟨hcompC, hcompτs, hcompτ⟩ :=
      BC.Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
    refine ⟨fun α hα => hΓ α (hfz α (LftVarConstraint.mem_lifetimes_openLft_of_mem hα))
        (fun hm => hfresh α hm (hcompC α hα)),
      fun τ' hτ' => BC.Ty.AllFrozen.of_openLft hΓ τ' 0
        (fresh_of_subset hfresh (hcompτs τ' hτ')) ((ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')),
      BC.Ty.AllFrozen.of_openLft hΓ τ 0 (fresh_of_subset hfresh hcompτ)
        ((ihop 0 (βs.map some)).2 hτ)⟩

private theorem ToBC.frozenDeep
    {Γ : LftCtx} {v : Value} {τ : BC.Ty}
    (hto : v.toBC = τ) (hfrozen : v.Frozen Γ) :
    BCValueAllFrozenDeep Γ τ := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | ifThenElse s b inner τ_i_0 τ =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) hfrozen.1 rfl
          cases b with
          | false =>
              simpa only [Value.toBC, BCValueAllFrozenDeep, Bool.false_eq_true, if_false]
                using And.intro hfrozen.2.2 hi
          | true =>
              simpa only [Value.toBC, BCValueAllFrozenDeep, if_true]
                using And.intro hi hfrozen.2.2
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases res with
          | false =>
              cases vis with
              | false => simpa only [Value.toBC] using hf
              | true =>
                  simpa only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_ofOpt, BC.LftVar.toFree?_monadLift] using
                    And.intro hfrozen.2.2.2.1 hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.1,
                ih (sizeOf c) (by simp at hsize; omega) hfrozen.2.2.2.2.1 rfl, hf⟩
      | resBorrow res =>
          have hs := latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases res with
          | false =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.2.1, hs⟩
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hs, hfrozen.2.2.2.2.2.2.1⟩
      | activatedResLoan =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.1, hfrozen.2.2.2.2.2⟩
      | activatedResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2⟩
      | cyclicResLoan vis =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hf⟩
      | cyclicResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.2.1, hfrozen.2.2.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2⟩
      | lit q lv =>
          cases q with
          | none => simp only [Value.toBC, BCValueAllFrozenDeep]
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases vis with
              | false => simp only [Value.toBC, BCValueAllFrozenDeep]
              | true => simp only [Value.toBC, BCValueAllFrozenDeep]
      | var name inner => simp only [Value.toBC, BCValueAllFrozenDeep]
      | tuple vs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          intro image hmem
          obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.Frozen.get hfrozen i hi) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.1 hfrozen.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hf⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          refine ⟨hfrozen.2.1, hfrozen.2.2.2.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hfrozen.2.2.2.2 rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          cases ov with
          | none => exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2⟩
          | some w => exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hfrozen.elim
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2⟩
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          refine ⟨hfrozen.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hfrozen.2 rfl
      | shrLoan vis ℓ α inner =>
          have hf := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hfrozen.2 rfl
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.1.resolve_left Bool.noConfusion, hf⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.2.2.1, hfrozen.2.2.2⟩
      | deadShrBorrow α τ₀ τ ov =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          cases ov with
          | none => exact ⟨hfrozen.1, hfrozen.2.2⟩
          | some w => exact ⟨hfrozen.1, hfrozen.2.2.1⟩
      | box inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hfrozen rfl
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              obtain ⟨lfts, he, hlfts, htypes⟩ := hfrozen.2 rfl
              subst αs
              simp only [Value.toBC, BCValueAllFrozenDeep]
              refine ⟨fun α hα => ?_, htypes⟩
              simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
                List.mem_singleton] at hα
              obtain ⟨a, ha, rfl⟩ := hα
              cases a with
              | none => exact hlfts none ha
              | some a => exact hlfts (some a) ha
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              intro image hmem
              obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hmem
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
              exact ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) (Values.Frozen.get hfrozen.1 i hi) rfl
      | bot inner τ => simp only [Value.toBC, BCValueAllFrozenDeep]
      | fnPtr f τs τ_fn τ_fn_0 => simpa only [Value.toBC] using hfrozen.2.1
      | variants T k τs vs V =>
          have hV := hfrozen.2
          simp only [BCValueAllFrozenDeep] at hV
          simp only [Value.toBC, BCValueAllFrozenDeep]
          intro υs hυs υ hυ
          rcases List.mem_or_eq_of_mem_set hυs with hm | heq
          · exact hV υs hm υ hυ
          · cases heq
            obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hυ
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
            exact ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.variants.sizeOf_spec] at hsize
              omega) (Values.Frozen.get hfrozen.1 i hi) rfl

private theorem bcVariants_lookup_back {V V' : List (Option (List BC.Ty))}
    (hnone : ∀ n, BC.Variants.lookup V n = none ↔ BC.Variants.lookup V' n = none)
    {n : Nat} {υs' : List BC.Ty} (h : BC.Variants.lookup V' n = some υs') :
    ∃ υs, BC.Variants.lookup V n = some υs := by
  cases hn : BC.Variants.lookup V n with
  | none => rw [(hnone n).mp hn] at h; cases h
  | some υs => exact ⟨υs, rfl⟩

/-- Transports a property of the fields of a set of variants along a pointwise
relation between the fields of two sets of variants with the same constructors. -/
private theorem bcVariants_pointwise_forall {V V' : List (Option (List BC.Ty))}
    {P Q : BC.Ty → Prop} {R : BC.Ty → BC.Ty → Prop}
    (hnone : ∀ n, BC.Variants.lookup V n = none ↔ BC.Variants.lookup V' n = none)
    (hlens : ∀ n υs υs', BC.Variants.lookup V n = some υs ∧
      BC.Variants.lookup V' n = some υs' → υs.length = υs'.length)
    (hR : ∀ n υs υs', BC.Variants.lookup V n = some υs ∧
      BC.Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), R υs[k] υs'[k])
    (hPQ : ∀ a b, R a b → P a → Q b)
    (h : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, P υ) :
    ∀ υs', some υs' ∈ V' → ∀ υ' ∈ υs', Q υ' := by
  intro υs' hυs' υ' hυ'
  obtain ⟨n, hn'⟩ := BC.Variants.exists_lookup_of_mem hυs'
  obtain ⟨υs, hn⟩ := bcVariants_lookup_back hnone hn'
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ'
  have hl := hlens n υs υs' ⟨hn, hn'⟩
  exact hPQ _ _ (hR n υs υs' ⟨hn, hn'⟩ k (by omega) hk')
    (h υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem _))

private theorem bcCopy_closed {Δ : BC.TyVarCtx} {a b : BC.Ty}
    (hc : BC.Copy D Δ a b) (hcl : a.Closed) : b.Closed := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      subst hs; subst ht
      exact hcl
  | shrLoan hs hc ih =>
      subst hs
      exact ih hcl.2
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Tys.LC_iff.mp hcl
      refine BC.Tys.LC_iff.mpr ?_
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega) (hparts _ (List.getElem_mem (by omega)))
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      exact ⟨ih₀ hcl.1, ih₁ hcl.2⟩
  | adt hs ht _ _ _ _ =>
      subst hs; subst ht
      exact hcl
  | @cons a b T n τs υs υs' hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Tys.LC_iff.mp hcl.2
      refine ⟨hcl.1, BC.Tys.LC_iff.mpr ?_⟩
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega) (hparts _ (List.getElem_mem (by omega)))
  | variants hs ht _ hnone hlens _ ih =>
      subst hs; subst ht
      exact ⟨hcl.1, BC.Variants.LC_iff.mpr (bcVariants_pointwise_forall
        (R := fun a b => a.Closed → b.Closed) hnone hlens ih
        (fun _ _ h ha => h ha) (BC.Variants.LC_iff.mp hcl.2))⟩

private theorem bcCopy_wf_shape {Δ : BC.TyVarCtx} {a b : BC.Ty}
    (hc : BC.Copy D Δ a b) (hw : a.WellFormedL D Δ) (hcl : a.Closed) :
    b.WellFormedL D Δ ∧ b.shape = a.shape := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      subst hs; subst ht
      exact ⟨hw, rfl⟩
  | shrLoan hs hc ih =>
      subst hs
      simpa only [BC.Ty.shape, BC.Ty.WellFormedL.shrLoan_iff] using
        ih (BC.Ty.WellFormedL.shrLoan_iff.mp hw) hcl.2
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Ty.WellFormedL.tuple_iff.mp hw
      have hcls := BC.Tys.LC_iff.mp hcl
      have hresults := fun i hi => ih i hi (hparts _ (List.getElem_mem hi))
        (hcls _ (List.getElem_mem hi))
      refine ⟨BC.Ty.WellFormedL.tuple_iff.mpr ?_, ?_⟩
      · intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (hresults i (by omega)).1
      · simp only [BC.Ty.shape]
        congr 1
        apply List.ext_getElem
        · simpa using hl.symm
        · intro i hi hj
          simp only [List.getElem_map]
          exact (hresults i (by simpa using hj)).2
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      obtain ⟨hcompat, hw₀, hw₁⟩ := BC.Ty.WellFormedL.ifThenElse_iff.mp hw
      obtain ⟨hw'₀, he₀⟩ := ih₀ hw₀ hcl.1
      obtain ⟨hw'₁, he₁⟩ := ih₁ hw₁ hcl.2
      exact ⟨BC.Ty.WellFormedL.ifThenElse_iff.mpr
        ⟨BC.Compat.ofShapeRec hw'₀ hw'₁ (bcCopy_closed h₀ hcl.1) (bcCopy_closed h₁ hcl.2)
          (he₀.trans (hcompat.toShape.trans he₁.symm)), hw'₀, hw'₁⟩,
        by simpa only [BC.Ty.shape] using he₀⟩
  | adt hs ht _ _ _ _ =>
      subst hs; subst ht
      exact ⟨hw, rfl⟩
  | @cons a b T n τs υs υs' hs ht hl hc ih =>
      subst hs; subst ht
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenf, hcompat⟩, hυs⟩ :=
        BC.Ty.WellFormedL.cons_iff.mp hw
      have hcls := BC.Tys.LC_iff.mp hcl.2
      have hresults := fun i hi => ih i hi (hυs _ (List.getElem_mem hi))
        (hcls _ (List.getElem_mem hi))
      refine ⟨BC.Ty.WellFormedL.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, hn, by omega,
        fun k hk hk' => ?_⟩, ?_⟩, by simp only [BC.Ty.shape]⟩
      · have hk₀ : k < υs.length := by omega
        exact (hcompat k hk hk₀).trans (BC.Compat.ofShapeRec
          (hυs _ (List.getElem_mem hk₀)) (hresults k hk₀).1
          (hcls _ (List.getElem_mem hk₀)) (bcCopy_closed (hc k hk₀) (hcls _ (List.getElem_mem hk₀)))
          (hresults k hk₀).2.symm)
      · intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (hresults i (by omega)).1
  | @variants a b T τs V V' hs ht hlen hnone hlens hc ih =>
      subst hs; subst ht
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hlenV, hne, hfl, hcompat⟩, hυs⟩ :=
        BC.Ty.WellFormedL.variants_iff.mp hw
      have hcls := BC.Variants.LC_iff.mp hcl.2
      refine ⟨BC.Ty.WellFormedL.variants_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, by omega,
        BC.Variants.exists_ne_none_of_none_iff hnone hne, ?_, ?_⟩, ?_⟩,
        by simp only [BC.Ty.shape]⟩
      · intro n υs' hn'
        obtain ⟨υs, hn⟩ := bcVariants_lookup_back hnone hn'
        rw [hfl n υs hn, hlens n υs υs' ⟨hn, hn'⟩]
      · intro n υs' hn' k hk hk'
        obtain ⟨υs, hn⟩ := bcVariants_lookup_back hnone hn'
        have hl := hlens n υs υs' ⟨hn, hn'⟩
        have hk₀ : k < υs.length := by omega
        have hm := BC.Variants.lookup_mem hn
        have hwk := hυs υs hm _ (List.getElem_mem hk₀)
        have hck := hcls υs hm _ (List.getElem_mem hk₀)
        have hres := ih n υs υs' ⟨hn, hn'⟩ k hk₀ hk hwk hck
        exact (hcompat n υs hn k hk₀ hk').trans (BC.Compat.ofShapeRec hwk hres.1 hck
          (bcCopy_closed (hc n υs υs' ⟨hn, hn'⟩ k hk₀ hk) hck) hres.2.symm)
      · exact bcVariants_pointwise_forall (P := fun a => a.WellFormedL D Δ ∧ a.Closed)
          (R := fun a b => a.WellFormedL D Δ → a.Closed → b.WellFormedL D Δ ∧ b.shape = a.shape)
          hnone hlens ih (fun _ _ h ha => (h ha.1 ha.2).1)
          (fun υs hm υ hυ => ⟨hυs υs hm υ hυ, hcls υs hm υ hυ⟩)

private theorem bcCopy_wf {Δ : BC.TyVarCtx} {a b : BC.Ty}
    (hc : BC.Copy D Δ a b) (hw : a.WellFormed D Δ) : b.WellFormed D Δ := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      subst hs; subst ht
      exact hw
  | shrLoan hs hc ih =>
      subst hs
      exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Ty.WellFormed.tuple_iff.mp hw
      refine BC.Ty.WellFormed.tuple_iff.mpr ?_
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega) (hparts _ (List.getElem_mem (by omega)))
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      obtain ⟨hcompat, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
      have hs₀ := (bcCopy_wf_shape h₀ hw₀.toL (hw₀.closed _)).2
      have hs₁ := (bcCopy_wf_shape h₁ hw₁.toL (hw₁.closed _)).2
      have hw'₀ := ih₀ hw₀
      have hw'₁ := ih₁ hw₁
      exact BC.Ty.WellFormed.ifThenElse_iff.mpr
        ⟨BC.Compat.ofShapeRec hw'₀.toL hw'₁.toL (hw'₀.closed _) (hw'₁.closed _)
          (hs₀.trans (hcompat.toShape.trans hs₁.symm)), hw'₀, hw'₁⟩
  | adt hs ht _ _ _ _ =>
      subst hs; subst ht
      exact hw
  | cons hs ht hl hc _ =>
      subst hs; subst ht
      exact BC.Ty.WellFormed.iff_closed_L.mpr
        ⟨bcCopy_closed (.cons rfl rfl hl hc) (hw.closed _),
          (bcCopy_wf_shape (.cons rfl rfl hl hc) hw.toL (hw.closed _)).1⟩
  | variants hs ht hlen hnone hlens hc _ =>
      subst hs; subst ht
      exact BC.Ty.WellFormed.iff_closed_L.mpr
        ⟨bcCopy_closed (.variants rfl rfl hlen hnone hlens hc) (hw.closed _),
          (bcCopy_wf_shape (.variants rfl rfl hlen hnone hlens hc) hw.toL (hw.closed _)).1⟩

private theorem bcCopy_live_frozen {Δ : BC.TyVarCtx} {a b : BC.Ty}
    (hc : BC.Copy D Δ a b) :
    (∀ Γ, a.ValidLifetimes Γ → b.ValidLifetimes Γ) ∧
    (∀ Γ, BCValueAllFrozenDeep Γ a → BCValueAllFrozenDeep Γ b) := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      rw [hs, ht]
      exact ⟨fun _ h => h, fun _ h => h⟩
  | shrLoan hs hc ih =>
      subst hs
      refine ⟨fun Γ h => ih.1 Γ h.unfoldStep.2, ?_⟩
      intro Γ h
      rw [BCValueAllFrozenDeep] at h
      exact ih.2 Γ h.2
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      constructor
      · intro Γ h
        have ofGet : ∀ us : List BC.Ty,
            (∀ i (hi : i < us.length), us[i].ValidLifetimes Γ) →
            BC.Tys.ValidLifetimes Γ us := by
          intro us
          induction us with
          | nil =>
              intro _
              exact BC.Tys.ValidLifetimes.ofUnfoldStep trivial
          | cons u us ih =>
              intro h
              exact BC.Tys.ValidLifetimes.ofUnfoldStep
                ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩
        refine BC.Ty.ValidLifetimes.ofUnfoldStep ?_
        exact ofGet ws (fun i hi => (ih i (by omega)).1 Γ
          (BC.Tys.ValidLifetimes.get h.unfoldStep i (by omega)))
      · intro Γ h
        rw [BCValueAllFrozenDeep] at h ⊢
        intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (ih i (by omega)).2 Γ (h _ (List.getElem_mem (by omega)))
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      constructor
      · intro Γ h
        exact BC.Ty.ValidLifetimes.ofUnfoldStep
          ⟨ih₀.1 Γ h.unfoldStep.1, ih₁.1 Γ h.unfoldStep.2⟩
      · intro Γ h
        simp only [BCValueAllFrozenDeep] at h ⊢
        exact ⟨ih₀.2 Γ h.1, ih₁.2 Γ h.2⟩
  | adt hs ht _ _ _ _ =>
      rw [hs, ht]
      exact ⟨fun _ h => h, fun _ h => h⟩
  | @cons a b T n τs υs υs' hs ht hl hc ih =>
      subst hs; subst ht
      constructor
      · intro Γ h
        rw [BC.Ty.ValidLifetimes_cons] at h ⊢
        intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (ih i (by omega)).1 Γ (h _ (List.getElem_mem (by omega)))
      · intro Γ h
        rw [BCValueAllFrozenDeep] at h ⊢
        intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (ih i (by omega)).2 Γ (h _ (List.getElem_mem (by omega)))
  | variants hs ht _ hnone hlens _ ih =>
      subst hs; subst ht
      constructor
      · intro Γ h
        rw [BC.Ty.ValidLifetimes_variants] at h ⊢
        exact bcVariants_pointwise_forall (R := fun a b =>
          (∀ Γ, a.ValidLifetimes Γ → b.ValidLifetimes Γ) ∧
          (∀ Γ, BCValueAllFrozenDeep Γ a → BCValueAllFrozenDeep Γ b))
          hnone hlens ih (fun _ _ h ha => h.1 Γ ha) h
      · intro Γ h
        rw [BCValueAllFrozenDeep] at h ⊢
        exact bcVariants_pointwise_forall (R := fun a b =>
          (∀ Γ, a.ValidLifetimes Γ → b.ValidLifetimes Γ) ∧
          (∀ Γ, BCValueAllFrozenDeep Γ a → BCValueAllFrozenDeep Γ b))
          hnone hlens ih (fun _ _ h ha => h.2 Γ ha) h


private theorem wf_consAnon_ifThenElse {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {s : SymbolicId} {b : Bool} {inner : Value} {τ_i_0 τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon inner Ω))
    (hwt : (Value.ifThenElse s b inner τ_i_0 τ).WellFormed D Δ Γ ∅)
    (hal : (Value.ifThenElse s b inner τ_i_0 τ).AllValidLifetimes Γ)
    (horigin : ∃ ρ v σ₀ σ, EnvRead (Env.consAnon inner Ω) ρ (.ifThenElse s b v σ₀ σ)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω) := by
  let shift : Path → Path
    | ⟨0, Q⟩ => ⟨0, .ifThenElse :: Q⟩
    | ⟨i + 1, Q⟩ => ⟨i + 1, Q⟩
  have append : ∀ (π : Path) (e : PathElem), shift (π ++ [e]) = shift π ++ [e] := by
    rintro ⟨i, Q⟩ e
    cases i with
    | zero => rfl
    | succ i => rfl
  have up : ∀ {π r}, EnvRead (Env.consAnon inner Ω) π r →
      EnvRead (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω) (shift π) r := by
    rintro ⟨i, Q⟩ r hr
    cases i with
    | zero =>
        exact consAnon_envRead_zero.mpr
          (.ifThenElse rfl rfl (consAnon_envRead_zero.mp hr))
    | succ i => exact consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)
  have down : ∀ {π r}, EnvRead (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω) π r →
      r = .ifThenElse s b inner τ_i_0 τ ∨
      ∃ ρ, π = shift ρ ∧ EnvRead (Env.consAnon inner Ω) ρ r := by
    rintro ⟨i, Q⟩ r hr
    cases i with
    | succ i => exact Or.inr ⟨⟨i + 1, Q⟩, rfl,
        consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
    | zero =>
        have hi := consAnon_envRead_zero.mp hr
        cases Q with
        | nil => exact Or.inl (hi.det (.base rfl rfl))
        | cons e Q =>
            obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hi
            cases e with
            | ifThenElse =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst c
                exact Or.inr ⟨⟨0, Q⟩, rfl, consAnon_envRead_zero.mpr hi⟩
            | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc
  have back : ∀ {π r}, r ≠ .ifThenElse s b inner τ_i_0 τ →
      EnvRead (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω) π r →
      ∃ ρ, π = shift ρ ∧ EnvRead (Env.consAnon inner Ω) ρ r := by
    intro π r hn hr
    exact (down hr).resolve_left hn
  have conditionalOrigin : ∀ {π t c v σ₀ σ},
      EnvRead (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω) π (.ifThenElse t c v σ₀ σ) →
      ∃ ρ v' σ₀' σ', EnvRead (Env.consAnon inner Ω) ρ (.ifThenElse t c v' σ₀' σ') := by
    intro π t c v σ₀ σ hr
    rcases down hr with he | ⟨ρ, _, hs⟩
    · cases he
      exact horigin
    · exact ⟨ρ, v, σ₀, σ, hs⟩
  have pairs : (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π v ho hr
      obtain ⟨ρ, _, hs⟩ := back (by
        rintro rfl
        simp [Value.loanId, Value.mutBorrowId] at ho) hr
      exact ⟨ρ, hs⟩
    · intro π v ho hr
      exact ⟨shift π, up hr⟩
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := pairs.rlToRb
    rbToRl := pairs.rbToRl
    crlToCrb := pairs.crlToCrb
    crbToCrl := pairs.crbToCrl
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, _, hs⟩ := back (by simp) hr
      obtain ⟨ρ', _, hs'⟩ := back (by simp) hr'
      exact hwf.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, _, hs⟩ := back (by simp) hr
      rcases down hr' with he | ⟨ρ', _, hs'⟩
      · cases he
        obtain ⟨ρ', v, σ₀, σ, hs'⟩ := horigin
        exact hwf.symbolicConditionalAgreement hs hs'
      · exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, v, σ₀, σ, hs⟩ := conditionalOrigin hr
      obtain ⟨ρ', v', σ₀', σ', hs'⟩ := conditionalOrigin hr'
      exact hwf.conditionalAgreement hs hs'
    allLive := ?_ }
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ifThenElse s b inner τ_i_0 τ) :: Ω.bindings from hp)
      with rfl | hp
    · exact hwt
    · exact hwf.bindingsWf p (List.mem_cons_of_mem _ hp)
  · intro π vis ℓ α₀ α f ts hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_b, β₀, β, p₀, p, c, hb, hrel⟩ := hwf.mlToMb hs
    exact ⟨shift π_b, β₀, β, p₀, p, c, up hb, hrel⟩
  · intro π ℓ α₀ α p₀ p c hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_l, vis, β₀, β, f, ts, hl, hrel⟩ := hwf.mbToMl hs
    exact ⟨shift π_l, vis, β₀, β, f, ts, up hl, hrel⟩
  · intro π vis ℓ A α f ts hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_b, β, p₀, p, c₀, c, v, hb, ht⟩ := hwf.cmlToCmb hs
    exact ⟨shift π_b, β, p₀, p, c₀, c, v, up hb, ht⟩
  · intro π ℓ A β p₀ p c₀ c v hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := hwf.cmbToCml hs
    exact ⟨shift π_l, vis, α, f, ts, up hl, ht⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨ρ, rfl, hs⟩ := back (by rintro rfl; simp [Value.loanId] at hid) hr
    obtain ⟨ρ', rfl, hs'⟩ := back (by rintro rfl; simp [Value.loanId] at hid') hr'
    exact congrArg shift (hwf.loanUnique hs hs' hid hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨ρ, rfl, hs⟩ := back (by rintro rfl; simp [Value.mutBorrowId] at hid) hr
    obtain ⟨ρ', rfl, hs'⟩ := back (by rintro rfl; simp [Value.mutBorrowId] at hid') hr'
    exact congrArg shift (hwf.borrowUnique hs hs' hid hid')
  · intro π ℓ α₀ τ₀ α τ_b hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_l, vis, β, v_l, hl, hle, ht⟩ := hwf.sbToSl hs
    exact ⟨shift π_l, vis, β, v_l, up hl, hle, ht⟩
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ifThenElse s b inner τ_i_0 τ) :: Ω.bindings from hp)
      with rfl | hp
    · exact hal
    · exact hwf.allLive p (List.mem_cons_of_mem _ hp)

private theorem shared_scalar_view {Δ : TyVarCtx} {Γ : LftCtx}
    {lv : Literal} {ty : BC.Literal.Ty}
    (h : SharedSubtypeVT D Δ Γ (.lit none lv) (.lit ty)) :
    ty = .val lv.lit ∨ ty = lv.lit.ty := by
  cases h with
  | lit hv ht hs => cases hv; cases ht; exact hs.literal_view
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | deadMutBorrowEnter hv | deadShrBorrowEnter hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | fnPtr hv | variants hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht
  | resLoanDeadRight ht | resBorrowRight ht => cases ht


private theorem Value.SharedCopyFrozenResult.ifThenElse
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {s : SymbolicId} {b : Bool} {inner : Value} {τ_i_0 τ τ' τ_c' ν ν' : BC.Ty}
    (hread : EnvRead Ω ρ (.ifThenElse s b inner τ_i_0 τ))
    (hcOther : BC.Compat D τ τ')
    (hwOther : τ'.WellFormed D Δ.toBC)
    (hlOther : τ'.ValidLifetimes Γ)
    (hcompat : BC.Compat D τ_c' τ')
    (hfrOther : BCValueAllFrozenDeep Γ ν' → BCValueAllFrozenDeep Γ τ')
    (hi : Value.SharedCopyFrozenResult D Δ Γ Ω inner ν τ_c') :
    Value.SharedCopyFrozenResult D Δ Γ Ω (.ifThenElse s b inner τ_i_0 τ)
      (if b then .ifThenElse s ν ν' else .ifThenElse s ν' ν)
      (if b then .ifThenElse s τ_c' τ' else .ifThenElse s τ' τ_c') := by
  obtain ⟨out, hc, hto, hfr, hw⟩ := hi
  have houtWf := hw.bindingsWf (.anon, out) (by simp [Env.consAnon])
  have houtLive := hw.allLive (.anon, out) (by simp [Env.consAnon])
  have hcompat' : CompatType D out τ' := by
    simpa only [CompatType, hto] using hcompat
  have hwrap : (Value.ifThenElse s b out τ' τ').WellFormed D Δ Γ ∅ :=
    ⟨houtWf, hwOther, hcompat', .refl, hwOther⟩
  refine ⟨.ifThenElse s b out τ' τ',
    .ifThenElse rfl rfl hc hcOther hlOther, ?_, ?_,
    wf_consAnon_ifThenElse hw hwrap ⟨houtLive, hlOther, hlOther⟩
      ⟨shiftPath ρ, inner, τ_i_0, τ, consAnon_envRead_succ.mpr hread⟩⟩
  · cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, if_false, hto]
    | true => simp only [Value.toBC, if_true, hto]
  · intro hsource hview
    have hviews : BCValueAllFrozenDeep Γ ν ∧ BCValueAllFrozenDeep Γ ν' := by
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false, BCValueAllFrozenDeep] at hview
          exact ⟨hview.2, hview.1⟩
      | true =>
          simp only [if_true, BCValueAllFrozenDeep] at hview
          exact hview
    have hτ' := hfrOther hviews.2
    simp only [Value.Frozen] at hsource ⊢
    exact ⟨hfr hsource.1 hviews.1, hτ', hτ'⟩

/-- The `k`-th instantiated field type is the `σ`-instance of the `k`-th
    declared field type, for `σ = T_d.substParams αs τs`. -/
theorem BC.TypeDecl.getElem_fieldTypes {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    (T_d.fieldTypes n αs τs)[k] =
      BC.Ty.subst (T_d.substParams αs τs)
        ((T_d.ctor n).fields[k]'(by rw [BC.TypeDecl.length_fieldTypes] at hk; exact hk)).type := by
  simp [BC.TypeDecl.fieldTypes, BC.Constructor.types]

/-- Inverting the validity of the lifetimes of a folded ADT type. -/
private theorem BC.Ty.ValidLifetimes.adt_inv {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : BC.Ty.ValidLifetimes Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    (∀ i (hi : i < αs.length), BC.LftValid Γ αs[i]) ∧
      (∀ j (hj : j < τs.length), BC.Ty.ValidLifetimes Γ τs[j]) := by
  obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_adt.mp h
  refine ⟨fun i hi => ?_, fun j hj => hτ _ (List.getElem_mem hj)⟩
  have hmem := hα _ (List.mem_map_of_mem (f := BC.LftVar.ofOpt) (List.getElem_mem hi))
  simpa using hmem

/-- Copying a value **through a shared view**.

    `hclosed`/`hacyc` express the project's design intent that *"we should never
    have to directly copy a cyclic mutable loan"*: `Copy` has no rule whose
    source is a cyclic mutable loan and no environment to jump through, so
    `SharedSubtype-CyclicMutableLoan` has to be *refuted*.
    `sharedView_not_copyable` does that: a cyclic mutable loan's shared view is
    never `BC.Copy`-able, because the retained value of its partner cyclic
    mutable borrow would then have nothing behind an indirection, contradicting
    the counted self-dependency `BorrowDep-Loan` builds from WF-CYCLE.

    The copy is frozen as soon as the source is frozen and the view is deep
    frozen. A type-variable payload is copied towards the concretization `τ_c`
    of the variable (`Copy-Var`), which is copyable and frozen: the copy has the
    view `copy(τ_c) ≤_∅ τ_c`, hence is typed at `τ_c`, and is frozen. -/
theorem Value.sharedCopyFrozen (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {v : Value} {τ τ' : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes Γ v)
    (hrel : SharedSubtypeVT D Δ Γ v τ)
    (halτ : BC.Ty.ValidLifetimes Γ τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    Value.SharedCopyFrozenResult D Δ Γ Ω v τ τ' := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Γ Ω ρ v τ τ'
  rename_i rank ihRank
  have recurse : ∀ {Γ₀ : LftCtx} {Ω₀ : Env} {ρ₀ : Path} {w : Value} {σ σ' : BC.Ty},
      Env.WellFormedAndLive D Δ Γ₀ Ω₀ → Ω₀.ClosedCycles → Ω₀.BorrowDepAcyclic →
      EnvRead Ω₀ ρ₀ w → w.AllValidLifetimes Γ₀ → SharedSubtypeVT D Δ Γ₀ w σ →
      BC.Ty.ValidLifetimes Γ₀ σ → BC.Copy D Δ.toBC σ σ' →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      Value.SharedCopyFrozenResult D Δ Γ₀ Ω₀ w σ σ' := by
    intro Γ₀ Ω₀ ρ₀ w σ σ' hw hc ha hr hl hs hσ hcopy hlt
    exact ihRank _ (hmeasure ▸ hlt) hw hc ha hr hl hs hσ hcopy rfl
  clear ihRank hmeasure
  obtain ⟨Α, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
  have hviewWf := hrel.wellFormed hD hsourceWf
  have hviewCl := hrel.closed hD hsourceWf
  /- Copying the fields of a constructor one at a time, each through its view,
     on top of the anonymous stack. -/
  have buildFields : ∀ (vs : List Value) (τf σf : List BC.Ty),
      vs.length = τf.length → τf.length = σf.length →
      (∀ i (hi : i < vs.length), Read v [.field i] vs[i]) →
      (∀ i (hi : i < vs.length), sizeOf vs[i] < sizeOf v) →
      (∀ i (hi : i < vs.length) (hi' : i < τf.length), SharedSubtypeVT D Δ Γ vs[i] τf[i]) →
      (∀ i (hi : i < τf.length), BC.Ty.ValidLifetimes Γ τf[i]) →
      (∀ i (hi : i < τf.length) (hi' : i < σf.length), BC.Copy D Δ.toBC τf[i] σf[i]) →
      ∃ outs : List Value, outs.length = vs.length ∧
        (∀ j (hj : j < vs.length) (hjOut : j < outs.length), Copy D Δ Γ vs[j] outs[j]) ∧
        (∀ j (hj : j < outs.length) (hj' : j < σf.length), outs[j].toBC = σf[j]) ∧
        (∀ j (hj : j < vs.length) (hjOut : j < outs.length) (hj' : j < τf.length),
          vs[j].Frozen Γ → BCValueAllFrozenDeep Γ τf[j] → outs[j].Frozen Γ) ∧
        Env.WellFormedAndLive D Δ Γ (Env.consAnonList outs.reverse Ω) := by
    intro vs τf σf hlenF hlenS hreadF hsizeF hrelF hvalF hcopyF
    have build : ∀ i, i ≤ vs.length →
        ∃ outs : List Value, outs.length = i ∧
          (∀ j (hj : j < vs.length) (hjOut : j < outs.length), Copy D Δ Γ vs[j] outs[j]) ∧
          (∀ j (hj : j < outs.length) (hj' : j < σf.length), outs[j].toBC = σf[j]) ∧
          (∀ j (hj : j < vs.length) (hjOut : j < outs.length) (hj' : j < τf.length),
            vs[j].Frozen Γ → BCValueAllFrozenDeep Γ τf[j] → outs[j].Frozen Γ) ∧
          Env.WellFormedAndLive D Δ Γ (Env.consAnonList outs.reverse Ω) := by
      intro i hi
      induction i with
      | zero =>
          exact ⟨[], rfl, (fun _ _ hj => by simp at hj), (fun _ hj _ => by simp at hj),
            (fun _ _ hj _ => by simp at hj), by simpa using hwf⟩
      | succ i ihi =>
          have hiVs : i < vs.length := by omega
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ := ihi (by omega)
          subst hlenOut
          have hreadField := hreadF outs.length hiVs
          have hreadHeld : EnvRead (Env.consAnonList outs.reverse Ω)
              ⟨outs.length + ρ.pos, ρ.projs ++ [.field outs.length]⟩ vs[outs.length] := by
            simpa only [List.length_reverse] using
              (consAnonList_envRead_shift (held := outs.reverse) (Ω := Ω)
                (k := ρ.pos) (P := ρ.projs ++ [.field outs.length]) (r := vs[outs.length])).2
                (hread.append hreadField)
          have hclosedOut : Env.ClosedCycles (Env.consAnonList outs.reverse Ω) :=
            Env.ClosedCycles.consAnonList hclosed (by
              intro w hw
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
              exact (hcopyOut j (by omega) hj).closedCycles)
          have hacycOut : Env.BorrowDepAcyclic (Env.consAnonList outs.reverse Ω) :=
            hacyc.consAnonList_noMutOrCyclicBorrow (by
              intro w hw
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
              exact (hcopyOut j (by omega) hj).noMutOrCyclicBorrow)
          obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
            recurse hwfOut hclosedOut hacycOut hreadHeld (hal.read hreadField)
              (hrelF outs.length hiVs (by omega)) (hvalF outs.length (by omega))
              (hcopyF outs.length (by omega) (by omega))
              (Prod.Lex.left _ _ (hsizeF outs.length hiVs))
          refine ⟨outs ++ [out], by simp, ?_, ?_, ?_, ?_⟩
          · intro j hj hjOut
            by_cases hji : j < outs.length
            · rw [List.getElem_append_left hji]
              exact hcopyOut j hj hji
            · have hjEq : j = outs.length := by
                simp only [List.length_append, List.length_singleton] at hjOut
                omega
              subst hjEq
              simpa using hcopyOne
          · intro j hj hj'
            by_cases hji : j < outs.length
            · rw [List.getElem_append_left hji]
              exact htoOut j hji hj'
            · have hjEq : j = outs.length := by
                simp only [List.length_append, List.length_singleton] at hj
                omega
              subst hjEq
              simpa using htoOne
          · intro j hj hjOut hj' hfrozen hview
            by_cases hji : j < outs.length
            · rw [List.getElem_append_left hji]
              exact hfrOut j hj hji hj' hfrozen hview
            · have hjEq : j = outs.length := by
                simp only [List.length_append, List.length_singleton] at hjOut
                omega
              subst hjEq
              simpa using hfrOne hfrozen hview
          · simpa [List.reverse_append, Env.consAnonList] using hwfOne
    exact build vs.length (Nat.le_refl _)
  /- Copying a constructor towards a set of variants (`Copy-Adt-Variants`): the
     actual constructor's fields are copied through their views, the other
     variants of the copied view keep the declared layout. -/
  have copyVariants : ∀ {T : String} {T_d : BC.TypeDecl} {n : Nat} {c : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Ty} {vs : List Value}
      {V' : List (Option (List BC.Ty))} {μs : List BC.Ty},
      τ = .variants T τs' V' →
      (∀ i (hi : i < vs.length), Read v [.field i] vs[i]) →
      (∀ i (hi : i < vs.length), sizeOf vs[i] < sizeOf v) →
      D.HasTypeDecl T T_d →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = some μs →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ vs[k] μs[k]) →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        μs'.length = (T_d.ctor m).fields.length) →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs')
            (T_d.ctor m).fields[l]) μs'[l]) →
      ∃ target : Value, Copy D Δ Γ (.adt T n c αs? τs vs) target ∧ target.toBC = τ' ∧
        (Values.Frozen Γ vs → BCValueAllFrozenDeep Γ τ → target.Frozen Γ) ∧
        Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω) := by
    intro T T_d n c αs? τs τs' vs V' μs hτ hreadF hsizeF hd hlenτ hcompatτ hlenV' hlk hlen
      hrels hlenm hcm
    subst hτ
    obtain ⟨-, ⟨T_d', hd', -, -, -, hflen, -⟩, hfieldsL⟩ := BC.Ty.WellFormedL.variants_iff.mp
        hviewWf
    obtain rfl := hd.unique hd'
    have hfieldsCl := BC.Variants.LC_iff.mp hviewCl.2
    cases hcp with
    | variants hsource htarget hlenC hnone hlens hcopies =>
        subst htarget
        injection hsource with hT hτs hV
        subst hT hτs hV
        rename_i V''
        obtain ⟨μs'', hlk''⟩ : ∃ μs'', BC.Variants.lookup V'' n = some μs'' := by
          cases h : BC.Variants.lookup V'' n with
          | none =>
              rw [(hnone n).mpr h] at hlk
              cases hlk
          | some μs'' => exact ⟨μs'', rfl⟩
        have hlen'' := hlens n μs μs'' ⟨hlk, hlk''⟩
        have hμsMem := BC.Variants.lookup_mem hlk
        obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
          buildFields vs μs μs'' hlen hlen'' hreadF hsizeF (fun i hi _ => hrels i hi)
            (fun i hi => BC.Ty.ValidLifetimes_variants.mp halτ μs hμsMem _ (List.getElem_mem hi))
            (fun i hi hi' => hcopies n μs μs'' ⟨hlk, hlk''⟩ i hi hi')
        have hcopyT : BC.Copy D Δ.toBC (.variants T τs' V') (.variants T τs' V'') :=
          .variants rfl rfl hlenC hnone hlens hcopies
        have hlf := bcCopy_live_frozen hcopyT
        have hvalid'' := BC.Ty.ValidLifetimes_variants.mp (hlf.1 Γ halτ)
        have hWF'' : (BC.Ty.variants T τs' V'').WellFormed D Δ.toBC :=
          BC.Ty.WellFormed.iff_closed_L.mpr
            ⟨bcCopy_closed hcopyT hviewCl, (bcCopy_wf_shape hcopyT hviewWf hviewCl).1⟩
        have hfieldCompat : ∀ m μ μ', BC.Variants.lookup V' m = some μ →
            BC.Variants.lookup V'' m = some μ' →
            ∀ l (hl : l < μ.length) (hl' : l < μ'.length), BC.Compat D μ[l] μ'[l] := by
          intro m μ μ' hm hm' l hl hl'
          have hmem := BC.Variants.lookup_mem hm
          have hwl := hfieldsL μ hmem _ (List.getElem_mem hl)
          have hcll := hfieldsCl μ hmem _ (List.getElem_mem hl)
          have hcpl := hcopies m μ μ' ⟨hm, hm'⟩ l hl hl'
          have hsh := bcCopy_wf_shape hcpl hwl hcll
          exact BC.Compat.ofShapeRec hwl hsh.1 hcll (bcCopy_closed hcpl hcll) hsh.2.symm
        have hW := BC.Variants.lookup_set_none_self V'' n
        have hto : (Value.variants T n τs' outs (V''.set n none)).toBC = .variants T τs' V'' := by
          simp only [Value.toBC]
          rw [Values.toBC_map_eq (by omega) (fun i hi => htoOut i hi (by omega)),
            BC.Variants.set_set_of_lookup _ hlk'']
        have hvalidW : BC.Ty.ValidLifetimes Γ (.variants T τs' (V''.set n none)) := by
          rw [BC.Ty.ValidLifetimes_variants]
          intro υs hυs υ hυ
          rcases List.mem_or_eq_of_mem_set hυs with hm | heq
          · exact hvalid'' υs hm υ hυ
          · cases heq
        have hn : n < T_d.constructors.length := hlenV' ▸ BC.Variants.lt_length_of_lookup hlk
        have hvalueWf : (Value.variants T n τs' outs (V''.set n none)).WellFormed D Δ Γ ∅ := by
          refine ⟨hW, ⟨T_d, hd, hn, by rw [List.set_set]; exact hWF''.variants_set_decl hD hd hn,
            fun τf hτf => ?_⟩, Values.WellFormed.of_stack hwfOut⟩
          subst hτf
          obtain ⟨hlenF, hcF⟩ := BC.Ty.WellFormedL.variants_fields hviewWf hd hlk
          refine ⟨by omega, fun k hk hk' => ?_⟩
          have hkμ : k < μs.length := by omega
          unfold CompatType
          rw [htoOut k hk (by omega)]
          exact ((hcF k hkμ).symm.trans (hfieldCompat n μs μs'' hlk hlk'' k hkμ (by omega))).symm
        have hvalueLive : (Value.variants T n τs' outs (V''.set n none)).AllValidLifetimes Γ :=
          ⟨Values.AllValidLifetimes.of_stack hwfOut, hvalidW⟩
        refine ⟨.variants T n τs' outs (V''.set n none),
          .adtVariants rfl rfl hlenOut.symm (fun k hk => hcopyOut k hk (by omega)) hd hlenτ
            hcompatτ (by rw [List.length_set]; omega) hW rfl ?_ ?_ hvalidW,
          hto, fun hfrozen hview => ?_, wf_variantsValue_of_stack hwfOut hvalueWf hvalueLive⟩
        · intro m μ hm
          obtain ⟨hne, hm''⟩ := BC.Variants.lookup_set_none_eq_some hm
          obtain ⟨μ₀, hm₀⟩ := bcVariants_lookup_back hnone hm''
          rw [← hlens m μ₀ μ ⟨hm₀, hm''⟩]
          exact hlenm m μ₀ ⟨hne, hm₀⟩
        · intro m μ hm l hl hl'
          obtain ⟨hne, hm''⟩ := BC.Variants.lookup_set_none_eq_some hm
          obtain ⟨μ₀, hm₀⟩ := bcVariants_lookup_back hnone hm''
          have hll := hlens m μ₀ μ ⟨hm₀, hm''⟩
          exact (hcm m μ₀ ⟨hne, hm₀⟩ l (by omega) hl').trans
            (hfieldCompat m μ₀ μ hm₀ hm'' l (by omega) hl)
        · have hdeep := hlf.2 Γ hview
          simp only [Value.Frozen]
          simp only [BCValueAllFrozenDeep] at hview hdeep ⊢
          refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun υs hυs υ hυ => ?_⟩
          · exact hfrOut i (by omega) hi (by omega) (Values.Frozen.get hfrozen i (by omega))
              (hview μs hμsMem _ (List.getElem_mem (by omega)))
          · rcases List.mem_or_eq_of_mem_set hυs with hm | heq
            · exact hdeep υs hm υ hυ
            · cases heq
    | lit hsource _ => simp at hsource
    | var hsource _ _ => simp at hsource
    | shrBorrow hsource _ => simp at hsource
    | tuple hsource _ _ _ => simp at hsource
    | shrLoan hsource _ => simp at hsource
    | symbolic hsource _ => simp at hsource
    | ifThenElse hsource _ _ _ => simp at hsource
    | fnPtr hsource _ => simp at hsource
    | adt hsource _ _ _ _ _ => simp at hsource
    | cons hsource _ _ _ => simp at hsource
  cases hrel with
  | ifThenElseTrue hv ht hinner hpin =>
      subst hv
      subst ht
      have hother := (hsourceWf.2.2.2.1.toCompatRec hD hsourceWf.2.2.2.2.toL).symm.trans
        (hpin.toCompatRec hD hsourceWf.2.2.2.2.toL)
      cases hcp with
      | ifThenElse hs ho hc₀ hc₁ =>
          cases hs
          subst ho
          have hwcopy := (bcCopy_wf_shape (.ifThenElse rfl rfl hc₀ hc₁) hviewWf hviewCl).1
          have hclcopy := bcCopy_closed hc₁ hviewCl.2
          simp only [BC.Ty.WellFormedL.ifThenElse_iff] at hwcopy hviewWf
          have hcOther := hother.trans
            (BC.Compat.ofShapeRec hviewWf.2.2 hwcopy.2.2 hviewCl.2 hclcopy
              (bcCopy_wf_shape hc₁ hviewWf.2.2 hviewCl.2).2.symm)
          exact Value.SharedCopyFrozenResult.ifThenElse hread hcOther
            (bcCopy_wf hc₁ (hpin.wf_fwd hD hsourceWf.2.2.2.2))
            ((bcCopy_live_frozen hc₁).1 Γ halτ.unfoldStep.2) hwcopy.1
            (bcCopy_frozenDeep hc₁)
            (recurse hwf hclosed hacyc
              (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
              hal.1 hinner halτ.unfoldStep.1 hc₀
              (by apply Prod.Lex.left; simp; omega))
      | lit hs | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | fnPtr hs
      | adt hs | cons hs | variants hs => cases hs
  | ifThenElseFalse hv ht hpin hinner =>
      subst hv
      subst ht
      have hother := (hsourceWf.2.2.2.1.toCompatRec hD hsourceWf.2.2.2.2.toL).symm.trans
        (hpin.toCompatRec hD hsourceWf.2.2.2.2.toL)
      cases hcp with
      | ifThenElse hs ho hc₀ hc₁ =>
          cases hs
          subst ho
          have hwcopy := (bcCopy_wf_shape (.ifThenElse rfl rfl hc₀ hc₁) hviewWf hviewCl).1
          have hclcopy := bcCopy_closed hc₀ hviewCl.1
          simp only [BC.Ty.WellFormedL.ifThenElse_iff] at hwcopy hviewWf
          have hcOther := hother.trans
            (BC.Compat.ofShapeRec hviewWf.2.1 hwcopy.2.1 hviewCl.1 hclcopy
              (bcCopy_wf_shape hc₀ hviewWf.2.1 hviewCl.1).2.symm)
          exact Value.SharedCopyFrozenResult.ifThenElse hread hcOther
            (bcCopy_wf hc₀ (hpin.wf_fwd hD hsourceWf.2.2.2.2))
            ((bcCopy_live_frozen hc₀).1 Γ halτ.unfoldStep.1) hwcopy.1.symm
            (bcCopy_frozenDeep hc₀)
            (recurse hwf hclosed hacyc
              (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
              hal.1 hinner halτ.unfoldStep.2 hc₁
              (by apply Prod.Lex.left; simp; omega))
      | lit hs | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | fnPtr hs
      | adt hs | cons hs | variants hs => cases hs
  | symbolicElim hv ht hinner =>
      subst hv
      subst ht
      rename_i s vis lv ty
      cases hcp with
      | lit hs ho =>
          cases hs
          subst ho
          rcases shared_scalar_view hinner with he | he
          · rw [he]
            exact ⟨.lit none ⟨true, lv.lit⟩,
              .symbolicElim rfl rfl
                (.literalValue (s := s) (vis := false) (vis' := false)
                  rfl rfl (Or.inl ⟨rfl, rfl⟩)),
              by simp only [Value.toBC, Literal.toBC],
              fun _ _ => by simp only [Value.Frozen],
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit none ⟨false, lv.lit⟩,
              .symbolicElim rfl rfl
                (.literalValue (s := s) (vis := false) (vis' := false)
                  rfl rfl (Or.inl ⟨rfl, rfl⟩)),
              by simp only [Value.toBC, Literal.toBC],
              fun _ _ => by simp only [Value.Frozen],
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
      | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | ifThenElse hs | fnPtr hs
      | adt hs | cons hs | variants hs => cases hs
  | symbolicSubtype hv ht hinner =>
      subst hv
      subst ht
      rename_i s vis lv ty
      cases hcp with
      | symbolic hs ho =>
          cases hs
          subst ho
          rcases shared_scalar_view hinner with he | he
          · rw [he]
            exact ⟨.lit (some (s, true)) ⟨true, lv.lit⟩,
              .literalValue rfl rfl (Or.inr ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              fun _ _ => by simp only [Value.Frozen],
              wf_consAnon_scalar_metadata hwf hread rfl
                (by intro t visible he; cases he; exact ⟨vis, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit (some (s, true)) ⟨false, lv.lit⟩,
              .literalValue rfl rfl (Or.inr ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              fun _ _ => by simp only [Value.Frozen],
              wf_consAnon_scalar_metadata hwf hread rfl
                (by intro t visible he; cases he; exact ⟨vis, rfl⟩)⟩
      | lit hs | var hs | shrBorrow hs | tuple hs | shrLoan hs | ifThenElse hs | fnPtr hs
      | adt hs | cons hs | variants hs => cases hs
  | resLoanDeadRight ht hd hp hf hi =>
      subst ht
      cases hcp with
      | lit hs | var hs | tuple hs | shrBorrow hs | shrLoan hs | symbolic hs
      | ifThenElse hs | fnPtr hs | adt hs | cons hs | variants hs =>
          cases hs
  | resBorrowRight ht hi =>
      subst ht
      cases hcp with
      | lit hs | var hs | tuple hs | shrBorrow hs | shrLoan hs | symbolic hs
      | ifThenElse hs | fnPtr hs | adt hs | cons hs | variants hs =>
          cases hs
  | resLoan hv ha hb hp hc hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      exact ((SharedReservedRoot.resLoan hnotDead hs).copy halτ hcp).elim
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      exact ((SharedReservedRoot.resBorrow (current := .tuple []) hnotDead hs).copy halτ hcp).elim
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      exact (BC.SharedSubtype.usableMutLoan_not_copy hnotDead hs halτ hcp).elim
  | cyclicResBorrow hv ht hb hm hf hc | activatedResBorrow hv ht hi =>
      subst ht
      cases hcp with
      | lit hv | var hv | tuple hv | shrBorrow hv | shrLoan hv | symbolic hv
      | ifThenElse hv | fnPtr hv | adt hv | cons hv | variants hv =>
          cases hv
  | activatedResLoan hv ht hd hp hc hl =>
      subst ht
      cases hcp with
      | lit hv | var hv | tuple hv | shrBorrow hv | shrLoan hv | symbolic hv
      | ifThenElse hv | fnPtr hv | adt hv | cons hv | variants hv =>
          cases hv
  | activatedResLoanSkip hv hi =>
      subst hv
      obtain ⟨target, hcopy, hto, hfr, hwf'⟩ := recurse hwf hclosed hacyc
        (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResLoanSkip rfl hcopy, hto,
        fun hsource hview => hfr hsource.2.2.1 hview, hwf'⟩
  | activatedResBorrowSkip hv hi =>
      subst hv
      obtain ⟨target, hcopy, hto, hfr, hwf'⟩ := recurse hwf hclosed hacyc
        (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResBorrowSkip rfl hcopy, hto,
        fun hsource hview => hfr hsource.2.2.1 hview, hwf'⟩
  | lit hv hτ hscalar =>
      subst hv
      subst hτ
      cases hcp with
      | lit hsource htarget =>
          cases hsource
          subst htarget
          rcases hscalar.literal_view with he | he
          · rw [he]
            exact ⟨.lit none ⟨true, _⟩,
              .literalValue (s := ⟨0⟩) (vis := false) (vis' := false)
                rfl rfl (Or.inl ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              fun _ _ => by simp only [Value.Frozen],
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit none ⟨false, _⟩,
              .literalValue (s := ⟨0⟩) (vis := false) (vis' := false)
                rfl rfl (Or.inl ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              fun _ _ => by simp only [Value.Frozen],
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
      | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | ifThenElse hs | fnPtr hs
          | adt hs | cons hs
      | variants hs =>
          cases hs
  | @fnPtr _ _ _ f τs τ_fn τ_fn_0 _ _ _ _ hv hτv hs =>
      /- BC copies the shared view `τ` of the pointer, a function-pointer type
         above its pinned initial visible type; the copy `τ'` is that type, and
         `Copy-FnPtr` re-annotates with it. -/
      subst hv
      subst hτv
      obtain ⟨f_d, hf, -⟩ := id hsourceWf
      obtain ⟨⟨_, _, _, _, hτ'⟩, hsub⟩ := hcp.fnSubView (φ := τ_fn_0) hs
      have hvalid := (bcCopy_live_frozen hcp).1 Γ halτ
      have hwτ' := hsub.wf_fwd hD hsourceWf.fnPtr_pin_wf
      refine ⟨.fnPtr f τs _ τ_fn_0, .fnPtr rfl rfl hτ' hsub hvalid,
        by simp only [Value.toBC], ?_⟩
      obtain ⟨hτs, -, hval₀⟩ := hal
      have hw : (Value.fnPtr f τs τ' τ_fn_0).WellFormed D Δ Γ ∅ :=
        (hsourceWf.fnPtr_retype hf hwτ' hsub ⟨_, _, _, _, hτ'⟩).fnPtr_toStrict
          hD ⟨hτs, hvalid, hval₀⟩
      have leaf : ∀ {Q r}, Read (Value.fnPtr f τs τ' τ_fn_0) Q r →
          r = .fnPtr f τs τ' τ_fn_0 := by
        intro Q r hr
        cases Q with
        | nil => exact hr.det (.base rfl rfl)
        | cons e Q =>
            obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hc
      refine ⟨fun hsource hview => ?_, wf_consAnon_loanFree hwf rfl hw ⟨hτs, hvalid, hval₀⟩
        (fun hr' => by cases leaf hr') (fun hr' => by cases leaf hr')⟩
      simp only [Value.Frozen] at hsource ⊢
      exact ⟨hsource.1, bcCopy_frozenDeep hcp hview, hsource.2.2⟩
  | var hv hτ hcontains =>
      /- The payload is copied towards the concretization `τ_c` of the type
         variable, which is copyable: its copy has the view `copy(τ_c) ≤_∅ τ_c`,
         so it is typed at `τ_c` at `∅`, and it is frozen since `τ_c` is. -/
      rename_i name inner
      subst hv
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint =>
          injection hsource with hname
          subst hname
          subst htarget
          obtain ⟨τ_c, hlookup, hwfInner, htype, hfrozenInner, hwfτc, -, hcopyC⟩ := hsourceWf
          obtain ⟨τ'_c, hcopyBC, hback⟩ :=
            BC.Copyable.copyResult (Δ := Δ) (Γ := Γ) (hcopyC hconstraint) hwfτc.toL
          have hclC : τ_c.Closed := BC.Ty.WellFormed.closed _ hwfτc
          have hfrozenC := hwf.tyVarsWf.frozen hlookup
          have hrelInner : SharedSubtypeVT D Δ Γ inner τ_c :=
            SharedSubtypeVT.trans hD hwfInner (hwfInner.shared_toBC hD)
              (BC.SubtypeM.toSharedAny htype)
          obtain ⟨out, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
            recurse hwf hclosed hacyc (hread.append (Read.var rfl rfl (Read.base rfl rfl)))
              hal hrelInner (allValid_of_allFrozen hfrozenC) hcopyBC
              (by apply Prod.Lex.left; simp; omega)
          have houtFrozen : out.Frozen Γ :=
            hfrOut hfrozenInner (BC.Ty.AllFrozen.toDeep τ_c hclC hfrozenC)
          have houtWf := hwfOut.bindingsWf (.anon, out) (by simp [Env.consAnon])
          have houtLive := hwfOut.allLive (.anon, out) (by simp [Env.consAnon])
          have houtType : HasType D Δ Γ ∅ out τ_c := by
            unfold HasType
            rw [htoOut]
            exact hback
          have houtForget : TyVarForget Δ name → Forgettable D Δ Γ ∅ false out := by
            intro hforget
            obtain ⟨τ_f, hlookupF, hforgetC⟩ := hwf.tyVarsWf.forget hforget
            obtain rfl : τ_f = τ_c := Option.some.inj (hlookupF.symm.trans hlookup)
            exact Forgettable.of_toBC hD houtWf houtLive htoOut
              (BC.Subtype.forgettable_leftRecCS hback
                (forget_of_frozenOnly hD (hwf.tyVarsWf.typesWf hlookup) hfrozenC hforgetC))
          have htargetWf : (Value.var name out).WellFormed D Δ Γ ∅ :=
            ⟨τ_c, hlookup, houtWf.to_allowDead, houtType, houtFrozen, hwfτc, houtForget, hcopyC⟩
          exact ⟨.var name out, .var rfl rfl hconstraint hcopyOut, by simp only [Value.toBC],
            fun _ _ => houtFrozen, wf_consAnon_var htargetWf hwfOut⟩
      | lit hsource _ => simp at hsource
      | shrBorrow hsource _ => simp at hsource
      | tuple hsource _ _ _ => simp at hsource
      | shrLoan hsource _ => simp at hsource
      | symbolic hsource _ => simp at hsource
      | ifThenElse hsource _ _ _ => simp at hsource
      | fnPtr hsource _ => simp at hsource
      | adt hsource _ _ _ _ _ => simp at hsource
      | cons hsource _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource
  | tuple hv hτ hlenShared hrels =>
      subst hv
      subst hτ
      rename_i vs τs
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlenCopy hcopies =>
          subst τ'
          injection hsource
          subst_vars
          rename_i τs τs'
          classical
          have build : ∀ i, (hi : i ≤ vs.length) →
              ∃ outs : List Value,
                outs.length = i ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  Copy D Δ Γ (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (outs.get ⟨j, hjOut⟩).toBC =
                    τs'.get ⟨j, by omega⟩) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  vs[j].Frozen Γ → BCValueAllFrozenDeep Γ (τs.get ⟨j, by omega⟩) →
                    (outs.get ⟨j, hjOut⟩).Frozen Γ) ∧
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
                  ihi (by omega)
                have hreadComp : EnvRead Ω
                    ⟨ρ.pos, ρ.projs ++ [.field i]⟩ vs[i] :=
                  hread.append
                    (Read.fieldTuple rfl
                      (List.getElem?_eq_getElem hiVs) rfl
                      (Read.base rfl rfl))
                have hreadHeld : EnvRead
                    (Env.consAnonList outs.reverse Ω)
                    ⟨outs.length + ρ.pos,
                      ρ.projs ++ [.field i]⟩ vs[i] := by
                  simpa only [List.length_reverse] using
                    (consAnonList_envRead_shift
                      (held := outs.reverse) (Ω := Ω)
                      (k := ρ.pos) (P := ρ.projs ++ [.field i])
                      (r := vs[i])).2 hreadComp
                have hclosedOut :
                    Env.ClosedCycles (Env.consAnonList outs.reverse Ω) :=
                  Env.ClosedCycles.consAnonList hclosed (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).closedCycles)
                have hacycOut :
                    Env.BorrowDepAcyclic (Env.consAnonList outs.reverse Ω) :=
                  hacyc.consAnonList_noMutOrCyclicBorrow (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).noMutOrCyclicBorrow)
                obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut hreadHeld
                    (Values.AllValidLifetimes.get hal i hiVs)
                    (hrels i hiVs)
                    (BC.Tys.ValidLifetimes.get halτ.unfoldStep i (by omega))
                    (hcopies i (by omega))
                    (by apply Prod.Lex.left; have hs := Values.getElem_sizeOf_lt vs i hiVs; simp; omega)
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hcopyOne
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert htoOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact congrArg Value.toBC (List.getElem_append_left (by omega))
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using htoOne
                · intro j hj hjOut hfrozen hview
                  by_cases hji : j < i
                  · convert hfrOut j hji (by omega) hfrozen hview using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne hfrozen hview
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
            build vs.length (by omega)
          exact ⟨.tuple outs,
            .tuple rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)),
            (by
              simp only [Value.toBC]
              exact congrArg BC.Ty.tuple
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i (by omega) hi))),
            fun hfrozen hview => by
              simp only [Value.Frozen, BCValueAllFrozenDeep] at hfrozen hview ⊢
              exact Values.Frozen.of_get (fun i hi => by
                have hiSource : i < vs.length := by omega
                exact hfrOut i hiSource hi (Values.Frozen.get hfrozen i hiSource)
                  (hview _ (List.getElem_mem (by omega)))),
            wf_tuple_of_stack hwfOut⟩
      | symbolic hsource | ifThenElse hsource
      | adt hsource | cons hsource | variants hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrBorrow _ _ _ ℓ α₀ τ₀ α β τ_b τ
      hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | @shrBorrow _ _ δ τ hsource htarget =>
          subst τ'
          injection hsource with hβ hτeq
          rw [BC.LftVar.monadLift_eq_some_free] at hβ
          subst_vars
          let copied :=
            Value.shrBorrow ℓ δ τ (some δ) τ
          have hcopy : Copy D Δ Γ
              (.shrBorrow ℓ α₀ τ₀ α τ_b) copied :=
            .shrBorrow rfl rfl hshared hge
          have hwfτb :
              BC.Ty.WellFormed D Δ.toBC τ := by
            obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
            exact hshared.wf_fwd hD hwfv.2.2.1
          have hwtCopied : copied.WellFormed D Δ Γ ∅ :=
            ⟨.refl, .refl, hwfτb, hwfτb⟩
          have halCopied : copied.AllValidLifetimes Γ :=
            ⟨by
                exact BC.LftValidV_free.mp halτ.unfoldStep.1,
              halτ.unfoldStep.2,
              by
                exact BC.LftValid_some.mpr (BC.LftValidV_free.mp halτ.unfoldStep.1),
              halτ.unfoldStep.2⟩
          obtain ⟨π_l, visL, γ, v_l, hloan, hα₀γ, hrel₀⟩ :=
            hwf.sbToSl hread
          have hrootLoan := hloan.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨Α_o, hwfOut⟩ :=
            hwf.wellFormed_of_envRead hrootLoan
          have hrel' : SharedSubtypeVT D Δ Γ v_l τ :=
            SharedSubtypeVT.trans hwf.declsWf hwfOut hrel₀ hshared
          exact ⟨copied, hcopy, (by simp only [copied, Value.toBC]; rfl),
            fun _ hview => by
              simp only [BCValueAllFrozenDeep] at hview
              exact ⟨hview.1, hview.2, hview.1, hview.2⟩,
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, visL, γ, v_l, hloan,
                .trans hge hα₀γ, hrel'⟩⟩
      | symbolic hsource | ifThenElse hsource
      | adt hsource | cons hsource | variants hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrLoan _ _ _ visL ℓ α β v_inner τ
      hv hτ hinner =>
      subst hv
      subst hτ
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          have hreadInner := hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
            recurse hwf hclosed hacyc hreadInner hal.2 hinner halτ.unfoldStep.2 hcpInner
              (by apply Prod.Lex.left; simp; omega)
          exact ⟨target, .shrLoan rfl hcopy,
            htoTarget, fun hsource hview => by
              simp only [BCValueAllFrozenDeep] at hview
              exact hfr hsource.2 hview.2, hinvariant⟩
      | symbolic hsource | ifThenElse hsource
      | adt hsource | cons hsource | variants hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | botEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          hal hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .botSkip rfl hcopy,
        htoTarget, fun hsource hview => hfr hsource hview, hinvariant⟩
  | deadMutBorrowEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2.2.2.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .deadMutBorrowSkip rfl hcopy,
        htoTarget, fun hsource hview => hfr hsource.2.2.2.2.2 hview, hinvariant⟩
  | deadShrBorrowEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .deadShrBorrowSkip rfl hcopy,
        htoTarget, fun hsource hview => hfr hsource.2.2.2 hview, hinvariant⟩
  | shrLoanLeft hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .shrLoan rfl hcopy,
        htoTarget, fun hsource hview => hfr hsource.2 hview, hinvariant⟩
  | virtualMutLoanSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2.2.1 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .virtualMutLoanSkip rfl hcopy,
        htoTarget, fun hsource hview => hfr hsource.2.2.1 hview, hinvariant⟩
  | fakeMutLoanSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .fakeMutLoanSkip rfl hcopy,
        htoTarget, fun hsource hview => hfr hsource.2 hview, hinvariant⟩
  | shrLoanRight hτ hinner =>
      subst hτ
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
            recurse hwf hclosed hacyc hread hal hinner halτ.unfoldStep.2 hcpInner
              (by apply Prod.Lex.right; simp; omega)
          exact ⟨target, hcopy, htoTarget, fun hsource hview => by
            simp only [BCValueAllFrozenDeep] at hview
            exact hfr hsource hview.2, hinvariant⟩
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | adt hsource _ _ _ _ _ => simp at hsource
      | cons hsource _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget =>
          injection hsource with hβ hτeq
          rw [BC.LftVar.monadLift_eq_some_free] at hβ
          subst_vars
          obtain ⟨Α_d, hwt⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hwt.deadShrBorrow_lifetime_eq_none hal
          subst hnone
          exact (LftCtxWellFormed.not_le_none
            (BC.LftValidV_free.mp halτ.unfoldStep.1) hge).elim
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
      | adt hsource _ _ _ _ _ => simp at hsource
      | cons hsource _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hal.1 hle
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        hnotDead hshared halτ hcp).elim
  | @virtualMutLoan _ _ _ α₀ α β v_inner
      τ_f τ_view τ_seq hv hle hmem hshared =>
      subst hv
      have hα₀live : BC.LftLive Γ α₀ := by
        simpa [BC.LftValid] using hal.1
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hα₀live hle
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        hnotDead hshared halτ hcp).elim
  | cyclicMutLoan hv hmem hshared =>
      /- `SharedSubtype-CyclicMutableLoan` puts no lower bound on the shared
         view's lifetime, so — unlike `mutLoan`/`virtualMutLoan` above — it
         cannot be refuted through `usableMutLoan_not_copy`. WF-CYCLE plus the
         counted invariant rule the case out instead: were the shared view
         copyable, the retained value of the loan's partner cyclic mutable
         borrow would have nothing behind an indirection, while `BorrowDep-Loan`
         makes the pair depend on itself at a positive count. -/
      subst hv
      exact (sharedView_not_copyable hwf hclosed hacyc hread hmem hshared (hviewWf.toWF hviewCl) halτ
        (copyable_of_copy hcp)).elim
  | mutBorrow hv hτ hge hcompat hinner
  | cyclicMutBorrow hv hτ hge hcompat hshared
  | deadMutBorrow hv hτ hge hcompat hshared
  | fakeMutLoan hv hτ hle hinner
  | box hv hτ hinner
  | botBot hv hτ hcompat
  | bot hτ hcompat
  | mutBorrowDeadRight hτ _ hcompat
  | mutLoanRight hτ hinner =>
      clear recurse buildFields copyVariants
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
      | symbolic hs | ifThenElse hs => subst_vars; simp_all
      | fnPtr _ _ => simp_all
      | adt _ _ _ _ _ _ => simp_all
      | cons _ _ _ _ => simp_all
      | variants _ _ _ _ _ _ => simp_all
  | @shrBorrowDeadRight _ _ _ α τ_b hτ hdead hcompat =>
      subst hτ
      clear recurse buildFields copyVariants
      cases hcp with
      | shrBorrow hsource htarget =>
          cases α with
          | none => simp at hsource
          | some a =>
              have hlive := (BC.Ty.ValidLifetimes_shrBorrow.mp halτ).1
              simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                BC.LftValidV_free] at hlive
              exact (hdead.not_live hlive).elim
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
      | symbolic hs | ifThenElse hs => subst_vars; simp_all
      | fnPtr _ _ => simp_all
      | adt _ _ _ _ _ _ => simp_all
      | cons _ _ _ _ => simp_all
      | variants _ _ _ _ _ _ => simp_all
  | @adt _ _ _ T T_d n c αs? τs αs' τs' σf vs hv hτ hd hlenα hlenτ hcompatτ hn hσf hlen₀
      hrels₀ =>
      /- The copy is folded and re-annotated with the view's arguments
         (`Copy-Adt`). Each field is copied through its instantiated declared
         field type, which is copyable since the view is; the BC copy of that
         type is a subtype of it, which types the copied field. -/
      subst hv
      subst hτ
      obtain ⟨τf, hτf⟩ : ∃ τf, T_d.fieldTypes n αs' τs' = τf := ⟨_, rfl⟩
      have hlen : vs.length = τf.length := by
        rw [← hτf, BC.TypeDecl.length_fieldTypes]
        exact hlen₀
      have hrels : ∀ k (hk : k < vs.length) (hk' : k < τf.length),
          SharedSubtypeVT D Δ Γ vs[k] τf[k] := by
        intro k hk hk'
        subst hτf hσf
        rw [BC.TypeDecl.getElem_fieldTypes]
        exact hrels₀ k hk
      clear hrels₀
      have hτsWf := hsourceWf.2.2
      have hviewCl' := hviewCl
      obtain ⟨-, hτs'Cl⟩ := hviewCl'
      cases hcp with
      | adt hsource htarget hd₂ hC hlenC hargs =>
          subst htarget
          injection hsource with hT hαs hτs₀
          subst hT hτs₀
          have hαs' := List.map_injective_iff.mpr
            (fun a b h => BC.LftVar.ofOpt_inj.mp h) hαs
          subst hαs'
          rename_i C αs₀
          obtain rfl := hd.unique hd₂
          obtain ⟨hαlive, hτlive⟩ := BC.Ty.ValidLifetimes.adt_inv halτ
          have hcopyF : ∀ k (hk : k < τf.length), BC.Copyable D Δ.toBC τf[k] := by
            intro k hk
            subst hτf
            exact BC.Copyable.fieldTypes hD hd hC (by simpa using hlenα.symm) hlenC hargs n
              (List.getElem_mem hk)
          have hvalidF : ∀ k (hk : k < τf.length), BC.Ty.ValidLifetimes Γ τf[k] := by
            intro k hk
            subst hτf
            refine BC.TypeDecl.fieldTypes_allLive (fun α hα => ?_) (fun τ hτ => ?_) n
              (List.getElem_mem hk)
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
              exact hαlive i hi
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              exact hτlive j hj
          have hwfF : ∀ k (hk : k < τf.length),
              τf[k].WellFormedL D Δ.toBC ∧ τf[k].Closed := by
            intro k hk
            subst hτf
            exact ⟨BC.TypeDecl.fieldTypes_wellFormedL hD hd hviewWf k hk hτs'Cl,
              BC.TypeDecl.fieldTypes_getElem_closed hD hd hτs'Cl k hk⟩
          classical
          have build : ∀ i, (hi : i ≤ vs.length) →
              ∃ outs : List Value,
                outs.length = i ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  Copy D Δ Γ (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  HasType D Δ Γ ∅ (outs.get ⟨j, hjOut⟩) (τf.get ⟨j, by omega⟩) ∧
                  CompatType D (outs.get ⟨j, hjOut⟩) (τf.get ⟨j, by omega⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  vs[j].Frozen Γ → BCValueAllFrozenDeep Γ (τf.get ⟨j, by omega⟩) →
                    (outs.get ⟨j, hjOut⟩).Frozen Γ) ∧
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                have hiF : i < τf.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htyOut, hfrOut, hwfOut⟩ :=
                  ihi (by omega)
                have hreadField : Read (.adt T n c αs? τs vs) [.field i] vs[i] :=
                  Read.fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl (Read.base rfl rfl)
                have hreadHeld : EnvRead
                    (Env.consAnonList outs.reverse Ω)
                    ⟨outs.length + ρ.pos,
                      ρ.projs ++ [.field i]⟩ vs[i] := by
                  simpa only [List.length_reverse] using
                    (consAnonList_envRead_shift
                      (held := outs.reverse) (Ω := Ω)
                      (k := ρ.pos) (P := ρ.projs ++ [.field i])
                      (r := vs[i])).2 (hread.append hreadField)
                have hclosedOut :
                    Env.ClosedCycles (Env.consAnonList outs.reverse Ω) :=
                  Env.ClosedCycles.consAnonList hclosed (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).closedCycles)
                have hacycOut :
                    Env.BorrowDepAcyclic (Env.consAnonList outs.reverse Ω) :=
                  hacyc.consAnonList_noMutOrCyclicBorrow (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).noMutOrCyclicBorrow)
                obtain ⟨σ', hcopyF', hsubF⟩ :=
                  BC.Copyable.copyResult (Δ := Δ) (Γ := Γ) (hcopyF i hiF) (hwfF i hiF).1
                obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut hreadHeld
                    (hal.read hreadField)
                    (hrels i hiVs hiF)
                    (hvalidF i hiF)
                    hcopyF'
                    (by
                      apply Prod.Lex.left
                      have hs := Values.getElem_sizeOf_lt vs i hiVs
                      simp
                      omega)
                have htyOne : HasType D Δ Γ ∅ out τf[i] := by
                  unfold HasType
                  rw [htoOne]
                  exact hsubF
                have hcompatOne : CompatType D out τf[i] := by
                  obtain ⟨hwk, hclk⟩ := hwfF i hiF
                  have hsh := bcCopy_wf_shape hcopyF' hwk hclk
                  unfold CompatType
                  rw [htoOne]
                  exact (BC.Compat.ofShapeRec hwk hsh.1 hclk (bcCopy_closed hcopyF' hclk)
                    hsh.2.symm).symm
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hcopyOne
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert htyOut j hji (by omega) using 2
                    · simp only [List.get_eq_getElem]
                      exact List.getElem_append_left (by omega)
                    · simp only [List.get_eq_getElem]
                      exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using And.intro htyOne hcompatOne
                · intro j hj hjOut hfrozen hview
                  by_cases hji : j < i
                  · convert hfrOut j hji (by omega) hfrozen hview using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne hfrozen hview
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htyOut, hfrOut, hwfOut⟩ :=
            build vs.length (by omega)
          have hτs'Wf : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact (hcompatτ j (by omega)).wf_fwd hD (hτsWf _ (List.getElem_mem (by omega)))
          have hfieldsTy : ∀ k (hk : k < outs.length) (hk' : k < τf.length),
              HasType D Δ Γ ∅ outs[k] τf[k] ∧ CompatType D outs[k] τf[k] := by
            intro k hk hk'
            simpa only [List.get_eq_getElem] using htyOut k (by omega) hk
          have hvalueWf : (Value.adt T n false (some (αs₀.map some)) τs' outs).WellFormed
              D Δ Γ ∅ := by
            refine ⟨⟨T_d, hd, by simp, fun αs h => by cases h; exact hlenα,
              hlenC, hn, ?_⟩, Values.WellFormed.of_stack hwfOut, hτs'Wf⟩
            intro αs₁ τf' hτf'
            have hαs₁ : αs₁ = αs₀.map some := rfl
            rw [hαs₁, hτf] at hτf'
            subst hτf'
            exact ⟨by omega, fun k hk hk' => (hfieldsTy k hk hk').2,
              fun _ k hk hk' => (hfieldsTy k hk hk').1⟩
          have hvalueLive : (Value.adt T n false (some (αs₀.map some)) τs' outs).AllValidLifetimes
              Γ := by
            refine ⟨fun α hα => ?_, fun τ hτ => ?_, Values.AllValidLifetimes.of_stack hwfOut⟩
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
              exact hαlive i hi
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              exact hτlive j hj
          refine ⟨.adt T n false (some (αs₀.map some)) τs' outs,
            .adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) hlenτ hcompatτ
              (fun _ => ⟨αs₀.map some, rfl, hlenα, hn, halτ, fun σ' hσ' k hk hk' => by
                subst hσ'
                have hkF : k < τf.length := by
                  rw [← hτf, BC.TypeDecl.length_fieldTypes]
                  exact hk'
                have hty := (hfieldsTy k hk hkF).1
                subst hτf
                rw [BC.TypeDecl.getElem_fieldTypes] at hty
                exact hty⟩),
            (by
              simp only [Value.toBC]
              rw [coe_list_ofOpt]),
            fun hfrozen hview => ?_,
            wf_adtValue_of_stack hwfOut hvalueWf hvalueLive⟩
          have hfields := BCValueAllFrozenDeep.fieldTypes hD hd hn (by simpa using hlenα.symm) hview
          rw [hτf] at hfields
          simp only [BCValueAllFrozenDeep] at hview
          simp only [Value.Frozen] at hfrozen ⊢
          refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun _ => ⟨αs₀.map some, rfl, ?_, hview.2⟩⟩
          · have hiSource : i < vs.length := by omega
            exact hfrOut i hiSource hi (Values.Frozen.get hfrozen.1 i hiSource)
              (hfields _ (List.getElem_mem (by omega)))
          · intro α hα
            have hα' := hview.1 _ (List.mem_map_of_mem (f := BC.LftVar.ofOpt) hα)
            rcases α with _ | a
            · exact hα'.elim
            · exact hα'
      | lit hsource _ => simp at hsource
      | var hsource _ _ => simp at hsource
      | shrBorrow hsource _ => simp at hsource
      | tuple hsource _ _ _ => simp at hsource
      | shrLoan hsource _ => simp at hsource
      | symbolic hsource _ => simp at hsource
      | ifThenElse hsource _ _ _ => simp at hsource
      | fnPtr hsource _ => simp at hsource
      | cons hsource _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource
  | @cons _ _ _ T n c αs? τs τs' vs μs hv hτ hlenτ hcompatτ hlenShared hrels =>
      /- The copy is a constructor application re-annotated with the view's type
         arguments (`Copy-Adt`); its fields are copied through the field views. -/
      subst hv
      subst hτ
      obtain ⟨⟨T_d, hd, -, -, -, -, -⟩, -, hτsWf⟩ := hsourceWf
      obtain ⟨hτs'L, ⟨T_d', hd', hlenτ', hn, hlenf, hcompatF⟩, hμsL⟩ :=
        BC.Ty.WellFormedL.cons_iff.mp hviewWf
      obtain rfl := hd.unique hd'
      have hμsCl := BC.Tys.LC_iff.mp hviewCl.2
      cases hcp with
      | cons hsource htarget hlenCopy hcopies =>
          subst htarget
          injection hsource with hT hn' hτs hμs
          subst hT hn' hτs hμs
          rename_i μs'
          classical
          have build : ∀ i, (hi : i ≤ vs.length) →
              ∃ outs : List Value,
                outs.length = i ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  Copy D Δ Γ (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (outs.get ⟨j, hjOut⟩).toBC =
                    μs'.get ⟨j, by omega⟩) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  vs[j].Frozen Γ → BCValueAllFrozenDeep Γ (μs.get ⟨j, by omega⟩) →
                    (outs.get ⟨j, hjOut⟩).Frozen Γ) ∧
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
                  ihi (by omega)
                have hreadField : Read (.adt T n c αs? τs vs) [.field i] vs[i] :=
                  Read.fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl (Read.base rfl rfl)
                have hreadComp : EnvRead Ω
                    ⟨ρ.pos, ρ.projs ++ [.field i]⟩ vs[i] :=
                  hread.append hreadField
                have hreadHeld : EnvRead
                    (Env.consAnonList outs.reverse Ω)
                    ⟨outs.length + ρ.pos,
                      ρ.projs ++ [.field i]⟩ vs[i] := by
                  simpa only [List.length_reverse] using
                    (consAnonList_envRead_shift
                      (held := outs.reverse) (Ω := Ω)
                      (k := ρ.pos) (P := ρ.projs ++ [.field i])
                      (r := vs[i])).2 hreadComp
                have hclosedOut :
                    Env.ClosedCycles (Env.consAnonList outs.reverse Ω) :=
                  Env.ClosedCycles.consAnonList hclosed (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).closedCycles)
                have hacycOut :
                    Env.BorrowDepAcyclic (Env.consAnonList outs.reverse Ω) :=
                  hacyc.consAnonList_noMutOrCyclicBorrow (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).noMutOrCyclicBorrow)
                obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut hreadHeld
                    (hal.read hreadField)
                    (hrels i hiVs)
                    (BC.Tys.ValidLifetimes.get halτ.unfoldStep i (by omega))
                    (hcopies i (by omega))
                    (by
                      apply Prod.Lex.left
                      have hs := Values.getElem_sizeOf_lt vs i hiVs
                      simp
                      omega)
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hcopyOne
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert htoOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact congrArg Value.toBC (List.getElem_append_left (by omega))
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using htoOne
                · intro j hj hjOut hfrozen hview
                  by_cases hji : j < i
                  · convert hfrOut j hji (by omega) hfrozen hview using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne hfrozen hview
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
            build vs.length (by omega)
          have hτs'Wf : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact (hcompatτ j (by omega)).wf_fwd hD (hτsWf _ (List.getElem_mem (by omega)))
          have hcompatOut : ∀ k (hk : k < outs.length)
              (hk' : k < (T_d.fieldTypes n
                (List.replicate T_d.lifetimes.length none) τs').length),
              CompatType D outs[k] (T_d.fieldTypes n
                (List.replicate T_d.lifetimes.length none) τs')[k] := by
            intro k hk hk'
            have hkμ : k < μs.length := by omega
            have hwk := hμsL _ (List.getElem_mem hkμ)
            have hclk := hμsCl _ (List.getElem_mem hkμ)
            have hsh := bcCopy_wf_shape (hcopies k hkμ) hwk hclk
            have hc : BC.Compat D μs[k] μs'[k] :=
              BC.Compat.ofShapeRec hwk hsh.1 hclk (bcCopy_closed (hcopies k hkμ) hclk)
                hsh.2.symm
            have hto_k : outs[k].toBC = μs'[k] := by
              simpa only [List.get_eq_getElem] using htoOut k (by omega) hk
            unfold CompatType
            rw [hto_k]
            exact (hcompatF k hk' hkμ).trans hc |>.symm
          exact ⟨.adt T n true none τs' outs,
            .adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) hlenτ hcompatτ
              (fun h => by cases h),
            (by
              simp only [Value.toBC]
              exact congrArg (BC.Ty.cons T n τs')
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i (by omega) hi))),
            fun hfrozen hview => by
              simp only [Value.Frozen, BCValueAllFrozenDeep] at hfrozen hview ⊢
              refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun h => by cases h⟩
              have hiSource : i < vs.length := by omega
              exact hfrOut i hiSource hi (Values.Frozen.get hfrozen.1 i hiSource)
                (hview _ (List.getElem_mem (by omega))),
            wf_cons_of_stack hwfOut hd hn (by simp) hlenτ' rfl
              (by rw [hlenOut]; omega) hcompatOut hτs'Wf⟩
      | lit hsource _ => simp at hsource
      | var hsource _ _ => simp at hsource
      | shrBorrow hsource _ => simp at hsource
      | tuple hsource _ _ _ => simp at hsource
      | shrLoan hsource _ => simp at hsource
      | symbolic hsource _ => simp at hsource
      | ifThenElse hsource _ _ _ => simp at hsource
      | fnPtr hsource _ => simp at hsource
      | adt hsource _ _ _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource

  | @consVariants _ _ _ T T_d n c αs? τs τs' vs V' μs σ hv hτ hd hlenτ hcompatτ hlenV' hlk hlen
      hrels hσ hlenm hcm =>
      subst hv hσ
      obtain ⟨target, hc, hto, hfr, hw⟩ := copyVariants hτ
        (fun i hi => Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (Read.base rfl rfl))
        (fun i hi => by
          have hs := Values.getElem_sizeOf_lt vs i hi
          simp
          omega)
        hd hlenτ hcompatτ hlenV' hlk hlen hrels hlenm hcm
      exact ⟨target, hc, hto, fun hfrozen hview => hfr hfrozen.1 hview, hw⟩
  | @variants _ _ _ T T_d n τs τs' vs V V' μs σ hv hτ hd hlenτ hcompatτ hlenV' hlk hlen hrels hσ
      hlenm hcm =>
      subst hv hσ
      obtain ⟨target, hc, hto, hfr, hw⟩ := copyVariants (c := true) (αs? := none) hτ
        (fun i hi => Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (Read.base rfl rfl))
        (fun i hi => by
          have hs := Values.getElem_sizeOf_lt vs i hi
          simp
          omega)
        hd hlenτ hcompatτ hlenV' hlk hlen hrels hlenm hcm
      exact ⟨target, .variantsSkip rfl hc, hto, fun hfrozen hview => hfr hfrozen.1 hview, hw⟩
  | @variantsCons _ _ _ T n τs τs' V vs μs hv hτ hlenτ hcompatτ hlenShared hrels =>
      /- As `SharedSubtype-Cons`, through the actual constructor of the set of
         variants (`Copy-Variants-Skip`). -/
      subst hv
      subst hτ
      obtain ⟨hτs'L, ⟨T_d, hd, hlenτ', hn, hlenf, hcompatF⟩, hμsL⟩ :=
        BC.Ty.WellFormedL.cons_iff.mp hviewWf
      have hτs'Cl := BC.Tys.LC_iff.mp hviewCl.1
      have hμsCl := BC.Tys.LC_iff.mp hviewCl.2
      cases hcp with
      | cons hsource htarget hlenCopy hcopies =>
          subst htarget
          injection hsource with hT hn' hτs hμs
          subst hT hn' hτs hμs
          rename_i μs'
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
            buildFields vs μs μs' hlenShared hlenCopy
              (fun i hi => Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl
                (Read.base rfl rfl))
              (fun i hi => by
                have hs := Values.getElem_sizeOf_lt vs i hi
                simp
                omega)
              (fun i hi _ => hrels i hi)
              (fun i hi => BC.Tys.ValidLifetimes.get halτ.unfoldStep i hi)
              (fun i hi _ => hcopies i hi)
          have hτs'Wf : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := fun τ hτ =>
            BC.Ty.WellFormed.iff_closed_L.mpr ⟨hτs'Cl τ hτ, hτs'L τ hτ⟩
          have hcompatOut : ∀ k (hk : k < outs.length)
              (hk' : k < (T_d.fieldTypes n
                (List.replicate T_d.lifetimes.length none) τs').length),
              CompatType D outs[k] (T_d.fieldTypes n
                (List.replicate T_d.lifetimes.length none) τs')[k] := by
            intro k hk hk'
            have hkμ : k < μs.length := by omega
            have hwk := hμsL _ (List.getElem_mem hkμ)
            have hclk := hμsCl _ (List.getElem_mem hkμ)
            have hsh := bcCopy_wf_shape (hcopies k hkμ) hwk hclk
            have hc : BC.Compat D μs[k] μs'[k] :=
              BC.Compat.ofShapeRec hwk hsh.1 hclk (bcCopy_closed (hcopies k hkμ) hclk)
                hsh.2.symm
            unfold CompatType
            rw [htoOut k hk (by omega)]
            exact (hcompatF k hk' hkμ).trans hc |>.symm
          exact ⟨.adt T n true none τs' outs,
            .variantsSkip rfl (.adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) hlenτ hcompatτ
              (fun h => by cases h)),
            (by
              simp only [Value.toBC]
              exact congrArg (BC.Ty.cons T n τs')
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i hi (by omega)))),
            fun hfrozen hview => by
              simp only [Value.Frozen, BCValueAllFrozenDeep] at hfrozen hview ⊢
              refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun h => by cases h⟩
              have hiSource : i < vs.length := by omega
              exact hfrOut i hiSource hi (by omega) (Values.Frozen.get hfrozen.1 i hiSource)
                (hview _ (List.getElem_mem (by omega))),
            wf_cons_of_stack hwfOut hd hn (by simp) hlenτ' rfl
              (by rw [hlenOut]; omega) hcompatOut hτs'Wf⟩
      | lit hsource _ => simp at hsource
      | var hsource _ _ => simp at hsource
      | shrBorrow hsource _ => simp at hsource
      | tuple hsource _ _ _ => simp at hsource
      | shrLoan hsource _ => simp at hsource
      | symbolic hsource _ => simp at hsource
      | ifThenElse hsource _ _ _ => simp at hsource
      | fnPtr hsource _ => simp at hsource
      | adt hsource _ _ _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource
  | @variantsAdt _ _ _ T T_d n τs V αs' τs' σf vs hv hτ hd hlenα hlenτ hcompatτ hn hσf hlen₀
      hrels₀ =>
      /- As `SharedSubtype-Adt`, through the actual constructor of the set of
         variants (`Copy-Variants-Skip`). -/
      subst hv
      subst hτ
      obtain ⟨τf, hτf⟩ : ∃ τf, T_d.fieldTypes n αs' τs' = τf := ⟨_, rfl⟩
      have hlen : vs.length = τf.length := by
        rw [← hτf, BC.TypeDecl.length_fieldTypes]
        exact hlen₀
      have hrels : ∀ k (hk : k < vs.length) (hk' : k < τf.length),
          SharedSubtypeVT D Δ Γ vs[k] τf[k] := by
        intro k hk hk'
        subst hτf hσf
        rw [BC.TypeDecl.getElem_fieldTypes]
        exact hrels₀ k hk
      clear hrels₀
      obtain ⟨T_dF, -, -, hbcF, -⟩ := hsourceWf.2.1
      have hτsWf := (BC.Ty.WellFormed.variants_inv hbcF).1
      have hviewCl' := hviewCl
      obtain ⟨-, hτs'Cl⟩ := hviewCl'
      cases hcp with
      | adt hsource htarget hd₂ hC hlenC hargs =>
          subst htarget
          injection hsource with hT hαs hτs₀
          subst hT hτs₀
          have hαs' := List.map_injective_iff.mpr
            (fun a b h => BC.LftVar.ofOpt_inj.mp h) hαs
          subst hαs'
          rename_i C αs₀
          obtain rfl := hd.unique hd₂
          obtain ⟨hαlive, hτlive⟩ := BC.Ty.ValidLifetimes.adt_inv halτ
          have hcopyF : ∀ k (hk : k < τf.length), BC.Copyable D Δ.toBC τf[k] := by
            intro k hk
            subst hτf
            exact BC.Copyable.fieldTypes hD hd hC (by simpa using hlenα.symm) hlenC hargs n
              (List.getElem_mem hk)
          have hvalidF : ∀ k (hk : k < τf.length), BC.Ty.ValidLifetimes Γ τf[k] := by
            intro k hk
            subst hτf
            refine BC.TypeDecl.fieldTypes_allLive (fun α hα => ?_) (fun τ hτ => ?_) n
              (List.getElem_mem hk)
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
              exact hαlive i hi
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              exact hτlive j hj
          have hwfF : ∀ k (hk : k < τf.length),
              τf[k].WellFormedL D Δ.toBC ∧ τf[k].Closed := by
            intro k hk
            subst hτf
            exact ⟨BC.TypeDecl.fieldTypes_wellFormedL hD hd hviewWf k hk hτs'Cl,
              BC.TypeDecl.fieldTypes_getElem_closed hD hd hτs'Cl k hk⟩
          have hres : ∀ k : Fin τf.length, ∃ σ', BC.Copy D Δ.toBC τf[k] σ' ∧
              BC.Subtype D Δ.toBC Γ ∅ σ' τf[k] := fun k =>
            BC.Copyable.copyResult (Δ := Δ) (Γ := Γ) (hcopyF k k.2) (hwfF k k.2).1
          choose σfn hσfn using hres
          have hσlen : (List.ofFn σfn).length = τf.length := List.length_ofFn
          have hσget : ∀ k (hk : k < (List.ofFn σfn).length) (hk' : k < τf.length),
              (List.ofFn σfn)[k] = σfn ⟨k, hk'⟩ := by
            intro k hk hk'
            simp
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
            buildFields vs τf (List.ofFn σfn) hlen hσlen.symm
              (fun i hi => Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl
                (Read.base rfl rfl))
              (fun i hi => by
                have hs := Values.getElem_sizeOf_lt vs i hi
                simp
                omega)
              hrels hvalidF
              (fun i hi hi' => by
                rw [hσget i hi' hi]
                exact (hσfn ⟨i, hi⟩).1)
          have hτs'Wf : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact (hcompatτ j (by omega)).wf_fwd hD (hτsWf _ (List.getElem_mem (by omega)))
          have hfieldsTy : ∀ k (hk : k < outs.length) (hk' : k < τf.length),
              HasType D Δ Γ ∅ outs[k] τf[k] ∧ CompatType D outs[k] τf[k] := by
            intro k hk hk'
            have hto := htoOut k hk (by omega)
            rw [hσget k (by omega) hk'] at hto
            obtain ⟨hcpk, hsubk⟩ := hσfn ⟨k, hk'⟩
            obtain ⟨hwk, hclk⟩ := hwfF k hk'
            have hsh := bcCopy_wf_shape hcpk hwk hclk
            refine ⟨?_, ?_⟩
            · unfold HasType
              rw [hto]
              exact hsubk
            · unfold CompatType
              rw [hto]
              exact (BC.Compat.ofShapeRec hwk hsh.1 hclk (bcCopy_closed hcpk hclk)
                hsh.2.symm).symm
          have hvalueWf : (Value.adt T n false (some (αs₀.map some)) τs' outs).WellFormed
              D Δ Γ ∅ := by
            refine ⟨⟨T_d, hd, by simp, fun αs h => by cases h; exact hlenα,
              hlenC, hn, ?_⟩, Values.WellFormed.of_stack hwfOut, hτs'Wf⟩
            intro αs₁ τf' hτf'
            have hαs₁ : αs₁ = αs₀.map some := rfl
            rw [hαs₁, hτf] at hτf'
            subst hτf'
            exact ⟨by omega, fun k hk hk' => (hfieldsTy k hk hk').2,
              fun _ k hk hk' => (hfieldsTy k hk hk').1⟩
          have hvalueLive : (Value.adt T n false (some (αs₀.map some)) τs' outs).AllValidLifetimes
              Γ := by
            refine ⟨fun α hα => ?_, fun τ hτ => ?_, Values.AllValidLifetimes.of_stack hwfOut⟩
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
              exact hαlive i hi
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              exact hτlive j hj
          refine ⟨.adt T n false (some (αs₀.map some)) τs' outs,
            .variantsSkip rfl (.adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) hlenτ hcompatτ
              (fun _ => ⟨αs₀.map some, rfl, hlenα, hn, halτ, fun σ' hσ' k hk hk' => by
                subst hσ'
                have hkF : k < τf.length := by
                  rw [← hτf, BC.TypeDecl.length_fieldTypes]
                  exact hk'
                have hty := (hfieldsTy k hk hkF).1
                subst hτf
                rw [BC.TypeDecl.getElem_fieldTypes] at hty
                exact hty⟩)),
            (by
              simp only [Value.toBC]
              rw [coe_list_ofOpt]),
            fun hfrozen hview => ?_,
            wf_adtValue_of_stack hwfOut hvalueWf hvalueLive⟩
          have hfields := BCValueAllFrozenDeep.fieldTypes hD hd hn (by simpa using hlenα.symm) hview
          rw [hτf] at hfields
          simp only [BCValueAllFrozenDeep] at hview
          simp only [Value.Frozen] at hfrozen ⊢
          refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun _ => ⟨αs₀.map some, rfl, ?_, hview.2⟩⟩
          · have hiSource : i < vs.length := by omega
            exact hfrOut i hiSource hi (by omega) (Values.Frozen.get hfrozen.1 i hiSource)
              (hfields _ (List.getElem_mem (by omega)))
          · intro α hα
            have hα' := hview.1 _ (List.mem_map_of_mem (f := BC.LftVar.ofOpt) hα)
            rcases α with _ | a
            · exact hα'.elim
            · exact hα'
      | lit hsource _ => simp at hsource
      | var hsource _ _ => simp at hsource
      | shrBorrow hsource _ => simp at hsource
      | tuple hsource _ _ _ => simp at hsource
      | shrLoan hsource _ => simp at hsource
      | symbolic hsource _ => simp at hsource
      | ifThenElse hsource _ _ _ => simp at hsource
      | fnPtr hsource _ => simp at hsource
      | cons hsource _ _ _ => simp at hsource
      | variants hsource _ _ _ _ _ => simp at hsource

/-- Copying a value through a shared view (`Value.sharedCopyFrozen` without its
    frozen part). -/
theorem Value.sharedCopy (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {v : Value} {τ τ' : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes Γ v)
    (hrel : SharedSubtypeVT D Δ Γ v τ)
    (halτ : BC.Ty.ValidLifetimes Γ τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    Value.ExactCopyResult D Δ Γ Ω v τ' := by
  obtain ⟨target, hcopy, hto, -, hinv⟩ :=
    Value.sharedCopyFrozen hD hwf hclosed hacyc hread hal hrel halτ hcp
  exact ⟨target, hcopy, hto, hinv⟩

/-- Copying an LLBCα value at its *own* BC type: a well-formed value is a
    shared subtype of its own view (`Value.WellFormed.shared_toBC`), so this is
    `Value.sharedCopyFrozen` at that view, which is deep frozen as soon as the
    value is frozen (`ToBC.frozenDeep`). -/
theorem Value.exactCopy (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {v : Value} {τ τ' : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ v)
    (hto : v.toBC = τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  subst hto
  obtain ⟨Α, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
  have hal := hwf.allLive_of_envRead hread
  obtain ⟨target, hcopy, htoTarget, hfr, hinv⟩ :=
    Value.sharedCopyFrozen hD hwf hclosed hacyc hread hal (hsourceWf.shared_toBC hD)
      (toBC_allLive (hsourceWf.weak hD) hal rfl) hcp
  exact ⟨target, hcopy, htoTarget, fun hfrozen => hfr hfrozen (ToBC.frozenDeep rfl hfrozen), hinv⟩

/-- Copy introduces no new semantic symbolic ids. Layout annotations are untouched
by `substSymbols` on both sides. -/
theorem copy_substSymbolicIds_eq_of_source_eq {Δ : BC.TyVarCtx}
    {τ τ' : BC.Ty} (h : BC.Copy D Δ τ τ') (σ : SymbolicId → SymbolicId) :
    τ.substSymbolicIds σ = τ → τ'.substSymbolicIds σ = τ' := by
  induction h with
  | lit hs ht =>
      intro he
      subst ht
      simp only [BC.Ty.substSymbolicIds]
  | fnPtr hs ht =>
      intro he
      rw [ht, ← hs]
      exact he
  | var hs ht hc =>
      intro he
      subst ht
      simp only [BC.Ty.substSymbolicIds]
  | symbolic hs ht =>
      intro he
      rw [ht, ← hs]
      exact he
  | shrBorrow hs ht =>
      intro he
      rw [ht, ← hs]
      exact he
  | shrLoan hs hc ih =>
      intro he
      subst hs
      simp only [BC.Ty.substSymbolicIds] at he
      exact ih (BC.Ty.shrLoan.inj he).2
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      intro he
      subst hs
      subst ht
      simp only [BC.Ty.substSymbolicIds] at he
      obtain ⟨hs, h₀, h₁⟩ := BC.Ty.ifThenElse.inj he
      simp only [BC.Ty.substSymbolicIds, hs, ih₀ h₀, ih₁ h₁]
  | tuple hs ht hlen hc ih =>
      intro he
      subst hs
      subst ht
      rename_i τs τs'
      simp only [BC.Ty.substSymbolicIds] at he
      have hmap := BC.Ty.tuple.inj he
      simp only [BC.Ty.substSymbolicIds]
      apply congrArg BC.Ty.tuple
      apply List.ext_getElem
      · simp only [List.length_map]
      · intro i hi hi'
        have hiSource : i < τs.length := by omega
        have hget := congrArg (fun xs : List BC.Ty => xs[i]?) hmap
        have hfixed : τs[i].substSymbolicIds σ = τs[i] := by
          simpa only [List.getElem?_map, List.getElem?_eq_getElem hiSource,
            Option.map_some, Option.some.injEq] using hget
        simpa only [List.getElem_map] using ih i hiSource hfixed
  | adt hs ht hd hC hlen hargs =>
      intro he
      rw [ht, ← hs]
      exact he
  | cons hs ht hlen hc ih =>
      intro he
      subst hs
      subst ht
      rename_i T n τs υs υs'
      simp only [BC.Ty.substSymbolicIds] at he
      obtain ⟨-, -, hτs, hmap⟩ := BC.Ty.cons.inj he
      simp only [BC.Ty.substSymbolicIds]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_map]
      · intro i hi hi'
        have hiSource : i < υs.length := by
          simp only [List.length_map] at hi
          omega
        have hget := congrArg (fun xs : List BC.Ty => xs[i]?) hmap
        have hfixed : υs[i].substSymbolicIds σ = υs[i] := by
          simpa only [List.getElem?_map, List.getElem?_eq_getElem hiSource,
            Option.map_some, Option.some.injEq] using hget
        simpa only [List.getElem_map] using ih i hiSource hfixed
  | variants hs ht hlen hnone hlens hc ih =>
      intro he
      subst hs
      subst ht
      rename_i T τs V V'
      rw [BC.Ty.substSymbolicIds_variants] at he ⊢
      have hV := (BC.Ty.variants.inj he).2.2
      congr 1
      apply BC.Variants.map_optMap_id
      intro υs' hυs'
      obtain ⟨n, hn'⟩ := BC.Variants.exists_lookup_of_mem hυs'
      obtain ⟨υs, hn⟩ := bcVariants_lookup_back hnone hn'
      have hl := hlens n υs υs' ⟨hn, hn'⟩
      have hlk := congrArg (fun W => BC.Variants.lookup W n) hV
      simp only [BC.Variants.lookup_map_optMap, hn, Option.map_some, Option.some.injEq] at hlk
      apply List.ext_getElem (by simp only [List.length_map])
      intro k hk hk'
      have hkυ : k < υs.length := by omega
      have hfix : υs[k].substSymbolicIds σ = υs[k] := by
        have hget := congrArg (fun xs : List BC.Ty => xs[k]?) hlk
        simpa only [List.getElem?_map, List.getElem?_eq_getElem hkυ, Option.map_some,
          Option.some.injEq] using hget
      simpa only [List.getElem_map] using ih n υs υs' ⟨hn, hn'⟩ k hkυ hk' hfix

theorem opCopy_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Ty}
    {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    OpSimHeld D Δ Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have haccFull :
      BC.Env.PlaceProj Γ (Env.consAnonList held Ω).toBC
        p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hpl, hrel, hread, hal⟩ :=
    access_shared hwf hacyc haccFull
  obtain ⟨i, Pi⟩ := π
  have halτ : BC.Ty.ValidLifetimes Γ τ :=
    access_toBC_allLive hwf haccFull
  obtain ⟨target, hcopy, htoTarget, hwfTarget⟩ :=
    Value.sharedCopy hwf.declsWf hwf hclosed hacyc hread hal hrel halτ hcp
  refine ⟨Ω, target,
    EvalOp.copy rfl hpl hcopy rfl,
    ?_, rfl, htoTarget⟩
  refine ⟨⟨by simpa [Env.consAnonList] using hwfTarget, hanon, hfrozen⟩, ?_,
    hacyc.consAnon_noMutOrCyclicBorrow hcopy.noMutOrCyclicBorrow⟩
  exact Env.ClosedCycles.consAnon (w := target) hclosed
    hcopy.closedCycles

/-- Namespace bookkeeping for the exact shared-view COPY realization. -/
theorem opCopy_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {p : BC.Place} {τ τ' : BC.Ty}
    {π : BC.Path} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .immut τ π)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = τ' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.Env.PlaceProj Γ Ω.toBC p .immut (τ.substSymbolicIds ρ) π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hacc.substSymbolicIds ρ
  have hback : (τ.substSymbolicIds ρ).substSymbolicIds ν = τ := by
    exact BC.Env.PlaceProj.det (hacc₀.substSymbolicIds ν) hacc
  have htarget : (τ'.substSymbolicIds ρ).substSymbolicIds ν = τ' := by
    rw [BC.Ty.substSymbolicIds_comp] at hback ⊢
    exact copy_substSymbolicIds_eq_of_source_eq hcp (ν ∘ ρ) hback
  obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
    opCopy_sim_held hinv hacc₀ (hcp.substSymbolicIds ρ)
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact congrArg (BC.Env.substSymbolicIds ν) hb
  · exact (congrArg (BC.Ty.substSymbolicIds ν) ht).trans htarget

/-- Build composite witnesses from a complete primitive-choice certificate.
The singleton-literal branch requires its own `literalValue` choice: the
opaque `lit` choice alone does not preserve an arbitrary output property. -/
theorem operand_sim_held_realization_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env} {ν : SymbolicId → SymbolicId}
    {P : Env → Prop} (hchoices : OperandRealizationWithNamespace D Δ Γ ν P)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBCWithSymbolicIds ν = Ω_r →
      P (Env.consAnonList held Ω) →
      OpSimHeldWithNamespace D Δ Γ ν P held Ω op τ Ω_r' := by
  induction hbc with
  | literalValue hop hτ =>
      intro held Ω hinv hΩ hP
      subst hop; subst hτ
      simpa [hΩ] using hchoices.literalValue hinv hP
  | move hop hacc hmv hwr =>
      intro held Ω hinv hΩ hP
      subst hop
      rw [← hΩ] at hacc hwr
      exact hchoices.move hinv hP hacc hmv hwr
  | copy hop hacc hcp =>
      intro held Ω hinv hΩ hP
      subst hop
      rw [← hΩ] at hacc
      simpa [hΩ] using hchoices.copy hinv hP hacc hcp
  | literal hop hτ =>
      intro held Ω hinv hΩ hP
      subst hop
      subst hτ
      simpa [hΩ] using hchoices.lit hinv hP
  | tuple hop hτ hops htypes henvs hfirst hlast hsteps ih =>
      intro held Ω hinv hΩ hP
      subst hop
      rename_i ops τs Ωs
      subst hops
      classical
      have build : ∀ i, (hi : i ≤ ops.length) →
          ∃ (vals : List Value) (envs : List Env) (cur : Env),
            ∃ hlenVals : vals.length = i,
            ∃ hlenEnvs : envs.length = i + 1,
            envs[0] = Env.consAnonList held Ω ∧
            envs[i] = Env.consAnonList held cur ∧
            (∀ j (hj : j < i),
              EvalOp D Δ Γ
                (Env.consAnonList (vals.take j).reverse envs[j])
                ops[j] vals[j]
                (Env.consAnonList (vals.take j).reverse envs[j + 1])) ∧
            Env.SimInvariant D Δ Γ (vals.reverse ++ held) cur ∧
            cur.toBCWithSymbolicIds ν = Ωs[i] ∧
            (∀ j (hj : j < i), vals[j].toBCWithSymbolicIds ν = τs[j]) ∧
            P (Env.consAnonList (vals.reverse ++ held) cur) := by
        intro i hi
        induction i with
        | zero =>
            refine ⟨[], [Env.consAnonList held Ω], Ω,
              rfl, rfl, rfl, ?_, ?_, hinv, ?_,
              (fun _ hj => by omega), hP⟩
            · simp
            · intro j hj
              omega
            · simpa [hfirst] using hΩ
        | succ i ihi =>
            have hiOps : i < ops.length := by omega
            obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
                henvFirst, henvLast, hevals, hinvCur,
                hcurBC, htos, hPCur⟩ := ihi (by omega)
            obtain ⟨next, value, heval, hinvNext,
                hnextBC, htoValue, hPNext⟩ :=
              ih i hiOps hinvCur hcurBC hPCur
            refine ⟨vals ++ [value],
              envs ++ [Env.consAnonList held next], next,
              by simp [hlenVals], by simp [hlenEnvs],
              ?_, ?_, ?_, ?_, hnextBC, ?_, ?_⟩
            · convert henvFirst using 1
              exact List.getElem_append_left (by omega)
            · simp [hlenEnvs]
            · intro j hj
              by_cases hji : j < i
              · have htake :
                    (vals ++ [value]).take j = vals.take j :=
                  List.take_append_of_le_length (by omega)
                have hjEnv : j < envs.length := by omega
                have hjEnvNew :
                    j < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hjVal : j < vals.length := by omega
                have hjValNew : j < (vals ++ [value]).length := by
                  simp [hlenVals]
                  omega
                have hjSuccEnv : j + 1 < envs.length := by omega
                have hjSuccEnvNew :
                    j + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have henvJ :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j, hjEnvNew⟩ =
                      envs.get ⟨j, hjEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjEnv
                have hvalJ :
                    (vals ++ [value]).get ⟨j, hjValNew⟩ =
                      vals.get ⟨j, hjVal⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjVal
                have henvSucc :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j + 1, hjSuccEnvNew⟩ =
                      envs.get ⟨j + 1, hjSuccEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjSuccEnv
                convert hevals j hji using 1
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvJ)
                · simpa only [List.get_eq_getElem] using hvalJ
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvSucc)
              · have hjiEq : j = i := by omega
                subst j
                have htakeVals : vals.take i = vals :=
                  (List.take_eq_self_iff vals).mpr (by omega)
                have hiEnvNew :
                    i < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hiValNew : i < (vals ++ [value]).length := by
                  simp [hlenVals]
                have hiNextEnvNew :
                    i + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                have henvCurrent :
                    (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList held cur := by
                  rw [List.getElem_append_left (by omega)]
                  exact henvLast
                have hvalueCurrent :
                    (vals ++ [value])[i] = value := by
                  simp [hlenVals]
                have henvNext :
                    (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList held next := by
                  simp [hlenEnvs]
                have htakeAppend :
                    (vals ++ [value]).take i = vals := by
                  rw [List.take_append_of_le_length (by omega)]
                  exact htakeVals
                have hinput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList (vals.reverse ++ held) cur := by
                  rw [htakeAppend, henvCurrent, consAnonList_append]
                have houtput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList (vals.reverse ++ held) next := by
                  rw [htakeAppend, henvNext, consAnonList_append]
                simpa only [hinput, hvalueCurrent, houtput] using heval
            · simpa [List.reverse_append, List.append_assoc] using
                hinvNext
            · intro j hj
              by_cases hji : j < i
              · convert htos j hji using 1
                exact congrArg (Value.toBCWithSymbolicIds ν) (List.getElem_append_left (by omega))
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
            · simpa [List.reverse_append, List.append_assoc] using hPNext
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos, hPFinal⟩ := build ops.length (by omega)
      obtain ⟨⟨hwfStack, hanon, hfrozen⟩, hclosedStack, hacycFinal⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      have hwfTuple := wf_tuple_of_stack hwfPrefix
      have hprefixClosed :
          Env.ClosedCycles
            (Env.consAnonList vals.reverse
              (Env.consAnonList held cur)) := by
        rw [← consAnonList_append]
        exact hclosedStack
      have hclosedTuple :
          Env.ClosedCycles
            (Env.consAnon (Value.tuple vals) (Env.consAnonList held cur)) := by
        exact Env.ClosedCycles.consAnon (w := Value.tuple vals)
          hprefixClosed.tail_consAnonList
          (Value.ClosedCycles.tuple (fun i hi =>
            hprefixClosed.mem_consAnonList
              (List.mem_reverse.mpr (List.getElem_mem hi))))
      refine ⟨cur, .tuple vals, ?_, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.tuple rfl rfl hlenEnvs henvFirst
          (by simp [henvLast]) hlenVals hevals
      · refine ⟨⟨?_, hanon, hfrozen⟩, ?_, ?_⟩
        · simpa [Env.consAnonList] using hwfTuple
        · exact hclosedTuple
        · exact Env.BorrowDepAcyclic.tuple_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds]
        exact congrArg BC.Ty.tuple
          (by
            apply List.ext_getElem
            · simp only [List.length_map]
              omega
            · intro i hi hi'
              simpa only [List.getElem_map, Value.toBCWithSymbolicIds] using htos i (by omega))
      · exact hchoices.tuple (by simpa [consAnonList_append] using hPFinal)
  | cons hop hτ hd hn hlenτ hτargsWfIdx hm hops htypes henvs
      hfirst hlast hsteps hσ hcompatσ ih =>
      intro held Ω hinv hΩ hP
      subst hop
      rename_i T n m τargs ops υs Ωs T_d σ
      subst hops
      have hτargsWf : ∀ τ ∈ τargs, BC.Ty.WellFormed D Δ.toBC τ := by
        intro τ hτ'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
        exact hτargsWfIdx j hj
      obtain ⟨τf, hfieldTypes⟩ :
          ∃ τf, T_d.fieldTypes n T_d.emptyLftArgs τargs = τf := ⟨_, rfl⟩
      have hlenf : υs.length = τf.length := by
        rw [← hfieldTypes, BC.TypeDecl.length_fieldTypes]
        omega
      have hcompatBC : ∀ k (hk : k < υs.length), BC.Compat D τf[k] υs[k] := by
        intro k hk
        subst hfieldTypes hσ
        rw [BC.TypeDecl.getElem_fieldTypes]
        exact hcompatσ k (by omega)
      clear hcompatσ
      classical
      have build : ∀ i, (hi : i ≤ ops.length) →
          ∃ (vals : List Value) (envs : List Env) (cur : Env),
            ∃ hlenVals : vals.length = i,
            ∃ hlenEnvs : envs.length = i + 1,
            envs[0] = Env.consAnonList held Ω ∧
            envs[i] = Env.consAnonList held cur ∧
            (∀ j (hj : j < i),
              EvalOp D Δ Γ
                (Env.consAnonList (vals.take j).reverse envs[j])
                ops[j] vals[j]
                (Env.consAnonList (vals.take j).reverse envs[j + 1])) ∧
            Env.SimInvariant D Δ Γ (vals.reverse ++ held) cur ∧
            cur.toBCWithSymbolicIds ν = Ωs[i] ∧
            (∀ j (hj : j < i), vals[j].toBCWithSymbolicIds ν = υs[j]) ∧
            P (Env.consAnonList (vals.reverse ++ held) cur) := by
        intro i hi
        induction i with
        | zero =>
            refine ⟨[], [Env.consAnonList held Ω], Ω,
              rfl, rfl, rfl, ?_, ?_, hinv, ?_,
              (fun _ hj => by omega), hP⟩
            · simp
            · intro j hj
              omega
            · simpa [hfirst] using hΩ
        | succ i ihi =>
            have hiOps : i < ops.length := by omega
            obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
                henvFirst, henvLast, hevals, hinvCur,
                hcurBC, htos, hPCur⟩ := ihi (by omega)
            obtain ⟨next, value, heval, hinvNext,
                hnextBC, htoValue, hPNext⟩ :=
              ih i hiOps hinvCur hcurBC hPCur
            refine ⟨vals ++ [value],
              envs ++ [Env.consAnonList held next], next,
              by simp [hlenVals], by simp [hlenEnvs],
              ?_, ?_, ?_, ?_, hnextBC, ?_, ?_⟩
            · convert henvFirst using 1
              exact List.getElem_append_left (by omega)
            · simp [hlenEnvs]
            · intro j hj
              by_cases hji : j < i
              · have htake :
                    (vals ++ [value]).take j = vals.take j :=
                  List.take_append_of_le_length (by omega)
                have hjEnv : j < envs.length := by omega
                have hjEnvNew :
                    j < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hjVal : j < vals.length := by omega
                have hjValNew : j < (vals ++ [value]).length := by
                  simp [hlenVals]
                  omega
                have hjSuccEnv : j + 1 < envs.length := by omega
                have hjSuccEnvNew :
                    j + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have henvJ :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j, hjEnvNew⟩ =
                      envs.get ⟨j, hjEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjEnv
                have hvalJ :
                    (vals ++ [value]).get ⟨j, hjValNew⟩ =
                      vals.get ⟨j, hjVal⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjVal
                have henvSucc :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j + 1, hjSuccEnvNew⟩ =
                      envs.get ⟨j + 1, hjSuccEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjSuccEnv
                convert hevals j hji using 1
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvJ)
                · simpa only [List.get_eq_getElem] using hvalJ
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvSucc)
              · have hjiEq : j = i := by omega
                subst j
                have htakeVals : vals.take i = vals :=
                  (List.take_eq_self_iff vals).mpr (by omega)
                have hiEnvNew :
                    i < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hiValNew : i < (vals ++ [value]).length := by
                  simp [hlenVals]
                have hiNextEnvNew :
                    i + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                have henvCurrent :
                    (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList held cur := by
                  rw [List.getElem_append_left (by omega)]
                  exact henvLast
                have hvalueCurrent :
                    (vals ++ [value])[i] = value := by
                  simp [hlenVals]
                have henvNext :
                    (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList held next := by
                  simp [hlenEnvs]
                have htakeAppend :
                    (vals ++ [value]).take i = vals := by
                  rw [List.take_append_of_le_length (by omega)]
                  exact htakeVals
                have hinput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList (vals.reverse ++ held) cur := by
                  rw [htakeAppend, henvCurrent, consAnonList_append]
                have houtput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList (vals.reverse ++ held) next := by
                  rw [htakeAppend, henvNext, consAnonList_append]
                simpa only [hinput, hvalueCurrent, houtput] using heval
            · simpa [List.reverse_append, List.append_assoc] using
                hinvNext
            · intro j hj
              by_cases hji : j < i
              · convert htos j hji using 1
                exact congrArg (Value.toBCWithSymbolicIds ν) (List.getElem_append_left (by omega))
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
            · simpa [List.reverse_append, List.append_assoc] using hPNext
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos, hPFinal⟩ := build ops.length (by omega)
      obtain ⟨⟨hwfStack, hanon, hfrozen⟩, hclosedStack, hacycFinal⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      have hclosedPrefix :
          Env.ClosedCycles
            (Env.consAnonList vals.reverse
              (Env.consAnonList held cur)) := by
        rw [← consAnonList_append]
        exact hclosedStack
      have hclosedAdt :
          Env.ClosedCycles
            (Env.consAnon
              (Value.adt T n true none τargs vals)
              (Env.consAnonList held cur)) := by
        exact Env.ClosedCycles.consAnon
          (w := Value.adt T n true none τargs vals)
          hclosedPrefix.tail_consAnonList
          (Value.ClosedCycles.adt (fun i hi =>
            hclosedPrefix.mem_consAnonList
              (List.mem_reverse.mpr (List.getElem_mem hi))))
      /- Declaration fields are layouts. Relate the original field image to
         its namespaced image using well-formedness, without renaming layouts. -/
      have hcompat : ∀ k (hk : k < vals.length) (hk' : k < τf.length),
          CompatType D vals[k] τf[k] := by
        intro k hk hk'
        have hto := htos k (by omega)
        have hmem : (.anon, vals[k]) ∈
            (Env.consAnonList vals.reverse (Env.consAnonList held cur)).bindings := by
          simp only [Env.bindings_consAnonList, List.mem_append, List.mem_map]
          exact Or.inl ⟨vals[k], List.mem_reverse.mpr (List.getElem_mem hk), rfl⟩
        have hwv := hwfPrefix.bindingsWf _ hmem
        have hnamespace := hwv.toBC.compat_substSymbolicIds
          (BC.Ty.ClosedIn.toLCv (hwv.weak hwfPrefix.declsWf).toBC_closed) ν
        change BC.Compat D vals[k].toBC (vals[k].toBCWithSymbolicIds ν) at hnamespace
        rw [hto] at hnamespace
        exact hnamespace.trans (BC.Compat.symm (hcompatBC k (by omega)))
      have hwfCons :=
        wf_cons_of_stack (T := T) (n := n) (αs := T_d.emptyLftArgs)
          (τargs := τargs)
          hwfPrefix hd hn (by simp [BC.TypeDecl.emptyLftArgs]) hlenτ
          hfieldTypes
          (by omega) hcompat hτargsWf
      refine ⟨cur,
        .adt T n true none τargs vals,
        ?_, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.cons rfl rfl hlenEnvs henvFirst.symm hd hn hlenτ
          (fun j hj => hτargsWf _ (List.getElem_mem hj)) rfl (by omega)
          (fun k hk => by
            have hck := hcompat k hk (by omega)
            subst hfieldTypes
            rw [BC.TypeDecl.getElem_fieldTypes] at hck
            exact hck)
          hlenVals hevals (by simp [henvLast])
      · refine ⟨⟨?_, hanon, hfrozen⟩, ?_, ?_⟩
        · simpa [Env.consAnonList] using hwfCons
        · exact hclosedAdt
        · exact Env.BorrowDepAcyclic.cons_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds]
        exact congrArg (BC.Ty.cons T n τargs)
          (by
            apply List.ext_getElem
            · simp only [List.length_map]
              omega
            · intro k hk hk'
              simpa only [List.getElem_map, Value.toBCWithSymbolicIds] using htos k (by omega))
      · exact hchoices.cons (by simpa [consAnonList_append] using hPFinal)

theorem OperandRealization.withNamespace_id {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {P : Env → Prop} (h : OperandRealization D Δ Γ P) :
    OperandRealizationWithNamespace D Δ Γ id P := by
  constructor
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbolicIds,
      Value.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id]
      using @h.move
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbolicIds,
      Value.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id]
      using @h.copy
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbolicIds,
      Value.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id]
      using @h.lit
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbolicIds,
      Value.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id]
      using @h.literalValue
  · exact h.tuple
  · exact h.cons

theorem operand_sim_held_realization {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {P : Env → Prop} (hchoices : OperandRealization D Δ Γ P)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      P (Env.consAnonList held Ω) →
      OpSimHeldWith D Δ Γ P held Ω op τ Ω_r' := by
  simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbolicIds,
    Value.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] using
    @operand_sim_held_realization_of_namespace D Δ Γ Ω_r id P
      hchoices.withNamespace_id op τ Ω_r' hbc

theorem operand_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBCWithSymbolicIds ν = Ω_r →
      OpSimHeldWithNamespace D Δ Γ ν (fun _ => True) held Ω op τ Ω_r' := by
  have hchoices : OperandRealizationWithNamespace D Δ Γ ν (fun _ => True) := by
    constructor
    · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opMove_sim_held_of_namespace hinj hinv hacc hm hw
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro held Ω p τ τ' π hinv hP hacc hc
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opCopy_sim_held_of_namespace hinj hinv hacc hc
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro held Ω lv hinv hP
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLit_sim_held_of_namespace ν hinv
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro held Ω lv hinv hP
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLiteralValue_sim_held_of_namespace ν hinv
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro Ω vals hP
      trivial
    · intro Ω vals T n αs τargs hP
      trivial
  intro held Ω hinv he
  exact operand_sim_held_realization_of_namespace hchoices hbc hinv he trivial

theorem operand_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      OpSimHeld D Δ Γ held Ω op τ Ω_r' := by
  intro held Ω hi hb
  have hb₀ : Ω.toBCWithSymbolicIds id = Ω_r := by
    simpa only [Env.toBCWithSymbolicIds_id] using hb
  obtain ⟨Ω', v, he, hi', hb', ht, hp⟩ :=
    operand_sim_held_of_namespace Function.injective_id hbc hi hb₀
  exact ⟨Ω', v, he, hi', by simpa only [Env.toBCWithSymbolicIds_id] using hb',
    by simpa only [Value.toBCWithSymbolicIds_id] using ht⟩

theorem operand_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ν : SymbolicId → SymbolicId} {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hbc : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω' v, EvalOp D Δ Γ Ω op v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ := by
  obtain ⟨Ω', v, he, hi, hb, ht, hp⟩ := operand_sim_held_of_namespace hinj hbc hinv rfl
  exact ⟨Ω', v, he, hi, hb, ht⟩

theorem operand_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    OpSim D Δ Γ Ω op τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (operand_sim_held hbc hinv rfl)

theorem opLit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    OpSim D Δ Γ Ω (.lit lv) lv.toType Ω.toBC := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opLit_sim_held (held := []) hinv)

theorem opMove_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Ty} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    (hmv : τ.Moveable D Δ.toBC)
    (hwr : BC.Env.Write Ω.toBC π (.bot τ) Ω_r') :
    OpSim D Δ Γ Ω (.move p) τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opMove_sim_held (held := []) hinv hacc hmv hwr)

theorem opCopy_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ τ' : BC.Ty} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    OpSim D Δ Γ Ω (.copy p) τ' Ω.toBC := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opCopy_sim_held (held := []) hinv hacc hcp)

end BorrowCheck.LLBCA

end
