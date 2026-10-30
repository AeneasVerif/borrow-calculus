module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.BC.Proofs.ScalarView
public import BorrowCheck.BC.Proofs.ExtScalarView
public import BorrowCheck.BC.Proofs.ExtFnPtrShared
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
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessB
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenConsAnon
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Regroup
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWriteWalk
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Unghost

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

/-- A function pointer read in a well-formed environment can be copied at its
    own visible type. -/
private theorem copy_fnPtr_self {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω ρ (.fnPtr f τs τ_fn τ_fn_0)) :
    Copy D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) (.fnPtr f τs τ_fn τ_fn_0) := by
  obtain ⟨Α, hwp⟩ := hwf.wellFormed_of_envRead hr
  obtain ⟨n, C, τs', τ', hshape⟩ := hwp.fnPtr_shape
  obtain ⟨-, hvalid⟩ := hwf.allLive_of_envRead hr
  exact .fnPtr rfl rfl hshape hwp.fnPtr_pin.1 hvalid.1

private theorem wf_consAnon_fnPtr {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω ρ (.fnPtr f τs τ_fn τ_fn_0)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω) := by
  have leaf : ∀ {Q r}, Read (Value.fnPtr f τs τ_fn τ_fn_0) Q r → r = .fnPtr f τs τ_fn τ_fn_0 := by
    intro Q r hr
    cases Q with
    | nil => exact hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  /- The read pointer is only known to be permissively well formed (below a
     `var` wrapper), but its lifetimes are valid, so the conditions (*) of the
     permissive mode are those of the strict mode (`FnPtrStar.ofValid`). -/
  have hw : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ ∅ := by
    obtain ⟨Α, hwp⟩ := hwf.wellFormed_of_envRead hr
    exact hwp.fnPtr_toStrict hwf.declsWf (hwf.allLive_of_envRead hr)
  exact wf_consAnon_loanFree hwf rfl hw (hwf.allLive_of_envRead hr)
    (fun hr' => by cases leaf hr') (fun hr' => by cases leaf hr')

private theorem wf_consAnon_scalar_metadata {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {q q' : Option (SymbolId × Bool)} {lv lv' : Literal}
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

/-- **BC accesses from a named variable see no hidden lifetime.** BC evaluates in
    `toBC(Γ)`, where the hidden lifetimes are dead; a move or copy access rooted at a
    named binding is also an access in `Γ`. -/
theorem Env.SimInvariant.envAccess_of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place} {k : BC.Capa} {τ : BC.Value}
    {π : BC.Path} (hinv : Env.SimInvariant D Δ Γ held Ω) (hk : k = .mut ∨ k = .immut)
    (h : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p k τ π) :
    BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p k τ π := by
  refine hinv.envAccess_of_toBC_of_cap (fun β hβ => ?_) h
  rcases hk with hk | hk
  · rw [hk] at hβ
    cases hβ
  · rw [hk] at hβ
    cases hβ

/-- A BC access reads a subterm of the accessed type outside its layout annotations: its
    lifetimes are among those of the accessed type. -/
theorem BC.Access.lifetimes_subset {Γ : BC.LftCtx} {τ τ' : BC.Value}
    {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ τ P k τ' Pi) : τ'.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | base _ he _ => subst he; exact Finset.Subset.refl _
  | derefBox hv _ _ _ ih => subst hv; simpa only [BC.Value.lifetimes] using ih
  | derefMutBorrow hv _ _ _ _ ih =>
      subst hv
      intro x hx
      have hx' := ih hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      tauto
  | derefSharedBorrow hv _ _ _ _ ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | enterMutableLoan hv _ _ _ _ ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | enterSharedLoan hv _ _ _ _ ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | enterReservedLoan hv _ _ _ _ _ ih =>
      subst hv
      intro x hx
      have hx' := ih hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      tauto
  | fieldTuple hv hg _ _ _ ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.mem_of_getElem? hg, ih hx⟩)
  | fieldCons hv hg _ _ _ ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.mem_of_getElem? hg, ih hx⟩)

/-- **A BC access in the image of a simulated environment sees no hidden lifetime**
    outside the layout annotations: the access is rooted at a named binding, whose BC
    image mentions no hidden lifetime (`hidden_wf`). -/
theorem Env.SimInvariant.envAccess_hiddenFree {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {ν : SymbolId → SymbolId} {Γ' : BC.LftCtx}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (h : BC.EnvAccess Γ' (Ω.toBCWithSymbols ν) p k τ π) :
    ∀ x ∈ τ.lifetimes, x ∉ Γ.hidden := by
  intro x hx hh
  cases h with
  | @base i τ₀ _ _ hl ha _ =>
      cases hg : (Ω.toBCWithSymbols ν).bindings[i]? with
      | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at hl
      | some q =>
          have he : q.2 = τ₀ := by
            simpa only [BC.Env.lookup, hg, Option.map_some, Option.some.injEq] using hl
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
          obtain ⟨⟨b, v⟩, hm, hb⟩ := List.mem_filterMap.mp hq'
          cases b with
          | anon => simp at hb
          | named y =>
              simp only [Option.some.injEq] at hb
              subst hb
              have h3 := hinv.hiddenWf.2.2.1 y v
                (mem_consAnonList_of_mem (Env.mem_bindings_of_mem_curFrame hm))
              have hx' : x ∈ v.toBC.lifetimes := by
                have hsub := BC.Access.lifetimes_subset ha hx
                rw [← he] at hsub
                simpa only [BC.Value.lifetimes_substSymbols] using hsub
              exact (Finset.eq_empty_iff_forall_notMem.mp h3) x (Finset.mem_inter.mpr ⟨hx', hh⟩)

theorem opLit_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val} (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = lv.toType := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := hinv
  refine ⟨Ω, .lit none ⟨false, lv⟩, EvalOp.lit rfl rfl rfl, ?_, rfl,
    (by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.toType, BC.Value.substSymbols])⟩
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit,
    hhwf.consAnon Read.lit_not_adt (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
      (Value.HiddenRBs.of_not_read fun _ _ _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
      (fun _ _ hr => by rw [Read.lit_eq hr]; exact id),
    hhcv.consAnon _,
    hcsc.consAnon Read.lit_not_cyclic, hshc.consAnon_lit⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)
  · exact Env.ClosedCycles.consAnon (w := .lit none ⟨false, lv⟩) hclosed Value.ClosedCycles.lit

theorem opLit_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  simpa only [OpSimHeld, Env.toBCWithSymbols, Value.toBCWithSymbols,
    BC.Env.substSymbols_id, BC.Value.substSymbols_id] using
    opLit_sim_held_of_namespace (lv := lv) id hinv

theorem opLiteralValue_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {lv : BC.Literal.Val} (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = .lit (.val lv) := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := hinv
  refine ⟨Ω, .lit none ⟨true, lv⟩, EvalOp.literalValue rfl rfl rfl, ?_, rfl,
    (by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Value.substSymbols])⟩
  exact ⟨⟨by simpa [Env.consAnonList] using
    wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩), hanon, hfrozen⟩,
    hclosed.consAnon Value.ClosedCycles.lit,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit,
    hhwf.consAnon Read.lit_not_adt (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
      (Value.HiddenRBs.of_not_read fun _ _ _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
      (fun _ _ hr => by rw [Read.lit_eq hr]; exact id),
    hhcv.consAnon _,
    hcsc.consAnon Read.lit_not_cyclic, hshc.consAnon_lit⟩

theorem opLiteralValue_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) (.lit (.val lv)) Ω.toBC := by
  simpa only [OpSimHeld, Env.toBCWithSymbols, Value.toBCWithSymbols,
    BC.Env.substSymbols_id, BC.Value.substSymbols_id] using
    opLiteralValue_sim_held_of_namespace (lv := lv) id hinv

theorem opMove_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ) Ω_r') :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.move p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
      Env.SharedLoansIn (Env.consAnonList (v :: held) Ω') (Env.consAnonList held Ω) := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.EnvAccess Γ Ω.toBC p .mut (τ.substSymbols ρ) π := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hacc.substSymbols ρ
  have hwr₀ : BC.EnvWrite Ω.toBC π (.bot τ) (Ω_r'.substSymbols ρ) := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id, BC.Value.substSymbols] using hwr.substSymbols ρ
  have hback : (τ.substSymbols ρ).substSymbols ν = τ :=
    (hacc₀.substSymbols ν).det hacc
  have henvBack : (Ω_r'.substSymbols ρ).substSymbols ν = Ω_r' := by
    have hw : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ)
        ((Ω_r'.substSymbols ρ).substSymbols ν) := by
      simpa only [Env.toBCWithSymbols, BC.Value.substSymbols] using hwr₀.substSymbols ν
    exact hw.det hwr
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := hinv
  have hD := hwf.declsWf
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v₀, i_l, Pi_l₀, hpl_base₀, hto₀, hal₀, hup₀, hmut₀, hreal₀⟩ :=
    access_toBC_mut_held_supported hwf hclosed.tail_consAnonList hacc₀
  -- the moved value is read under its ghost holders, so that it is its own `unghost`
  obtain ⟨v, Q, hpl_base, hto₁, hng, hup, hmut, hreal, hal₁⟩ :=
    Place.peelGhost hpl_base₀ hup₀ hmut₀ hreal₀
  have hto : v.toBC = τ.substSymbols ρ := hto₁.trans hto₀
  have hal := hal₁ hal₀
  generalize Pi_l₀ ++ Q = Pi_l at hpl_base hup hmut hreal
  have hug : v.unghost = v := Value.unghost_of_not_ghost hng
  have hpl := place_mut_lift (held := held) hpl_base
  have hnb : PathElem.bot ∉ Pi_l :=
    Value.RealizesPath.env_bot_not_mem hreal (place_envRead hpl_base)
  have hwf_v : v.WellFormed D Δ Γ ∅ true :=
    place_wellFormed (hD := hwf.declsWf) hwf.bindingsWf hclosed hpl
  have htoν : v.toBCWithSymbols ν = τ := by
    simpa only [Value.toBCWithSymbols, hto] using hback
  have hwτ : τ.WellFormed D Δ.toBC := by
    rw [← htoν]
    simpa only [Value.toBCWithSymbols] using
      (hwf_v.weak hwf.declsWf).toBCWF.substSymbols ν
  have hcompat : BC.Compat D v.toBC τ := by
    simpa only [← htoν, Value.toBCWithSymbols] using hwf_v.toBC.compat_substSymbols
      (BC.Value.ClosedIn.toLCv (hwf_v.weak hwf.declsWf).toBC_closed) ν
  have hmv_v : Moveable D Δ (Env.consAnonList held Ω) v :=
    toBC_moveable hwf hwf.tyVarsWf.move hclosed (place_outsideCycleContent hclosed hpl)
      (place_envRead hpl) hwf_v hal hto
      ((τ.isMoveable_substSymbols ρ).mpr hmv) (hhwf.hiddenDistinct (place_envRead hpl))
      (hhwf.hiddenOf_hidden (place_envRead hpl))
  obtain ⟨Ω_full', hwl⟩ :=
    writeExists_of_place hpl (.bot none τ)
  obtain ⟨Ω', hΩ', hwl_base⟩ := envWrite_consAnonList_inv hwl
  subst hΩ'
  have hacc_full :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC
        p .mut (τ.substSymbols ρ) ⟨i_r, Pi⟩ := by
    simpa using hacc₀
  have hwr_full :
      BC.EnvWrite (Env.consAnonList held Ω).toBC
        ⟨i_r, Pi⟩ (.bot τ) (Ω_r'.substSymbols ρ) := by
    simpa using hwr₀
  have hto_env :=
    envWrite_toBC hpl hacc_full hwl hwr_full (by simp only [Value.toBC])
      hclosed (hmut.consAnonList (held := held)) (hup.consAnonList (held := held))
      (fun root hroot => hreal root ((lookup_consAnonList held Ω i_l).symm.trans hroot))
  refine ⟨Ω', v,
    EvalOp.move rfl hpl hmv_v hcompat hwl hug.symm, ?_, ?_, htoν, ?_⟩
  · refine ⟨⟨wf_move_relocate hwf rfl hcompat.symm hwτ hwl
      (Env.UnfoldedPath.consAnonList (held := held) hup)
      (hmut.consAnonList (held := held)) hnb,
      hanon.write_place hpl_base hclosed.tail_consAnonList hwl_base,
      hfrozen.write_place hpl_base hclosed.tail_consAnonList hwl_base⟩, ?_,
      hacyc.move_relocate (hmut.consAnonList (held := held)) hwl, ?_, ?_, ?_, ?_⟩
    · exact Env.ClosedCycles.movePlace hclosed hpl hwl
        (Value.ClosedCycles.bot (by simp))
    · simpa [Env.consAnonList] using HiddenWf.moveOut (place_envRead hpl) (.base rfl rfl) hwl hhwf
    · cases place_envRead hpl with
      | base hlr _ =>
          simpa [Env.consAnonList] using
            HiddenConstraintsValid.moveOut hlr (hmut.consAnonList (held := held) _ hlr)
              (.base rfl rfl) (fun S _ _ _ _ _ => ⟨S, rfl⟩)
              (fun S _ _ _ _ _ _ _ _ _ => ⟨S, rfl⟩) (fun S _ _ _ _ _ _ _ _ _ => ⟨S, rfl⟩) hwl hhcv
    · cases place_envRead hpl with
      | base hlr hrd =>
          simpa [Env.consAnonList] using
            CyclicSetsCovered.moveOutEnv (D := []) (W' := []) hlr
              (by simpa using hmut.consAnonList (held := held) _ hlr) hrd hwl
              (fun _ _ _ => Or.inr (List.nil_prefix)) (.base rfl rfl)
              (fun _ _ _ _ => List.nil_prefix)
              (fun _ _ hr => by
                rw [Read.leaf_eq (fun _ => rfl) hr]
                exact id)
              hcsc
    · cases place_envRead hpl with
      | base hlr _ =>
          simpa [Env.consAnonList] using
            ShcClosed.moveOut hlr (hmut.consAnonList (held := held) _ hlr) hwl hshc
  · change Ω'.toBC.substSymbols ν = Ω_r'
    have hto_env₀ : Ω'.toBC = Ω_r'.substSymbols ρ := by
      simpa using hto_env
    rw [hto_env₀, henvBack]
  · cases place_envRead hpl with
    | base hlr _ =>
        exact Env.SharedLoansIn.moveOut hlr (hmut.consAnonList (held := held) _ hlr) hwl

theorem opMove_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    OpSimHeld D Δ Γ held Ω (.move p) τ Ω_r' := by
  have haccν : BC.EnvAccess Γ (Ω.toBCWithSymbols id) p .mut τ π := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_id] using hacc
  have hwrν : BC.EnvWrite (Ω.toBCWithSymbols id) π (.bot τ) Ω_r' := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_id] using hwr
  obtain ⟨Ω', v, he, hi, hb, ht, -⟩ :=
    opMove_sim_held_of_namespace Function.injective_id hinv haccν hmv hwrν
  simp only [Env.toBCWithSymbols, Value.toBCWithSymbols,
    BC.Env.substSymbols_id, BC.Value.substSymbols_id] at hb ht
  exact ⟨Ω', v, he, hi, hb, ht⟩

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
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    {Q : PathElems}
    (hv : v = .shrBorrow ℓ α₀ τ₀ α τ)
    (hread : Read v Q u) :
    u = .shrBorrow ℓ α₀ τ₀ α τ := by
  subst hv
  cases hread with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | ghost hv => cases hv
  | base _ hu => exact hu
  | var hu _ _ => simp at hu
  | derefBox hu _ _ => simp at hu
  | derefMutBorrow hu _ _ => simp at hu
  | cyclicMutBorrow hu _ _ => simp at hu
  | virtualMutLoan hu _ _ => simp at hu
  | fakeMutLoan hu _ _ => simp at hu
  | bot hu _ _ => simp at hu
  | shrLoan hu _ _ => simp at hu
  | fieldTuple hu _ _ _ => simp at hu
  | fieldAdt hu _ _ _ => simp at hu

/-- **Function-pointer views are plain shared subtyping.** An extended subtyping step
    in `ext(Γ)` from a pinned function-pointer type to a function-pointer type is a plain BC
    shared subtyping (`BC.ExtSubtype.fnCore_toShared`: the loans crossed on the way are dead
    and function-pointer types bind no existential lifetime), provided the lifetime of a
    `shared-exists(ρ^?)` mode is not dead.

    The liveness hypothesis is needed: in `shared-exists(ρ^?)` with `ρ^?` dead (e.g. `∅`),
    `fn(&α u32) ≤ mut_loan α fn(&δ u32)` (Shared-MutableLoan-Right, the pointers compared
    in `kill(Γ, α)`), `≤ mut_loan β fn(&δ u32)` (Shared-MutableLoan-Exists, `Γ ⊢ ρ^? ≤ β`,
    `β` dead) and `≤ fn(&δ u32)` (MutableLoan-Dead-Left) relate the pointers for a live
    `α` and an unrelated live `δ`, which plain shared subtyping does not. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.fnPtr_toShared {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode}
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ) {n₀ : Nat}
    {C₀ : List BC.LftVarConstraint}
    {τs₀ : List BC.Value} {τ₀ : BC.Value} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m (.fnPtr n₀ C₀ τs₀ τ₀) (.fnPtr n C τs τ)) :
    BC.SharedSubtype D Δ Γ (.fnPtr n₀ C₀ τs₀ τ₀) (.fnPtr n C τs τ) :=
  (h.fnCore_toShared ⟨rfl, rfl⟩ hρ trivial).2 ∅

theorem wf_consAnon_shrBorrow_existing {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwt : Value.WellFormed D Δ Γ ∅
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hal : Value.AllValidLifetimes Γ
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hmatch : ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime)
      (v_l : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ (some α₀) u) ∧
        Value.BoundAt Ω U v_l ∧
        SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v_l τ₀) :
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
    crlContent := hreserved.crlContent
    cmbContent := by
      intro π_b k A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
      rcases consAnon_shrBorrow_read hread with
        hzero | ⟨ρ, hpath, hsource⟩
      · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
      · subst π_b
        obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ :=
          hwf.cmbContent hsource
        exact ⟨⟨π_l.pos + 1, π_l.projs⟩, vis, α, τ_f, τs,
          (consAnon_envRead_succ (v := head)).mpr hloan, htype⟩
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
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | ghost hv => cases hv
      | base hQ hvalue =>
          injection hvalue with hk hβ₀ hσ₀ hβ hσ
          subst_vars
          obtain ⟨π_l, visL, γ, v_l, hloan, hle, U, hαU, hU, hshared⟩ := hmatch
          exact ⟨⟨π_l.pos + 1, π_l.projs⟩, visL, γ, v_l,
            (consAnon_envRead_succ
              (v := Value.shrBorrow k β₀ σ₀ β σ)).mpr hloan,
            hle, U, hαU, hU.consAnon _, hshared⟩
      | var hv _ _ => simp at hv
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | fieldAdt hv _ _ _ => simp at hv
    · subst π_b
      obtain ⟨π_l, visL, γ, v_l, hloan, hle, U, hαU, hU, hshared⟩ :=
        hwf.sbToSl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, visL, γ, v_l,
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hle, U, hαU, hU.consAnon _, hshared⟩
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
      {τ_f : BC.Value} {τs : List BC.Value},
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
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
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
  | shrBorrow _ hv' _ _ _ =>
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
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | ghost hv hQ hinner =>
          cases hv
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

/-- A copied value never contains a shared loan (Copy-SharedLoan copies the content of the
    loan, not the loan). -/
theorem Copy.noShrLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {w : Value},
      ¬ Read v' Q (.shrLoan vis ℓ ρ w) := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q vis ℓ ρ w hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q vis ℓ ρ w hr
      cases hr with
      | base hp he => cases he
      | ifThenElse hv hp hi => cases hv; exact ih hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q vis ℓ ρ w hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ _ =>
      subst hv'
      intro Q vis ℓ ρ w hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q vis ℓ ρ w hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q vis ℓ ρ w hread
      cases hread with
      | base _ hv => simp at hv
      | ghost hv hQ hinner =>
          cases hv
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

theorem Copy.noCyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ {Q : PathElems} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {w : Value},
      ¬ Read v' Q (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w) := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hr
      cases hr with
      | base hp he => cases he
      | ifThenElse hv hp hi => cases hv; exact ih hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ _ =>
      subst hv'
      intro Q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hread
      cases hread with
      | base _ hv => simp at hv
      | ghost hv hQ hinner =>
          cases hv
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

theorem Copy.noCyclicResLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w : Value},
      ¬ Read v' Q (.cyclicResLoan vis ℓ Α β₀ β τ_f τs w) := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q vis ℓ Α β₀ β τ_f τs w hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q vis ℓ Α β₀ β τ_f τs w hr
      cases hr with
      | base hp he => cases he
      | ifThenElse hv hp hi => cases hv; exact ih hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q vis ℓ Α β₀ β τ_f τs w hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ _ =>
      subst hv'
      intro Q vis ℓ Α β₀ β τ_f τs w hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q vis ℓ Α β₀ β τ_f τs w hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q vis ℓ Α β₀ β τ_f τs w hread
      cases hread with
      | base _ hv => simp at hv
      | ghost hv hQ hinner =>
          cases hv
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

theorem Copy.closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : Value.ClosedCycles v' := by
  apply Value.ClosedCycles.of_noCyclicMutLoan h.noCyclicMutLoan
  have hno : ∀ {Q ℓ Α_c β₀ β f₀ f p ts},
      ¬ Read v' Q (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) := by
    induction h with
    | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
    | shrLoan hv hi ih | virtualMutLoanSkip hv hi ih | fakeMutLoanSkip hv hi ih
    | botSkip hv hi ih
    | ifThenElseSkip hv hi ih => exact ih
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
        | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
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
    | ghost hv ho hc ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | ghost hv hp hi => cases hv; exact ih hi
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
  exact @hno

/-- A copied value contains no ADT value: `Copy` has no ADT clause. -/
theorem Copy.noAdt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ Q T n cons αs? τs vs ηs, ¬ Read v' Q (.adt T n cons αs? τs vs ηs) := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q T n cons αs? τs vs ηs hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q T n cons αs? τs vs ηs hr
      cases hr with
      | base hp he => cases he
      | ifThenElse hv hp hi => cases hv; exact ih _ _ _ _ _ _ _ _ hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q T n cons αs? τs vs ηs hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih _ _ _ _ _ _ _ _ hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ _ =>
      subst hv'
      intro Q T n cons αs? τs vs ηs hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q T n cons αs? τs vs ηs hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) _ _ _ _ _ _ _ _ (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q T n cons αs? τs vs ηs hread
      cases hread with
      | base _ hv => simp at hv
      | ghost hv hQ hinner =>
          cases hv
          exact ih _ _ _ _ _ _ _ _ hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

/-- A copied value holds no reserved borrow: `Copy` has no reserved-borrow clause. -/
theorem Copy.noResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      ¬ Read v' Q (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
      cases hr with
      | base hp he => cases he
      | ifThenElse hv hp hi => cases hv; exact ih _ _ _ _ _ _ _ _ _ _ _ hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih _ _ _ _ _ _ _ _ _ _ _ hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ _ =>
      subst hv'
      intro Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) _ _ _ _ _ _ _ _ _ _ _ (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hread
      cases hread with
      | base _ hv => simp at hv
      | ghost hv hQ hinner =>
          cases hv
          exact ih _ _ _ _ _ _ _ _ _ _ _ hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

/-- A copied value holds no view holder (loan, mutable or reserved borrow). -/
theorem Copy.noViewHolder {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : ∀ Q x, Read v' Q x → ¬ x.ViewHolder := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
  | ifThenElseSkip hv hi ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      intro Q x hread
      cases hread with
      | base _ hv => subst hv; exact id
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q x hr
      cases hr with
      | base hp he => subst he; exact id
      | ifThenElse hv hp hi => cases hv; exact ih _ _ hi
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q x hread
      cases hread with
      | base _ hv => subst hv; exact id
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih _ _ hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ _ =>
      subst hv'
      intro Q x hread
      cases hread with
      | base _ hv => subst hv; exact id
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q x hread
      cases hread with
      | base _ hv => subst hv; exact id
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) _ _ (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q x hread
      cases hread with
      | base _ hv => subst hv; exact id
      | ghost hv hQ hinner =>
          cases hv
          exact ih _ _ hinner
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | botSkip _ _ ih =>
      exact ih

private theorem foldl_hiddenAdt_of_empty :
    ∀ (vs : List Value) (acc : Finset Lifetime), (∀ w ∈ vs, w.hiddenAdt = ∅) →
      vs.foldl (fun acc w => acc ∪ w.hiddenAdt) acc = acc
  | [], _, _ => rfl
  | w :: ws, acc, h => by
      rw [List.foldl_cons, h w List.mem_cons_self, Finset.union_empty]
      exact foldl_hiddenAdt_of_empty ws acc (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- A copied value has no hidden lifetimes: `Copy` has no ADT clause. -/
theorem Copy.hiddenAdt_eq_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.hiddenAdt = ∅ := by
  induction h with
  | activatedResLoanSkip _ _ ih | activatedResBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih
  | fakeMutLoanSkip _ _ ih | botSkip _ _ ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' | shrBorrow _ hv' =>
      subst hv'
      simp only [Value.hiddenAdt]
  | ifThenElse _ ho _ _ _ ih =>
      subst ho
      simpa only [Value.hiddenAdt] using ih
  | var _ hv' _ _ ih =>
      subst hv'
      simpa only [Value.hiddenAdt] using ih
  | ghost _ hv' _ ih =>
      subst hv'
      simpa only [Value.hiddenAdt] using ih
  | tuple _ hv' hlen _ ih =>
      subst hv'
      simp only [Value.hiddenAdt]
      refine foldl_hiddenAdt_of_empty _ ∅ fun w hw => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega)

private theorem mem_foldl_retained_copy {x : Lifetime} :
    ∀ (l : List Value) (acc : Multiset Lifetime),
      x ∈ l.foldl (fun acc w => acc + w.retained) acc ↔ x ∈ acc ∨ ∃ w ∈ l, x ∈ w.retained
  | [], acc => by simp
  | w :: l, acc => by
      rw [List.foldl_cons, mem_foldl_retained_copy l, Multiset.mem_add]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- A lifetime retained by a copied value is retained by the original (Copy-Ghost copies the
    retained list of a ghost holder). -/
theorem Copy.mem_retained {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') {x : Lifetime} (hx : x ∈ v'.retained) :
    x ∈ v.retained := by
  induction h with
  | activatedResLoanSkip hv _ ih | activatedResBorrowSkip hv _ ih
  | ifThenElseSkip hv _ ih | virtualMutLoanSkip hv _ ih
  | fakeMutLoanSkip hv _ ih | botSkip hv _ ih =>
      subst hv
      simp only [Value.retained, Multiset.mem_add]
      first
        | exact ih hx
        | exact Or.inl (ih hx)
  | shrLoan hv _ ih =>
      subst hv
      simp only [Value.retained]
      exact ih hx
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' | shrBorrow _ hv' =>
      subst hv'
      simp [Value.retained] at hx
  | ifThenElse hv ho _ _ _ ih =>
      subst hv ho
      simp only [Value.retained] at hx ⊢
      exact ih hx
  | var hv hv' _ _ ih =>
      subst hv hv'
      simp only [Value.retained] at hx ⊢
      exact ih hx
  | ghost hv hv' _ ih =>
      subst hv hv'
      simp only [Value.retained, Multiset.mem_add] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (ih hx)
      · exact Or.inr hx
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.retained] at hx ⊢
      rcases (mem_foldl_retained_copy _ _).mp hx with hx | ⟨w, hw, hxw⟩
      · simp at hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact (mem_foldl_retained_copy _ _).mpr (Or.inr ⟨_, List.getElem_mem (by omega),
          ih i (by omega) hxw⟩)

/-- The hidden lifetimes of a copied value are hidden in the original (as sets). -/
theorem Copy.hiddenOf_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset := by
  intro x hx
  simp only [Value.hiddenOf, h.hiddenAdt_eq_empty, Finset.empty_val, zero_add,
    Multiset.mem_toFinset] at hx ⊢
  exact Multiset.mem_add.mpr (Or.inr (h.mem_retained hx))

/-- A copied value contains no cyclic value: `Copy` has no cyclic clause. -/
theorem Copy.noCyclic {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ Q r, Read v' Q r → ¬ r.IsCyclic := by
  induction h with
  | activatedResLoanSkip _ _ ih | activatedResBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih
  | fakeMutLoanSkip _ _ ih | botSkip _ _ ih => exact ih
  | lit _ hv' | literalValue _ hv' | symbolicElim _ hv' | fnPtr _ hv' | shrBorrow _ hv' =>
      subst hv'
      intro Q r hread hc
      cases hread with
      | base _ hv =>
          subst hv
          exact hc
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv ho hc hcompat hvalid ih =>
      subst ho
      intro Q r hr hcy
      cases hr with
      | base hp he =>
          subst he
          exact hcy
      | ifThenElse hv hp hi =>
          cases hv
          exact ih _ _ hi hcy
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q r hread hc
      cases hread with
      | base _ hv =>
          subst hv
          exact hc
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih _ _ hinner hc
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q r hread hc
      cases hread with
      | base _ hv =>
          subst hv
          exact hc
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) _ _ (by rw [← hget] at hinner; exact hinner) hc
      | _ => simp only [reduceCtorEq] at *
  | ghost _ hv' _ ih =>
      subst hv'
      intro Q r hread hc
      cases hread with
      | base _ hv =>
          subst hv
          exact hc
      | ghost hv hQ hinner =>
          cases hv
          exact ih _ _ hinner hc
      | _ => simp only [reduceCtorEq] at *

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
    (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Copy D Δ Γ source target ∧
    target.toBC = targetTy ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

def Value.ExactCopyFrozenResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Copy D Δ Γ source target ∧
    target.toBC = targetTy ∧
    (∀ Γf : BC.LftCtx, source.Frozen Γf → target.Frozen Γf) ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

/-- A hidden shared loan leaves the payload's functional image untouched. -/
private theorem toBC_shrLoanHidden_inv {ℓ : LoanId} {α : Option Lifetime}
    {w : Value} {τ : BC.Value}
    (h : (Value.shrLoan false ℓ α w).toBC = τ) : w.toBC = τ := by
  simpa only [Value.toBC] using h

/-- **Peeling a hidden shared loan.** `toBC`'s hidden-SL case leaves no BC node,
    so a hidden shared loan is never refuted by the BC shape — and it is not
    refutable at all, since one is legitimate underneath a visible loan. It is
    peeled instead: `Copy-SharedLoan` skips a shared loan of either visibility,
    the BC image is unchanged, and `Value.Frozen` of the loan is the payload's
    together with the loan's own lifetime. -/
private theorem Value.ExactCopyFrozenResult.ofHiddenShrLoan
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {v w : Value} {τ' : BC.Value}
    {ℓ : LoanId} {α : Option Lifetime}
    (hv : v = .shrLoan false ℓ α w)
    (h : Value.ExactCopyFrozenResult D Δ Γ Ω w τ') :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  obtain ⟨target, hcopy, hto, hfrozen, hinv⟩ := h
  refine ⟨target, .shrLoan hv hcopy, hto, ?_, hinv⟩
  intro Γf hsource
  rw [hv] at hsource
  exact hfrozen Γf hsource.2

private theorem Values.Frozen.of_get
    {Γ : BC.LftCtx} {vs : List Value}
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
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

private theorem BC.Copyable.copyResult {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {τ : BC.Value}
    (hcopy : BC.Copyable BC.TyVarCtx.empty τ) :
    ∃ τ', BC.Copy Δ.toBC τ τ' ∧
      BC.Subtype D Δ.toBC Γ ∅ τ' τ := by
  induction hcopy with
  | symbolic hv =>
      subst hv
      exact ⟨_, .symbolic rfl rfl, .refl rfl⟩
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      obtain ⟨τ'₀, hc₀, hs₀⟩ := ih₀
      obtain ⟨τ'₁, hc₁, hs₁⟩ := ih₁
      exact ⟨_, .ifThenElse rfl rfl hc₀ hc₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  | lit hτ =>
      subst_vars
      exact ⟨_, .lit rfl rfl, .refl rfl⟩
  | var hτ hconstraint =>
      subst_vars
      exact (hconstraint.elim)
  | shrBorrow hτ =>
      subst_vars
      exact ⟨_, .shrBorrow rfl rfl, .refl rfl⟩
  | tuple hτ hcomponents ih =>
      subst_vars
      rename_i τs
      classical
      let τs' : List BC.Value :=
        List.ofFn (fun i : Fin τs.length =>
          (ih i.val i.isLt).choose)
      have hlen : τs.length = τs'.length := by
        simp [τs']
      exact ⟨.tuple τs',
        .tuple rfl rfl hlen (fun i hi => by
          simpa [τs'] using (ih i hi).choose_spec.1),
        .tuple rfl rfl hlen.symm (fun i hi => by
          have hiSource : i < τs.length := by omega
          simpa [τs'] using (ih i hiSource).choose_spec.2)⟩
  | shrLoan hτ hinner ih =>
      subst_vars
      obtain ⟨τ', hcopy, hsub⟩ := ih
      exact ⟨τ', .shrLoan rfl hcopy,
        .shrLoanRight rfl rfl hsub.of_empty_alpha⟩
  | fnPtr hv =>
      subst hv
      exact ⟨_, .fnPtr rfl rfl, .refl rfl⟩

/-- Opening keeps the free lifetimes of constraints. -/
private theorem LftVarConstraint.mem_lifetimes_openLft_of_mem {k : Nat}
    {a : List (Option Lifetime)} {C : List BC.LftVarConstraint} {α : Lifetime}
    (h : α ∈ BC.LftVarConstraint.lifetimes C) :
    α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.openLft k a C) := by
  obtain ⟨c, hc, hα⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp h
  refine BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
  exact hα.imp BC.LftVar.mem_freeLifetimes_openLft_of_mem
    BC.LftVar.mem_freeLifetimes_openLft_of_mem

/-- A lifetime frozen in `Γ'` which is not one of the opening lifetimes `βs`
    is frozen in `Γ`: the frozen part of an opened lifetime is frozen in `Γ`, a
    lifetime bound by the binder being frozen or bound by definition. -/
private theorem LftFrozenOptOrBound.of_openLft {Γ Γ' : BC.LftCtx} {βs : List Lifetime}
    (hΓ : ∀ a ∈ Γ'.frozen, a ∉ βs → a ∈ Γ.frozen) {k : Nat} {α : Option BC.LftVar}
    (hβ : ∀ β ∈ βs, β ∉ BC.LftVar.freeLifetimes α)
    (h : BC.LftFrozenOptOrBound Γ' (α.bind (BC.LftVar.openLft k (βs.map some)))) :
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
private theorem BC.Value.AllFrozen.of_openLft {Γ Γ' : BC.LftCtx} {βs : List Lifetime}
    (hΓ : ∀ a ∈ Γ'.frozen, a ∉ βs → a ∈ Γ.frozen) :
    ∀ (τ : BC.Value) (k : Nat), (∀ β ∈ βs, β ∉ τ.allLifetimes) →
      (τ.openLft k (βs.map some)).AllFrozen Γ' → τ.AllFrozen Γ := by
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro _ _ _; simp only [BC.Value.AllFrozen]
  | lit _ => intro _ _ _; simp only [BC.Value.AllFrozen]
  | var _ => intro _ _ _; simp only [BC.Value.AllFrozen]
  | bot _ _ => intro _ _ _; simp only [BC.Value.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      refine ⟨ih₀ k (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih₁ k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inr hx
  | resLoan α p c β f ihp ihc ihf =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      have hsub : ∀ x, (x ∈ BC.LftVar.freeLifetimes α → x ∈ (BC.Value.resLoan α p c β f).allLifetimes) ∧
          (x ∈ p.allLifetimes → x ∈ (BC.Value.resLoan α p c β f).allLifetimes) ∧
          (x ∈ c.allLifetimes → x ∈ (BC.Value.resLoan α p c β f).allLifetimes) ∧
          (x ∈ BC.LftVar.freeLifetimes β → x ∈ (BC.Value.resLoan α p c β f).allLifetimes) ∧
          (x ∈ f.allLifetimes → x ∈ (BC.Value.resLoan α p c β f).allLifetimes) := by
        intro x
        simp only [BC.Value.allLifetimes, Finset.mem_union]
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
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      have hsub : ∀ x, (x ∈ BC.LftVar.freeLifetimes α → x ∈ (BC.Value.resBorrow α p β f).allLifetimes) ∧
          (x ∈ p.allLifetimes → x ∈ (BC.Value.resBorrow α p β f).allLifetimes) ∧
          (x ∈ BC.LftVar.freeLifetimes β → x ∈ (BC.Value.resBorrow α p β f).allLifetimes) ∧
          (x ∈ f.allLifetimes → x ∈ (BC.Value.resBorrow α p β f).allLifetimes) := by
        intro x
        simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact ⟨fun hx => Or.inl (Or.inl (Or.inl hx)), fun hx => Or.inl (Or.inl (Or.inr hx)),
          fun hx => Or.inl (Or.inr hx), Or.inr⟩
      exact ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x => (hsub x).1) h.1,
        LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x => (hsub x).2.2.1) h.2.1,
        ihp k (fresh_of_subset hβ fun x => (hsub x).2.1) h.2.2.1,
        ihf k (fresh_of_subset hβ fun x => (hsub x).2.2.2) h.2.2.2⟩
  | tuple τs ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen, List.forall_mem_map] at h ⊢
      exact fun τ' hτ' => ih τ' hτ' k (fresh_of_subset hβ fun x hx => by
        simp only [BC.Value.allLifetimes]
        exact BC.Values.mem_foldl_allLifetimes hτ' hx) (h τ' hτ')
  | mutBorrow α p c ihp ihc =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ihp k (fresh_of_subset hβ fun x hx => ?_) h.2.1,
        ihc k (fresh_of_subset hβ fun x hx => ?_) h.2.2⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inl (Or.inr hx)
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inr hx
  | shrBorrow α τ ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inr hx
  | mutLoan α τ ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inr hx
  | shrLoan α τ ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      refine ⟨LftFrozenOptOrBound.of_openLft hΓ (fresh_of_subset hβ fun x hx => ?_) h.1,
        ih k (fresh_of_subset hβ fun x hx => ?_) h.2⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inl hx
      · simp only [BC.Value.allLifetimes, Finset.mem_union]; exact Or.inr hx
  | box τ ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen] at h ⊢
      exact ih k (fresh_of_subset hβ fun x hx => by
        simpa only [BC.Value.allLifetimes] using hx) h
  | adt T αs τs ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen, List.forall_mem_map] at h ⊢
      refine ⟨fun α hα => LftFrozenOptOrBound.of_openLft hΓ
          (fresh_of_subset hβ fun x hx => ?_) (h.1 α hα),
        fun τ' hτ' => ih τ' hτ' k (fresh_of_subset hβ fun x hx => ?_) (h.2 τ' hτ')⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine Or.inl ⟨α, hα, ?_⟩
        simpa only [BC.LftVar.freeLifetimes, List.mem_toFinset] using hx
      · simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ' hx)
  | cons T n τs υs ihτ ihυ =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen, List.forall_mem_map] at h ⊢
      exact fun υ hυ => ihυ υ hυ k (fresh_of_subset hβ fun x hx => by
        simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact Or.inr (BC.Values.mem_foldl_allLifetimes hυ hx)) (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro k hβ h
      simp only [BC.Value.openLft, BC.Value.AllFrozen, List.forall_mem_map] at h ⊢
      obtain ⟨hC, hτs, hτ⟩ := h
      obtain ⟨hcompC, hcompτs, hcompτ⟩ :=
        BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      refine ⟨fun α hα => hΓ α (hC α (LftVarConstraint.mem_lifetimes_openLft_of_mem hα))
          (fun hm => hβ α hm (hcompC α hα)),
        fun τ' hτ' => ihs τ' hτ' (k + 1) (fresh_of_subset hβ (hcompτs τ' hτ')) (hτs τ' hτ'),
        ih (k + 1) (fresh_of_subset hβ hcompτ) hτ⟩

private theorem frozenOptOrBound_of_toFree {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) : BC.LftFrozenOptOrBound Γ α := by
  rcases α with _ | ⟨a⟩ | b
  · exact h
  · exact h
  · trivial

/-- `BCValueAllFrozenDeep` implies `BC.Value.AllFrozen`: the two definitions agree
    clause for clause, except under a function-pointer binder, which
    `BCValueAllFrozenDeep` opens with fresh frozen lifetimes and `BC.Value.AllFrozen`
    leaves closed. -/
private theorem BCValueAllFrozenDeep.allFrozen :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ → τ.AllFrozen Γ := by
  refine BC.Value.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx},
      BCValueAllFrozenDeep Γ τ → τ.AllFrozen Γ) ?lit ?var ?tuple ?mutBorrow ?shrBorrow
    ?mutLoan ?shrLoan ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [BC.Value.AllFrozen]
  case var => intros; simp only [BC.Value.AllFrozen]
  case bot => intros; simp only [BC.Value.AllFrozen]
  case symbolic => intros; simp only [BC.Value.AllFrozen]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, frozenOptOrBound_of_toFree h.2.1,
      ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, frozenOptOrBound_of_toFree h.2.1,
      ihp h.2.2.1, ihf h.2.2.2⟩
  case tuple =>
    intro τs ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact fun τ' hτ' => ih τ' hτ' (h τ' hτ')
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨frozenOptOrBound_of_toFree h.1, ih h.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact ⟨fun α hα => frozenOptOrBound_of_toFree (h.1 α hα),
      fun τ' hτ' => ih τ' hτ' (h.2 τ' hτ')⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
    exact fun υ' hυ' => ihυ υ' hυ' (h υ' hυ')
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.AllFrozen]
    obtain ⟨βs, ⟨_, _, hdisj⟩, _, hfz, hτs, hτ⟩ := h
    have hfresh : ∀ β ∈ βs, β ∉ (BC.Value.fnPtr n C τs τ).allLifetimes := by
      intro β hβ hmem
      have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, Finset.mem_union_right _ hmem⟩
      rw [hdisj] at this
      exact Finset.notMem_empty _ this
    have hΓ : ∀ a ∈ (Γ.addFrozen βs).frozen, a ∉ βs → a ∈ Γ.frozen := by
      intro a ha hn
      simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at ha
      exact ha.resolve_right hn
    obtain ⟨hcompC, hcompτs, hcompτ⟩ :=
      BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
    refine ⟨fun α hα => hΓ α (hfz α (LftVarConstraint.mem_lifetimes_openLft_of_mem hα))
        (fun hm => hfresh α hm (hcompC α hα)),
      fun τ' hτ' => BC.Value.AllFrozen.of_openLft hΓ τ' 0
        (fresh_of_subset hfresh (hcompτs τ' hτ')) ((ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')),
      BC.Value.AllFrozen.of_openLft hΓ τ 0 (fresh_of_subset hfresh hcompτ)
        ((ihop 0 (βs.map some)).2 hτ)⟩

/-- **Copyability travels backwards along subtyping between frozen types.**

    Both hypotheses are the *same* predicate (`BCValueAllFrozenDeep` and
    `BC.Value.AllFrozen` agree clause for clause), and each is used at exactly
    one end of `BC.Subtype.copyable`. -/
private theorem BC.Copyable.of_subtype {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {source target : BC.Value}
    (hsourceFrozen : BCValueAllFrozenDeep Γ source)
    (htargetFrozen : target.AllFrozen Γ)
    (hsub : BC.Subtype D Δ.toBC Γ Α source target)
    (hcopy : BC.Copyable BC.TyVarCtx.empty target) :
    BC.Copyable BC.TyVarCtx.empty source :=
  BC.Subtype.copyable frozen_not_dead
    (fun _ hd => BC.LftCtx.kill_eq_of_dead hd)
    (BCValueAllFrozenDeep.allFrozen _ hsourceFrozen) htargetFrozen hsub hcopy


/-- The shape of a `BC.Copy` output: shared loans are erased; symbolic leaves
    and both copied conditional branches are retained. -/
def BCCopyShape : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .shrBorrow _ _ => True
  | .tuple τs => ∀ τ ∈ τs, BCCopyShape τ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => BCCopyShape τ₀ ∧ BCCopyShape τ₁
  | .fnPtr _ _ _ _ => True
  | _ => False

theorem BC.Copy.copyShape {Δc : BC.TyVarCtx} {μ μ' : BC.Value}
    (h : BC.Copy Δc μ μ') : BCCopyShape μ' := by
  induction h with
  | symbolic hv ho => subst ho; simp only [BCCopyShape]
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst ho
      simp only [BCCopyShape]
      exact ⟨ih₀, ih₁⟩
  | lit _ hτ' => subst hτ'; simp [BCCopyShape]
  | var _ hτ' _ => subst hτ'; simp [BCCopyShape]
  | shrBorrow _ hτ' => subst hτ'; simp [BCCopyShape]
  | tuple _ hτ' hlen _ ih =>
      subst hτ'
      simp only [BCCopyShape]
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
      exact ih i (by omega)
  | shrLoan _ _ ih => exact ih
  | fnPtr _ hτ' => subst hτ'; simp [BCCopyShape]

/-- The possible outer constructors of a `BC.Copyable` type. -/
private def BCCopyableShape : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .shrBorrow _ _ => True
  | .tuple _ => True
  | .shrLoan _ _ => True
  | .symbolic _ _ | .ifThenElse _ _ _ => True
  | .fnPtr _ _ _ _ => True
  | _ => False

private theorem BC.Copyable.shapeOk {Δc : BC.TyVarCtx} {τ : BC.Value}
    (h : BC.Copyable Δc τ) : BCCopyableShape τ := by
  cases h with
  | symbolic hv | ifThenElse hv => subst hv; trivial
  | lit hv => subst hv; trivial
  | var hv _ => subst hv; trivial
  | shrBorrow hv => subst hv; trivial
  | tuple hv _ => subst hv; trivial
  | shrLoan hv _ => subst hv; trivial
  | fnPtr hv => subst hv; trivial

private theorem BC.Copyable.tuple_inv {Δc : BC.TyVarCtx} {τs : List BC.Value}
    (h : BC.Copyable Δc (.tuple τs)) :
    ∀ i (hi : i < τs.length), BC.Copyable Δc τs[i] := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | tuple hv hcomp => injection hv with hτs; subst hτs; exact hcomp
  | lit hv => simp at hv
  | var hv _ => simp at hv
  | shrBorrow hv => simp at hv
  | shrLoan hv _ => simp at hv
  | fnPtr hv => cases hv

private theorem BC.Copyable.shrLoan_inv {Δc : BC.TyVarCtx}
    {α : Option BC.LftVar} {σ : BC.Value}
    (h : BC.Copyable Δc (.shrLoan α σ)) : BC.Copyable Δc σ := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | shrLoan hv hinner => injection hv with _ hσ; subst hσ; exact hinner
  | lit hv => simp at hv
  | var hv _ => simp at hv
  | shrBorrow hv => simp at hv
  | tuple hv _ => simp at hv
  | fnPtr hv => cases hv

/-- **A shared-loan-free source makes the enclosing-shared-loan index inert.**
    `Α` is read by exactly one trans-free rule, `Subtype-SharedLoan-Subsumed`,
    whose source is a shared loan; a `BC.Copy` output has none. The four rules
    whose `Forgettable` premise would also carry the index are ruled out by the
    conditions on the *target*: `Subtype-Bot`, `-MutableBorrow-Dead-Right` and
    `-MutableLoan-Right` have a target that is not copyable, and
    `-SharedBorrow-Dead-Right` needs a dead lifetime where the target is
    frozen. -/
private theorem BC.SubtypeTF.alpha_free_of_copyShape
    {Δ Δc : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {μ τ : BC.Value}
    (h : BC.SubtypeTF D Δ Γ Α μ τ) :
    BCCopyShape μ → BC.Copyable Δc τ →
    BC.Value.AllFrozen Γ τ →
    ∀ Α' : BC.LftSet, BC.SubtypeTF D Δ Γ Α' μ τ := by
  apply BC.SubtypeTF.rec (t := h)
    (motive_1 := fun Γ₀ _ v₀ v₁ _ =>
      BCCopyShape v₀ → BC.Copyable Δc v₁ →
      BC.Value.AllFrozen Γ₀ v₁ →
      ∀ Α' : BC.LftSet, BC.SubtypeTF D Δ Γ₀ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
  case literalValue =>
    intro Γ Α v₀ v₁ lit hs ht hshape hcopy hf Α'
    exact .literalValue hs ht
  case fnPtr =>
    intro Γ Α v₀ v₁ n n' C C' τs τs' τ τ' hs ht hsub hshape hcopy hf Α'
    exact .fnPtr hs ht hsub
  case symbolicElim =>
    intro Γ Α v₀ v₁ s τ hs ht hshape hcopy hf Α'
    exact .symbolicElim hs ht
  case symbolicSubtype =>
    intro Γ Α v₀ v₁ s τ τ' hs ht hsub ih hshape hcopy hf Α'
    exact .symbolicSubtype hs ht
      (ih (by simp [BCCopyShape]) (.lit rfl) (by simp [BC.Value.AllFrozen]) Α')
  case symbolicLeft =>
    intro Γ Α v w s τ hs hsub ih hshape hcopy hf Α'
    exact .symbolicLeft hs (ih (by simp [BCCopyShape]) hcopy hf Α')
  case ifThenElse =>
    intro Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hs ht h₀ h₁ ih₀ ih₁ hshape hcopy hf Α'
    subst hs
    subst ht
    simp only [BCCopyShape] at hshape
    simp only [BC.Value.AllFrozen] at hf
    have hc : BC.Copyable Δc τ'₀ ∧ BC.Copyable Δc τ'₁ := by
      cases hcopy with
      | ifThenElse he hc₀ hc₁ => cases he; exact ⟨hc₀, hc₁⟩
      | lit he | var he | shrBorrow he | tuple he | shrLoan he | symbolic he | fnPtr he => cases he
    exact .ifThenElse rfl rfl
      (ih₀ hshape.1 hc.1 hf.1 Α') (ih₁ hshape.2 hc.2 hf.2 Α')
  case resLoan =>
    intro Γ Α v₀ v₁ α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resBorrow =>
    intro Γ Α v₀ v₁ α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resLoanLeft =>
    intro Γ Α v₀ v₁ α β p c f e hs hpc hcf hcs hce hf hi _ ih hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resBorrowLeft =>
    intro Γ Α v₀ v₁ α β p f hs hd hi ih hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resLoanRight =>
    intro Γ Α v₀ v₁ α β p c f ht hd hpc hcf hi _ _ ih hshape hcopy hfrozen Α'
    subst ht
    simp only [BC.Value.AllFrozen, BC.LftVar.monadLift_eq_ofOpt,
      BC.LftFrozenOptOrBound_ofOpt] at hfrozen
    exact (frozen_not_dead α hfrozen.1 hd).elim
  case resBorrowRight =>
    intro Γ Α v₀ v₁ α β p f ht hi _ ih hshape hcopy hfrozen Α'
    subst ht
    have hb := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hb
  case refl =>
    intro _ _ _ _ he _ _ _ _
    exact .refl he
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ _ _ _ _ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hge hshared _ _ _ Α'
    exact BC.SubtypeTF.shrBorrow he₀ he₁ hge hshared
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ he₀ _ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ he₀ _ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ he₀ _ _ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case box =>
    intro _ _ _ _ _ _ he₀ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case tuple =>
    intro _ _ _ _ τs τs' he₀ he₁ hlen _ ih hshape hcopy hfrozen Α'
    subst he₀
    subst he₁
    simp only [BCCopyShape] at hshape
    simp only [BC.Value.AllFrozen] at hfrozen
    refine .tuple rfl rfl hlen (fun i hi => ih i hi ?_ ?_ ?_ Α')
    · exact hshape _ (List.getElem_mem hi)
    · exact BC.Copyable.tuple_inv hcopy i (by omega)
    · exact hfrozen _ (List.getElem_mem (by omega))
  case bot =>
    intro _ _ _ _ _ _ _ he₁ _ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ he₀ _ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ he₀ _ _ _ _ hshape _ _ _
    subst he₀
    simp [BCCopyShape] at hshape
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case shrLoanRight =>
    intro _ _ _ _ α _ _ he₀ he₁ _ ih hshape hcopy hfrozen Α'
    subst he₀
    subst he₁
    simp only [BC.Value.AllFrozen] at hfrozen
    exact .shrLoanRight rfl rfl
      (ih hshape (BC.Copyable.shrLoan_inv hcopy) hfrozen.2 (insert α Α'))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case cons =>
    intro Γ₀ Α v₀ v₁ T n τs τs' υs υs'
      he₀ he₁ hlenτ hcomp hlenυ hfields _ ih hshape hcopy hfrozen Α'
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case consAdt =>
    intro Γ₀ Α v₀ v₁ T Td n αs' τs τs' υs τf
      he₀ he₁ hd hlenα hlenτ hcomp _ hn _ hf hlenυ hfields ih hshape hcopy hfrozen Α'
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case adtStruct =>
    intro Γ₀ Α v₀ v₁ T Td αs τs τs' υs τf
      he₀ he₁ hd hlenα hone _ hlenτ hcomp hf hlenυ hfields _ _ ih hshape hcopy hfrozen Α'
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case adtStructAdt =>
    intro Γ₀ Α v₀ v₁ T Td αs αs' τs τs'
      he₀ he₁ hd hone _ hlenα hlenα' hlenτ hcomp _ hfields _ ih hshape hcopy hfrozen Α'
    subst he₀
    simp [BCCopyShape] at hshape
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial


/-- `Α` is irrelevant when the source is a copied type and the target is
    copyable and frozen (`BC.SubtypeTF.alpha_free_of_copyShape`, transported
    through the enriched trans-free normalizer). -/
private theorem BC.Subtype.alpha_free_of_copy {Δ Δc : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {μ τ : BC.Value}
    (hD : D.WellFormed)
    (h : BC.Subtype D Δ Γ Α μ τ)
    (hwfμ : BC.Value.WellFormed D Δ μ) (hlμ : μ.Closed) (hlτ : τ.Closed)
    (hshape : BCCopyShape μ)
    (hcopy : BC.Copyable Δc τ)
    (hfrozen : BC.Value.AllFrozen Γ τ) :
    BC.Subtype D Δ Γ ∅ μ τ :=
  (BC.SubtypeTF.alpha_free_of_copyShape (h.toTransFreeRec hD hwfμ hlμ hlτ)
    hshape hcopy hfrozen ∅).toSubtype

private theorem ToBC.frozenDeep
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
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
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hfrozen.elim
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
      | ghost inner ηs =>
          simp only [Value.toBC]
          exact ih (sizeOf inner) (by
            simp only [Value.ghost.sizeOf_spec] at hsize
            omega) hfrozen rfl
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
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2⟩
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

private theorem bcCopy_closed {Δ : BC.TyVarCtx} {a b : BC.Value}
    (hc : BC.Copy Δ a b) (hcl : a.Closed) : b.Closed := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      subst hs; subst ht
      exact hcl
  | shrLoan hs hc ih =>
      subst hs
      exact ih hcl.2
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Values.LC_iff.mp hcl
      refine BC.Values.LC_iff.mpr ?_
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega) (hparts _ (List.getElem_mem (by omega)))
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      exact ⟨ih₀ hcl.1, ih₁ hcl.2⟩

private theorem bcCopy_wf_shape {Δ : BC.TyVarCtx} {a b : BC.Value}
    (hc : BC.Copy Δ a b) (hw : a.WellFormedL D Δ) (hcl : a.Closed) :
    b.WellFormedL D Δ ∧ b.shape = a.shape := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      subst hs; subst ht
      exact ⟨hw, rfl⟩
  | shrLoan hs hc ih =>
      subst hs
      simpa only [BC.Value.shape, BC.Value.WellFormedL.shrLoan_iff] using
        ih (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Value.WellFormedL.tuple_iff.mp hw
      have hcls := BC.Values.LC_iff.mp hcl
      have hresults := fun i hi => ih i hi (hparts _ (List.getElem_mem hi))
        (hcls _ (List.getElem_mem hi))
      refine ⟨BC.Value.WellFormedL.tuple_iff.mpr ?_, ?_⟩
      · intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (hresults i (by omega)).1
      · simp only [BC.Value.shape]
        congr 1
        apply List.ext_getElem
        · simpa using hl.symm
        · intro i hi hj
          simp only [List.getElem_map]
          exact (hresults i (by simpa using hj)).2
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      obtain ⟨hcompat, hw₀, hw₁⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hw
      obtain ⟨hw'₀, he₀⟩ := ih₀ hw₀ hcl.1
      obtain ⟨hw'₁, he₁⟩ := ih₁ hw₁ hcl.2
      exact ⟨BC.Value.WellFormedL.ifThenElse_iff.mpr
        ⟨BC.Compat.ofShapeRec hw'₀ hw'₁ (bcCopy_closed h₀ hcl.1) (bcCopy_closed h₁ hcl.2)
          (he₀.trans (hcompat.toShape.trans he₁.symm)), hw'₀, hw'₁⟩,
        by simpa only [BC.Value.shape] using he₀⟩

private theorem bcCopy_wf {Δ : BC.TyVarCtx} {a b : BC.Value}
    (hc : BC.Copy Δ a b) (hw : a.WellFormed D Δ) : b.WellFormed D Δ := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | symbolic hs ht | fnPtr hs ht =>
      subst hs; subst ht
      exact hw
  | shrLoan hs hc ih =>
      subst hs
      exact ih (BC.Value.WellFormed.shrLoan_iff.mp hw).1
  | @tuple a b vs ws hs ht hl hc ih =>
      subst hs; subst ht
      have hparts := BC.Value.WellFormed.tuple_iff.mp hw
      refine BC.Value.WellFormed.tuple_iff.mpr ?_
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega) (hparts _ (List.getElem_mem (by omega)))
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      obtain ⟨hcompat, hw₀, hw₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hw
      have hs₀ := (bcCopy_wf_shape h₀ hw₀.toL (hw₀.closed _)).2
      have hs₁ := (bcCopy_wf_shape h₁ hw₁.toL (hw₁.closed _)).2
      have hw'₀ := ih₀ hw₀
      have hw'₁ := ih₁ hw₁
      exact BC.Value.WellFormed.ifThenElse_iff.mpr
        ⟨BC.Compat.ofShapeRec hw'₀.toL hw'₁.toL (hw'₀.closed _) (hw'₁.closed _)
          (hs₀.trans (hcompat.toShape.trans hs₁.symm)), hw'₀, hw'₁⟩

private theorem bcCopy_live_frozen {Δ : BC.TyVarCtx} {a b : BC.Value}
    (hc : BC.Copy Δ a b) :
    (∀ Γ, a.AllValidLifetimes Γ → b.AllValidLifetimes Γ) ∧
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
        have ofGet : ∀ us : List BC.Value,
            (∀ i (hi : i < us.length), us[i].AllValidLifetimes Γ) →
            BC.Values.AllValidLifetimes Γ us := by
          intro us
          induction us with
          | nil =>
              intro _
              exact BC.Values.AllValidLifetimes.ofUnfoldStep trivial
          | cons u us ih =>
              intro h
              exact BC.Values.AllValidLifetimes.ofUnfoldStep
                ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩
        refine BC.Value.AllValidLifetimes.ofUnfoldStep ?_
        exact ofGet ws (fun i hi => (ih i (by omega)).1 Γ
          (BC.Values.AllValidLifetimes.get h.unfoldStep i (by omega)))
      · intro Γ h
        rw [BCValueAllFrozenDeep] at h ⊢
        intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (ih i (by omega)).2 Γ (h _ (List.getElem_mem (by omega)))
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      constructor
      · intro Γ h
        exact BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨ih₀.1 Γ h.unfoldStep.1, ih₁.1 Γ h.unfoldStep.2⟩
      · intro Γ h
        simp only [BCValueAllFrozenDeep] at h ⊢
        exact ⟨ih₀.2 Γ h.1, ih₁.2 Γ h.2⟩


private theorem wf_consAnon_ifThenElse {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {s : SymbolId} {b : Bool} {inner : Value} {τ_i_0 τ : BC.Value}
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
    crlContent := pairs.crlContent
    cmbContent := by
      intro π ℓ A β p₀ p c₀ c v hr
      obtain ⟨ρ, _, hs⟩ := back (by simp) hr
      obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := hwf.cmbContent hs
      exact ⟨shift π_l, vis, α, f, ts, up hl, ht⟩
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
    obtain ⟨π_l, vis, β, v_l, hl, hle, U, hαU, hU, ht⟩ := hwf.sbToSl hs
    exact ⟨shift π_l, vis, β, v_l, up hl, hle, U, hαU,
      hU.relocateAll fun hr => ⟨_, up hr⟩, ht⟩
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ifThenElse s b inner τ_i_0 τ) :: Ω.bindings from hp)
      with rfl | hp
    · exact hal
    · exact hwf.allLive p (List.mem_cons_of_mem _ hp)

private theorem wf_consAnon_ghost {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {inner : Value} {ηs : List Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon inner Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.ghost inner ηs) Ω) := by
  let shift : Path → Path
    | ⟨0, Q⟩ => ⟨0, .loan :: Q⟩
    | ⟨i + 1, Q⟩ => ⟨i + 1, Q⟩
  have append : ∀ (π : Path) (e : PathElem), shift (π ++ [e]) = shift π ++ [e] := by
    rintro ⟨i, Q⟩ e
    cases i with
    | zero => rfl
    | succ i => rfl
  have up : ∀ {π r}, EnvRead (Env.consAnon inner Ω) π r →
      EnvRead (Env.consAnon (.ghost inner ηs) Ω) (shift π) r := by
    rintro ⟨i, Q⟩ r hr
    cases i with
    | zero =>
        exact consAnon_envRead_zero.mpr
          (.ghost rfl rfl (consAnon_envRead_zero.mp hr))
    | succ i => exact consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)
  have down : ∀ {π r}, EnvRead (Env.consAnon (.ghost inner ηs) Ω) π r →
      r = .ghost inner ηs ∨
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
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst c
                exact Or.inr ⟨⟨0, Q⟩, rfl, consAnon_envRead_zero.mpr hi⟩
            | var | deref | ifThenElse | bot | cycle | field => simp [Value.childAt] at hc
  have back : ∀ {π r}, r ≠ .ghost inner ηs →
      EnvRead (Env.consAnon (.ghost inner ηs) Ω) π r →
      ∃ ρ, π = shift ρ ∧ EnvRead (Env.consAnon inner Ω) ρ r := by
    intro π r hn hr
    exact (down hr).resolve_left hn
  have conditionalOrigin : ∀ {π t c v σ₀ σ},
      EnvRead (Env.consAnon (.ghost inner ηs) Ω) π (.ifThenElse t c v σ₀ σ) →
      ∃ ρ v' σ₀' σ', EnvRead (Env.consAnon inner Ω) ρ (.ifThenElse t c v' σ₀' σ') := by
    intro π t c v σ₀ σ hr
    rcases down hr with he | ⟨ρ, _, hs⟩
    · cases he
    · exact ⟨ρ, v, σ₀, σ, hs⟩
  have pairs : (Env.consAnon (.ghost inner ηs) Ω).ReservedPairs D Δ Γ := by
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
    crlContent := pairs.crlContent
    cmbContent := by
      intro π ℓ A β p₀ p c₀ c v hr
      obtain ⟨ρ, _, hs⟩ := back (by simp) hr
      obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := hwf.cmbContent hs
      exact ⟨shift π_l, vis, α, f, ts, up hl, ht⟩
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
      · exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, v, σ₀, σ, hs⟩ := conditionalOrigin hr
      obtain ⟨ρ', v', σ₀', σ', hs'⟩ := conditionalOrigin hr'
      exact hwf.conditionalAgreement hs hs'
    allLive := ?_ }
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ghost inner ηs) :: Ω.bindings from hp)
      with rfl | hp
    · exact hwf.bindingsWf (.anon, inner) (by simp [Env.consAnon])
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
    obtain ⟨π_l, vis, β, v_l, hl, hle, U, hαU, hU, ht⟩ := hwf.sbToSl hs
    exact ⟨shift π_l, vis, β, v_l, up hl, hle, U, hαU,
      hU.relocateAll fun hr => ⟨_, up hr⟩, ht⟩
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ghost inner ηs) :: Ω.bindings from hp)
      with rfl | hp
    · exact hwf.allLive (.anon, inner) (by simp [Env.consAnon])
    · exact hwf.allLive p (List.mem_cons_of_mem _ hp)

/-- The converse of `wf_consAnon_ghost`: stripping a ghost holder at the head keeps the
    environment well formed (the content is read one `loan` projection higher). -/
private theorem wf_consAnon_of_ghost {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {inner : Value} {ηs : List Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon (.ghost inner ηs) Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon inner Ω) := by
  let shift : Path → Path
    | ⟨0, Q⟩ => ⟨0, .loan :: Q⟩
    | ⟨i + 1, Q⟩ => ⟨i + 1, Q⟩
  have shift_inj : ∀ {π π' : Path}, shift π = shift π' → π = π' := by
    rintro ⟨i, Q⟩ ⟨i', Q'⟩ h
    cases i with
    | zero =>
        cases i' with
        | zero =>
            simp only [shift, Path.mk.injEq, List.cons.injEq, true_and] at h
            rw [h]
        | succ i' => simp [shift] at h
    | succ i =>
        cases i' with
        | zero => simp [shift] at h
        | succ i' =>
            simp only [shift] at h
            exact h
  have up : ∀ {π r}, EnvRead (Env.consAnon inner Ω) π r →
      EnvRead (Env.consAnon (.ghost inner ηs) Ω) (shift π) r := by
    rintro ⟨i, Q⟩ r hr
    cases i with
    | zero =>
        exact consAnon_envRead_zero.mpr
          (.ghost rfl rfl (consAnon_envRead_zero.mp hr))
    | succ i => exact consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)
  have down : ∀ {π r}, EnvRead (Env.consAnon (.ghost inner ηs) Ω) π r →
      r = .ghost inner ηs ∨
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
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst c
                exact Or.inr ⟨⟨0, Q⟩, rfl, consAnon_envRead_zero.mpr hi⟩
            | var | deref | ifThenElse | bot | cycle | field => simp [Value.childAt] at hc
  have back : ∀ {π r}, r ≠ .ghost inner ηs →
      EnvRead (Env.consAnon (.ghost inner ηs) Ω) π r →
      ∃ ρ, π = shift ρ ∧ EnvRead (Env.consAnon inner Ω) ρ r := by
    intro π r hn hr
    exact (down hr).resolve_left hn
  have pairs : (Env.consAnon inner Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π v ho hr
      exact ⟨shift π, up hr⟩
    · intro π v ho hr
      obtain ⟨ρ, _, hs⟩ := back (by
        rintro rfl
        simp [Value.loanId, Value.mutBorrowId] at ho) hr
      exact ⟨ρ, hs⟩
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
    crlContent := pairs.crlContent
    cmbContent := by
      intro π ℓ A β p₀ p c₀ c v hr
      obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := hwf.cmbContent (up hr)
      obtain ⟨ρ, _, hs⟩ := back (by simp) hl
      exact ⟨ρ, vis, α, f, ts, hs, ht⟩
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := fun hr hr' => hwf.symbolicAgreement (up hr) (up hr')
    symbolicConditionalAgreement := fun hr hr' =>
      hwf.symbolicConditionalAgreement (up hr) (up hr')
    conditionalAgreement := fun hr hr' => hwf.conditionalAgreement (up hr) (up hr')
    allLive := ?_ }
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, inner) :: Ω.bindings from hp)
      with rfl | hp
    · simpa only [Value.WellFormed] using
        hwf.bindingsWf (.anon, .ghost inner ηs) (by simp [Env.consAnon])
    · exact hwf.bindingsWf p (List.mem_cons_of_mem _ hp)
  · intro π vis ℓ α₀ α f ts hr
    obtain ⟨π_b, β₀, β, p₀, p, c, hb, hrel⟩ := hwf.mlToMb (up hr)
    obtain ⟨ρ, _, hs⟩ := back (by simp) hb
    exact ⟨ρ, β₀, β, p₀, p, c, hs, hrel⟩
  · intro π ℓ α₀ α p₀ p c hr
    obtain ⟨π_l, vis, β₀, β, f, ts, hl, hrel⟩ := hwf.mbToMl (up hr)
    obtain ⟨ρ, _, hs⟩ := back (by simp) hl
    exact ⟨ρ, vis, β₀, β, f, ts, hs, hrel⟩
  · intro π vis ℓ A α f ts hr
    obtain ⟨π_b, β, p₀, p, c₀, c, v, hb, ht⟩ := hwf.cmlToCmb (up hr)
    obtain ⟨ρ, _, hs⟩ := back (by simp) hb
    exact ⟨ρ, β, p₀, p, c₀, c, v, hs, ht⟩
  · intro π ℓ A β p₀ p c₀ c v hr
    obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := hwf.cmbToCml (up hr)
    obtain ⟨ρ, _, hs⟩ := back (by simp) hl
    exact ⟨ρ, vis, α, f, ts, hs, ht⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    exact shift_inj (hwf.loanUnique (up hr) (up hr') hid hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    exact shift_inj (hwf.borrowUnique (up hr) (up hr') hid hid')
  · intro π ℓ α₀ τ₀ α τ_b hr
    obtain ⟨π_l, vis, β, v_l, hl, hle, U, hαU, hU, ht⟩ := hwf.sbToSl (up hr)
    obtain ⟨ρ, _, hs⟩ := back (by simp) hl
    exact ⟨ρ, vis, β, v_l, hs, hle, U, hαU,
      hU.relocate (fun hr => (back (by simp) hr).imp fun _ h => h.2)
        ⟨fun hr => (back (by simp) hr).imp fun _ h => h.2,
          fun hr => (back (by simp) hr).imp fun _ h => h.2⟩, ht⟩
  · intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, inner) :: Ω.bindings from hp)
      with rfl | hp
    · simpa only [Value.AllValidLifetimes] using
        hwf.allLive (.anon, .ghost inner ηs) (by simp [Env.consAnon])
    · exact hwf.allLive p (List.mem_cons_of_mem _ hp)

/-- Stripping the ghost holders of the head of the environment keeps it well formed. -/
theorem wf_consAnon_unghost {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon v.unghost Ω) :=
  Value.unghost_ghost_rec (P := fun v => Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω))
    (fun _ _ h => wf_consAnon_of_ghost h) hwf

/-- A scalar is not a view holder. -/
theorem Value.IsScalar.not_viewHolder {x : Value} (hs : x.IsScalar) : ¬ x.ViewHolder := by
  cases x with
  | lit | fnPtr => exact id
  | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan
  | box | adt | bot | ifThenElse => exact hs.elim

/-- The facts about a pushed scalar that the simulation invariant needs. -/
private theorem scalar_push_facts {s : Value} (hs : s.IsScalar) :
    s.ClosedCycles ∧ s.NoMutOrCyclicBorrow ∧
    (∀ P T n cons αs? τs vs ηs, ¬ Read s P (.adt T n cons αs? τs vs ηs)) ∧
    s.hiddenOf = 0 ∧ (∀ P r, Read s P r → ¬ r.IsCyclic) := by
  have hcyc : ∀ P r, Read s P r → ¬ r.IsCyclic := by
    intro P r hr hc
    rw [Read.scalar_eq hs hr] at hc
    cases s with
    | lit => exact hc
    | fnPtr => exact hc
    | var => exact hs
    | tuple => exact hs
    | mutLoan => exact hs
    | mutBorrow => exact hs
    | deadMutBorrow => exact hs
    | cyclicMutLoan => exact hs
    | cyclicMutBorrow => exact hs
    | virtualMutLoan => exact hs
    | fakeMutLoan => exact hs
    | shrLoan => exact hs
    | shrBorrow => exact hs
    | deadShrBorrow => exact hs
    | resBorrow => exact hs
    | activatedResBorrow => exact hs
    | cyclicResBorrow => exact hs
    | resLoan => exact hs
    | activatedResLoan => exact hs
    | cyclicResLoan => exact hs
    | box => exact hs
    | adt => exact hs
    | bot => exact hs
    | ifThenElse => exact hs
    | ghost => exact hs
  refine ⟨⟨fun hr => ?_, fun hr => ?_⟩, fun hr => ?_, fun P T n cons αs? τs vs ηs hr => ?_, ?_,
    hcyc⟩
  · have he := Read.scalar_eq hs hr
    rw [← he] at hs
    exact hs.elim
  · have he := Read.scalar_eq hs hr
    rw [← he] at hs
    exact hs.elim
  · rw [Read.scalar_eq hs hr]
    cases s with
    | lit => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
    | fnPtr => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
    | var => exact absurd hs id
    | tuple => exact absurd hs id
    | mutLoan => exact absurd hs id
    | mutBorrow => exact absurd hs id
    | deadMutBorrow => exact absurd hs id
    | cyclicMutLoan => exact absurd hs id
    | cyclicMutBorrow => exact absurd hs id
    | virtualMutLoan => exact absurd hs id
    | fakeMutLoan => exact absurd hs id
    | shrLoan => exact absurd hs id
    | shrBorrow => exact absurd hs id
    | deadShrBorrow => exact absurd hs id
    | resBorrow => exact absurd hs id
    | activatedResBorrow => exact absurd hs id
    | cyclicResBorrow => exact absurd hs id
    | resLoan => exact absurd hs id
    | activatedResLoan => exact absurd hs id
    | cyclicResLoan => exact absurd hs id
    | box => exact absurd hs id
    | adt => exact absurd hs id
    | bot => exact absurd hs id
    | ifThenElse => exact absurd hs id
    | ghost => exact absurd hs id
  · have he := Read.scalar_eq hs hr
    rw [← he] at hs
    exact hs
  · cases s with
    | lit => simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    | fnPtr => simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    | var => exact absurd hs id
    | tuple => exact absurd hs id
    | mutLoan => exact absurd hs id
    | mutBorrow => exact absurd hs id
    | deadMutBorrow => exact absurd hs id
    | cyclicMutLoan => exact absurd hs id
    | cyclicMutBorrow => exact absurd hs id
    | virtualMutLoan => exact absurd hs id
    | fakeMutLoan => exact absurd hs id
    | shrLoan => exact absurd hs id
    | shrBorrow => exact absurd hs id
    | deadShrBorrow => exact absurd hs id
    | resBorrow => exact absurd hs id
    | activatedResBorrow => exact absurd hs id
    | cyclicResBorrow => exact absurd hs id
    | resLoan => exact absurd hs id
    | activatedResLoan => exact absurd hs id
    | cyclicResLoan => exact absurd hs id
    | box => exact absurd hs id
    | adt => exact absurd hs id
    | bot => exact absurd hs id
    | ifThenElse => exact absurd hs id
    | ghost => exact absurd hs id

/-- **The held head may be replaced by its `unghost`.** When `unghost(v) ≠ v`, `v` is a stack
    of ghost holders around a scalar: the holders are dropped with their retained lists (the
    hidden-lifetime conditions only constrain the hidden ADT lists, and a scalar binds
    nothing), and the scalar has no loan, borrow, ADT value or cyclic value. -/
theorem Env.SimInvariant.unghost_head {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {v : Value} (h : Env.SimInvariant D Δ Γ (v :: held) Ω) :
    Env.SimInvariant D Δ Γ (v.unghost :: held) Ω := by
  rcases Value.unghost_eq_or_scalar v with he | hs
  · rw [he]
    exact h
  obtain ⟨hcl, hnm, hadt, hhid, hcyc⟩ := scalar_push_facts hs
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := h
  have hcons : ∀ (w : Value), Env.consAnonList (w :: held) Ω =
      Env.consAnon w (Env.consAnonList held Ω) := fun _ => rfl
  have hreadv : ∀ {P r}, Read v P r → ¬ r.IsCyclic ∧ ∀ vis ℓ ρ w, r ≠ .shrLoan vis ℓ ρ w := by
    intro P r hr
    rcases Read.of_unghost_scalar hs hr with ⟨w, ηs, rfl⟩ | rfl
    · exact ⟨id, fun _ _ _ _ h => Value.noConfusion h⟩
    · refine ⟨hcyc [] _ (.base rfl rfl), fun vis ℓ ρ w h => ?_⟩
      rw [h] at hs
      exact hs
  rw [hcons] at hwf hclosed hacyc hhwf hhcv hcsc hshc
  refine ⟨⟨wf_consAnon_unghost hwf, hanon, hfrozen⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Env.ClosedCycles.consAnon
      (Env.ClosedCycles.tail_consAnonList (held := [v]) hclosed) hcl
  · exact Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow
      (Env.BorrowDepAcyclic.tail_consAnonList (held := [v]) hacyc) hnm
  · refine HiddenWf.consAnon hadt (by rw [hhid]; simp) ?_ ?_ (HiddenWf.of_consAnon hhwf)
    · refine Value.HiddenRBs.of_not_read fun _ _ _ _ _ _ _ _ _ _ _ hr => ?_
      rw [← Read.scalar_eq hs hr] at hs
      exact hs
    · intro _ x hr
      rw [← Read.scalar_eq hs hr] at hs
      exact hs.not_viewHolder
  · exact HiddenConstraintsValid.consAnon _ (HiddenConstraintsValid.of_consAnon
      (fun P vis ℓ ρ w hr => (hreadv hr).2 vis ℓ ρ w rfl)
      (fun _ _ _ _ _ _ _ _ _ hr => (hreadv hr).1 True.intro)
      (fun _ _ _ _ _ _ _ _ _ hr => (hreadv hr).1 True.intro) hhcv)
  · exact CyclicSetsCovered.consAnon hcyc
      (CyclicSetsCovered.of_consAnon (fun P r hr => (hreadv hr).1) hcsc)
  · refine ShcClosed.consAnon ?_ ?_ (ShcClosed.of_consAnon hshc)
    · intro P ℓ α₀ τ₀ α τ hr
      have hs' := hs
      rw [← Read.scalar_eq hs hr] at hs'
      exact hs'
    · intro P vis ℓ ρ v_l hr
      have hs' := hs
      rw [← Read.scalar_eq hs hr] at hs'
      exact hs'

/-- **Peeling a ghost value.** `Copy-Ghost` copies the content and keeps the ghost
    wrapper with its hidden lifetimes; the BC image and `Value.Frozen` are the content's. -/
private theorem Value.ExactCopyFrozenResult.ghost
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {v w : Value} {ηs : List Lifetime} {τ' : BC.Value}
    (hv : v = .ghost w ηs)
    (h : Value.ExactCopyFrozenResult D Δ Γ Ω w τ') :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  obtain ⟨target, hcopy, hto, hfrozen, hinv⟩ := h
  refine ⟨.ghost target ηs, .ghost hv rfl hcopy, by simpa only [Value.toBC] using hto, ?_,
    wf_consAnon_ghost hinv⟩
  intro Γf hsource
  rw [hv] at hsource
  exact hfrozen Γf hsource

private theorem Value.ExactCopyFrozenResult.ifThenElse
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {s : SymbolId} {b : Bool} {inner : Value} {τ_i_0 τ τ' τ_c' : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ (.ifThenElse s b inner τ_i_0 τ))
    (hc : BC.Copy Δ.toBC inner.toBC τ_c')
    (hcOther : BC.Copy Δ.toBC τ τ')
    (hi : Value.ExactCopyFrozenResult D Δ Γ Ω inner τ_c') :
    Value.ExactCopyFrozenResult D Δ Γ Ω (.ifThenElse s b inner τ_i_0 τ)
      (if b then .ifThenElse s τ_c' τ' else .ifThenElse s τ' τ_c') := by
  obtain ⟨out, hcopy, hto, hf, hw⟩ := hi
  have hD := hwf.declsWf
  obtain ⟨Α, hsource⟩ := hwf.wellFormed_of_envRead hread
  have hsourceLive := hwf.allLive_of_envRead hread
  have houtWf := hw.bindingsWf (.anon, out) (by simp [Env.consAnon])
  have houtLive := hw.allLive (.anon, out) (by simp [Env.consAnon])
  have hother := bcCopy_wf_shape hcOther hsource.2.1.toL (hsource.2.1.closed _)
  have hactual := bcCopy_wf_shape hc hsource.1.toBC (hsource.1.weak hwf.declsWf).toBC_closed
  have hwτ' := bcCopy_wf hcOther hsource.2.1
  have hwrap : (Value.ifThenElse s b out τ' τ').WellFormed D Δ Γ ∅ := by
    refine ⟨houtWf, hwτ', BC.Compat.ofShapeRec houtWf.toBC hother.1
      (houtWf.weak hwf.declsWf).toBC_closed (hwτ'.closed _) ?_, pinned_refl _, hwτ'⟩
    rw [hto]
    exact hactual.2.trans (hsource.2.2.1.toShape.trans hother.2.symm)
  have hliveτ := (bcCopy_live_frozen hcOther).1 Γ hsourceLive.2.2
  have hlive : (Value.ifThenElse s b out τ' τ').AllValidLifetimes Γ :=
    ⟨houtLive, hliveτ, hliveτ⟩
  refine ⟨.ifThenElse s b out τ' τ',
    .ifThenElse rfl rfl hcopy
      (BC.Compat.ofShapeRec hsource.2.1.toL hother.1 (hsource.2.1.closed _) (hwτ'.closed _)
        hother.2.symm) hliveτ, ?_, ?_,
    wf_consAnon_ifThenElse hw hwrap hlive
      ⟨shiftPath ρ, inner, τ_i_0, τ, consAnon_envRead_succ.mpr hread⟩⟩
  · cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, if_false, hto]
    | true => simp only [Value.toBC, if_true, hto]
  · intro Γf hfr
    have hfrτ := (bcCopy_live_frozen hcOther).2 Γf hfr.2.2
    exact ⟨hf Γf hfr.1, hfrτ, hfrτ⟩

/-- Copying an LLBCα value at its *own* BC type.

    `Env.ClosedCycles` together with `Env.BorrowDepAcyclic` is what makes the
    two hidden-loan alternatives of the `ToBC` inversions refutable:
    `toBC`'s hidden-CML case erases the loan wrapper just as
    `toBC`'s hidden-ML case does, but a cyclic loan's lifetime is optional so the
    dead/live clash is unavailable. `hiddenView_not_copyable` refutes it
    instead: the loan's hidden view is `BC.Copyable` here, so the retained value
    of its partner cyclic mutable borrow has nothing behind an indirection,
    which contradicts the counted self-dependency `BorrowDep-Loan` builds. -/
theorem Value.exactCopy (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hsatL : Env.LoansHiddenSat Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hto : v.toBC = τ)
    (hcp : BC.Copy Δ.toBC τ τ')
    (rank : Nat) (hrank : sizeOf v < rank) :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  induction rank using Nat.strong_induction_on generalizing Ω ρ v τ τ'
  rename_i rank recurse
  induction hcp generalizing Ω ρ v with
  | symbolic hs ht =>
      subst hs; subst ht
      apply Value.toBC_cases hto
      case fnPtr =>
          intro _ _ _ _ hv he
          subst hv
          obtain ⟨_, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (Value.WellFormed.visibleFnPtr_foreign_absurd hw (by simp [← he, visibleFnPtrForeignHead])).elim
      case litVisible =>
          intro s lv hv he
          subst hv
          exact ⟨_, .lit rfl rfl,
            (by simpa only [Value.toBC] using he.symm), fun _ hf => hf,
            wf_consAnon_scalar hwf (Or.inr ⟨some (s, true), lv, ρ, rfl, hread⟩)⟩
      case shrLoanHidden =>
          intro ℓ α inner τ_inner hv hi he
          subst hv; subst he
          exact Value.ExactCopyFrozenResult.ofHiddenShrLoan rfl
            (recurse (sizeOf inner + 1) (by simp at hrank; omega)
              hwf hclosed hacyc hsatL (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
              hi (.symbolic rfl rfl) (Nat.lt_succ_self _))
      case ghost =>
          intro inner ηs hv hi
          subst hv
          exact Value.ExactCopyFrozenResult.ghost rfl
            (recurse (sizeOf inner + 1) (by simp at hrank; omega)
              hwf hclosed hacyc hsatL (hread.append (.ghost rfl rfl (.base rfl rfl)))
              hi (.symbolic rfl rfl) (Nat.lt_succ_self _))
      case mutLoanHidden =>
          intros
          rename_i hv he
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (Value.HiddenMutLoan.absurd ⟨_, _, _, _, _, hv, he.symm⟩ hw
            (hwf.allLive_of_envRead hread)).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hv he
          exact (hiddenLoan_absurd_copyable hwf hclosed hacyc hread
            (.symbolic rfl) (Or.inr ⟨_, _, _, _, _, hv, he.symm⟩)).elim
      case resLoanHidden =>
          intros
          rename_i ℓ a₀ α p inner b₀ β f ts hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live
            (hwf.allLive_of_envRead hread).2.2.1).elim
      case cyclicResLoanHidden =>
          intros
          rename_i ℓ b₀ β f ts inner hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact ((hw.2.1 rfl).not_live (hwf.allLive_of_envRead hread).2.1).elim
      case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot | adt | cons
      | resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
      | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow
      | ifThenElseTrue | ifThenElseFalse =>
          intros
          simp only [reduceCtorEq] at *
  | @ifThenElse source target τ₀ τ₁ τ'₀ τ'₁ s hs ht hc₀ hc₁ ih₀ ih₁ =>
      subst hs; subst ht
      have hcopyable : BC.Copyable Δ.toBC (.ifThenElse s τ₀ τ₁) :=
        .ifThenElse rfl (copyable_of_copy hc₀) (copyable_of_copy hc₁)
      apply Value.toBC_cases hto
      case fnPtr =>
          intro _ _ _ _ hv he
          subst hv
          obtain ⟨_, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (Value.WellFormed.visibleFnPtr_foreign_absurd hw (by simp [← he, visibleFnPtrForeignHead])).elim
      case ifThenElseTrue =>
          intro s' inner τ_inner τ_i_0 τ_other hv hi he
          cases he
          subst hv
          have hcActual : BC.Copy Δ.toBC inner.toBC τ'₀ := by rw [hi]; exact hc₀
          exact Value.ExactCopyFrozenResult.ifThenElse hwf hread hcActual hc₁
            (ih₀ hwf hclosed hacyc hsatL (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
              hi (by simp at hrank; omega))
      case ifThenElseFalse =>
          intro s' inner τ_inner τ_i_0 τ_other hv hi he
          cases he
          subst hv
          have hcActual : BC.Copy Δ.toBC inner.toBC τ'₁ := by rw [hi]; exact hc₁
          exact Value.ExactCopyFrozenResult.ifThenElse hwf hread hcActual hc₀
            (ih₁ hwf hclosed hacyc hsatL (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
              hi (by simp at hrank; omega))
      case shrLoanHidden =>
          intro ℓ α inner τ_inner hv hi he
          subst hv; subst he
          exact Value.ExactCopyFrozenResult.ofHiddenShrLoan rfl
            (recurse (sizeOf inner + 1) (by simp at hrank; omega)
              hwf hclosed hacyc hsatL (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
              hi (.ifThenElse rfl rfl hc₀ hc₁) (Nat.lt_succ_self _))
      case ghost =>
          intro inner ηs hv hi
          subst hv
          exact Value.ExactCopyFrozenResult.ghost rfl
            (recurse (sizeOf inner + 1) (by simp at hrank; omega)
              hwf hclosed hacyc hsatL (hread.append (.ghost rfl rfl (.base rfl rfl)))
              hi (.ifThenElse rfl rfl hc₀ hc₁) (Nat.lt_succ_self _))
      case mutLoanHidden =>
          intros
          rename_i hv he
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (Value.HiddenMutLoan.absurd ⟨_, _, _, _, _, hv, he.symm⟩ hw
            (hwf.allLive_of_envRead hread)).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hv he
          exact (hiddenLoan_absurd_copyable hwf hclosed hacyc hread
            hcopyable (Or.inr ⟨_, _, _, _, _, hv, he.symm⟩)).elim
      case resLoanHidden =>
          intros
          rename_i ℓ a₀ α p inner b₀ β f ts hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live
            (hwf.allLive_of_envRead hread).2.2.1).elim
      case cyclicResLoanHidden =>
          intros
          rename_i ℓ b₀ β f ts inner hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact ((hw.2.1 rfl).not_live (hwf.allLive_of_envRead hread).2.1).elim
      case litUntagged | litHidden | litVisible | var | tuple | mutLoanVisible | mutBorrow | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot | adt | cons
      | resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
      | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
          intros
          simp only [reduceCtorEq] at *
  | lit hτ hτ' =>
      subst hτ
      subst hτ'
      apply Value.toBC_cases hto
      case fnPtr =>
          intro _ _ _ _ hv he
          subst hv
          obtain ⟨_, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (Value.WellFormed.visibleFnPtr_foreign_absurd hw (by simp [← he, visibleFnPtrForeignHead])).elim
      case resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
      | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
          intros
          simp only [reduceCtorEq] at *
      case resLoanHidden =>
          intros
          rename_i ℓ a₀ α p inner b₀ β f ts hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live
            (hwf.allLive_of_envRead hread).2.2.1).elim
      case cyclicResLoanHidden =>
          intros
          rename_i ℓ b₀ β f ts inner hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact ((hw.2.1 rfl).not_live (hwf.allLive_of_envRead hread).2.1).elim
      case var =>
          intros
          rename_i _ htype
          simp at htype
      case litUntagged =>
          intros
          rename_i hv htype
          subst hv
          exact ⟨.lit none _, .lit rfl rfl,
            (by simpa only [Value.toBC] using htype.symm),
            fun _ hfrozen => hfrozen,
            wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
      case litHidden =>
          intro s lv hv htype
          subst hv
          exact ⟨.lit (some (s, false)) lv, .lit rfl rfl,
            (by simpa only [Value.toBC] using htype.symm),
            fun _ hfrozen => hfrozen,
            wf_consAnon_scalar hwf (Or.inr ⟨_, _, ρ, rfl, hread⟩)⟩
      case tuple =>
          intros
          rename_i _ htype _ _
          simp at htype
      case mutLoanVisible =>
          intros
          rename_i _ htype
          simp at htype
      case mutLoanHidden =>
          intros
          rename_i hvalue htype
          /- `toBC`'s hidden-ML case: a hidden loan's BC image is an arbitrary value,
             so the shape does not refute it; its current lifetime is dead by
             well-formedness and live by `Value.AllValidLifetimes`, both in `Γ`. -/
          obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
          exact ((Value.HiddenMutLoan.absurd
            ⟨_, _, _, _, _, hvalue, htype.symm⟩ hwfv
            (hwf.allLive_of_envRead hread)).elim)
      case mutBorrow =>
          intros
          rename_i _ _ htype
          simp at htype
      case deadMutBorrow =>
          intros
          rename_i _ htype
          simp at htype
      case virtualMutLoan =>
          intros
          rename_i _ htype
          simp at htype
      case cyclicMutLoanVisible =>
          intros
          rename_i _ htype
          simp at htype
      case cyclicMutLoanHidden =>
          intros
          rename_i hvalue htype
          /- `toBC`'s hidden-CML case: the dead/live clash is unavailable here
             (a cyclic loan's lifetime is optional), so the copyability of the
             hidden view does the work. -/
          exact ((hiddenLoan_absurd_copyable hwf hclosed hacyc hread
            (BC.Copyable.lit rfl)
            (Or.inr ⟨_, _, _, _, _, hvalue, htype.symm⟩)).elim)
      case cyclicMutBorrow =>
          intros
          rename_i _ htype
          simp at htype
      case fakeMutLoan =>
          intros
          rename_i _ _ htype
          simp at htype
      case shrLoanVisible =>
          intros
          rename_i _ _ htype
          simp at htype
      case shrLoanHidden =>
          intros
          rename_i ℓ_h α_h inner _ hvalue hinner htype
          subst hvalue
          subst htype
          have hreadInner := hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          have hrankDecrease : sizeOf inner + 1 < rank := by
            simp only [Value.shrLoan.sizeOf_spec] at hrank
            omega
          exact Value.ExactCopyFrozenResult.ofHiddenShrLoan rfl
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinner
              (.lit rfl rfl) (Nat.lt_succ_self _))
      case ghost =>
          intros
          rename_i inner _ hvalue hinner
          subst hvalue
          have hreadInner := hread.append
            (Read.ghost rfl rfl (Read.base rfl rfl))
          have hrankDecrease : sizeOf inner + 1 < rank := by
            simp only [Value.ghost.sizeOf_spec] at hrank
            omega
          exact Value.ExactCopyFrozenResult.ghost rfl
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinner
              (.lit rfl rfl) (Nat.lt_succ_self _))
      case shrBorrow =>
          intros
          rename_i _ htype
          simp at htype
      case deadShrBorrow =>
          intros
          rename_i _ htype
          simp at htype
      case box =>
          intros
          rename_i _ _ htype
          simp at htype
      case bot =>
          intros
          rename_i _ htype
          simp at htype
      case adt | cons | litVisible | ifThenElseTrue | ifThenElseFalse =>
          intros
          simp only [reduceCtorEq] at *
  | var hτ hτ' hconstraint =>
      rename_i vSource vTarget name
      subst_vars
      apply Value.toBC_cases hto
      case fnPtr =>
          intro f τs τ_fn τ_fn_0 hv he
          subst hv
          obtain ⟨_, hw⟩ := hwf.wellFormed_of_envRead hread
          obtain ⟨_, _, _, _, hshape⟩ := hw.fnPtr_shape
          rw [hshape] at he
          cases he
      case resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
      | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
          intros
          simp only [reduceCtorEq] at *
      case resLoanHidden =>
          intros
          rename_i ℓ a₀ α p inner b₀ β f ts hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live
            (hwf.allLive_of_envRead hread).2.2.1).elim
      case cyclicResLoanHidden =>
          intros
          rename_i ℓ b₀ β f ts inner hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact ((hw.2.1 rfl).not_live (hwf.allLive_of_envRead hread).2.1).elim
      case var =>
          intros
          rename_i hv hresult
          rename_i innerName inner
          injection hresult with hname
          subst innerName
          have hsourceEq := hv
          rw [hsourceEq] at hread
          have hwrapWf :=
            hwf.wellFormed_of_envRead hread
          obtain ⟨Α_w, τ_c, hlookup, hwfInner, htype,
              hfrozen, hwfτc⟩ := hwrapWf
          have hsub := htype
          obtain ⟨τ_c', hlookup', hcopyable⟩ :=
            hwf.tyVarsWf.copy hconstraint
          have hτc : τ_c' = τ_c :=
            Option.some.inj (hlookup'.symm.trans hlookup)
          subst τ_c'
          have hsourceFrozen :=
            ToBC.frozenDeep (v := inner) rfl hfrozen
          -- the payload is frozen up to hidden lifetimes, which are live
          have hsubH : BC.Subtype D Δ.toBC Γ.hiddenAsFrozen Α_w inner.toBC τ_c :=
            BC.Subtype.mono (Γ := Γ.toLftCtx) (Γ' := Γ.hiddenAsFrozen)
              (BC.Ctx.Le.of_subset (fun _ h => h) (fun _ h => BC.LftDead.mem h))
              (show BC.Subtype D Δ.toBC Γ.toLftCtx Α_w inner.toBC τ_c by
                -- TODO(exadt-w3): the payload typing `hsub` is `has_type` (extended, may
                -- bind hidden lifetimes of the payload); the copyability transport
                -- (`BC.Copyable.of_subtype`) needs its extended counterpart.
                sorry)
          have hτcH : τ_c.AllFrozen Γ.hiddenAsFrozen :=
            BC.Value.AllFrozen.mono (fun _ h => Finset.mem_union_left _ h)
              (hwf.tyVarsWf.frozen hlookup)
          have hcopyableSource :=
            BC.Copyable.of_subtype hsourceFrozen hτcH hsubH hcopyable
          obtain ⟨τ_v', hcopyBC, hback⟩ :=
            BC.Copyable.copyResult (Γ := Γ) hcopyableSource
          have hreadInner := hread.append
            (Read.var rfl rfl (Read.base rfl rfl))
          have hdecrease :
              sizeOf inner < sizeOf (Value.var name inner) := by
            simp only [Value.var.sizeOf_spec]
            omega
          have hrankDecrease : sizeOf inner + 1 < rank := by
            have hsourceSize :
                sizeOf (Value.var name inner) = sizeOf v :=
              congrArg sizeOf hsourceEq.symm
            have hbound :
                sizeOf inner + 1 ≤
                  sizeOf (Value.var name inner) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
          obtain ⟨targetInner, hcopyInner, htoTarget,
              htargetFrozen, htargetInv⟩ :=
            recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL
              hreadInner rfl hcopyBC (Nat.lt_succ_self _)
          have htargetInnerWf : targetInner.WellFormed D Δ Γ ∅ :=
            htargetInv.bindingsWf
              (.anon, targetInner)
              (by simp [Env.consAnon])
          /- The composite `τ_v' ≤_{Α_w} τ_c` runs at the index the environment
             read supplies, but a *binding* must be well formed at `∅`. The copy
             type `τ_v'` is shared-loan free and `τ_c` is copyable and frozen, so
             `Α` is inert here. -/
          have htargetType : HasType D Δ Γ ∅ targetInner τ_c := by
            apply HasType.of_subtype
            rw [htoTarget]
            exact BC.Subtype.alpha_free_of_copy hD
                (BC.Subtype.trans (Α := Α_w) hback.of_empty_alpha
                  (by
                    -- TODO(exadt-w3): as above, the payload typing `hsub` is extended;
                    -- the copy result's typing needs the extended counterparts of
                    -- `BC.Subtype.trans`/`alpha_free_of_copy` (cut with binding).
                    sorry))
                (htoTarget ▸ (htargetInnerWf.weak hD).toBCWF)
                (htoTarget ▸ htargetInnerWf.toBC_closed)
                (BC.Value.WellFormed.closed _ hwfτc.1)
                (BC.Copy.copyShape hcopyBC) hcopyable
                (hwf.tyVarsWf.frozen hlookup)
          have htargetForget : TyVarForget Δ name →
              Forgettable₀ D Δ (.ext Γ) ∅ false targetInner := by
            intro hconstraint
            -- TODO(exadt-w3): forgettability of the copy `targetInner` (at `∅`, outside a
            -- borrow) from that of the copied value `hwfτc.2 hconstraint`: needs an LLBCα-native
            -- transport of forgettability along `Copy` (the round trip through the BC image is
            -- unsound: the deleted `Forgettable.toBC` was FALSE).
            sorry
          have htargetWf :
              (Value.var name targetInner).WellFormed D Δ Γ ∅ :=
            ⟨τ_c, hlookup, htargetInnerWf.to_allowDead,
              htargetType, htargetFrozen Γ.hiddenAsFrozen hfrozen, hwfτc.1, htargetForget⟩
          exact ⟨.var name targetInner,
            .var hsourceEq rfl hconstraint hcopyInner,
            (by simp only [Value.toBC]),
            fun Γf hsource => by
              rw [hsourceEq] at hsource
              simp only [Value.Frozen] at hsource ⊢
              exact htargetFrozen Γf hsource,
            wf_consAnon_var htargetWf htargetInv⟩
      case litUntagged | litHidden =>
          intros
          rename_i hv hresult
          cases hresult
      case tuple =>
          intros
          rename_i hv hresult hlen hcomponents
          cases hresult
      case mutLoanVisible =>
          intros
          rename_i hv hresult
          cases hresult
      case mutLoanHidden =>
          intros
          rename_i hvalue hresult
          /- `toBC`'s hidden-ML case: as above, the hidden source is refuted by
             well-formedness rather than by the BC shape. -/
          obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
          exact ((Value.HiddenMutLoan.absurd
            ⟨_, _, _, _, _, hvalue, hresult.symm⟩ hwfv
            (hwf.allLive_of_envRead hread)).elim)
      case mutBorrow =>
          intros
          rename_i hv hinner hresult
          cases hresult
      case deadMutBorrow =>
          intros
          rename_i hv hresult
          cases hresult
      case virtualMutLoan =>
          intros
          rename_i hv hresult
          cases hresult
      case cyclicMutLoanVisible =>
          intros
          rename_i hv hresult
          cases hresult
      case cyclicMutLoanHidden =>
          intros
          rename_i hvalue hresult
          exact ((hiddenLoan_absurd_copyable hwf hclosed hacyc hread
            (BC.Copyable.var rfl hconstraint)
            (Or.inr ⟨_, _, _, _, _, hvalue, hresult.symm⟩)).elim)
      case cyclicMutBorrow =>
          intros
          rename_i hv hresult
          cases hresult
      case fakeMutLoan =>
          intros
          rename_i hv hinner hresult
          cases hresult
      case shrLoanVisible =>
          intros
          rename_i hv hinner hresult
          cases hresult
      case shrLoanHidden =>
          intros
          rename_i ℓ_h α_h inner _ hvalue hinnerTo hresult
          subst hvalue
          subst hresult
          have hreadInner := hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          have hrankDecrease : sizeOf inner + 1 < rank := by
            simp only [Value.shrLoan.sizeOf_spec] at hrank
            omega
          exact Value.ExactCopyFrozenResult.ofHiddenShrLoan rfl
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinnerTo
              (.var rfl rfl hconstraint) (Nat.lt_succ_self _))
      case ghost =>
          intros
          rename_i inner _ hvalue hinnerTo
          subst hvalue
          have hreadInner := hread.append
            (Read.ghost rfl rfl (Read.base rfl rfl))
          have hrankDecrease : sizeOf inner + 1 < rank := by
            simp only [Value.ghost.sizeOf_spec] at hrank
            omega
          exact Value.ExactCopyFrozenResult.ghost rfl
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinnerTo
              (.var rfl rfl hconstraint) (Nat.lt_succ_self _))
      case shrBorrow =>
          intros
          rename_i hv hresult
          cases hresult
      case deadShrBorrow =>
          intros
          rename_i hv hresult
          cases hresult
      case box =>
          intros
          rename_i hv hinner hresult
          cases hresult
      case bot =>
          intros
          rename_i hv hresult
          cases hresult
      case adt | cons | litVisible | ifThenElseTrue | ifThenElseFalse =>
          intros
          simp only [reduceCtorEq] at *
  | fnPtr hτ hτ' =>
      subst hτ
      subst hτ'
      apply Value.toBC_cases hto
      case resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
      | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
          intros
          simp only [reduceCtorEq] at *
      case resLoanHidden =>
          intros
          rename_i ℓ a₀ α p inner b₀ β f ts hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live
            (hwf.allLive_of_envRead hread).2.2.1).elim
      case cyclicResLoanHidden =>
          intros
          rename_i ℓ b₀ β f ts inner hv ht
          subst hv
          obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
          exact ((hw.2.1 rfl).not_live (hwf.allLive_of_envRead hread).2.1).elim
      case mutLoanHidden =>
          intros
          rename_i hvalue htype
          obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
          exact ((Value.HiddenMutLoan.absurd
            ⟨_, _, _, _, _, hvalue, htype.symm⟩ hwfv
            (hwf.allLive_of_envRead hread)).elim)
      case cyclicMutLoanHidden =>
          intros
          rename_i hvalue htype
          exact ((hiddenLoan_absurd_copyable hwf hclosed hacyc hread
            (BC.Copyable.fnPtr rfl)
            (Or.inr ⟨_, _, _, _, _, hvalue, htype.symm⟩)).elim)
      case shrLoanHidden =>
          intros
          rename_i ℓ_h α_h inner _ hvalue hinner htype
          subst hvalue
          subst htype
          have hreadInner := hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          have hrankDecrease : sizeOf inner + 1 < rank := by
            simp only [Value.shrLoan.sizeOf_spec] at hrank
            omega
          exact Value.ExactCopyFrozenResult.ofHiddenShrLoan rfl
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinner
              (.fnPtr rfl rfl) (Nat.lt_succ_self _))
      case ghost =>
          intros
          rename_i inner _ hvalue hinner
          subst hvalue
          have hreadInner := hread.append
            (Read.ghost rfl rfl (Read.base rfl rfl))
          have hrankDecrease : sizeOf inner + 1 < rank := by
            simp only [Value.ghost.sizeOf_spec] at hrank
            omega
          exact Value.ExactCopyFrozenResult.ghost rfl
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinner
              (.fnPtr rfl rfl) (Nat.lt_succ_self _))
      case fnPtr =>
          intro f τs τ_fn τ_fn_0 hv htype
          subst hv
          subst htype
          exact ⟨_, copy_fnPtr_self hwf hread, by simp only [Value.toBC], fun _ hfrozen => hfrozen,
            wf_consAnon_fnPtr hwf hread⟩
      case var | litUntagged | litHidden | tuple | mutLoanVisible | mutBorrow | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan | shrLoanVisible
      | shrBorrow | deadShrBorrow | box | bot | adt | cons | litVisible | ifThenElseTrue
      | ifThenElseFalse =>
          intros
          simp only [reduceCtorEq] at *
  | @shrBorrow source target α τ hsource htarget =>
      subst source
      subst target
      have hfnv : v.FnPtrShaped := by
        obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead hread
        exact hwv.fnPtrShaped
      rcases toBC_shrBorrow_inv (α := some α) hfnv hto with
        ⟨ℓ, α₀, τ₀, hvalue⟩ |
        ⟨v_inner, hvalue⟩ | hhidden | hhidden |
        ⟨ℓ_h, α_h, inner, hvalue, hinner⟩ | hres
        | ⟨inner, ηs, hvalue, hinner⟩
      · rw [hvalue] at hread
        obtain ⟨Α_b, hwt⟩ := hwf.wellFormed_of_envRead hread
        have hal := hwf.allLive_of_envRead hread
        obtain ⟨π_l, visL, β, v_l, hloan, hle, U, hαU, hU, hup⟩ :=
          hwf.sbToSl hread
        let copied :=
          Value.shrBorrow ℓ α τ (some α) τ
        have hcopy : Copy D Δ Γ
            v copied :=
          .shrBorrow hvalue rfl BC.ExtSubtypeMode.isShared_sharedStrict
            (BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict hwt.1) hwt.2.1
        have hwtCopied : copied.WellFormed D Δ Γ ∅ :=
          ⟨BC.ExtSubtype.refl_ext _, .refl rfl, hwt.2.2.2, hwt.2.2.2⟩
        have halCopied : copied.AllValidLifetimes Γ :=
          ⟨hal.2.2.1, hal.2.2.2,
            by simpa using hal.2.2.1, hal.2.2.2⟩
        have hsharedCopied : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α)) v_l τ := by
          have hcont := hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨Α_l, hwfl⟩ := hwf.wellFormed_of_envRead hcont
          have hstep := BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict hwt.1
          obtain ⟨hvB, hsatU⟩ := hup.atLoanSat hwt.2.2.1 hsatL hloan hle hU
          exact SharedSubtypeVTB.UpToSat.of_view hD (BC.ExtSubtypeMode.isShared_sharedExists _)
            (SharedSubtypeVTB.shrBorrow_deref BC.ExtSubtypeMode.isShared_sharedStrict
              (fun _ h => by cases h) hD hwfl hαU hsatU (hwf.allLive_of_envRead hcont) hvB hstep)
        exact ⟨copied, hcopy, (by simp only [copied, Value.toBC]; rfl),
            fun _ hfrozen => by
              rw [hvalue] at hfrozen
              simp only [Value.Frozen] at hfrozen ⊢
              exact ⟨hfrozen.2.2.1, hfrozen.2.2.2,
                hfrozen.2.2.1, hfrozen.2.2.2⟩,
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, visL, β, v_l, hloan,
                .trans hwt.2.1 hle, U, fun u hu => hwt.2.1.trans (hαU u hu), hU,
                hsharedCopied⟩⟩
      · rw [hvalue] at hread
        obtain ⟨Α_d, hwt⟩ := hwf.wellFormed_of_envRead hread
        have hal := hwf.allLive_of_envRead hread
        have hnone :=
          hwt.deadShrBorrow_lifetime_eq_none
            hal
        simp at hnone
      · /- Hidden loans: an ordinary one by the dead/live clash, a cyclic one by
           the copyability of its hidden view. -/
        exact (hiddenLoan_absurd_copyable hwf hclosed hacyc hread
          (BC.Copyable.shrBorrow rfl) (Or.inl hhidden)).elim
      · exact (hiddenLoan_absurd_copyable hwf hclosed hacyc hread
          (BC.Copyable.shrBorrow rfl) (Or.inr hhidden)).elim
      · rw [hvalue] at hread hrank
        have hreadInner := hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hrankDecrease : sizeOf inner + 1 < rank := by
          simp only [Value.shrLoan.sizeOf_spec] at hrank
          omega
        exact Value.ExactCopyFrozenResult.ofHiddenShrLoan hvalue
          (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinner
            (.shrBorrow rfl rfl) (Nat.lt_succ_self _))
      · obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
        exact (hres.not_plain hw (hwf.allLive_of_envRead hread) trivial).elim
      · rw [hvalue] at hread hrank
        have hreadInner := hread.append
          (Read.ghost rfl rfl (Read.base rfl rfl))
        have hrankDecrease : sizeOf inner + 1 < rank := by
          simp only [Value.ghost.sizeOf_spec] at hrank
          omega
        exact Value.ExactCopyFrozenResult.ghost hvalue
          (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hsatL hreadInner hinner
            (.shrBorrow rfl rfl) (Nat.lt_succ_self _))
  | tuple hsource htarget hlen hcopies ih =>
      subst hsource
      subst htarget
      by_cases hhidSL : ∃ (ℓ : LoanId) (α : Option Lifetime) (w : Value),
          v = .shrLoan false ℓ α w
      · obtain ⟨ℓ_h, α_h, w, hvalue⟩ := hhidSL
        rw [hvalue] at hread hrank hto
        have hreadW := hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hrankDecrease : sizeOf w + 1 < rank := by
          simp only [Value.shrLoan.sizeOf_spec] at hrank
          omega
        exact Value.ExactCopyFrozenResult.ofHiddenShrLoan hvalue
          (recurse (sizeOf w + 1) hrankDecrease hwf hclosed hacyc hsatL hreadW
            (toBC_shrLoanHidden_inv hto)
            (.tuple rfl rfl hlen hcopies) (Nat.lt_succ_self _))
      by_cases hhidGH : ∃ (w : Value) (ηs : List Lifetime), v = .ghost w ηs
      · obtain ⟨w, ηs, hvalue⟩ := hhidGH
        rw [hvalue] at hread hrank hto
        have hreadW := hread.append
          (Read.ghost rfl rfl (Read.base rfl rfl))
        have hrankDecrease : sizeOf w + 1 < rank := by
          simp only [Value.ghost.sizeOf_spec] at hrank
          omega
        exact Value.ExactCopyFrozenResult.ghost hvalue
          (recurse (sizeOf w + 1) hrankDecrease hwf hclosed hacyc hsatL hreadW
            (by simpa only [Value.toBC] using hto)
            (.tuple rfl rfl hlen hcopies) (Nat.lt_succ_self _))
      have hfnv : v.FnPtrShaped := by
        obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead hread
        exact hwv.fnPtrShaped
      obtain ⟨vs, hvalue, hlenTo, htos⟩ :=
        (toBC_tuple_inv hfnv hto).resolve_right (fun hrest => by
          rcases hrest with hhidden | hhidden | ⟨ℓ_h, α_h, w, hvalue, _⟩ | hres
            | ⟨w, ηs, hvalue, _⟩
          · exact hiddenLoan_absurd_copyable hwf hclosed hacyc hread
              (BC.Copyable.tuple rfl
                (fun i hi => copyable_of_copy (hcopies i hi)))
              (Or.inl hhidden)
          · exact hiddenLoan_absurd_copyable hwf hclosed hacyc hread
              (BC.Copyable.tuple rfl
                (fun i hi => copyable_of_copy (hcopies i hi)))
              (Or.inr hhidden)
          · exact hhidSL ⟨ℓ_h, α_h, w, hvalue⟩
          · obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
            exact hres.not_plain hw (hwf.allLive_of_envRead hread) trivial
          · exact hhidGH ⟨w, ηs, hvalue⟩)
      rw [hvalue] at hread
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
              ∀ Γf : BC.LftCtx, vs[j].Frozen Γf →
                (outs.get ⟨j, hjOut⟩).Frozen Γf) ∧
            Env.WellFormedAndLive D Δ Γ
              (Env.consAnonList outs.reverse Ω) := by
        intro i hi
        induction i with
        | zero =>
            exact ⟨[], rfl, (fun _ hj _ => by omega),
              (fun _ hj _ => by omega),
              (fun _ hj _ _ _ => by omega), by simpa using hwf⟩
        | succ i ihi =>
            have hiVs : i < vs.length := by omega
            have hiTarget : i < τs'.length := by omega
            obtain ⟨outs, hlenOut, hcopyOut, htoOut,
                hfrozenOut, hwfOut⟩ :=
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
            have hsatLOut :
                Env.LoansHiddenSat Γ (Env.consAnonList outs.reverse Ω) := by
              refine hsatL.of_sharedLoansIn (Env.SharedLoansIn.consAnonList Ω ?_)
              intro w hw
              obtain ⟨j, hj, rfl⟩ :=
                List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
              have hc := hcopyOut j (by omega) hj
              exact ⟨fun _ _ _ _ _ hr => hc.noShrLoan hr,
                fun _ _ _ _ _ _ _ _ _ hr => hc.noCyclic _ _ hr True.intro,
                fun _ _ _ _ _ _ _ _ _ hr => hc.noCyclic _ _ hr True.intro⟩
            obtain ⟨out, hcopyOne, htoOne,
                hfrozenOne, hwfOne⟩ :=
              ih i (by omega) hwfOut hclosedOut hacycOut hsatLOut
                hreadHeld
                (htos i hiVs (by omega))
                (by
                  have hchild := Value.getElem_size_lt vs i hiVs
                  have hvRank :
                      sizeOf (Value.tuple vs) < rank := by
                    rw [← hvalue]
                    exact hrank
                  exact lt_trans hchild hvRank)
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
            · intro j hj hjOut Γf hfrozen
              by_cases hji : j < i
              · convert hfrozenOut j hji (by omega) Γf hfrozen using 1
                simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenOut] using hfrozenOne Γf hfrozen
            · simpa [List.reverse_append, Env.consAnonList] using hwfOne
      obtain ⟨outs, hlenOut, hcopyOut, htoOut,
          hfrozenOut, hwfOut⟩ :=
        build vs.length (by omega)
      exact ⟨.tuple outs,
        .tuple hvalue rfl hlenOut.symm
          (fun i hi => hcopyOut i hi (by omega)),
        (by
          simp only [Value.toBC]
          exact congrArg BC.Value.tuple
            (Values.toBC_map_eq (by omega) (fun i hi => htoOut i (by omega) hi))),
        fun Γf hfrozen => by
          rw [hvalue] at hfrozen
          simp only [Value.Frozen] at hfrozen ⊢
          exact Values.Frozen.of_get (fun i hi => by
            have hiSource : i < vs.length := by omega
            exact hfrozenOut i hiSource hi Γf
              (Values.Frozen.get hfrozen i hiSource)),
        wf_tuple_of_stack hwfOut⟩
  | shrLoan hsource hinner ih =>
      subst hsource
      by_cases hhidSL : ∃ (ℓ : LoanId) (α : Option Lifetime) (w : Value),
          v = .shrLoan false ℓ α w
      · obtain ⟨ℓ_h, α_h, w, hvalue⟩ := hhidSL
        rw [hvalue] at hread hrank hto
        have hreadW := hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hrankDecrease : sizeOf w + 1 < rank := by
          simp only [Value.shrLoan.sizeOf_spec] at hrank
          omega
        exact Value.ExactCopyFrozenResult.ofHiddenShrLoan hvalue
          (recurse (sizeOf w + 1) hrankDecrease hwf hclosed hacyc hsatL hreadW
            (toBC_shrLoanHidden_inv hto)
            (.shrLoan rfl hinner) (Nat.lt_succ_self _))
      by_cases hhidGH : ∃ (w : Value) (ηs : List Lifetime), v = .ghost w ηs
      · obtain ⟨w, ηs, hvalue⟩ := hhidGH
        rw [hvalue] at hread hrank hto
        have hreadW := hread.append
          (Read.ghost rfl rfl (Read.base rfl rfl))
        have hrankDecrease : sizeOf w + 1 < rank := by
          simp only [Value.ghost.sizeOf_spec] at hrank
          omega
        exact Value.ExactCopyFrozenResult.ghost hvalue
          (recurse (sizeOf w + 1) hrankDecrease hwf hclosed hacyc hsatL hreadW
            (by simpa only [Value.toBC] using hto)
            (.shrLoan rfl hinner) (Nat.lt_succ_self _))
      have hfnv : v.FnPtrShaped := by
        obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead hread
        exact hwv.fnPtrShaped
      obtain ⟨α', -, ℓ, v_inner, hvalue, htoInner⟩ :=
        (toBC_shrLoan_inv_lftVar hfnv hto).resolve_right (fun hrest => by
          rcases hrest with hhidden | hhidden | ⟨ℓ_h, α_h, w, hvalue, _⟩ | hres
            | ⟨w, ηs, hvalue, _⟩
          · exact hiddenLoan_absurd_copyable hwf hclosed hacyc hread
              (BC.Copyable.shrLoan rfl (copyable_of_copy hinner))
              (Or.inl hhidden)
          · exact hiddenLoan_absurd_copyable hwf hclosed hacyc hread
              (BC.Copyable.shrLoan rfl (copyable_of_copy hinner))
              (Or.inr hhidden)
          · exact hhidSL ⟨ℓ_h, α_h, w, hvalue⟩
          · obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
            exact hres.not_plain hw (hwf.allLive_of_envRead hread) trivial
          · exact hhidGH ⟨w, ηs, hvalue⟩)
      rw [hvalue] at hread
      have hreadInner := hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨target, hcopy, htoTarget,
          htargetFrozen, hinvariant⟩ :=
        ih hwf hclosed hacyc hsatL hreadInner htoInner
          (by
            have hbound :
                sizeOf v_inner < sizeOf v := by
              rw [hvalue]
              simp only [Value.shrLoan.sizeOf_spec]
              omega
            omega)
      exact ⟨target, .shrLoan hvalue hcopy,
        htoTarget, (fun Γf hfrozen => by
          rw [hvalue] at hfrozen
          exact htargetFrozen Γf hfrozen.2), hinvariant⟩


private theorem shared_scalar_view {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {lv : Literal} {ty : BC.Literal.Ty}
    (h : SharedSubtypeVT D Δ Γ m (.lit none lv) (.lit ty)) :
    ty = .val lv.lit ∨ ty = lv.lit.ty := by
  generalize hv₀ : Value.lit none lv = v at h
  generalize ht₀ : BC.Value.lit ty = τ at h
  induction h with
  | lit hv ht hs =>
      subst hv₀ ht₀
      cases hv
      cases ht
      exact hs.literal_view
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | fnPtr hv | mutBorrowExists hv | cyclicMutBorrowExists hv | deadMutBorrowExists hv
  | mutLoanExists hv | virtualMutLoanExists hv | fakeMutLoanExists hv | resBorrowExists hv
  | cyclicResBorrowExists hv | resLoanExists hv | cyclicResLoanExists hv | adtView hv | ghost hv =>
      subst hv₀
      cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht | mutLoanRightExists ht | resBorrowRightExists ht
  | resLoanDeadRight ht | resBorrowRight ht =>
      subst ht₀
      cases ht
  | lower _ _ _ ih => exact ih hv₀ ht₀


private theorem Value.ExactCopyResult.ifThenElse
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {s : SymbolId} {b : Bool} {inner : Value} {τ_i_0 τ τ' τ_c' : BC.Value}
    (hread : EnvRead Ω ρ (.ifThenElse s b inner τ_i_0 τ))
    (hcOther : BC.Compat D τ τ')
    (hwOther : τ'.WellFormed D Δ.toBC)
    (hlOther : τ'.AllValidLifetimes Γ)
    (hcompat : BC.Compat D τ_c' τ')
    (hi : Value.ExactCopyResult D Δ Γ Ω inner τ_c') :
    Value.ExactCopyResult D Δ Γ Ω (.ifThenElse s b inner τ_i_0 τ)
      (if b then .ifThenElse s τ_c' τ' else .ifThenElse s τ' τ_c') := by
  obtain ⟨out, hc, hto, hw⟩ := hi
  have houtWf := hw.bindingsWf (.anon, out) (by simp [Env.consAnon])
  have houtLive := hw.allLive (.anon, out) (by simp [Env.consAnon])
  have hcompat' : CompatType D out τ' := by
    simpa only [CompatType, hto] using hcompat
  have hwrap : (Value.ifThenElse s b out τ' τ').WellFormed D Δ Γ ∅ :=
    ⟨houtWf, hwOther, hcompat', pinned_refl _, hwOther⟩
  refine ⟨.ifThenElse s b out τ' τ',
    .ifThenElse rfl rfl hc hcOther hlOther, ?_,
    wf_consAnon_ifThenElse hw hwrap ⟨houtLive, hlOther, hlOther⟩
      ⟨shiftPath ρ, inner, τ_i_0, τ, consAnon_envRead_succ.mpr hread⟩⟩
  cases b with
  | false => simp only [Value.toBC, Bool.false_eq_true, if_false, hto]
  | true => simp only [Value.toBC, if_true, hto]

/-- Copying a value **through a shared view**.

    `hclosed`/`hacyc` express the project's design intent that *"we should never
    have to directly copy a cyclic mutable loan"*: `Copy` has no rule whose
    source is a cyclic mutable loan and no environment to jump through, so
    `SharedSubtype-CyclicMutableLoan` has to be *refuted*.
    `sharedView_not_copyable` does that: a cyclic mutable loan's shared view is
    never `BC.Copy`-able, because the retained value of its partner cyclic
    mutable borrow would then have nothing behind an indirection, contradicting
    the counted self-dependency `BorrowDep-Loan` builds from WF-CYCLE. -/
theorem Value.sharedCopy (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path} {m : BC.ExtSubtypeMode}
    {v : Value} {τ τ' : BC.Value}
    (hm : ExtModeLive Γ m)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hsatL : Env.LoansHiddenSat Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes Γ v)
    (hrel : SharedSubtypeVT D Δ Γ m v τ)
    (halτ : BC.Value.AllValidLifetimes Γ τ)
    (hcp : BC.Copy Δ.toBC τ τ') :
    Value.ExactCopyResult D Δ Γ Ω v τ' := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Γ Ω ρ m v τ τ'
  rename_i rank ihRank
  have recurse : ∀ {Γ₀ : LftCtx} {Ω₀ : Env} {ρ₀ : Path} {m₀ : BC.ExtSubtypeMode} {w : Value}
      {σ σ' : BC.Value}, ExtModeLive Γ₀ m₀ →
      Env.WellFormedAndLive D Δ Γ₀ Ω₀ → Ω₀.ClosedCycles → Ω₀.BorrowDepAcyclic → Env.LoansHiddenSat Γ₀ Ω₀ →
      EnvRead Ω₀ ρ₀ w → w.AllValidLifetimes Γ₀ → SharedSubtypeVT D Δ Γ₀ m₀ w σ →
      BC.Value.AllValidLifetimes Γ₀ σ → BC.Copy Δ.toBC σ σ' →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      Value.ExactCopyResult D Δ Γ₀ Ω₀ w σ' := by
    intro Γ₀ Ω₀ ρ₀ m₀ w σ σ' hm₀ hw hc ha hsl hr hl hs hσ hcopy hlt
    exact ihRank _ (hmeasure ▸ hlt) hm₀ hw hc ha hsl hr hl hs hσ hcopy rfl
  clear ihRank hmeasure
  obtain ⟨Α, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
  have hviewWf := hrel.wellFormed hD hsourceWf
  have hviewCl := hrel.closed hD hsourceWf
  generalize hΓ₀ : Γ = Γ₁ at hrel
  generalize hv₀ : v = w at hrel
  generalize hτ₀ : τ = σ at hrel
  induction hrel with
  | ifThenElseTrue hv ht hinner hpin =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      subst ht
      have hother := (pinned_toCompatRec hD hsourceWf.2.2.2.1 hsourceWf.2.2.2.2.toL).symm.trans
        (pinned_toCompatRec hD hpin hsourceWf.2.2.2.2.toL)
      cases hcp with
      | ifThenElse hs ho hc₀ hc₁ =>
          cases hs
          subst ho
          have hwcopy := (bcCopy_wf_shape (.ifThenElse rfl rfl hc₀ hc₁) hviewWf hviewCl).1
          have hclcopy := bcCopy_closed hc₁ hviewCl.2
          simp only [BC.Value.WellFormedL.ifThenElse_iff] at hwcopy hviewWf
          have hcOther := hother.trans
            (BC.Compat.ofShapeRec hviewWf.2.2 hwcopy.2.2 hviewCl.2 hclcopy
              (bcCopy_wf_shape hc₁ hviewWf.2.2 hviewCl.2).2.symm)
          exact Value.ExactCopyResult.ifThenElse hread hcOther
            (bcCopy_wf hc₁ (pinned_wf_fwd hpin hD hsourceWf.2.2.2.2))
            ((bcCopy_live_frozen hc₁).1 Γ halτ.unfoldStep.2) hwcopy.1
            (recurse hm hwf hclosed hacyc hsatL
              (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
              hal.1 hinner halτ.unfoldStep.1 hc₀
              (by apply Prod.Lex.left; simp; omega))
      | lit hs | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | fnPtr hs => cases hs
  | ifThenElseFalse hv ht hpin hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      subst ht
      have hother := (pinned_toCompatRec hD hsourceWf.2.2.2.1 hsourceWf.2.2.2.2.toL).symm.trans
        (pinned_toCompatRec hD hpin hsourceWf.2.2.2.2.toL)
      cases hcp with
      | ifThenElse hs ho hc₀ hc₁ =>
          cases hs
          subst ho
          have hwcopy := (bcCopy_wf_shape (.ifThenElse rfl rfl hc₀ hc₁) hviewWf hviewCl).1
          have hclcopy := bcCopy_closed hc₀ hviewCl.1
          simp only [BC.Value.WellFormedL.ifThenElse_iff] at hwcopy hviewWf
          have hcOther := hother.trans
            (BC.Compat.ofShapeRec hviewWf.2.1 hwcopy.2.1 hviewCl.1 hclcopy
              (bcCopy_wf_shape hc₀ hviewWf.2.1 hviewCl.1).2.symm)
          exact Value.ExactCopyResult.ifThenElse hread hcOther
            (bcCopy_wf hc₀ (pinned_wf_fwd hpin hD hsourceWf.2.2.2.2))
            ((bcCopy_live_frozen hc₀).1 Γ halτ.unfoldStep.1) hwcopy.1.symm
            (recurse hm hwf hclosed hacyc hsatL
              (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
              hal.1 hinner halτ.unfoldStep.2 hc₁
              (by apply Prod.Lex.left; simp; omega))
      | lit hs | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | fnPtr hs => cases hs
  | symbolicElim hv ht hinner ih =>
      clear ih
      subst hΓ₀ hv₀ hτ₀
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
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit none ⟨false, lv.lit⟩,
              .symbolicElim rfl rfl
                (.literalValue (s := s) (vis := false) (vis' := false)
                  rfl rfl (Or.inl ⟨rfl, rfl⟩)),
              by simp only [Value.toBC, Literal.toBC],
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
      | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | ifThenElse hs | fnPtr hs => cases hs
  | symbolicSubtype hv ht hinner ih =>
      clear ih
      subst hΓ₀ hv₀ hτ₀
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
              wf_consAnon_scalar_metadata hwf hread rfl
                (by intro t visible he; cases he; exact ⟨vis, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit (some (s, true)) ⟨false, lv.lit⟩,
              .literalValue rfl rfl (Or.inr ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              wf_consAnon_scalar_metadata hwf hread rfl
                (by intro t visible he; cases he; exact ⟨vis, rfl⟩)⟩
      | lit hs | var hs | shrBorrow hs | tuple hs | shrLoan hs | ifThenElse hs | fnPtr hs => cases hs
  | resLoanDeadRight ht hd hp hf hi =>
      subst hΓ₀ hv₀ hτ₀
      subst ht
      cases hcp with
      | lit hs | var hs | tuple hs | shrBorrow hs | shrLoan hs | symbolic hs | ifThenElse hs | fnPtr hs =>
          cases hs
  | resBorrowRight ht hi =>
      subst hΓ₀ hv₀ hτ₀
      subst ht
      cases hcp with
      | lit hs | var hs | tuple hs | shrBorrow hs | shrLoan hs | symbolic hs | ifThenElse hs | fnPtr hs =>
          cases hs
  | resLoan hv ha hb hp hc hmem hs =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      exact ((ExtReservedRoot.resLoan hm hnotDead hs).copy halτ hcp).elim
  | resLoanExists hv hmρ _ ha hb hp hc hmem hs =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hb)
      exact ((ExtReservedRoot.resLoan hm hnotDead hs).copy halτ hcp).elim
  | resBorrow hv ha hb hmem hf hs =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm hnotDead hs).copy halτ hcp).elim
  | resBorrowExists hv hmρ ha hb hmem hc hs =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd ha)
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm hnotDead hs).copy halτ hcp).elim
  | cyclicResLoan hv hb hmem hs =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm hnotDead hs halτ hcp).elim
  | cyclicResLoanExists hv hmρ hb hmem hs =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hb)
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm hnotDead hs halτ hcp).elim
  | cyclicResBorrow hv ht hb hm hf hc | activatedResBorrow hv ht hi =>
      subst hΓ₀ hv₀ hτ₀
      subst ht
      cases hcp with
      | lit hv | var hv | tuple hv | shrBorrow hv | shrLoan hv | symbolic hv | ifThenElse hv | fnPtr hv =>
          cases hv
  | activatedResLoan hv ht hd hp hc hl =>
      subst hΓ₀ hv₀ hτ₀
      subst ht
      cases hcp with
      | lit hv | var hv | tuple hv | shrBorrow hv | shrLoan hv | symbolic hv | ifThenElse hv | fnPtr hv =>
          cases hv
  | activatedResLoanSkip hv hi =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, hto, hwf'⟩ := recurse hm hwf hclosed hacyc hsatL
        (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResLoanSkip rfl hcopy, hto, hwf'⟩
  | activatedResBorrowSkip hv hi =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, hto, hwf'⟩ := recurse hm hwf hclosed hacyc hsatL
        (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResBorrowSkip rfl hcopy, hto, hwf'⟩
  | lit hv hτ hscalar =>
      subst hΓ₀ hv₀ hτ₀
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
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit none ⟨false, _⟩,
              .literalValue (s := ⟨0⟩) (vis := false) (vis' := false)
                rfl rfl (Or.inl ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
      | var hs | shrBorrow hs | tuple hs | shrLoan hs | symbolic hs | ifThenElse hs | fnPtr hs =>
          cases hs
  | @fnPtr _ _ _ _ f τs τ_fn τ_fn_0 n C' τs' τ'_out hv hτv hs =>
      subst hΓ₀ hv₀ hτ₀
      /- BC copies the shared view `τ` of the pointer, a function-pointer type
         above its pinned initial visible type; the copy `τ'` is that type, and
         `Copy-FnPtr` re-annotates with it. -/
      subst hv
      subst hτv
      obtain ⟨f_d, hf, -, n₀, C₀, τs₀, τ₀, hpin, -⟩ := id hsourceWf
      have hvalid := (bcCopy_live_frozen hcp).1 Γ halτ
      -- BC copies a function-pointer type exactly
      have hτ' : τ' = .fnPtr n C' τs' τ'_out := by
        cases hcp with
        | fnPtr hc hc' =>
            cases hc
            exact hc'
        | lit hc | var hc | tuple hc | shrBorrow hc | shrLoan hc | symbolic hc
        | ifThenElse hc =>
            cases hc
      have hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict τ_fn_0 τ' := by
        rw [hτ']
        exact hpin ▸ BC.SharedSubtype.toExt BC.ExtSubtypeMode.isShared_sharedStrict
          (BC.ExtSubtype.fnPtr_toShared hm.2 (hpin ▸ hs))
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
      exact wf_consAnon_loanFree hwf rfl hw ⟨hτs, hvalid, hval₀⟩
        (fun hr' => by cases leaf hr') (fun hr' => by cases leaf hr')
  | var hv hτ hcontains =>
      subst hΓ₀ hv₀ hτ₀
      rename_i name inner
      obtain ⟨target, hcopy, htoTarget, _,
          hinvariant⟩ :=
        Value.exactCopy hD hwf hclosed hacyc hsatL hread
          (by simpa only [hv, Value.toBC] using hτ.symm) hcp
          (sizeOf v + 1) (Nat.lt_succ_self _)
      exact ⟨target, hcopy, htoTarget, hinvariant⟩
  | tuple hv hτ hlenShared hrels ih =>
      clear ih
      subst hΓ₀ hv₀ hτ₀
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
          rename_i τs'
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
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htoOut, hwfOut⟩ :=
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
                have hsatLOut :
                    Env.LoansHiddenSat Γ (Env.consAnonList outs.reverse Ω) := by
                  refine hsatL.of_sharedLoansIn (Env.SharedLoansIn.consAnonList Ω ?_)
                  intro w hw
                  obtain ⟨j, hj, rfl⟩ :=
                    List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                  have hc := hcopyOut j (by omega) hj
                  exact ⟨fun _ _ _ _ _ hr => hc.noShrLoan hr,
                    fun _ _ _ _ _ _ _ _ _ hr => hc.noCyclic _ _ hr True.intro,
                    fun _ _ _ _ _ _ _ _ _ hr => hc.noCyclic _ _ hr True.intro⟩
                obtain ⟨out, hcopyOne, htoOne, hwfOne⟩ :=
                  recurse hm hwfOut hclosedOut hacycOut hsatLOut hreadHeld
                    (Values.AllValidLifetimes.get hal i hiVs)
                    (hrels i hiVs)
                    (BC.Values.AllValidLifetimes.get halτ.unfoldStep i (by omega))
                    (hcopies i (by omega))
                    (by apply Prod.Lex.left; have hs := Values.getElem_sizeOf_lt vs i hiVs; simp; omega)
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_⟩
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
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hwfOut⟩ :=
            build vs.length (by omega)
          exact ⟨.tuple outs,
            .tuple rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)),
            (by
              simp only [Value.toBC]
              exact congrArg BC.Value.tuple
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i (by omega) hi))),
            wf_tuple_of_stack hwfOut⟩
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrBorrow _ _ _ _ ℓ α₀ τ₀ α β τ_b τ
      hv hτ hge hshared =>
      subst hΓ₀ hv₀ hτ₀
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
            .shrBorrow rfl rfl hm.1 hshared hge
          have hwfτb :
              BC.Value.WellFormed D Δ.toBC τ := by
            obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
            have hwfB := hshared.wf_fwd hD
              (BC.Value.WellFormed.shrBorrow_iff.mpr ⟨hwfv.2.2.1, by simp⟩)
            exact (BC.Value.WellFormed.shrBorrow_iff.mp hwfB).1
          have hwtCopied : copied.WellFormed D Δ Γ ∅ :=
            ⟨BC.ExtSubtype.refl_ext _, .refl rfl, hwfτb, hwfτb⟩
          have halCopied : copied.AllValidLifetimes Γ :=
            ⟨by
                exact BC.LftLiveOptV_free.mp halτ.unfoldStep.1,
              halτ.unfoldStep.2,
              by
                exact BC.LftLiveOptV_free.mp halτ.unfoldStep.1,
              halτ.unfoldStep.2⟩
          obtain ⟨π_l, visL, γ, v_l, hloan, hα₀γ, U, hαU, hU, hup⟩ :=
            hwf.sbToSl hread
          have hrel' : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some δ)) v_l τ := by
            have hcont := hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
            obtain ⟨Α_l, hwfl⟩ := hwf.wellFormed_of_envRead hcont
            obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
            obtain ⟨hvB, hsatU⟩ := hup.atLoanSat hwfv.2.2.1 hsatL hloan hα₀γ hU
            exact SharedSubtypeVTB.UpToSat.of_view hD (BC.ExtSubtypeMode.isShared_sharedExists _)
              (SharedSubtypeVTB.shrBorrow_deref hm.1 hm.2 hD hwfl hαU hsatU
                (hwf.allLive_of_envRead hcont) hvB hshared)
          exact ⟨copied, hcopy, (by simp only [copied, Value.toBC]; rfl),
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, visL, γ, v_l, hloan,
                .trans hge hα₀γ, U, fun u hu => hge.trans (hαU u hu), hU, hrel'⟩⟩
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrLoan _ _ _ _ visL ℓ α β v_inner τ
      hv hτ hinner =>
      subst hΓ₀ hv₀ hτ₀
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
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            recurse hm hwf hclosed hacyc hsatL hreadInner hal.2 hinner halτ.unfoldStep.2 hcpInner
              (by apply Prod.Lex.left; simp; omega)
          exact ⟨target, .shrLoan rfl hcopy,
            htoTarget, hinvariant⟩
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | botEnter hv hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hm hwf hclosed hacyc hsatL
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          hal hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .botSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | shrLoanLeft hv hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hm hwf hclosed hacyc hsatL
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .shrLoan rfl hcopy,
        htoTarget, hinvariant⟩
  | virtualMutLoanSkip hv hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hm hwf hclosed hacyc hsatL
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2.2.1 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .virtualMutLoanSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | fakeMutLoanSkip hv hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hm hwf hclosed hacyc hsatL
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .fakeMutLoanSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | ghost hv hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hm hwf hclosed hacyc hsatL
          (hread.append
            (Read.ghost rfl rfl (Read.base rfl rfl)))
          hal hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨.ghost target _, .ghost rfl rfl hcopy,
        by simpa only [Value.toBC] using htoTarget, wf_consAnon_ghost hinvariant⟩
  | shrLoanRight hτ hinner =>
      subst hΓ₀ hv₀ hτ₀
      subst hτ
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            recurse hm hwf hclosed hacyc hsatL hread hal hinner halτ.unfoldStep.2 hcpInner
              (by apply Prod.Lex.right; simp; omega)
          exact ⟨target, hcopy, htoTarget, hinvariant⟩
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | deadShrBorrow hv hτ hge hshared =>
      subst hΓ₀ hv₀ hτ₀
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
            (BC.LftLiveOptV_free.mp halτ.unfoldStep.1) hge).elim
      | symbolic hsource | ifThenElse hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | mutLoan hv hle hmem hshared =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hal.1 hle
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        hnotDead hshared halτ hcp).elim
  | mutLoanExists hv hmρ hle hmem hshared
  | virtualMutLoanExists hv hmρ hle hmem hshared =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hle)
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        hnotDead hshared halτ hcp).elim
  | @virtualMutLoan _ _ _ _ α₀ α β v_inner
      τ_f τ_view τ_seq hv hle hmem hshared =>
      subst hΓ₀ hv₀ hτ₀
      subst hv
      have hα₀live : BC.LftLive Γ α₀ := by
        simpa [BC.LftLiveOpt] using hal.1
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hα₀live hle
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        hnotDead hshared halτ hcp).elim
  | cyclicMutLoan hv hmem hshared =>
      subst hΓ₀ hv₀ hτ₀
      /- `SharedSubtype-CyclicMutableLoan` puts no lower bound on the shared
         view's lifetime, so — unlike `mutLoan`/`virtualMutLoan` above — it
         cannot be refuted through `usableMutLoan_not_copy`. WF-CYCLE plus the
         counted invariant rule the case out instead: were the shared view
         copyable, the retained value of the loan's partner cyclic mutable
         borrow would have nothing behind an indirection, while `BorrowDep-Loan`
         makes the pair depend on itself at a positive count. -/
      subst hv
      exact (sharedView_not_copyable hwf hclosed hacyc hread hmem hm.2 hshared halτ
        (copyable_of_copy hcp)).elim
  | mutBorrow hv hτ hge hcompat hinner ih
  | fakeMutLoan hv hτ hle hinner ih
  | box hv hτ hinner ih
  | mutLoanRight hτ hinner ih
  | mutBorrowExists hv hτ _ _ _ _ _ _ ih | fakeMutLoanExists hv hτ _ _ _ ih
  | mutLoanRightExists hτ _ _ _ ih | resBorrowRightExists hτ _ _ _ ih =>
      clear ih
      subst hΓ₀ hv₀ hτ₀
      clear recurse
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
      | symbolic hs | ifThenElse hs => subst_vars; simp_all
      | fnPtr _ _ => simp_all
  | cyclicMutBorrow hv hτ hge hcompat hshared
  | deadMutBorrow hv hτ hge hcompat hshared
  | botBot hv hτ hcompat
  | bot hτ hcompat
  | cyclicMutBorrowExists hv hτ | deadMutBorrowExists hv hτ
  | cyclicResBorrowExists hv hτ =>
      subst hΓ₀ hv₀ hτ₀
      clear recurse
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
      | symbolic hs | ifThenElse hs => subst_vars; simp_all
      | fnPtr _ _ => simp_all
  | lower hmρ hle _ ih =>
      subst hΓ₀
      have hm' : ExtModeLive Γ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm.2 _ hmρ (hd.leDead hle)⟩
      exact ih hm' rfl hv₀ hτ₀
  | adt hv hτ | adtView hv hτ =>
      subst hΓ₀ hv₀ hτ₀
      -- The shared view is a folded ADT, which `BC.Copy` cannot consume.
      clear recurse
      subst_vars
      cases hcp with
      | lit | var | shrBorrow | tuple | shrLoan | symbolic | ifThenElse | fnPtr => simp_all
  | cons hv hτ hshared hlen hcomponents =>
      subst hΓ₀ hv₀ hτ₀
      -- The shared view is a constructor application, which `BC.Copy` cannot consume.
      clear recurse
      subst_vars
      cases hcp with
      | lit | var | shrBorrow | tuple | shrLoan | symbolic | ifThenElse | fnPtr => simp_all

/-- Copy introduces no new semantic symbols. Layout annotations are untouched
by `substSymbols` on both sides. -/
theorem copy_substSymbols_eq_of_source_eq {Δ : BC.TyVarCtx}
    {τ τ' : BC.Value} (h : BC.Copy Δ τ τ') (σ : SymbolId → SymbolId) :
    τ.substSymbols σ = τ → τ'.substSymbols σ = τ' := by
  induction h with
  | lit hs ht =>
      intro he
      subst ht
      simp only [BC.Value.substSymbols]
  | fnPtr hs ht =>
      intro he
      rw [ht, ← hs]
      exact he
  | var hs ht hc =>
      intro he
      subst ht
      simp only [BC.Value.substSymbols]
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
      simp only [BC.Value.substSymbols] at he
      exact ih (BC.Value.shrLoan.inj he).2
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      intro he
      subst hs
      subst ht
      simp only [BC.Value.substSymbols] at he
      obtain ⟨hs, h₀, h₁⟩ := BC.Value.ifThenElse.inj he
      simp only [BC.Value.substSymbols, hs, ih₀ h₀, ih₁ h₁]
  | tuple hs ht hlen hc ih =>
      intro he
      subst hs
      subst ht
      rename_i τs τs'
      simp only [BC.Value.substSymbols] at he
      have hmap := BC.Value.tuple.inj he
      simp only [BC.Value.substSymbols]
      apply congrArg BC.Value.tuple
      apply List.ext_getElem
      · simp only [List.length_map]
      · intro i hi hi'
        have hiSource : i < τs.length := by omega
        have hget := congrArg (fun xs : List BC.Value => xs[i]?) hmap
        have hfixed : τs[i].substSymbols σ = τs[i] := by
          simpa only [List.getElem?_map, List.getElem?_eq_getElem hiSource,
            Option.map_some, Option.some.injEq] using hget
        simpa only [List.getElem_map] using ih i hiSource hfixed

/-- A shared view of a place read under its ghost holders (PlaceProj-Enter-Ghost): the value
    read is then not a ghost holder, hence its own `unghost`. -/
theorem shared_place_peelGhost {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {m : BC.ExtSubtypeMode} {τ : BC.Value} :
    ∀ {v : Value} {π ρ : Path},
      Place Γ Ω p .immut v π → SharedSubtypeVT D Δ Γ m v τ → EnvRead Ω ρ v →
      Value.AllValidLifetimes Γ v →
      ∃ w π' ρ', Place Γ Ω p .immut w π' ∧ SharedSubtypeVT D Δ Γ m w τ ∧
        EnvRead Ω ρ' w ∧ Value.AllValidLifetimes Γ w ∧ ∀ u ηs, w ≠ .ghost u ηs
  | .ghost w ηs, π, ρ, hpl, hrel, hread, hal =>
      have hpl' : Place Γ Ω p .immut w (π ++ [PathElem.loan]) := by
        cases hpl with
        | base hf hl hp => exact .base hf hl (hp.then_empty (.enterGhost rfl (.base rfl rfl)))
      shared_place_peelGhost hpl' (hrel.ghost_inv rfl)
        (hread.append (.ghost rfl rfl (.base rfl rfl))) hal
  | .lit .., _, _, hpl, hrel, hread, hal | .var .., _, _, hpl, hrel, hread, hal
  | .tuple .., _, _, hpl, hrel, hread, hal | .mutLoan .., _, _, hpl, hrel, hread, hal
  | .mutBorrow .., _, _, hpl, hrel, hread, hal | .deadMutBorrow .., _, _, hpl, hrel, hread, hal
  | .cyclicMutLoan .., _, _, hpl, hrel, hread, hal
  | .cyclicMutBorrow .., _, _, hpl, hrel, hread, hal
  | .virtualMutLoan .., _, _, hpl, hrel, hread, hal | .fakeMutLoan .., _, _, hpl, hrel, hread, hal
  | .shrLoan .., _, _, hpl, hrel, hread, hal | .shrBorrow .., _, _, hpl, hrel, hread, hal
  | .deadShrBorrow .., _, _, hpl, hrel, hread, hal | .resBorrow .., _, _, hpl, hrel, hread, hal
  | .activatedResBorrow .., _, _, hpl, hrel, hread, hal
  | .cyclicResBorrow .., _, _, hpl, hrel, hread, hal | .resLoan .., _, _, hpl, hrel, hread, hal
  | .activatedResLoan .., _, _, hpl, hrel, hread, hal
  | .cyclicResLoan .., _, _, hpl, hrel, hread, hal | .box .., _, _, hpl, hrel, hread, hal
  | .adt .., _, _, hpl, hrel, hread, hal | .bot .., _, _, hpl, hrel, hread, hal
  | .fnPtr .., _, _, hpl, hrel, hread, hal | .ifThenElse .., _, _, hpl, hrel, hread, hal =>
      ⟨_, _, _, hpl, hrel, hread, hal, fun _ _ h => Value.noConfusion h⟩

theorem opCopy_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hsat : HiddenSaturated Γ (Env.consAnonList held Ω))
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    OpSimHeld D Δ Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc⟩ := hinv
  have haccFull :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC
        p .immut τ π := by
    simpa using hacc
  obtain ⟨v₀, π'₀, ρ₀, hpl₀, ⟨m, hm, hrel₀, -⟩, hread₀, hal₀⟩ :=
    access_shared hwf (hsat.loansHiddenSat hhwf.2.1.2.2) hhwf.2.2.1 hacyc haccFull
  obtain ⟨v, π', ρ, hpl, hrel, hread, hal, hng⟩ :=
    shared_place_peelGhost hpl₀ hrel₀ hread₀ hal₀
  obtain ⟨i, Pi⟩ := π
  have halτ : BC.Value.AllValidLifetimes Γ τ :=
    access_toBC_allLive hwf haccFull
  obtain ⟨target, hcopy, htoTarget, hwfTarget⟩ :=
    Value.sharedCopy hwf.declsWf hm hwf hclosed hacyc (hsat.loansHiddenSat hhwf.2.1.2.2) hread hal
      hrel halτ hcp
  have hhwfTarget : HiddenWf D Γ (Env.consAnon target (Env.consAnonList held Ω)) :=
    HiddenWf.consAnon hcopy.noAdt
      (hcopy.hiddenOf_subset.trans ((hread.hiddenOf_subset).trans hhwf.2.1.2.2))
      (Value.HiddenRBs.of_not_read hcopy.noResBorrow) hcopy.noViewHolder hhwf
  -- The premise `shc_closed(Γ, (_ ↦ v', Ω))` of Op-Copy: the copy holds no shared loan, so the
  -- saturation of `Γ` carries over to the extended environment, where it implies the closure.
  have hshcCopy : ShcClosed Γ (Env.consAnon target (Env.consAnonList held Ω)) :=
    ShcClosed.of_saturated hwfTarget.toWellFormed.sharedBorrowsBelowLoans hhwfTarget.2.1.2.2
      (hsat.of_sharedLoansIn (Env.SharedLoansIn.consAnon _
        (fun _ _ _ _ _ hr => hcopy.noShrLoan hr)
        (fun _ _ _ _ _ _ _ _ _ hr => hcopy.noCyclic _ _ hr True.intro)
        (fun _ _ _ _ _ _ _ _ _ hr => hcopy.noCyclic _ _ hr True.intro)))
  refine ⟨Ω, target,
    EvalOp.copy rfl hpl (by rw [Value.unghost_of_not_ghost hng]; exact hcopy) hshcCopy rfl,
    ?_, rfl, htoTarget⟩
  refine ⟨⟨by simpa [Env.consAnonList] using hwfTarget, hanon, hfrozen⟩, ?_,
    hacyc.consAnon_noMutOrCyclicBorrow hcopy.noMutOrCyclicBorrow, ?_, ?_,
    hcsc.consAnon hcopy.noCyclic, hshcCopy⟩
  · exact Env.ClosedCycles.consAnon (w := target) hclosed
      hcopy.closedCycles
  · simpa [Env.consAnonList] using hhwfTarget
  · exact hhcv.consAnon target

/-- An evaluated copy or literal operand holds no shared loan and leaves the environment
    unchanged: it reads no new shared loan. -/
theorem EvalOp.sharedLoansIn_of_copy_or_lit {Δ : TyVarCtx} {Γ : LftCtx} {E E' : Env}
    {op : BC.Operand} {v : Value} (he : EvalOp D Δ Γ E op v E')
    (hop : (∃ p, op = .copy p) ∨ ∃ lv, op = .lit lv) :
    Env.SharedLoansIn (Env.consAnon v E') E := by
  cases he with
  | copy _ _ hcopy _ hE =>
      subst hE
      exact Env.SharedLoansIn.consAnon _ (fun _ _ _ _ _ hr => hcopy.noShrLoan hr)
        (fun _ _ _ _ _ _ _ _ _ hr => hcopy.noCyclic _ _ hr True.intro)
        (fun _ _ _ _ _ _ _ _ _ hr => hcopy.noCyclic _ _ hr True.intro)
  | lit _ hv hE =>
      subst hE
      subst hv
      exact Env.SharedLoansIn.consAnon _ (fun _ _ _ _ _ hr => by cases Read.lit_eq hr)
        (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
        (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
  | literalValue _ hv hE =>
      subst hE
      subst hv
      exact Env.SharedLoansIn.consAnon _ (fun _ _ _ _ _ hr => by cases Read.lit_eq hr)
        (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
        (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
  | move hop' =>
      rcases hop with ⟨p, rfl⟩ | ⟨lv, rfl⟩
      · cases hop'
      · cases hop'
  | tuple hop' =>
      rcases hop with ⟨p, rfl⟩ | ⟨lv, rfl⟩
      · cases hop'
      · cases hop'
  | cons hop' =>
      rcases hop with ⟨p, rfl⟩ | ⟨lv, rfl⟩
      · cases hop'
      · cases hop'

/-- Namespace bookkeeping for the exact shared-view COPY realization. -/
theorem opCopy_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hsat : HiddenSaturated Γ (Env.consAnonList held Ω))
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = τ' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.EnvAccess Γ Ω.toBC p .immut (τ.substSymbols ρ) π := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hacc.substSymbols ρ
  have hback : (τ.substSymbols ρ).substSymbols ν = τ := by
    exact BC.EnvAccess.det (hacc₀.substSymbols ν) hacc
  have htarget : (τ'.substSymbols ρ).substSymbols ν = τ' := by
    rw [BC.Value.substSymbols_comp] at hback ⊢
    exact copy_substSymbols_eq_of_source_eq hcp (ν ∘ ρ) hback
  obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
    opCopy_sim_held hinv hsat hacc₀ (hcp.substSymbols ρ)
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact congrArg (BC.Env.substSymbols ν) hb
  · exact (congrArg (BC.Value.substSymbols ν) ht).trans htarget

/-- Build composite witnesses from a complete primitive-choice certificate.
The singleton-literal branch requires its own `literalValue` choice: the
opaque `lit` choice alone does not preserve an arbitrary output property. -/
theorem operand_sim_held_realization_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env} {ν : SymbolId → SymbolId}
    {P : Env → Prop} (hchoices : OperandRealizationWithNamespace D Δ Γ ν P)
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBCWithSymbols ν = Ω_r →
      P (Env.consAnonList held Ω) →
      OpSimHeldWithNamespace D Δ Γ ν P held Ω op τ Ω_r' := by
  induction hbc with
  | literalValue hop hτ hΩ' =>
      intro held Ω hinv hΩ hP
      subst hop; subst hτ; subst hΩ'
      simpa [hΩ] using hchoices.literalValue hinv hP
  | move hop hacc hmv hwr =>
      intro held Ω hinv hΩ hP
      subst hop
      rw [← hΩ] at hacc hwr
      exact hchoices.move hinv hP hacc hmv hwr
  | copy hop hacc hcp hΩ' =>
      intro held Ω hinv hΩ hP
      subst hop
      subst hΩ'
      rw [← hΩ] at hacc
      simpa [hΩ] using hchoices.copy hinv hP hacc hcp
  | lit hop hτ hΩ' =>
      intro held Ω hinv hΩ hP
      subst hop
      subst hτ
      subst hΩ'
      simpa [hΩ] using hchoices.lit hinv hP
  | tuple hop hτ henvs hfirst hlast htypes hsteps ih =>
      intro held Ω hinv hΩ hP
      subst hop
      rename_i ops τs Ωs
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
            cur.toBCWithSymbols ν = Ωs[i] ∧
            (∀ j (hj : j < i), vals[j].toBCWithSymbols ν = τs[j]) ∧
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
                exact congrArg (Value.toBCWithSymbols ν) (List.getElem_append_left (by omega))
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
            · simpa [List.reverse_append, List.append_assoc] using hPNext
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos, hPFinal⟩ := build ops.length (by omega)
      obtain ⟨⟨hwfStack, hanon, hfrozen⟩, hclosedStack, hacycFinal, hhwfStack, hhcvStack,
        hcscStack, hshcStack⟩ := hinvFinal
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
      · refine ⟨⟨?_, hanon, hfrozen⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [Env.consAnonList] using hwfTuple
        · exact hclosedTuple
        · exact Env.BorrowDepAcyclic.tuple_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
        · rw [consAnonList_append] at hhwfStack
          simpa using HiddenWf.regroup (W := Value.tuple vals) (fun _ _ h => h)
            (fun _ _ h => Value.childAt_tuple_inv h)
            (fun _ _ _ _ _ _ _ h => by cases h)
            (fun x hx => Value.mem_hiddenOf_fields (by
              simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx))
            (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) id
            hhwfStack
        · rw [consAnonList_append] at hhcvStack
          simpa using HiddenConstraintsValid.regroup (W := Value.tuple vals) (fun _ _ h => h)
            hhcvStack
        · rw [consAnonList_append] at hcscStack
          simpa using CyclicSetsCovered.regroup (W := Value.tuple vals) (fun _ _ h => h)
            (fun _ _ h => Value.childAt_tuple_inv h) (by simp [Value.IsCyclic]) hcscStack
        · rw [consAnonList_append] at hshcStack
          simpa using ShcClosed.regroup (W := Value.tuple vals)
            (fun _ _ h => Value.childAt_tuple_inv h) (fun _ _ _ _ _ h => Value.noConfusion h)
            (fun _ _ _ _ h => Value.noConfusion h) hshcStack
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        simp only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols]
        exact congrArg BC.Value.tuple
          (by
            apply List.ext_getElem
            · simp only [List.length_map]
              omega
            · intro i hi hi'
              simpa only [List.getElem_map, Value.toBCWithSymbols] using htos i (by omega))
      · exact hchoices.tuple (by simpa [consAnonList_append] using hPFinal)
  | cons hop hτ hd hn hlenα hlenτ hαsLive hτargsWf henvs
      hfirst hlast htypes hsteps hfieldTypes hlenf hcompatBC ih =>
      intro held Ω hinv hΩ hP
      subst hop
      rename_i T n αs τargs ops υs τf Ωs _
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
            cur.toBCWithSymbols ν = Ωs[i] ∧
            (∀ j (hj : j < i), vals[j].toBCWithSymbols ν = υs[j]) ∧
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
                exact congrArg (Value.toBCWithSymbols ν) (List.getElem_append_left (by omega))
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
            · simpa [List.reverse_append, List.append_assoc] using hPNext
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos, hPFinal⟩ := build ops.length (by omega)
      obtain ⟨⟨hwfStack, hanon, hfrozen⟩, hclosedStack, hacycFinal, hhwfStack, hhcvStack,
        hcscStack, hshcStack⟩ := hinvFinal
      have hD := hwfStack.declsWf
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
              (Value.adt T n true none τargs vals [])
              (Env.consAnonList held cur)) := by
        exact Env.ClosedCycles.consAnon
          (w := Value.adt T n true none τargs vals [])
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
        have hnamespace := hwv.toBC.compat_substSymbols
          (BC.Value.ClosedIn.toLCv (hwv.weak hwfPrefix.declsWf).toBC_closed) ν
        change BC.Compat D vals[k].toBC (vals[k].toBCWithSymbols ν) at hnamespace
        rw [hto] at hnamespace
        exact hnamespace.trans (BC.Compat.symm (hcompatBC k (by omega)))
      have hwfCons :=
        wf_cons_of_stack (T := T) (n := n) (αs := αs.map Option.some)
          (τargs := τargs)
          hwfPrefix hd hn (by simpa using hlenα) hlenτ
          hfieldTypes
          (by omega) hcompat hτargsWf
      refine ⟨cur,
        .adt T n true none τargs vals [],
        ?_, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.cons rfl rfl hd hn hlenα hlenτ
          (fun α hα => LftCtx.live_of_toBC_live (hαsLive α hα))
          hτargsWf hlenEnvs henvFirst (by simp [henvLast]) hlenVals hevals
          hfieldTypes (by omega)
          (fun k hk => hcompat k hk (by omega))
      · refine ⟨⟨?_, hanon, hfrozen⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [Env.consAnonList] using hwfCons
        · exact hclosedAdt
        · exact Env.BorrowDepAcyclic.cons_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
        · rw [consAnonList_append] at hhwfStack
          simpa using HiddenWf.regroup (W := Value.adt T n true none τargs vals [])
            (fun _ _ h => h) (fun _ _ h => Value.childAt_adt_inv h)
            (fun _ _ _ _ _ _ _ h => by
              cases h
              exact ⟨rfl, rfl, _, hd⟩)
            (fun x hx => Value.mem_hiddenOf_fields (by
              simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained, List.toFinset_nil,
                Finset.union_empty] using hx))
            (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) id
            hhwfStack
        · rw [consAnonList_append] at hhcvStack
          simpa using HiddenConstraintsValid.regroup
            (W := Value.adt T n true none τargs vals []) (fun _ _ h => h) hhcvStack
        · rw [consAnonList_append] at hcscStack
          simpa using CyclicSetsCovered.regroup (W := Value.adt T n true none τargs vals [])
            (fun _ _ h => h) (fun _ _ h => Value.childAt_adt_inv h) (by simp [Value.IsCyclic])
            hcscStack
        · rw [consAnonList_append] at hshcStack
          simpa using ShcClosed.regroup (W := Value.adt T n true none τargs vals [])
            (fun _ _ h => Value.childAt_adt_inv h) (fun _ _ _ _ _ h => Value.noConfusion h)
            (fun _ _ _ _ h => Value.noConfusion h) hshcStack
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        simp only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols]
        exact congrArg (BC.Value.cons T n τargs)
          (by
            apply List.ext_getElem
            · simp only [List.length_map]
              omega
            · intro k hk hk'
              simpa only [List.getElem_map, Value.toBCWithSymbols] using htos k (by omega))
      · exact hchoices.cons (by simpa [consAnonList_append] using hPFinal)

theorem OperandRealization.withNamespace_id {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {P : Env → Prop} (h : OperandRealization D Δ Γ P) :
    OperandRealizationWithNamespace D Δ Γ id P := by
  constructor
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbols,
      Value.toBCWithSymbols, BC.Env.substSymbols_id, BC.Value.substSymbols_id]
      using @h.move
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbols,
      Value.toBCWithSymbols, BC.Env.substSymbols_id, BC.Value.substSymbols_id]
      using @h.copy
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbols,
      Value.toBCWithSymbols, BC.Env.substSymbols_id, BC.Value.substSymbols_id]
      using @h.lit
  · simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbols,
      Value.toBCWithSymbols, BC.Env.substSymbols_id, BC.Value.substSymbols_id]
      using @h.literalValue
  · exact h.tuple
  · exact h.cons

theorem operand_sim_held_realization {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {P : Env → Prop} (hchoices : OperandRealization D Δ Γ P)
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      P (Env.consAnonList held Ω) →
      OpSimHeldWith D Δ Γ P held Ω op τ Ω_r' := by
  simpa only [OpSimHeldWithNamespace, OpSimHeldWith, Env.toBCWithSymbols,
    Value.toBCWithSymbols, BC.Env.substSymbols_id, BC.Value.substSymbols_id] using
    @operand_sim_held_realization_of_namespace D Δ Γ Ω_r id P
      hchoices.withNamespace_id op τ Ω_r' hbc

theorem operand_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBCWithSymbols ν = Ω_r →
      HiddenSaturated Γ (Env.consAnonList held Ω) →
      OpSimHeldWithNamespace D Δ Γ ν (HiddenSaturated Γ) held Ω op τ Ω_r' := by
  have hchoices : OperandRealizationWithNamespace D Δ Γ ν (HiddenSaturated Γ) := by
    constructor
    · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
      obtain ⟨Ω', v, he, hi, hb, ht, hin⟩ :=
        opMove_sim_held_of_namespace hinj hinv (hinv.envAccess_of_toBC (Or.inl rfl) hacc) hm hw
      exact ⟨Ω', v, he, hi, hb, ht, hP.of_sharedLoansIn hin⟩
    · intro held Ω p τ τ' π hinv hP hacc hc
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        opCopy_sim_held_of_namespace hinj hinv hP (hinv.envAccess_of_toBC (Or.inr rfl) hacc) hc
      exact ⟨Ω', v, he, hi, hb, ht,
        hP.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inl ⟨p, rfl⟩))⟩
    · intro held Ω lv hinv hP
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLit_sim_held_of_namespace ν hinv
      exact ⟨Ω', v, he, hi, hb, ht,
        hP.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inr ⟨lv, rfl⟩))⟩
    · intro held Ω lv hinv hP
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLiteralValue_sim_held_of_namespace ν hinv
      exact ⟨Ω', v, he, hi, hb, ht,
        hP.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inr ⟨lv, rfl⟩))⟩
    · intro Ω vals hP
      exact hP.of_sharedLoansIn (Env.SharedLoansIn.regroup (W := .tuple vals)
        (fun _ _ h => Value.childAt_tuple_inv h) (fun _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h))
    · intro Ω vals T n αs τargs hP
      exact hP.of_sharedLoansIn (Env.SharedLoansIn.regroup
        (W := .adt T n true αs τargs vals [])
        (fun _ _ h => Value.childAt_adt_inv h) (fun _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h))
  intro held Ω hinv he hsat
  exact operand_sim_held_realization_of_namespace hchoices hbc hinv he hsat

theorem operand_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      HiddenSaturated Γ (Env.consAnonList held Ω) →
      OpSimHeldWith D Δ Γ (HiddenSaturated Γ) held Ω op τ Ω_r' := by
  intro held Ω hi hb hsat
  have hb₀ : Ω.toBCWithSymbols id = Ω_r := by
    simpa only [Env.toBCWithSymbols_id] using hb
  obtain ⟨Ω', v, he, hi', hb', ht, hp⟩ :=
    operand_sim_held_of_namespace Function.injective_id hbc hi hb₀ hsat
  exact ⟨Ω', v, he, hi', by simpa only [Env.toBCWithSymbols_id] using hb',
    by simpa only [Value.toBCWithSymbols_id] using ht, hp⟩

theorem operand_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ν : SymbolId → SymbolId} {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω) :
    ∃ Ω' v, EvalOp D Δ Γ Ω op v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
      HiddenSaturated Γ (Env.consAnon v Ω') := by
  obtain ⟨Ω', v, he, hi, hb, ht, hp⟩ := operand_sim_held_of_namespace hinj hbc hinv rfl hsat
  exact ⟨Ω', v, he, hi, hb, ht, hp⟩

theorem operand_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω) :
    OpSim D Δ Γ Ω op τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (operand_sim_held hbc hinv rfl hsat).sim

theorem opLit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    OpSim D Δ Γ Ω (.lit lv) lv.toType Ω.toBC := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opLit_sim_held (held := []) hinv)

theorem opMove_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    OpSim D Δ Γ Ω (.move p) τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opMove_sim_held (held := []) hinv hacc hmv hwr)

theorem opCopy_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    OpSim D Δ Γ Ω (.copy p) τ' Ω.toBC := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opCopy_sim_held (held := []) hinv hsat hacc hcp)

end BorrowCheck.LLBCA

end
