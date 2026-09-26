module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Realization
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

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

theorem opLit_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  refine ⟨Ω, .lit lv, EvalOp.lit rfl rfl rfl, ?_, rfl,
    (by simp only [Value.toBC])⟩
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwf rfl (by trivial) (by trivial)
  · exact Env.ClosedCycles.consAnon (w := .lit lv) hclosed Value.ClosedCycles.lit

theorem opMove_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    OpSimHeld D Δ Γ held Ω (.move p) τ Ω_r' := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_held_supported hwf hclosed.tail_consAnonList hacc
  have hpl := place_mut_lift (held := held) hpl_base
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  have hwf_v : v.WellFormed D Δ Γ ∅ true := place_wellFormed hwf.bindingsWf hpl
  have hmv_v : Moveable D Δ (Env.consAnonList held Ω) v :=
    toBC_moveable hwf hwf.tyVarsWf.move (place_envRead hpl) hwf_v hal hto hmv
  obtain ⟨Ω_full', hwl⟩ :=
    writeExists_of_place hpl (.bot none τ)
  obtain ⟨Ω', hΩ', hwl_base⟩ := envWrite_consAnonList_inv hwl
  subst hΩ'
  have hacc_full :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC
        p .mut τ ⟨i_r, Pi⟩ := by
    simpa using hacc
  have hwr_full :
      BC.EnvWrite (Env.consAnonList held Ω).toBC
        ⟨i_r, Pi⟩ (.bot τ) Ω_r' := by
    simpa using hwr
  have hto_env :=
    envWrite_toBC hpl hacc_full hwl hwr_full (by simp only [Value.toBC])
      hclosed (hmut.consAnonList (held := held)) (hup.consAnonList (held := held))
  refine ⟨Ω', v,
    EvalOp.move rfl hpl hmv_v (.refl hto) hwl, ?_, ?_, hto⟩
  · refine ⟨⟨wf_move_relocate hwf hto (BC.Compat.refl rfl) hwl
      (Env.UnfoldedPath.consAnonList (held := held) hup)
      (hmut.consAnonList (held := held)) (BC.PathElems.bot_not_mem_toLLBCA Pi),
      hanon.write_place hpl_base hclosed.tail_consAnonList hwl_base,
      hfrozen.write_place hpl_base hclosed.tail_consAnonList hwl_base⟩, ?_,
      hacyc.move_relocate (hmut.consAnonList (held := held)) hwl⟩
    exact Env.ClosedCycles.movePlace hclosed hpl hwl
      (Value.ClosedCycles.bot (by simp))
  · simpa using hto_env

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
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    {Q : PathElems}
    (hv : v = .shrBorrow ℓ P α₀ τ₀ α τ)
    (hread : Read v Q u) :
    u = .shrBorrow ℓ P α₀ τ₀ α τ := by
  subst hv
  cases hread with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | base _ hu => exact hu
  | var hu _ _ => simp at hu
  | derefBox hu _ _ => simp at hu
  | derefMutBorrow hu _ _ => simp at hu
  | deadMutBorrow hu _ _ => simp at hu
  | deadShrBorrow hu _ _ => simp at hu
  | cyclicMutBorrow hu _ _ => simp at hu
  | virtualMutLoan hu _ _ => simp at hu
  | fakeMutLoan hu _ _ => simp at hu
  | bot hu _ _ => simp at hu
  | shrLoan hu _ _ => simp at hu
  | fieldTuple hu _ _ _ => simp at hu
  | fieldAdt hu _ _ _ => simp at hu

theorem wf_consAnon_shrBorrow_existing {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwt : Value.WellFormed D Δ Γ ∅
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hal : Value.AllValidLifetimes Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hmatch : ∃ (π_l π' : Path) (vis : Bool) (β : Option Lifetime)
      (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
        v_l P (.deref α₀) v' π' ∧
      SharedSubtypeVT D Δ Γ v' τ₀) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.shrBorrow ℓ P α₀ τ₀ α τ) Ω) := by
  let head := Value.shrBorrow ℓ P α₀ τ₀ α τ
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
      obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
          hborrow, hrelated⟩ :=
        hwf.mlToMb hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩,
        α_b₀, α_b, τ_p, v_cur,
        (consAnon_envRead_succ (v := head)).mpr hborrow,
        hrelated⟩
  · intro π_b k α_b₀ α_b τ_p v_cur hread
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
  · intro π_l vis k α τ_f τs hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_l
      obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ :=
        hwf.cmlToCmb hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩, β, τ_p, τ_c, v_c,
        (consAnon_envRead_succ (v := head)).mpr hborrow, htype⟩
  · intro π_b k β τ_p τ_c v_c hread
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
  · intro π_b k Q β₀ σ₀ β σ hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 with
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
      | base hQ hvalue =>
          injection hvalue with hk hQ hβ₀ hσ₀ hβ hσ
          subst_vars
          obtain ⟨π_l, π', visL, γ, v_l, v',
              hloan, hle, hpe, hshared⟩ := hmatch
          have hpe' := hpe.consAnon
            (v₀ := Value.shrBorrow k Q β₀ σ₀ β σ)
          exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
            shiftPath π', visL, γ, v_l, v',
            (consAnon_envRead_succ
              (v := Value.shrBorrow k Q β₀ σ₀ β σ)).mpr hloan,
            hle, by
              change PlaceEval Γ
                (Env.consAnon
                  (Value.shrBorrow k Q β₀ σ₀ β σ) Ω)
                ⟨π_l.pos + 1,
                  π_l.projs ++ [PathElem.loan]⟩
                v_l Q (.deref β₀) v' (shiftPath π')
              simpa [shiftPath] using hpe',
            hshared⟩
      | var hv _ _ => simp at hv
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | deadMutBorrow hv _ _ => simp at hv
      | deadShrBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | fieldAdt hv _ _ _ => simp at hv
    · subst π_b
      obtain ⟨π_l, π', visL, γ, v_l, v',
          hloan, hle, hpe, hshared⟩ :=
        hwf.sbToSl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
        shiftPath π', visL, γ, v_l, v',
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hle,
        by
          change PlaceEval Γ (Env.consAnon head Ω)
            ⟨π_l.pos + 1,
              π_l.projs ++ [PathElem.loan]⟩
            v_l Q (.deref β₀) v' (shiftPath π')
          simpa [head, shiftPath] using
            hpe.consAnon (v₀ := head),
        hshared⟩
  · intro binding hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hal
    · exact hwf.allLive binding hmem

/-- A copied value never contains a cyclic mutable loan: `Copy` only ever builds
    literals, type-variable wrappers, shared borrows and tuples, none of which
    is (or contains) a `CML`. This is what keeps the `Env.ClosedCycles`
    bookkeeping of `Value.exactCopy` / `Value.sharedCopy` trivial when a partial
    tuple of copies is pushed onto the environment. -/
theorem Copy.noCyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      ¬ Read v' Q (.cyclicMutLoan vis ℓ α τ_f τs) := by
  induction h with
  | resLoan hv hl hi ih | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih => exact ih
  | lit _ hv' =>
      subst hv'
      intro Q vis ℓ α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | var _ hv' _ _ ih =>
      subst hv'
      intro Q vis ℓ α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | var hv hQ hinner =>
          injection hv with _ hv'
          subst hv'
          exact ih hinner
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow _ hv' _ _ =>
      subst hv'
      intro Q vis ℓ α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | _ => simp only [reduceCtorEq] at *
  | tuple _ hv' hlen _ ih =>
      subst hv'
      intro Q vis ℓ α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
          injection hv with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih i (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih | botSkip _ _ ih =>
      exact ih

theorem Copy.closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : Value.ClosedCycles v' := by
  apply Value.ClosedCycles.of_noCyclicMutLoan h.noCyclicMutLoan
  have hno : ∀ {Q ℓ β₀ β f p ts}, ¬ Read v' Q (.cyclicResBorrow ℓ β₀ β f p ts) := by
    induction h with
    | resLoan hv hl hi ih | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih
    | shrLoan hv hi ih | virtualMutLoanSkip hv hi ih | fakeMutLoanSkip hv hi ih
    | deadMutBorrowSkip hv hi ih | deadShrBorrowSkip hv hi ih | botSkip hv hi ih => exact ih
    | lit hv ho | shrBorrow hv ho =>
        subst ho
        intro Q ℓ β₀ β f p ts hr
        cases hr with
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | var hv ho ht hc ih =>
        subst ho
        intro Q ℓ β₀ β f p ts hr
        cases hr with
        | var hv hp hi => cases hv; exact ih hi
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | tuple hv ho hl hc ih =>
        subst ho
        intro Q ℓ β₀ β f p ts hr
        cases hr with
        | fieldTuple hv hg hp hi =>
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
    (source.Frozen Γ → target.Frozen Γ) ∧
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
  intro hsource
  rw [hv] at hsource
  exact hfrozen hsource.2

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
    {Γ : LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

private theorem BC.Copyable.copyResult {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : BC.Value}
    (hcopy : BC.Copyable BC.TyVarCtx.empty τ) :
    ∃ τ', BC.Copy Δ.toBC τ τ' ∧
      BC.Subtype D Δ.toBC Γ ∅ τ' τ := by
  induction hcopy with
  | resLoan hv hc ih =>
      /- TODO(reserved-copy-back): the isolated reserved_copy_has_no_copy_back
         regression proves that RL (some α) unit unit (some α) unit is
         Copyable, but its only Copy output is unit and unit cannot subtype
         the original reservation while α is live. This legacy copy-result
         helper is used to type a copied type-variable payload at its original
         concrete type; preserving that type needs a different interface or
         a prior materialization step, not an ordinary copy-back subtype. -/
      sorry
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

/-- `BCValueAllFrozenDeep` is `BC.Value.AllFrozen` spelled out again; the two
    definitions agree clause for clause. -/
private theorem BCValueAllFrozenDeep.allFrozen {Γ : LftCtx} :
    ∀ {τ : BC.Value}, BCValueAllFrozenDeep Γ τ → τ.AllFrozen Γ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [BCValueAllFrozenDeep, BC.Value.AllFrozen] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | lit _ => intro _; simp only [BC.Value.AllFrozen]
  | var _ => intro _; simp only [BC.Value.AllFrozen]
  | tuple τs ih =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact fun τ' hτ' => ih τ' hτ' (h τ' hτ')
  | mutBorrow _ _ _ ihp ihc =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact ⟨h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact ⟨h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact ⟨h.1, ih h.2⟩
  | box _ ih =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact ih h
  | adt _ _ τs ih =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact ⟨h.1, fun τ' hτ' => ih τ' hτ' (h.2 τ' hτ')⟩
  | cons _ _ τs υs ihτ ihυ =>
      intro h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.AllFrozen]
      exact fun υ' hυ' => ihυ υ' hυ' (h υ' hυ')
  | bot _ _ => intro _; simp only [BC.Value.AllFrozen]

/-- **Copyability travels backwards along subtyping between frozen types.**

    Both hypotheses are the *same* predicate (`BCValueAllFrozenDeep` and
    `BC.Value.AllFrozen` agree clause for clause), and each is used at exactly
    one end of `BC.Subtype.copyable`. -/
private theorem BC.Copyable.of_subtype {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet}
    {source target : BC.Value}
    (hsourceFrozen : BCValueAllFrozenDeep Γ source)
    (htargetFrozen : target.AllFrozen Γ)
    (hsub : BC.Subtype D Δ.toBC Γ Α source target)
    (hcopy : BC.Copyable BC.TyVarCtx.empty target) :
    BC.Copyable BC.TyVarCtx.empty source :=
  BC.Subtype.copyable frozen_not_dead
    (fun _ hd => BC.LftCtx.kill_eq_of_dead hd)
    (BCValueAllFrozenDeep.allFrozen hsourceFrozen) htargetFrozen hsub hcopy


/-- The shape of a `BC.Copy` output: `Copy-SharedLoan` erases shared loans, so a
    copied type is built out of literals, type variables, shared borrows and
    tuples alone. -/
def BCCopyShape : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .shrBorrow _ _ => True
  | .tuple τs => ∀ τ ∈ τs, BCCopyShape τ
  | _ => False

theorem BC.Copy.copyShape {Δc : BC.TyVarCtx} {μ μ' : BC.Value}
    (h : BC.Copy Δc μ μ') : BCCopyShape μ' := by
  induction h with
  | resLoan hv hc ih => exact ih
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

/-- The five shapes a `BC.Copyable` type can have. -/
private def BCCopyableShape : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .shrBorrow _ _ => True
  | .tuple _ => True
  | .shrLoan _ _ => True
  | .resLoan .. => True
  | _ => False

private theorem BC.Copyable.shapeOk {Δc : BC.TyVarCtx} {τ : BC.Value}
    (h : BC.Copyable Δc τ) : BCCopyableShape τ := by
  cases h with
  | resLoan hv hc => subst hv; trivial
  | lit hv => subst hv; trivial
  | var hv _ => subst hv; trivial
  | shrBorrow hv => subst hv; trivial
  | tuple hv _ => subst hv; trivial
  | shrLoan hv _ => subst hv; trivial

private theorem BC.Copyable.tuple_inv {Δc : BC.TyVarCtx} {τs : List BC.Value}
    (h : BC.Copyable Δc (.tuple τs)) :
    ∀ i (hi : i < τs.length), BC.Copyable Δc τs[i] := by
  cases h with
  | resLoan hv hc => cases hv
  | tuple hv hcomp => injection hv with hτs; subst hτs; exact hcomp
  | lit hv => simp at hv
  | var hv _ => simp at hv
  | shrBorrow hv => simp at hv
  | shrLoan hv _ => simp at hv

private theorem BC.Copyable.shrLoan_inv {Δc : BC.TyVarCtx}
    {α : Option Lifetime} {σ : BC.Value}
    (h : BC.Copyable Δc (.shrLoan α σ)) : BC.Copyable Δc σ := by
  cases h with
  | resLoan hv hc => cases hv
  | shrLoan hv hinner => injection hv with _ hσ; subst hσ; exact hinner
  | lit hv => simp at hv
  | var hv _ => simp at hv
  | shrBorrow hv => simp at hv
  | tuple hv _ => simp at hv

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
  case resLoan =>
    intro Γ Α v₀ v₁ α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihp ihc ihf hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resBorrow =>
    intro Γ Α v₀ v₁ α α' β β' p p' f f' hs ht ha hb hp hf ihp ihf hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resLoanLeft =>
    intro Γ Α v₀ v₁ α β p c f hs hpc hcf hf hi ih hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resBorrowLeft =>
    intro Γ Α v₀ v₁ α β p f hs hd hi ih hshape hcopy hfrozen Α'
    subst hs
    simp [BCCopyShape] at hshape
  case resLoanRight =>
    intro Γ Α v₀ v₁ α β p c f ht hd hpc hcf hi ih hshape hcopy hfrozen Α'
    subst ht
    simp only [BC.Value.AllFrozen] at hfrozen
    exact (frozen_not_dead _ hfrozen.1 hd).elim
  case resBorrowRight =>
    intro Γ Α v₀ v₁ α β p f ht hi ih hshape hcopy hfrozen Α'
    subst ht
    have hb := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hb
  case refl =>
    intro _ _ _ _ he _ _ _ _
    exact .refl he
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ _ _ _ _ _ _ hshape _ _ _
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
    intro _ _ _ _ _ _ _ he₁ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case mutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case shrBorrowDeadRight =>
    intro _ _ _ _ _ _ he₁ hdead _ _ _ _ hfrozen _
    subst he₁
    simp only [BC.Value.AllFrozen] at hfrozen
    exact absurd hdead (frozen_not_dead _ hfrozen.1)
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
    intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hcopy _ _
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case cons =>
    intro Γ₀ Α v₀ v₁ T n τs τs' υs υs'
      he₀ he₁ hlenτ hcomp hlenυ hfields ih hshape hcopy hfrozen Α'
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case consAdt =>
    intro Γ₀ Α v₀ v₁ T Td n αs' τs τs' υs τf
      he₀ he₁ hd hlenα hlenτ hcomp hn hf hlenυ hfields ih hshape hcopy hfrozen Α'
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case adtStruct =>
    intro Γ₀ Α v₀ v₁ T Td αs τs τs' υs τf
      he₀ he₁ hd hlenα hone hlenτ hcomp hf hlenυ hfields ih hshape hcopy hfrozen Α'
    subst he₁
    have hbad := BC.Copyable.shapeOk hcopy
    simp [BCCopyableShape] at hbad
  case adtStructAdt =>
    intro Γ₀ Α v₀ v₁ T Td αs αs' τs τs'
      he₀ he₁ hd hone hlenα hlenα' hlenτ hcomp hfields ih hshape hcopy hfrozen Α'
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
    (hwfμ : BC.Value.WellFormed D Δ μ)
    (hshape : BCCopyShape μ)
    (hcopy : BC.Copyable Δc τ)
    (hfrozen : BC.Value.AllFrozen Γ τ) :
    BC.Subtype D Δ Γ ∅ μ τ :=
  (BC.SubtypeTF.alpha_free_of_copyShape (h.toTransFree hD hwfμ)
    hshape hcopy hfrozen ∅).toSubtype

private theorem ToBC.frozenDeep
    {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hto : v.toBC = τ) (hfrozen : v.Frozen Γ) :
    BCValueAllFrozenDeep Γ τ := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | resLoan vis ℓ a₀ α p c b₀ β f ts =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC, BCValueAllFrozenDeep, BC.LftFrozenOpt] using And.intro hfrozen.2.2.2.1 hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.1,
                ih (sizeOf c) (by simp at hsize; omega) hfrozen.2.2.2.2.1 rfl, hf⟩
      | resBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.1, hfrozen.2.2.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2.2, hfrozen.2.2.2.2.2.1⟩
      | activatedResLoan =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.1, hfrozen.2.2.2.2.2⟩
      | activatedResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2⟩
      | cyclicResLoan vis =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true => simpa only [Value.toBC, BCValueAllFrozenDeep, BC.LftFrozenOpt] using And.intro hfrozen.2.1 hf
      | cyclicResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.1, hfrozen.2.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2⟩
      | lit lv => simp only [Value.toBC, BC.Literal.Val.toType, BCValueAllFrozenDeep]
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
      | mutBorrow ℓ α₀ α τ_p inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          refine ⟨hfrozen.2.1, hfrozen.2.2.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hfrozen.2.2.2 rfl
      | deadMutBorrow α τ_p τ_c inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          cases inner with
          | none => exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2⟩
          | some inner => exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1⟩
      | cyclicMutLoan vis ℓ α τ_f τs => exact hfrozen.elim
      | cyclicMutBorrow ℓ α τ_p τ_c inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1⟩
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2⟩
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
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
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.1, hf⟩
      | shrBorrow ℓ P α₀ τ₀ α τ =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.2.1, hfrozen.2.2.2⟩
      | deadShrBorrow α τ inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          cases inner with
          | none => exact ⟨hfrozen.1, hfrozen.2⟩
          | some inner => exact ⟨hfrozen.1, hfrozen.2.1⟩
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
              exact ⟨hlfts, htypes⟩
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
    (hread : EnvRead Ω ρ v)
    (hto : v.toBC = τ)
    (hcp : BC.Copy Δ.toBC τ τ')
    (rank : Nat) (hrank : sizeOf v < rank) :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  induction rank using Nat.strong_induction_on generalizing Ω ρ v τ τ'
  rename_i rank recurse
  induction hcp generalizing Ω ρ v with
  | resLoan htype hcopy ih =>
      subst htype
      obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
      have hal := hwf.allLive_of_envRead hread
      cases v with
      | resLoan vis ℓ a₀ α p c b₀ β f ts =>
          cases vis with
          | false => simp only [Value.toBC, reduceCtorEq] at hto
          | true =>
              simp only [Value.toBC, BC.Value.resLoan.injEq] at hto
              obtain ⟨rfl, rfl, hcurrent, rfl, rfl⟩ := hto
              obtain ⟨target, hc, ht, hf, hwf'⟩ := ih hwf hclosed hacyc
                (hread.append (.resLoan rfl rfl (.base rfl rfl))) hcurrent
                (by simp at hrank; omega)
              exact ⟨target, .resLoan rfl hal.1 hc, ht, fun hs => hf hs.2.2.2.2.1, hwf'⟩
      | activatedResLoan α p c β f inner =>
          simp only [Value.toBC, BC.Value.resLoan.injEq] at hto
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hto
          exact (hw.1.not_live hal.1).elim
      | shrLoan vis ℓ α inner =>
          cases vis with
          | true => simp only [Value.toBC, reduceCtorEq] at hto
          | false =>
              have hinner := hread.append (.shrLoan rfl rfl (.base rfl rfl))
              have hrankDecrease : sizeOf inner + 1 < rank := by simp at hrank; omega
              exact Value.ExactCopyFrozenResult.ofHiddenShrLoan rfl
                (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hinner
                  (by simpa only [Value.toBC] using hto) (.resLoan rfl hcopy) (Nat.lt_succ_self _))
      | mutLoan vis ℓ a₀ α f ts =>
          cases vis with
          | true => simp only [Value.toBC, reduceCtorEq] at hto
          | false => exact ((hw.2.1 rfl).not_live hal.2.1).elim
      | cyclicMutLoan vis ℓ α f ts =>
          cases vis with
          | true => simp only [Value.toBC, reduceCtorEq] at hto
          | false =>
              exact (hiddenLoan_absurd_copyable hwf hclosed hacyc hread
                (.resLoan rfl (copyable_of_copy hcopy))
                (Or.inr ⟨ℓ, α, f, ts, rfl, by simpa only [Value.toBC] using hto⟩)).elim
      | cyclicResLoan vis ℓ b₀ β f ts c =>
          cases vis with
          | true => simp only [Value.toBC, reduceCtorEq] at hto
          | false => exact ((hw.2.1 rfl).not_live hal.2.1).elim
      | lit => simp only [Value.toBC, BC.Literal.Val.toType, reduceCtorEq] at hto
      | var | tuple | box | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
      | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | bot =>
          simp only [Value.toBC, reduceCtorEq] at hto
      | adt T n cons αs ts vs =>
          cases cons with
          | true => simp only [Value.toBC, reduceCtorEq] at hto
          | false =>
              cases αs with
              | none | some => simp only [Value.toBC, reduceCtorEq] at hto
  | lit hτ hτ' =>
      subst hτ
      subst hτ'
      apply Value.toBC_cases hto
      case resLoanVisible | resLoanHidden | resBorrow | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow =>
          intros
          simp only [reduceCtorEq] at *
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
      case lit =>
          intros
          rename_i hv htype
          subst hv
          injection htype with hlit
          subst hlit
          exact ⟨.lit _, .lit rfl rfl,
            (by simp only [Value.toBC, BC.Literal.Val.toType]),
            fun hfrozen => hfrozen,
            wf_consAnon_loanFree hwf rfl
              (by trivial) (by trivial)⟩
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
            (Or.inr ⟨_, _, _, _, hvalue, htype.symm⟩)).elim)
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
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hreadInner hinner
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
      case adt | cons =>
          intros
          simp only [reduceCtorEq] at *
  | var hτ hτ' hconstraint =>
      rename_i vSource vTarget name
      subst_vars
      apply Value.toBC_cases hto
      case resLoanVisible | resLoanHidden | resBorrow | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow =>
          intros
          simp only [reduceCtorEq] at *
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
          have hcopyableSource :=
            BC.Copyable.of_subtype hsourceFrozen
              (hwf.tyVarsWf.frozen hlookup) hsub hcopyable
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
            recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc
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
            simpa only [HasType, htoTarget] using
              BC.Subtype.alpha_free_of_copy hD
                (BC.Subtype.trans hback.of_empty_alpha hsub)
                (htoTarget ▸ htargetInnerWf.toBC)
                (BC.Copy.copyShape hcopyBC) hcopyable
                (hwf.tyVarsWf.frozen hlookup)
          have htargetForget : TyVarForget Δ name →
              Forgettable D Δ Γ ∅ false targetInner := by
            intro hconstraint
            have hbcSrc := (hwfτc.2 hconstraint).toBC hwfInner
            exact Forgettable.of_toBC hD htargetInnerWf htoTarget
              (BC.Subtype.forgettable_left hD
                (htoTarget ▸ htargetInnerWf.toBC) hback hbcSrc)
          have htargetWf :
              (Value.var name targetInner).WellFormed D Δ Γ ∅ :=
            ⟨τ_c, hlookup, htargetInnerWf.to_allowDead,
              htargetType, htargetFrozen hfrozen, hwfτc.1, htargetForget⟩
          exact ⟨.var name targetInner,
            .var hsourceEq rfl hconstraint hcopyInner,
            (by simp only [Value.toBC]),
            fun hsource => by
              rw [hsourceEq] at hsource
              simp only [Value.Frozen] at hsource ⊢
              exact htargetFrozen hsource,
            wf_consAnon_var htargetWf htargetInv⟩
      case lit =>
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
            (Or.inr ⟨_, _, _, _, hvalue, hresult.symm⟩)).elim)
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
            (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hreadInner hinnerTo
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
      case adt | cons =>
          intros
          simp only [reduceCtorEq] at *
  | @shrBorrow source target α τ hsource htarget =>
      subst source
      subst target
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P, α₀, τ₀, hvalue⟩ |
        ⟨v_inner, hvalue⟩ | hhidden | hhidden |
        ⟨ℓ_h, α_h, inner, hvalue, hinner⟩ | hres
      · rw [hvalue] at hread
        obtain ⟨Α_b, hwt⟩ := hwf.wellFormed_of_envRead hread
        have hal := hwf.allLive_of_envRead hread
        obtain ⟨π_l, π', visL, β, v_l, v',
            hloan, hle, hpe, hshared⟩ :=
          hwf.sbToSl hread
        let copied :=
          Value.shrBorrow ℓ P α τ (some α) τ
        have hcopy : Copy D Δ Γ
            v copied :=
          .shrBorrow hvalue rfl hwt.2.1 hwt.1
        have hwtCopied : copied.WellFormed D Δ Γ ∅ :=
          ⟨.refl rfl, .refl rfl, hwt.2.2.2, hwt.2.2.2⟩
        have halCopied : copied.AllValidLifetimes Γ :=
          ⟨hal.2.2.1, hal.2.2.2,
            by simpa using hal.2.2.1, hal.2.2.2⟩
        have hrootLoan := hloan.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        obtain ⟨ρ_out, hreadOut⟩ :=
          hpe.outputEnvRead hrootLoan
        obtain ⟨Α_o, hwfOut⟩ :=
          hwf.wellFormed_of_envRead hreadOut
        have hsharedCopied : SharedSubtypeVT D Δ Γ v' τ :=
          SharedSubtypeVT.trans hwf.declsWf hwfOut hshared hwt.2.1
        exact ⟨copied, hcopy, (by simp only [copied, Value.toBC]),
            fun hfrozen => by
              rw [hvalue] at hfrozen
              simp only [Value.Frozen] at hfrozen ⊢
              exact ⟨hfrozen.2.2.1, hfrozen.2.2.2,
                hfrozen.2.2.1, hfrozen.2.2.2⟩,
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, π', visL, β, v_l, v', hloan,
                .trans hwt.1 hle,
                hpe.deref_mono hwt.1,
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
          (recurse (sizeOf inner + 1) hrankDecrease hwf hclosed hacyc hreadInner hinner
            (.shrBorrow rfl rfl) (Nat.lt_succ_self _))
      · obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
        exact (hres.not_plain hw (hwf.allLive_of_envRead hread) trivial).elim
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
          (recurse (sizeOf w + 1) hrankDecrease hwf hclosed hacyc hreadW
            (toBC_shrLoanHidden_inv hto)
            (.tuple rfl rfl hlen hcopies) (Nat.lt_succ_self _))
      obtain ⟨vs, hvalue, hlenTo, htos⟩ :=
        (toBC_tuple_inv hto).resolve_right (fun hrest => by
          rcases hrest with hhidden | hhidden | ⟨ℓ_h, α_h, w, hvalue, _⟩ | hres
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
            exact hres.not_plain hw (hwf.allLive_of_envRead hread) trivial)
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
              vs[j].Frozen Γ →
                (outs.get ⟨j, hjOut⟩).Frozen Γ) ∧
            Env.WellFormedAndLive D Δ Γ
              (Env.consAnonList outs.reverse Ω) := by
        intro i hi
        induction i with
        | zero =>
            exact ⟨[], rfl, (fun _ hj _ => by omega),
              (fun _ hj _ => by omega),
              (fun _ hj _ _ => by omega), by simpa using hwf⟩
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
            obtain ⟨out, hcopyOne, htoOne,
                hfrozenOne, hwfOne⟩ :=
              ih i (by omega) hwfOut hclosedOut hacycOut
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
            · intro j hj hjOut hfrozen
              by_cases hji : j < i
              · convert hfrozenOut j hji (by omega) hfrozen using 1
                simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenOut] using hfrozenOne hfrozen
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
        fun hfrozen => by
          rw [hvalue] at hfrozen
          simp only [Value.Frozen] at hfrozen ⊢
          exact Values.Frozen.of_get (fun i hi => by
            have hiSource : i < vs.length := by omega
            exact hfrozenOut i hiSource hi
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
          (recurse (sizeOf w + 1) hrankDecrease hwf hclosed hacyc hreadW
            (toBC_shrLoanHidden_inv hto)
            (.shrLoan rfl hinner) (Nat.lt_succ_self _))
      obtain ⟨ℓ, v_inner, hvalue, htoInner⟩ :=
        (toBC_shrLoan_inv hto).resolve_right (fun hrest => by
          rcases hrest with hhidden | hhidden | ⟨ℓ_h, α_h, w, hvalue, _⟩ | hres
          · exact hiddenLoan_absurd_copyable hwf hclosed hacyc hread
              (BC.Copyable.shrLoan rfl (copyable_of_copy hinner))
              (Or.inl hhidden)
          · exact hiddenLoan_absurd_copyable hwf hclosed hacyc hread
              (BC.Copyable.shrLoan rfl (copyable_of_copy hinner))
              (Or.inr hhidden)
          · exact hhidSL ⟨ℓ_h, α_h, w, hvalue⟩
          · obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hread
            exact hres.not_plain hw (hwf.allLive_of_envRead hread) trivial)
      rw [hvalue] at hread
      have hreadInner := hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨target, hcopy, htoTarget,
          htargetFrozen, hinvariant⟩ :=
        ih hwf hclosed hacyc hreadInner htoInner
          (by
            have hbound :
                sizeOf v_inner < sizeOf v := by
              rw [hvalue]
              simp only [Value.shrLoan.sizeOf_spec]
              omega
            omega)
      exact ⟨target, .shrLoan hvalue hcopy,
        htoTarget, (fun hfrozen => by
          rw [hvalue] at hfrozen
          exact htargetFrozen hfrozen.2), hinvariant⟩

private theorem BC.SharedSubtype.usableMutLoan_not_copy {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ σ σ' : BC.Value}
    (hnotDead : ¬ BC.LftDead Γ α)
    (hsub : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) σ)
    (hal : BC.Value.AllValidLifetimes Γ σ)
    (hcp : BC.Copy Δ.toBC σ σ') :
    False :=
  BorrowCheck.BC.SharedSubtype.usableMutLoan_not_copy hnotDead hsub hal hcp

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
    {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes Γ v)
    (hrel : SharedSubtypeVT D Δ Γ v τ)
    (halτ : BC.Value.AllValidLifetimes Γ τ)
    (hcp : BC.Copy Δ.toBC τ τ') :
    Value.ExactCopyResult D Δ Γ Ω v τ' := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Γ Ω ρ v τ τ'
  rename_i rank ihRank
  have recurse : ∀ {Γ₀ : LftCtx} {Ω₀ : Env} {ρ₀ : Path} {w : Value} {σ σ' : BC.Value},
      Env.WellFormedAndLive D Δ Γ₀ Ω₀ → Ω₀.ClosedCycles → Ω₀.BorrowDepAcyclic →
      EnvRead Ω₀ ρ₀ w → w.AllValidLifetimes Γ₀ → SharedSubtypeVT D Δ Γ₀ w σ →
      BC.Value.AllValidLifetimes Γ₀ σ → BC.Copy Δ.toBC σ σ' →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      Value.ExactCopyResult D Δ Γ₀ Ω₀ w σ' := by
    intro Γ₀ Ω₀ ρ₀ w σ σ' hw hc ha hr hl hs hσ hcopy hlt
    exact ihRank _ (hmeasure ▸ hlt) hw hc ha hr hl hs hσ hcopy rfl
  clear ihRank hmeasure
  cases hrel with
  | resLoanDeadRight ht hd hp hf hi =>
      subst ht
      cases hcp with
      | resLoan hs hc =>
          cases hs
          exact (hd.not_live halτ.1).elim
      | lit hs | var hs | tuple hs | shrBorrow hs | shrLoan hs => cases hs
  | resBorrowDeadRight ht hd hi =>
      subst ht
      cases hcp with
      | lit hs | var hs | tuple hs | shrBorrow hs | shrLoan hs | resLoan hs => cases hs
  | resLoan hv ha hb hp hc hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      obtain ⟨inner, ho, hsub, hcopy, halinner⟩ :=
        (SharedReservedRoot.resLoan hnotDead hs).copy halτ hcp
      have hr := hread.append (.resLoan rfl rfl (.base rfl rfl))
      obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead hr
      have hcurrent := SharedSubtypeVT.trans hD hw hc hsub
      obtain ⟨target, hcopy', hto, hwf'⟩ :=
        recurse hwf hclosed hacyc hr hal.2.2.2.2.1
          hcurrent halinner hcopy (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .resLoan rfl hal.1 hcopy', hto, hwf'⟩
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      obtain ⟨inner, ho, hsub, hc, halinner⟩ :=
        (SharedReservedRoot.resBorrow (current := .tuple []) hnotDead hs).copy halτ hcp
      cases ho
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      exact (BC.SharedSubtype.usableMutLoan_not_copy hnotDead hs halτ hcp).elim
  | cyclicResBorrow hv ht hb hm hf hc | activatedResBorrow hv ht hi =>
      subst ht
      cases hcp with
      | lit hv | var hv | tuple hv | shrBorrow hv | shrLoan hv | resLoan hv => cases hv
  | activatedResLoan hv ht hd hp hc hl =>
      subst ht
      cases hcp with
      | resLoan hv hi =>
          cases hv
          exact (hd.not_live halτ.1).elim
      | lit hv | var hv | tuple hv | shrBorrow hv | shrLoan hv => cases hv
  | activatedResLoanSkip hv hi =>
      subst hv
      obtain ⟨target, hcopy, hto, hwf'⟩ := recurse hwf hclosed hacyc
        (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResLoanSkip rfl hcopy, hto, hwf'⟩
  | activatedResBorrowSkip hv hi =>
      subst hv
      obtain ⟨target, hcopy, hto, hwf'⟩ := recurse hwf hclosed hacyc
        (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResBorrowSkip rfl hcopy, hto, hwf'⟩
  | @lit _ _ _ lv hv hτ =>
      subst hv
      subst hτ
      cases hcp with
      | resLoan hs hi =>
          cases lv with
          | bool | u32 | i32 => simp only [BC.Literal.Val.toType, reduceCtorEq] at hs
      | var hsource htarget hconstraint =>
          cases lv with
          | bool => simp [BC.Literal.Val.toType] at hsource
          | u32 => simp [BC.Literal.Val.toType] at hsource
          | i32 => simp [BC.Literal.Val.toType] at hsource
      | lit hsource htarget =>
          have htarget' : τ' = lv.toType :=
            htarget.trans hsource.symm
          exact ⟨.lit _, .lit rfl rfl, (by simpa only [Value.toBC] using htarget'.symm),
            wf_consAnon_loanFree hwf rfl
              (by trivial) (by trivial)⟩
      | shrBorrow hsource htarget =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
      | tuple hsource htarget hlen hcomponents =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
      | shrLoan hsource hinner =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
  | var hv hτ hcontains =>
      rename_i name inner
      obtain ⟨target, hcopy, htoTarget, _,
          hinvariant⟩ :=
        Value.exactCopy hD hwf hclosed hacyc hread
          (by simpa only [hv, Value.toBC] using hτ.symm) hcp
          (sizeOf v + 1) (Nat.lt_succ_self _)
      exact ⟨target, hcopy, htoTarget, hinvariant⟩
  | tuple hv hτ hlenShared hrels =>
      subst hv
      subst hτ
      rename_i vs τs
      cases hcp with
      | resLoan hs hi => cases hs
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
                obtain ⟨out, hcopyOne, htoOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut hreadHeld
                    (Values.AllValidLifetimes.get hal i hiVs)
                    (hrels i hiVs)
                    (BC.Values.AllValidLifetimes.get halτ i (by omega))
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
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrBorrow _ _ _ ℓ P α₀ τ₀ α β τ_b τ
      hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | resLoan hs hi => cases hs
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | @shrBorrow _ _ δ τ hsource htarget =>
          subst τ'
          injection hsource
          subst_vars
          let copied :=
            Value.shrBorrow ℓ P δ τ (some δ) τ
          have hcopy : Copy D Δ Γ
              (.shrBorrow ℓ P α₀ τ₀ α τ_b) copied :=
            .shrBorrow rfl rfl hshared hge
          have hwfτb :
              BC.Value.WellFormed D Δ.toBC τ := by
            obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
            exact (BC.SharedSubtype.wellFormed_compat hD hshared).1.mp
              hwfv.2.2.1
          have hwtCopied : copied.WellFormed D Δ Γ ∅ :=
            ⟨.refl rfl, .refl rfl, hwfτb, hwfτb⟩
          have halCopied : copied.AllValidLifetimes Γ :=
            ⟨by
                have h := halτ.1
                change BC.LftLive Γ δ at h
                exact h,
              halτ.2,
              by
                have h := halτ.1
                change BC.LftLive Γ δ at h
                exact h,
              halτ.2⟩
          obtain ⟨π_l, π', visL, γ, v_l, v',
              hloan, hα₀γ, hpe, hrel₀⟩ :=
            hwf.sbToSl hread
          have hrootLoan := hloan.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨ρ_out, hreadOut⟩ :=
            hpe.outputEnvRead hrootLoan
          obtain ⟨Α_o, hwfOut⟩ :=
            hwf.wellFormed_of_envRead hreadOut
          have hrel' : SharedSubtypeVT D Δ Γ v' τ :=
            SharedSubtypeVT.trans hwf.declsWf hwfOut hrel₀ hshared
          exact ⟨copied, hcopy, (by simp only [copied, Value.toBC]),
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, π', visL, γ, v_l, v', hloan,
                .trans hge hα₀γ,
                hpe.deref_mono hge, hrel'⟩⟩
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrLoan _ _ _ visL ℓ α β v_inner τ
      hv hτ hinner =>
      subst hv
      subst hτ
      cases hcp with
      | resLoan hs hi => cases hs
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          have hreadInner := hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            recurse hwf hclosed hacyc hreadInner hal.2 hinner halτ.2 hcpInner
              (by apply Prod.Lex.left; simp; omega)
          exact ⟨target, .shrLoan rfl hcopy,
            htoTarget, hinvariant⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | deadMutBorrowSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .deadMutBorrowSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | deadShrBorrowSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .deadShrBorrowSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | botEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          hal hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .botSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | shrLoanLeft hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .shrLoan rfl hcopy,
        htoTarget, hinvariant⟩
  | virtualMutLoanSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2.2.1 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .virtualMutLoanSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | fakeMutLoanSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        recurse hwf hclosed hacyc
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .fakeMutLoanSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | shrLoanRight hτ hinner =>
      subst hτ
      cases hcp with
      | resLoan hs hi => cases hs
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            recurse hwf hclosed hacyc hread hal hinner halτ.2 hcpInner
              (by apply Prod.Lex.right; simp; omega)
          exact ⟨target, hcopy, htoTarget, hinvariant⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | shrBorrowDeadRight hτ hdead hcompat =>
      subst hτ
      cases hcp with
      | resLoan hs hi => cases hs
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget =>
          injection hsource
          subst_vars
          exact (LftCtxWellFormed.not_live_of_dead hdead
            (by
              have h := halτ.1
              change BC.LftLive _ _ at h
              exact h)).elim
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | resLoan hs hi => cases hs
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget =>
          injection hsource
          subst_vars
          obtain ⟨Α_d, hwt⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hwt.deadShrBorrow_lifetime_eq_none hal
          subst hnone
          exact (LftCtxWellFormed.not_le_none
            (by
              have h := halτ.1
              change BC.LftLive _ _ at h
              exact h) hge).elim
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead
          ⟨_, hal.1, hle⟩
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        hnotDead hshared halτ hcp).elim
  | @virtualMutLoan _ _ _ α₀ α β v_inner
      τ_f τ_view τ_seq hv hle hmem hshared =>
      subst hv
      have hα₀live : BC.LftLive Γ α₀ := by
        simpa [BC.LftLiveOpt] using hal.1
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead
          ⟨_, hα₀live, hle⟩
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
      exact (sharedView_not_copyable hwf hclosed hacyc hread hmem hshared halτ
        (copyable_of_copy hcp)).elim
  | mutBorrow hv hτ hge hcompat hinner
  | cyclicMutBorrow hv hτ hge hcompat hshared
  | deadMutBorrow hv hτ hge hcompat hshared
  | fakeMutLoan hv hτ hle hinner
  | box hv hτ hinner
  | botBot hv hτ hcompat
  | bot hτ hcompat
  | mutLoanRight hτ hinner
  | mutBorrowDeadRight hτ hdead hcompat =>
      clear recurse
      cases hcp with
      | resLoan hs hi => simp_all only [reduceCtorEq]
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
  | adt hv hτ hshared =>
      -- The shared view is a folded ADT, which `BC.Copy` cannot consume.
      clear recurse
      subst_vars
      cases hcp with
      | lit | var | shrBorrow | tuple | shrLoan | resLoan => simp_all
  | cons hv hτ hshared hlen hcomponents =>
      -- The shared view is a constructor application, which `BC.Copy` cannot consume.
      clear recurse
      subst_vars
      cases hcp with
      | lit | var | shrBorrow | tuple | shrLoan | resLoan => simp_all

theorem opCopy_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    OpSimHeld D Δ Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have haccFull :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC
        p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hpl, hrel, hread, hal⟩ :=
    access_shared hwf hacyc haccFull
  obtain ⟨i, Pi⟩ := π
  have halτ : BC.Value.AllValidLifetimes Γ τ :=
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

theorem operand_sim_held_realization {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {P : Env → Prop} (hchoices : OperandRealization D Δ Γ P)
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      P (Env.consAnonList held Ω) →
      OpSimHeldWith D Δ Γ P held Ω op τ Ω_r' := by
  induction hbc with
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
            cur.toBC = Ωs[i] ∧
            (∀ j (hj : j < i), vals[j].toBC = τs[j]) ∧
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
                exact congrArg Value.toBC (List.getElem_append_left (by omega))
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
        simp only [Value.toBC]
        exact congrArg BC.Value.tuple
          (Values.toBC_map_eq (by omega) (fun i hi => htos i (by omega)))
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
            cur.toBC = Ωs[i] ∧
            (∀ j (hj : j < i), vals[j].toBC = υs[j]) ∧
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
                exact congrArg Value.toBC (List.getElem_append_left (by omega))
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
      -- the field values are compatible with the declared field types: the BC
      -- premise gives `Compat τf[k] τs[k]` and `htos` converts `vals[k]` to
      -- `τs[k]`
      have hcompat : ∀ k (hk : k < vals.length) (hk' : k < τf.length),
          CompatType D vals[k] τf[k] := by
        intro k hk hk'
        have hto := htos k (by omega)
        simpa only [CompatType, hto] using BC.Compat.symm (hcompatBC k (by omega))
      have hwfCons :=
        wf_cons_of_stack (T := T) (n := n) (αs := αs.map Option.some)
          (τargs := τargs)
          hwfPrefix hd hn (by simpa using hlenα) hlenτ hfieldTypes
          (by omega) hcompat hτargsWf
      refine ⟨cur,
        .adt T n true none τargs vals,
        ?_, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.cons rfl rfl hd hn hlenα hlenτ hαsLive
          hτargsWf hlenEnvs henvFirst (by simp [henvLast]) hlenVals hevals
          hfieldTypes (by omega)
          (fun k hk => hcompat k hk (by omega))
      · refine ⟨⟨?_, hanon, hfrozen⟩, ?_, ?_⟩
        · simpa [Env.consAnonList] using hwfCons
        · exact hclosedAdt
        · exact Env.BorrowDepAcyclic.cons_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        simp only [Value.toBC]
        exact congrArg (BC.Value.cons T n τargs)
          (Values.toBC_map_eq (by omega) (fun k hk => htos k (by omega)))
      · exact hchoices.cons (by simpa [consAnonList_append] using hPFinal)

theorem operand_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      OpSimHeld D Δ Γ held Ω op τ Ω_r' := by
  have hchoices : OperandRealization D Δ Γ (fun _ => True) := by
    constructor
    · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opMove_sim_held hinv hacc hm hw
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro held Ω p τ τ' π hinv hP hacc hc
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opCopy_sim_held hinv hacc hc
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro held Ω lv hinv hP
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLit_sim_held hinv
      exact ⟨Ω', v, he, hi, hb, ht, trivial⟩
    · intro Ω vals hP
      trivial
    · intro Ω vals T n αs τargs hP
      trivial
  intro held Ω hinv he
  exact (operand_sim_held_realization hchoices hbc hinv he trivial).sim

theorem operand_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    OpSim D Δ Γ Ω op τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (operand_sim_held hbc hinv rfl)

theorem opLit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {lv : Literal}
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
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    OpSim D Δ Γ Ω (.copy p) τ' Ω.toBC := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (opCopy_sim_held (held := []) hinv hacc hcp)

end BorrowCheck.LLBCA

end
