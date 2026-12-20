module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.BC.Proofs.ScalarView
public import BorrowCheck.BC.Proofs.SymbolsAccess
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SymbolsMoveable
public import BorrowCheck.LLBCA.Proofs.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Realization
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldHiddenFree
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarPayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitRelocate
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LoansLandedAnon
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208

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

theorem Env.AnonDroppable.write_place {Δ : TyVarCtx} {Γ Γp : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hpl : Place Γp Ω p .mut v π)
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
theorem Env.outFrames_write_place {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π nv Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  have hfindOut := hpl.findVarPos_of_closed hclosed
  cases hpl with
  | @base pos v_root hfind hlook hpe =>
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          have hpos : π.pos = pos := Option.some.inj (hfindOut.symm.trans hfind)
          rw [hpos]
          exact Env.outFrames_bindings_update_of_lt _ _ _
            (Env.lt_curFrame_length_of_findVarPos hfind)

/-- `Env.outFrames_write_place` as an equality of environments. -/
theorem Env.outFrames_write_place_env {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π nv Ω') :
    Ω'.outFrames = Ω.outFrames := by
  have hfindOut := hpl.findVarPos_of_closed hclosed
  cases hpl with
  | @base pos v_root hfind hlook hpe =>
      have hpos : π.pos = pos := Option.some.inj (hfindOut.symm.trans hfind)
      exact hwr.outFrames_of_lt_kst (hpos ▸ Env.lt_curFrame_length_of_findVarPos hfind)

theorem Env.OuterFramesFrozen.write_place {Γ K : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (hfrozen : Env.OuterFramesFrozen K Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.OuterFramesFrozen K Ω' :=
  hfrozen.of_outFrames (fun q hq => by rwa [Env.outFrames_write_place hpl hclosed hwr] at hq)

/-- Writing into a mutable place and pushing a new anonymous binding `w` keeps the frozen
    outer frames: the outer frames are untouched. -/
theorem Env.OuterFramesFrozen.movePlaceWith {Γ K : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv w : Value} {π : Path}
    (hfrozen : Env.OuterFramesFrozen K Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.OuterFramesFrozen K (Env.consAnon w Ω') := by
  refine hfrozen.of_outFrames (fun q hq => ?_)
  rw [show (Env.consAnon w Ω').outFrames = Ω'.outFrames from Env.outFrames_consAnonList [w] Ω',
    Env.outFrames_write_place hpl hclosed hwr] at hq
  exact hq

/-- Writing into a mutable place and pushing a new anonymous binding keeps
    `outer_revealed_covered` when it keeps the hidden lifetimes and `Γ^Ω` (`hW`): the outer
    frames are untouched. -/
theorem Env.OuterRevealedCovered.movePlaceWith_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v nv w : Value} {π : Path}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω) (hwr : EnvWrite Ω π nv Ω')
    (hhid : ∀ a, a ∈ (Env.consAnon w Ω').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.hctx Γ (Env.consAnon w Ω') = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Env.consAnon w Ω') :=
  h.of_outFrames_hctx (fun q hq => by
    rwa [show (Env.consAnon w Ω').outFrames = Ω'.outFrames from Env.outFrames_consAnonList [w] Ω',
      Env.outFrames_write_place hpl hclosed hwr] at hq) hhid hW

/-- Moving a value out of a mutable place into a new anonymous binding keeps the frozen outer
    frames. -/
theorem Env.OuterFramesFrozen.movePlace {Γ K : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v : Value} {τ : BC.Ty} {π : Path}
    (hfrozen : Env.OuterFramesFrozen K Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω)
    (hwr : EnvWrite Ω π (.bot none τ) Ω') :
    Env.OuterFramesFrozen K (Env.consAnon v Ω') :=
  hfrozen.movePlaceWith hpl hclosed hwr

/-- Twins of `Env.OuterFramesFrozen.write_place` / `movePlaceWith` / `movePlace` for the stored
    `outer_anchor` (round m151D): the outer frames are untouched. -/
theorem Env.OuterAnchAtP_m160A.write_place {Γ : LftCtx} {K : Finset Lifetime} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : Path}
    (h : Env.OuterAnchAtP_m160A K Ω) (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω) (hwr : EnvWrite Ω π nv Ω') :
    Env.OuterAnchAtP_m160A K Ω' :=
  h.of_outFrames (fun q hq => by rwa [Env.outFrames_write_place hpl hclosed hwr] at hq)

theorem Env.OuterAnchAtP_m160A.movePlaceWith {Γ : LftCtx} {K : Finset Lifetime} {Ω Ω' : Env}
    {p : BC.Place} {v nv w : Value} {π : Path}
    (h : Env.OuterAnchAtP_m160A K Ω) (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω) (hwr : EnvWrite Ω π nv Ω') :
    Env.OuterAnchAtP_m160A K (Env.consAnon w Ω') := by
  refine h.of_outFrames (fun q hq => ?_)
  rw [show (Env.consAnon w Ω').outFrames = Ω'.outFrames from Env.outFrames_consAnonList [w] Ω',
    Env.outFrames_write_place hpl hclosed hwr] at hq
  exact hq

theorem Env.OuterAnchAtP_m160A.movePlace {Γ : LftCtx} {K : Finset Lifetime} {Ω Ω' : Env}
    {p : BC.Place} {v : Value} {τ : BC.Ty} {π : Path}
    (h : Env.OuterAnchAtP_m160A K Ω) (hpl : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω) (hwr : EnvWrite Ω π (.bot none τ) Ω') :
    Env.OuterAnchAtP_m160A K (Env.consAnon v Ω') :=
  h.movePlaceWith hpl hclosed hwr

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
  have hhid : head.hidden = [] := by
    rcases hscalar with ⟨lv, rfl⟩ | ⟨s, lv, ρ, rfl, hs⟩
    · rfl
    · rfl
  have hwt : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ head := by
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

  exact wf_consAnon_loanFree hwf hlf hhid hwt
    (hal.monoLive fun _ h => BC.LftCtx.live_extend_nil h) symbols conditionals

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
  apply wf_consAnon_loanFree_literalValues (v0 := .lit q' lv') hwf rfl rfl trivial trivial
  · intro P s vis actual h
    have he := leaf h
    have hq := (Value.lit.inj he).1.symm
    have hlv := (Value.lit.inj he).2
    obtain ⟨vis', hsource⟩ := hids s vis hq
    exact ⟨ρ, vis', lv, (congrArg Literal.lit hlv).trans hlit, hsource ▸ hr⟩
  · intro P s b v τ_i_0 τ h
    have he := leaf h
    cases he

/-- `hidden_wf` survives a write, at a path without bottoms holding `v`, of a value `nv`,
    together with a new anonymous binding `w`, when `nv` and `w` share out the hidden lists of
    `v` and the BC view of `nv` only adds lifetimes of `Γ` or of the BC view of `v`. This is
    the shape of moves (`nv = ⊥ τ`, `w = v`) and of the borrows (`nv` the loan, `w` the borrow;
    one of them retains `v`). The hidden lists are only relocated, and the BC view of the
    written binding either keeps its lifetimes (the path crosses a position whose BC view
    ignores its child) or gains only those of `nv`, `v`'s being already among its own. -/
theorem Env.HiddenWf.writePlace_selfref {Γ : LftCtx} {Ω Ω' : Env}
    {v nv w : Value} {π : Path} (hhw : Env.HiddenWf Γ Ω) (hread : EnvRead Ω π v)
    (_hcyc : Ω.CycleFreePath π) (hnoBot : PathElem.bot ∉ π.projs)
    (hwr : EnvWrite Ω π nv Ω') (hhid : (nv.hidden ++ w.hidden).Perm v.hidden)
    (hanc : v.AnchorsHidden → nv.AnchorsHidden ∧ w.AnchorsHidden)
    (hnvBC : ∀ a ∈ nv.toBC.lifetimes, a ∈ Γ.lifetimes ∨ a ∈ v.toBC.lifetimes) :
    Env.HiddenWf Γ (Env.consAnon w Ω') := by
  obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := hhw
  cases hwr with
  | @base root out hl hwrite he =>
      subst Ω'
      cases hread with
      | @base root' hl' hr =>
          rw [hl] at hl'
          cases hl'
          obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
          obtain ⟨b, r⟩ := q
          change r = root at hqv
          subst hqv
          have hget : Ω.bindings[π.pos]? = some (b, r) := by simpa using hq
          have hswap := Env.hidden_swap_perm hl hr hwrite
          have hperm : (Env.consAnon w (Ω.update π.pos out)).hidden.Perm Ω.hidden := by
            rw [Env.hidden_consAnon]
            rw [List.perm_iff_count] at hswap hhid ⊢
            intro c
            have h1 := hswap c
            have h2 := hhid c
            simp only [List.count_append] at h1 h2 ⊢
            omega
          have hfin : (Env.consAnon w (Ω.update π.pos out)).hidden.toFinset =
              Ω.hidden.toFinset :=
            Finset.ext fun a => by simp only [List.mem_toFinset, hperm.mem_iff]
          have hrootA := hanchors b r (List.mem_of_getElem? hget)
          obtain ⟨hnvA, hwA⟩ := hanc (hr.anchorsHidden hnoBot hrootA)
          refine ⟨hperm.nodup_iff.mpr hnd, hfin ▸ hdisj, ?_, ?_⟩
          · intro x u hu
            simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
              false_and, false_or] at hu
            rw [hfin]
            rw [Env.bindings_update Ω π.pos out hget] at hu
            rcases List.mem_or_eq_of_mem_set hu with hu | he
            · exact hnamed x u hu
            · cases he
              have hroot := hnamed x r (List.mem_of_getElem? hget)
              have hnot : ∀ a, a ∈ Ω.hidden.toFinset → a ∈ r.toBC.lifetimes → False := by
                intro a h₁ h₂
                have hmem := Finset.mem_inter.mpr ⟨h₁, h₂⟩
                rw [hroot] at hmem
                simp at hmem
              apply Finset.eq_empty_of_forall_notMem
              intro a ha
              obtain ⟨haH, haO⟩ := Finset.mem_inter.mp ha
              rcases hwrite.toBC_lifetimes_visible hr with hsub | hsub
              · exact hnot a haH (hsub haO)
              · rcases Finset.mem_union.mp (hwrite.toBC_lifetimes_subset haO) with h | h
                · exact hnot a haH h
                · rcases hnvBC a h with hΓ | hv
                  · have hmem := Finset.mem_inter.mpr ⟨haH, hΓ⟩
                    rw [hdisj] at hmem
                    simp at hmem
                  · exact hnot a haH (hsub hv)
          · intro b' u hu
            simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq] at hu
            rcases hu with ⟨-, rfl⟩ | hu
            · exact hwA
            · rw [Env.bindings_update Ω π.pos out hget] at hu
              rcases List.mem_or_eq_of_mem_set hu with hu | he
              · exact hanchors b' u hu
              · cases he
                exact hwrite.anchorsHidden hnvA hrootA

/-- A value without loans or hidden lifetimes on top of the stack does not matter for the
    self-referential invariants: no borrow or loan is read in it, and every other path is shifted
    by one position, which keeps its visibility and its frame. -/
theorem Env.selfrefFields_consAnon_iff {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {w : Value}
    {h : Nat} (hloans : w.loans = []) (hhid : w.hidden = []) :
    ((Env.consAnon w Ω).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Env.consAnon w Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnon w Ω)) ↔
    (Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) := by
  have hH : (Env.consAnon w Ω).hidden = Ω.hidden := by
    rw [Env.hidden_consAnon, hhid, List.nil_append]
  have hA : ∀ p, p ∈ (Env.consAnon w Ω).anchors ↔ p ∈ Ω.anchors := fun p => by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hhid, List.nil_append]
  have hP : Env.prot Γ (Env.consAnon w Ω) = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hC : ∀ α₀, Env.chain (Env.consAnon w Ω) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (fun x => by rw [hH]) hA
  have hW : Env.hctx Γ (Env.consAnon w Ω) = Env.hctx Γ Ω :=
    Env.hctx_consAnon_of_hidden_nil hhid
  have hzero : ∀ {P : PathElems} {r : Value}, EnvRead (Env.consAnon w Ω) ⟨0, P⟩ r →
      r.loans = [] := by
    intro P r hr
    have h := (consAnon_envRead_zero.mp hr).loans_subset
    rw [hloans] at h
    exact List.eq_nil_iff_forall_not_mem.mpr (fun ℓ hℓ => by simpa using h ℓ hℓ)
  have hvis : ∀ {k : Nat} {P : PathElems},
      (Env.consAnon w Ω).VisiblePath ⟨k + 1, P⟩ ↔ Ω.VisiblePath ⟨k, P⟩ := by
    intro k P
    simp [Env.VisiblePath, Env.bindings_consAnon]
  have hout : ∀ {k : Nat} {P : PathElems},
      (Env.consAnon w Ω).OutsideCurFrame ⟨k + 1, P⟩ ↔ Ω.OutsideCurFrame ⟨k, P⟩ := by
    intro k P
    simp [Env.OutsideCurFrame, Env.curFrame_consAnon, Env.bindings_consAnon]
  constructor
  · rintro ⟨hp, hl, hf⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x v hm
      have h := hp x v (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)
      rwa [hH, hP] at h
    · rintro ⟨k, P⟩ ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
      obtain ⟨⟨kl, Pl⟩, vis, α_l, τ_f, τs, hl', hs, ht⟩ :=
        hl ⟨k + 1, P⟩ ℓ α₀ _ τ_p_0 τ_p τ_c v_c (consAnon_envRead_succ.mpr hr)
      cases kl with
      | zero =>
          have h := hzero hl'
          simp [Value.loans] at h
      | succ kl =>
          rw [hW] at hs ht
          exact ⟨⟨kl, Pl⟩, vis, α_l, τ_f, τs, consAnon_envRead_succ.mp hl', hs, ht⟩
    · rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v ⟨hr, hnv, hcond, hfold⟩
      have h := hf.1 ⟨k + 1, P⟩ ℓ α₀ α τ_p_0 τ_p v
        ⟨consAnon_envRead_succ.mpr hr, by rwa [hvis], by rwa [hP, hH, hout],
          by rwa [Env.insideFoldedHidingChain_consAnon_succ (hC α₀)]⟩
      rw [hW, Env.insideFoldedNotHiding_consAnon_succ] at h
      exact h
    · rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v hr hcond hfold hi
      have h := hf.2 ⟨k + 1, P⟩ ℓ α₀ α τ_p_0 τ_p v (consAnon_envRead_succ.mpr hr)
        (by rwa [hP, hH, hout]) (by rwa [Env.insideFoldedHidingChain_consAnon_succ (hC α₀)])
        (Env.insideFoldedNotHidingHeld_consAnon_succ.mpr hi)
      rwa [hW] at h
  · rintro ⟨hp, hl, hf⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x v hm
      rw [Env.bindings_consAnon] at hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he
      · rw [hH, hP]
        exact hp x v hm
    · rintro ⟨k, P⟩ ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
      cases k with
      | zero =>
          have h := hzero hr
          simp [Value.loans] at h
      | succ k =>
          obtain ⟨⟨kl, Pl⟩, vis, α_l, τ_f, τs, hl', hs, ht⟩ :=
            hl ⟨k, P⟩ ℓ α₀ _ τ_p_0 τ_p τ_c v_c (consAnon_envRead_succ.mp hr)
          rw [hW]
          exact ⟨⟨kl + 1, Pl⟩, vis, α_l, τ_f, τs, consAnon_envRead_succ.mpr hl', hs, ht⟩
    · rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v ⟨hr, hnv, hcond, hfold⟩
      cases k with
      | zero =>
          have h := hzero hr
          simp [Value.loans] at h
      | succ k =>
          rw [hW]
          rw [hvis] at hnv
          rw [hP, hH, hout] at hcond
          rw [Env.insideFoldedHidingChain_consAnon_succ (hC α₀)] at hfold
          rw [Env.insideFoldedNotHiding_consAnon_succ]
          exact hf.1 ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v ⟨consAnon_envRead_succ.mp hr, hnv, hcond, hfold⟩
    · rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v hr hcond hfold hi
      cases k with
      | zero =>
          have h := hzero hr
          simp [Value.loans] at h
      | succ k =>
          rw [hW]
          rw [hP, hH, hout] at hcond
          rw [Env.insideFoldedHidingChain_consAnon_succ (hC α₀)] at hfold
          exact hf.2 ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v (consAnon_envRead_succ.mp hr) hcond hfold
            (Env.insideFoldedNotHidingHeld_consAnon_succ.mp hi)

/-- No pinned mutable borrow is reachable in `v`. -/
def Value.NoPinnedMutBorrow (v : Value) : Prop :=
  ∀ {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {w_c : Value},
    ¬ Read v Q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w_c)

theorem Value.NoPinnedMutBorrow.lit {q : Option (SymbolicId × Bool)} {lv : Literal} :
    (Value.lit q lv).NoPinnedMutBorrow := by
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
  cases hread with
  | base hQ hw => cases hw
  | _ => simp only [reduceCtorEq] at *

/-- `Copy` builds no pinned mutable borrow (see `Copy.noMutOrCyclicBorrow`). -/
theorem Copy.noPinnedMutBorrow {Δ : TyVarCtx} {Γ : LftCtx} {v out : Value}
    (hcopy : Copy D Δ Γ v out) : out.NoPinnedMutBorrow := by
  induction hcopy with
  | activatedResLoanSkip hv hi ih
  | activatedResBorrowSkip hv hi ih => exact ih
  | lit hv hout | literalValue hv hout =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | var hv hout _ hinner ih =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | var hvalue hP hreadInner =>
          injection hvalue with _ hv_inner
          subst hv_inner
          exact ih hreadInner
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | fnPtr hv hout =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow hv hout _ _ =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | tuple hv hout hlen hcomponents ih =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | fieldTuple hvalue hlookup hP hinner =>
          injection hvalue with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          rw [← hget] at hinner
          exact ih _ (by omega) hinner
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | adt hv hout hlen hcomponents _ _ _ _ _ _ _ ih =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | fieldAdt hvalue hlookup hP hinner =>
          injection hvalue with _ _ _ _ _ hυs _ _ _
          subst hυs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          rw [← hget] at hinner
          exact ih _ (by omega) hinner
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | adtVariants hv hout hlen hcomponents _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | fieldVariants hvalue hlookup hP hinner =>
          injection hvalue with _ _ _ hυs _
          subst hυs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          rw [← hget] at hinner
          exact ih _ (by omega) hinner
      | base hQ hw =>
          cases hw
      | _ => simp only [reduceCtorEq] at *
  | variantsSkip hv _ ih => exact ih
  | shrLoan hv _ ih => exact ih
  | virtualMutLoanSkip hv _ ih => exact ih
  | fakeMutLoanSkip hv _ ih => exact ih
  | botSkip hv _ ih => exact ih
  | deadMutBorrowSkip hv _ ih | deadShrBorrowSkip hv _ ih => exact ih
  | symbolicElim hv hout hi ih =>
      subst hout
      exact Value.NoPinnedMutBorrow.lit
  | ifThenElseSkip hv hi ih => exact ih
  | ifThenElse hv hout hc hcompat hvalid ih =>
      subst hout
      intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c w_c hread
      cases hread with
      | base hQ hw =>
          cases hw
      | ifThenElse he hQ hi =>
          cases he
          exact ih hi
      | var he | derefBox he | derefMutBorrow he | pinnedMutBorrow he
      | cyclicMutBorrow he | virtualMutLoan he
      | fakeMutLoan he | bot he | deadMutBorrow he | deadShrBorrow he | shrLoan he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | resLoan he | activatedResLoan he | activatedResBorrow he | cyclicResLoan he =>
          cases he

/-- Pushing a literal preserves the self-referential invariants. -/
theorem Env.selfrefFields_pushLit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolicId × Bool)} {lv : Literal} {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    (Env.consAnon (.lit q lv) Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnon (.lit q lv) Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnon (.lit q lv) Ω) :=
  Env.selfrefFields_consAnon_of_noMutBorrow rfl
    (fun hr => Value.NoMutOrCyclicBorrow.lit hr rfl) Value.NoPinnedMutBorrow.lit hsel

/-- Collapsing the evaluated components on the stack into a tuple or constructor value
    preserves the self-referential invariants. -/
theorem Env.selfrefFields_consAnon_stack {Δ : TyVarCtx} {Γ : LftCtx}
    {held vals : List Value} {cur : Env} {w : Value}
    (hw : w = .tuple vals ∨ ∃ T n τs, w = .adt T n true none τs vals [] none false)
    (h : (Env.consAnonList (vals.reverse ++ held) cur).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList (vals.reverse ++ held) cur) ∧
      Env.FrozenKillStepsHeld D Δ Γ (vals.reverse ++ held).length
        (Env.consAnonList (vals.reverse ++ held) cur)) :
    (Env.consAnonList (w :: held) cur).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList (w :: held) cur) ∧
      Env.FrozenKillStepsHeld D Δ Γ (w :: held).length (Env.consAnonList (w :: held) cur) := by
  set Ω₀ := Env.consAnonList held cur
  have hpre : Env.consAnonList (vals.reverse ++ held) cur = Env.consAnonList vals.reverse Ω₀ :=
    consAnonList_append _ _ _
  rw [hpre] at h
  change (Env.consAnon w Ω₀).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Env.consAnon w Ω₀) ∧
    Env.FrozenKillStepsHeld D Δ Γ (held.length + 1) (Env.consAnon w Ω₀)
  -- the reads of the collapsed value and of the stack correspond along `TupleStackCorr`
  obtain ⟨hback, hfwd, hwH⟩ :
      (∀ {σt : Path} {r : Value}, EnvRead (Env.consAnon w Ω₀) σt r → r ≠ w →
        ∃ σs, TupleStackCorr vals.length σt σs ∧
          EnvRead (Env.consAnonList vals.reverse Ω₀) σs r) ∧
      (∀ {σs : Path} {r : Value}, EnvRead (Env.consAnonList vals.reverse Ω₀) σs r →
        ∃ σt, TupleStackCorr vals.length σt σs ∧ EnvRead (Env.consAnon w Ω₀) σt r) ∧
      w.hidden = Values.hidden vals := by
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · exact ⟨fun hr hne => envRead_tuple_to_stack' hr hne, fun hr => envRead_stack_to_tuple hr,
        rfl⟩
    · exact ⟨fun hr hne => envRead_cons_to_stack' hr hne, fun hr => envRead_stack_to_cons hr,
        by simp [Value.hidden]⟩
  have hcorr : ∀ {σt σs : Path}, TupleStackCorr vals.length σt σs →
      ((Env.consAnon w Ω₀).VisiblePath σt ↔
        (Env.consAnonList vals.reverse Ω₀).VisiblePath σs) ∧
      ((Env.consAnon w Ω₀).OutsideCurFrame σt ↔
        (Env.consAnonList vals.reverse Ω₀).OutsideCurFrame σs) := by
    intro σt σs hc
    rcases hc with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
    · have hlt : vals.length - 1 - i < vals.reverse.length := by
        rw [List.length_reverse]
        omega
      exact ⟨iff_of_false Env.not_visiblePath_consAnon_zero
          (Env.not_visiblePath_consAnonList_lt hlt),
        iff_of_false Env.not_outsideCurFrame_consAnon_zero
          (Env.not_outsideCurFrame_consAnonList_lt hlt)⟩
    · have hl : k + vals.length = k + vals.reverse.length := by rw [List.length_reverse]
      rw [hl, Env.visiblePath_consAnon_succ, Env.visiblePath_consAnonList_add,
        Env.outsideCurFrame_consAnon_succ, Env.outsideCurFrame_consAnonList_add]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ w := by
    intro ℓ α₀ α τ_p_0 τ_p u he
    rcases hw with hw | ⟨T, n, τs, hw⟩
    · rw [hw] at he
      cases he
    · rw [hw] at he
      cases he
  have hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value},
      Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c u ≠ w := by
    intro ℓ α₀ β_c τ_p_0 τ_p τ_c u he
    rcases hw with hw | ⟨T, n, τs, hw⟩
    · rw [hw] at he
      cases he
    · rw [hw] at he
      cases he
  have hH : ∀ a, a ∈ (Env.consAnon w Ω₀).hidden ↔
      a ∈ (Env.consAnonList vals.reverse Ω₀).hidden := by
    intro a
    simp only [Env.hidden_consAnon, Env.hidden_consAnonList, hwH, Values.hidden_eq_flatMap,
      List.mem_append, List.mem_flatMap, List.mem_reverse]
  have hW : Env.hctx Γ (Env.consAnon w Ω₀) = Env.hctx Γ (Env.consAnonList vals.reverse Ω₀) := by
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · exact id (Env.hctx_consAnon_tuple Γ vals Ω₀)
    · exact id (Env.hctx_consAnon_adt_nil Γ T n true none τs vals none false Ω₀)
  have hA : ∀ p ∈ (Env.consAnonList vals.reverse Ω₀).anchors, p ∈ (Env.consAnon w Ω₀).anchors := by
    intro p hp
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · simpa [Env.anchors, Env.folds_consAnon, Env.folds_consAnonList, Value.folds,
        Values.mem_folds] using hp
    · simpa [Env.anchors, Env.folds_consAnon, Env.folds_consAnonList, Value.folds,
        Values.mem_folds, foldAnchors] using hp
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) hA α₀
  refine ⟨Env.HiddenPinned.transportW h.1 hH hA ?_,
    Env.selfrefLinks_transport hW ?_ ?_ (Env.prot_mono_of_anchors subset_rfl hA) ?_ h.2⟩
  · intro x v hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ⟨v, by rw [Env.bindings_consAnonList]; exact List.mem_append_right _ hm,
        Finset.Subset.refl _⟩
  · intro π' ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    obtain ⟨σs, -, hs⟩ := hback hr hnpmb
    exact ⟨σs, hs⟩
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨σt, -, ht⟩ := hfwd hr
    exact ⟨σt, ht⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hcond _
    obtain ⟨σs, hc, hs⟩ := hback hr hnmb
    obtain ⟨hv, ho⟩ := hcorr hc
    refine ⟨σs, hs, fun hvis => hnv (hv.mpr hvis), ?_, ?_, ?_, fun hih => Or.inr ?_⟩
    · rcases hcond with hα | ⟨hout, hf⟩
      · exact Or.inl ((hH α₀).mp hα)
      · exact Or.inr ⟨ho.mp hout, hf⟩
    · refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ => ?_)
      refine Env.InsideFoldedHiding.of_prefixReads
        (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_)
      obtain ⟨σt', hc', hrt⟩ := hfwd hrQ
      refine ⟨σt'.projs, e, S, ?_, ?_⟩
      · rcases hc with ⟨i, R, hi, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
        · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
          · simp only [Path.mk.injEq] at he
            obtain ⟨hpos, rfl⟩ := he
            have hii : i' = i := by omega
            subst hii
            change PathElem.field i' :: R = PathElem.field i' :: (Q ++ e :: S)
            change R = Q ++ e :: S at hP
            rw [hP]
          · simp only [Path.mk.injEq] at he
            omega
        · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
          · simp only [Path.mk.injEq] at he
            omega
          · simp only [Path.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact hP
      · have hpos : σt'.pos = π'.pos := by
          rcases hc with ⟨i, R, hi, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
          · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
            · rfl
            · simp only [Path.mk.injEq] at he
              omega
          · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
            · simp only [Path.mk.injEq] at he
              omega
            · simp only [Path.mk.injEq] at he
              change k' + 1 = k + 1
              omega
        rw [← hpos]
        exact hrt
    · intro hih
      left
      obtain ⟨x, v, hb, hal⟩ := Env.insideFoldedNotHiding_iff_along.mp hih
      refine Env.insideFoldedNotHiding_iff_along.mpr ⟨x, v, ?_, ?_⟩
      · rcases hc with ⟨i, R, -, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
        · simp [Env.bindings_consAnon] at hb
        · change (Env.consAnonList vals.reverse Ω₀).bindings[k + vals.length]? = _
          have hadd := Env.consAnonList_bindings_getElem?_add (held := vals.reverse) (Ω := Ω₀)
            (i := k)
          rw [List.length_reverse] at hadd
          rw [hadd]
          simpa [Env.bindings_consAnon] using hb
      · rcases hc with ⟨i, R, -, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
        · simp [Env.bindings_consAnon] at hb
        · exact hal
    · rcases hc with ⟨i, R, hlti, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
      · obtain ⟨-, hal⟩ := Env.insideFoldedNotHidingHeld_consAnon_zero'.mp hih
        obtain ⟨c, hc, hcal⟩ := hal.of_cons (fun T n αs τs υs ηs ζ φ he => by
          rcases hw with rfl | ⟨T', n', τs', rfl⟩
          · cases he
          · cases he)
        have hci : vals[i]? = some c := by
          rcases hw with rfl | ⟨T', n', τs', rfl⟩
          · simpa [Value.upToFoldedChildAt] using hc
          · simpa [Value.upToFoldedChildAt] using hc
        have hlt : vals.length - 1 - i < vals.reverse.length := by
          rw [List.length_reverse]
          omega
        refine Env.insideFoldedNotHidingHeld_iff_along.mpr ⟨by simp; omega, c, ?_, hcal⟩
        change (Env.consAnonList vals.reverse Ω₀).bindings[vals.length - 1 - i]? = _
        rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hlt),
          List.getElem?_map, List.getElem?_reverse (by simpa using hlt)]
        have hidx : vals.length - 1 - (vals.length - 1 - i) = i := by omega
        rw [hidx, hci]
        rfl
      · obtain ⟨hlt, v, hv, hal⟩ :=
          Env.insideFoldedNotHidingHeld_iff_along.mp (Env.insideFoldedNotHidingHeld_consAnon_succ.mp hih)
        refine Env.insideFoldedNotHidingHeld_iff_along.mpr ⟨?_, v, ?_, hal⟩
        · change k + vals.length < (vals.reverse ++ held).length
          change k < held.length at hlt
          simp
          omega
        · change (Env.consAnonList vals.reverse Ω₀).bindings[k + vals.length]? = _
          have hadd := Env.consAnonList_bindings_getElem?_add (held := vals.reverse) (Ω := Ω₀) (i := k)
          rw [List.length_reverse] at hadd
          rw [hadd]
          exact hv


/-- `Env.selfrefFields_consAnon_stack` for the held v2 body. -/
theorem Env.FrozenKillStepsHeld2.consAnon_stack {Δ : TyVarCtx} {Γ : LftCtx}
    {held vals : List Value} {cur : Env} {w : Value}
    (hw : w = .tuple vals ∨ ∃ T n τs, w = .adt T n true none τs vals [] none false)
    (h : Env.FrozenKillStepsHeld2 D Δ Γ (vals.reverse ++ held).length
      (Env.consAnonList (vals.reverse ++ held) cur)) :
    Env.FrozenKillStepsHeld2 D Δ Γ (w :: held).length (Env.consAnonList (w :: held) cur) := by
  set Ω₀ := Env.consAnonList held cur
  have hpre : Env.consAnonList (vals.reverse ++ held) cur = Env.consAnonList vals.reverse Ω₀ :=
    consAnonList_append _ _ _
  rw [hpre] at h
  change Env.FrozenKillStepsHeld2 D Δ Γ (held.length + 1) (Env.consAnon w Ω₀)
  -- the reads of the collapsed value and of the stack correspond along `TupleStackCorr`
  obtain ⟨hback, hfwd, hwH⟩ :
      (∀ {σt : Path} {r : Value}, EnvRead (Env.consAnon w Ω₀) σt r → r ≠ w →
        ∃ σs, TupleStackCorr vals.length σt σs ∧
          EnvRead (Env.consAnonList vals.reverse Ω₀) σs r) ∧
      (∀ {σs : Path} {r : Value}, EnvRead (Env.consAnonList vals.reverse Ω₀) σs r →
        ∃ σt, TupleStackCorr vals.length σt σs ∧ EnvRead (Env.consAnon w Ω₀) σt r) ∧
      w.hidden = Values.hidden vals := by
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · exact ⟨fun hr hne => envRead_tuple_to_stack' hr hne, fun hr => envRead_stack_to_tuple hr,
        rfl⟩
    · exact ⟨fun hr hne => envRead_cons_to_stack' hr hne, fun hr => envRead_stack_to_cons hr,
        by simp [Value.hidden]⟩
  have hcorr : ∀ {σt σs : Path}, TupleStackCorr vals.length σt σs →
      ((Env.consAnon w Ω₀).VisiblePath σt ↔
        (Env.consAnonList vals.reverse Ω₀).VisiblePath σs) ∧
      ((Env.consAnon w Ω₀).OutsideCurFrame σt ↔
        (Env.consAnonList vals.reverse Ω₀).OutsideCurFrame σs) := by
    intro σt σs hc
    rcases hc with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
    · have hlt : vals.length - 1 - i < vals.reverse.length := by
        rw [List.length_reverse]
        omega
      exact ⟨iff_of_false Env.not_visiblePath_consAnon_zero
          (Env.not_visiblePath_consAnonList_lt hlt),
        iff_of_false Env.not_outsideCurFrame_consAnon_zero
          (Env.not_outsideCurFrame_consAnonList_lt hlt)⟩
    · have hl : k + vals.length = k + vals.reverse.length := by rw [List.length_reverse]
      rw [hl, Env.visiblePath_consAnon_succ, Env.visiblePath_consAnonList_add,
        Env.outsideCurFrame_consAnon_succ, Env.outsideCurFrame_consAnonList_add]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ w := by
    intro ℓ α₀ α τ_p_0 τ_p u he
    rcases hw with hw | ⟨T, n, τs, hw⟩
    · rw [hw] at he
      cases he
    · rw [hw] at he
      cases he
  have hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value},
      Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c u ≠ w := by
    intro ℓ α₀ β_c τ_p_0 τ_p τ_c u he
    rcases hw with hw | ⟨T, n, τs, hw⟩
    · rw [hw] at he
      cases he
    · rw [hw] at he
      cases he
  have hH : ∀ a, a ∈ (Env.consAnon w Ω₀).hidden ↔
      a ∈ (Env.consAnonList vals.reverse Ω₀).hidden := by
    intro a
    simp only [Env.hidden_consAnon, Env.hidden_consAnonList, hwH, Values.hidden_eq_flatMap,
      List.mem_append, List.mem_flatMap, List.mem_reverse]
  have hW : Env.hctx Γ (Env.consAnon w Ω₀) = Env.hctx Γ (Env.consAnonList vals.reverse Ω₀) := by
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · exact id (Env.hctx_consAnon_tuple Γ vals Ω₀)
    · exact id (Env.hctx_consAnon_adt_nil Γ T n true none τs vals none false Ω₀)
  have hA : ∀ p ∈ (Env.consAnonList vals.reverse Ω₀).anchors, p ∈ (Env.consAnon w Ω₀).anchors := by
    intro p hp
    rcases hw with rfl | ⟨T, n, τs, rfl⟩
    · simpa [Env.anchors, Env.folds_consAnon, Env.folds_consAnonList, Value.folds,
        Values.mem_folds] using hp
    · simpa [Env.anchors, Env.folds_consAnon, Env.folds_consAnonList, Value.folds,
        Values.mem_folds, foldAnchors] using hp
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) hA α₀
  have hHf : ∀ a, a ∈ (Env.consAnon w Ω₀).hidden.toFinset ↔
      a ∈ (Env.consAnonList vals.reverse Ω₀).hidden.toFinset := fun a => by
    simp only [List.mem_toFinset, hH]
  have hP := Env.prot_mono_of_anchors (Γ := Γ) subset_rfl hA
  have hsubj : ∀ {π' σs : Path} {α₀ : Lifetime}, TupleStackCorr vals.length π' σs →
      Env.FksSubject Γ (Env.consAnon w Ω₀) π' α₀ →
      Env.FksSubject Γ (Env.consAnonList vals.reverse Ω₀) σs α₀ := by
    intro π' σs α₀ hc hcond
    obtain ⟨-, ho⟩ := hcorr hc
    rcases hcond with hc' | ⟨hout, hn⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc'
      exact .inl (Finset.mem_sdiff.mpr ⟨(hHf _).mp h1, fun hp => h2 (hP hp)⟩)
    · refine .inr ⟨ho.mp hout, fun hm => hn ?_⟩
      rcases Finset.mem_union.mp hm with hm | hm
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ ((hHf _).mpr hm)
  have hrev : ∀ {π' σs : Path}, TupleStackCorr vals.length π' σs →
      ((Env.consAnon w Ω₀).RevealablePath π' ∨
        Env.RevealablePathHeld (held.length + 1) (Env.consAnon w Ω₀) π') →
      ((Env.consAnonList vals.reverse Ω₀).RevealablePath σs ∨
        Env.RevealablePathHeld (vals.reverse ++ held).length
          (Env.consAnonList vals.reverse Ω₀) σs) := by
    intro π' σs hc hl
    rcases hc with ⟨i, R, hlti, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
    · rcases hl with hl | hl
      · exact absurd hl Env.not_revealablePath_consAnon_zero
      · obtain ⟨hR, hnV⟩ := Env.revealablePathHeld_consAnon_zero.mp hl
        obtain ⟨c, hc, hcR⟩ := Value.revealableAlong_cons.mp hR
        have hci : vals[i]? = some c := by
          rcases hw with rfl | ⟨T', n', τs', rfl⟩
          · simpa [Value.revealableChildAt, Value.upToFoldedChildAt] using hc
          · simpa [Value.revealableChildAt, Value.upToFoldedChildAt] using hc
        have hcV : ¬ c.VisibleAlong R := fun hv => hnV (Value.visibleAlong_cons.mpr ⟨c, by
          rcases hw with rfl | ⟨T', n', τs', rfl⟩
          · simpa [Value.visibleChildAt] using hci
          · simpa [Value.visibleChildAt] using hci, hv⟩)
        have hlt : vals.length - 1 - i < vals.reverse.length := by
          rw [List.length_reverse]
          omega
        refine .inr ⟨c, by simp; omega, ?_, hcR, hcV⟩
        change (Env.consAnonList vals.reverse Ω₀).bindings[vals.length - 1 - i]? = _
        rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hlt),
          List.getElem?_map, List.getElem?_reverse (by simpa using hlt)]
        have hidx : vals.length - 1 - (vals.length - 1 - i) = i := by omega
        rw [hidx, hci]
        rfl
    · have hadd := Env.consAnonList_bindings_getElem?_add (held := vals.reverse) (Ω := Ω₀) (i := k)
      rw [List.length_reverse] at hadd
      rcases hl with hl | hl
      · refine .inl ?_
        obtain ⟨x, v, hv, hR⟩ := Env.revealablePath_consAnon_succ.mp hl
        exact ⟨x, v, by change (Env.consAnonList vals.reverse Ω₀).bindings[k + vals.length]? = _
                        rw [hadd]; exact hv, hR⟩
      · refine .inr ?_
        obtain ⟨v, hlt, hv, hR, hnV⟩ := Env.revealablePathHeld_consAnon_succ.mp hl
        refine ⟨v, ?_, ?_, hR, hnV⟩
        · change k + vals.length < (vals.reverse ++ held).length
          change k < held.length at hlt
          simp
          omega
        · change (Env.consAnonList vals.reverse Ω₀).bindings[k + vals.length]? = _
          rw [hadd]
          exact hv
  refine h.transport' hW ?_ ?_
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hcond
    obtain ⟨σs, hc, hs⟩ := hback hr hnmb
    obtain ⟨hv, ho⟩ := hcorr hc
    refine ⟨σs, w', hs, rfl, fun hvis => hnv (hv.mpr hvis), hsubj hc hcond, ?_, ?_⟩
    · refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ => ?_)
      refine Env.InsideFoldedHiding.of_prefixReads
        (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_)
      obtain ⟨σt', hc', hrt⟩ := hfwd hrQ
      refine ⟨σt'.projs, e, S, ?_, ?_⟩
      · rcases hc with ⟨i, R, hi, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
        · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
          · simp only [Path.mk.injEq] at he
            obtain ⟨hpos, rfl⟩ := he
            have hii : i' = i := by omega
            subst hii
            change PathElem.field i' :: R = PathElem.field i' :: (Q ++ e :: S)
            change R = Q ++ e :: S at hP
            rw [hP]
          · simp only [Path.mk.injEq] at he
            omega
        · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
          · simp only [Path.mk.injEq] at he
            omega
          · simp only [Path.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact hP
      · have hpos : σt'.pos = π'.pos := by
          rcases hc with ⟨i, R, hi, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
          · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
            · rfl
            · simp only [Path.mk.injEq] at he
              omega
          · rcases hc' with ⟨i', R', hi', rfl, he⟩ | ⟨k', R', rfl, he⟩
            · simp only [Path.mk.injEq] at he
              omega
            · simp only [Path.mk.injEq] at he
              change k' + 1 = k + 1
              omega
        rw [← hpos]
        exact hrt
    · have hifnh : (Env.consAnon w Ω₀).InsideFoldedNotHiding π' α₀ →
          (Env.consAnonList vals.reverse Ω₀).InsideFoldedNotHiding σs α₀ := by
        intro hih
        obtain ⟨x, v, hb, hal⟩ := Env.insideFoldedNotHiding_iff_along.mp hih
        refine Env.insideFoldedNotHiding_iff_along.mpr ⟨x, v, ?_, ?_⟩
        · rcases hc with ⟨i, R, -, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
          · simp [Env.bindings_consAnon] at hb
          · change (Env.consAnonList vals.reverse Ω₀).bindings[k + vals.length]? = _
            have hadd := Env.consAnonList_bindings_getElem?_add (held := vals.reverse) (Ω := Ω₀)
              (i := k)
            rw [List.length_reverse] at hadd
            rw [hadd]
            simpa [Env.bindings_consAnon] using hb
        · rcases hc with ⟨i, R, -, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
          · simp [Env.bindings_consAnon] at hb
          · exact hal
      have hifnhh : (Env.consAnon w Ω₀).InsideFoldedNotHidingHeld (held.length + 1) π' α₀ →
          (Env.consAnonList vals.reverse Ω₀).InsideFoldedNotHidingHeld
            (vals.reverse ++ held).length σs α₀ := by
        intro hih
        rcases hc with ⟨i, R, hlti, rfl, rfl⟩ | ⟨k, R, rfl, rfl⟩
        · obtain ⟨-, hal⟩ := Env.insideFoldedNotHidingHeld_consAnon_zero'.mp hih
          obtain ⟨c, hc, hcal⟩ := hal.of_cons (fun T n αs τs υs ηs ζ φ he => by
            rcases hw with rfl | ⟨T', n', τs', rfl⟩
            · cases he
            · cases he)
          have hci : vals[i]? = some c := by
            rcases hw with rfl | ⟨T', n', τs', rfl⟩
            · simpa [Value.upToFoldedChildAt] using hc
            · simpa [Value.upToFoldedChildAt] using hc
          have hlt : vals.length - 1 - i < vals.reverse.length := by
            rw [List.length_reverse]
            omega
          refine Env.insideFoldedNotHidingHeld_iff_along.mpr ⟨by simp; omega, c, ?_, hcal⟩
          change (Env.consAnonList vals.reverse Ω₀).bindings[vals.length - 1 - i]? = _
          rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hlt),
            List.getElem?_map, List.getElem?_reverse (by simpa using hlt)]
          have hidx : vals.length - 1 - (vals.length - 1 - i) = i := by omega
          rw [hidx, hci]
          rfl
        · obtain ⟨hlt, v, hv, hal⟩ :=
            Env.insideFoldedNotHidingHeld_iff_along.mp (Env.insideFoldedNotHidingHeld_consAnon_succ.mp hih)
          refine Env.insideFoldedNotHidingHeld_iff_along.mpr ⟨?_, v, ?_, hal⟩
          · change k + vals.length < (vals.reverse ++ held).length
            change k < held.length at hlt
            simp
            omega
          · change (Env.consAnonList vals.reverse Ω₀).bindings[k + vals.length]? = _
            have hadd := Env.consAnonList_bindings_getElem?_add (held := vals.reverse) (Ω := Ω₀) (i := k)
            rw [List.length_reverse] at hadd
            rw [hadd]
            exact hv
      rintro (hl | hl | ⟨hh, hl⟩)
      · exact .inl (hifnh hl)
      · exact .inr (.inl (hifnhh hl))
      · exact .inr (.inr ⟨(hHf _).mp hh, hrev hc hl⟩)
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hr hnv ho hh hαh
    obtain ⟨σs, hc, hs⟩ := hback hr hnmb
    obtain ⟨hv, hoc⟩ := hcorr hc
    exact ⟨σs, w', hs, rfl, fun hvis => hnv (hv.mpr hvis), hoc.mp ho,
      fun hm => hh ((hHf _).mpr hm), fun hm => hαh ((hHf _).mpr hm)⟩

theorem opLit_sim_held_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val} (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = lv.toType := by
  have hvfS := hinv.varFrozen
  have hp2S := hinv.hiddenPinned2
  have haaS := hinv.anchorsAcyclic
  have hf2S := hinv.fks2
  have hkS := hinv.kitH
  have hhhS := hinv.hiddenWfHeld
  have hupWfS := hinv.upWf
  have hpin2VS := hinv.curHiddenPinned2V
  have hhpin2VS := hinv.heldHiddenPinned2V
  have hksT : Env.SimKitKS D Δ Γ (.lit none ⟨false, lv⟩ :: held) Ω :=
    Env.SimKitKS.pushPlain_kst hinv rfl
  /- The stored landing clauses (round m98I): the push keeps the frames below the current one. -/
  obtain ⟨hloT, hploT⟩ := hinv.outerPushPlain_m98I (u := .lit none ⟨false, lv⟩) rfl
  have hfvaT := Env.FksViewHidUnprot_m112D.pushNoMB_m114D (u := .lit none ⟨false, lv⟩) hinv rfl
    (Read.no_mutBorrow_of_leaf
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h))
  /- round m244B (R2 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the push -/
  have houT := Env.MembersUnexposed_m210C.pushNoHidden_m244B (u := .lit none ⟨false, lv⟩)
    hinv.outerUnexposed rfl
  /- round m354A: `outer_nf_syn` across the push -/
  have hnfT := hinv.outerNFSyn.consAnon_m354A (u := .lit none ⟨false, lv⟩)
  have hmbT := hinv.outerMbSyn.consAnon_m367B (u := .lit none ⟨false, lv⟩)
  /- round m418B: `rb_hidden_eq` across the push of a literal -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList (.lit none ⟨false, lv⟩ :: held) Ω) :=
    hinv.rbHiddenEq.consAnon .lit fun a ha => by simp [Value.hidden] at ha
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := hinv
  have hev : EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) (.lit none ⟨false, lv⟩)
      (Env.consAnonList held Ω) := EvalOp.lit rfl rfl rfl
  have hkT : Env.SimKitH D Δ Γ (.lit none ⟨false, lv⟩ :: held) Ω :=
    hkS.pushPlain rfl
      (fun hr => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) _ _ _ _ _ _ _ hr)
      (.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (.of_leafNode (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ h => by cases h))
  have hsel := Env.selfrefFields_pushLit (q := none) (lv := ⟨false, lv⟩) ⟨hpin, hlinks, hfks⟩
  have hhhT : Env.HeldHiddenWf (.lit none ⟨false, lv⟩ :: held) Ω :=
    hhhS.consLit rfl (by simp [Value.toBC, Literal.toBC, BC.Ty.lifetimes])
  refine ⟨Ω, .lit none ⟨false, lv⟩, hev, ?_, rfl,
    (by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.toType, BC.Ty.substSymbolicIds])⟩
  refine Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvfS.consAnon (by simp [Call.varPayloads]))
    (hkh := hkT) (hlo := hloT) (hplo := hploT) (hhh := hhhT)
    (hks := hksT) (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hrb := hrbT) (hmb := hmbT)
    (hpin2V := hpin2VS.consAnon rfl)
    (hhpin2V := hhpin2VS.cons_of_noMutBorrow
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
      (fun P ℓ α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) P ℓ α₀ (some a) τ₀ τ w hr)) ⟨⟨?_, fun hm hb => by
      rw [show Env.consAnonList (Value.lit none ⟨false, lv⟩ :: held) Ω =
          Env.consAnon (.lit none ⟨false, lv⟩) (Env.consAnonList held Ω) from rfl,
        Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
      exact hanon hm hb, hfrozen, hanch⟩, ?_,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit,
    hhw.consAnon rfl trivial, hsel.1, hsel.2.1, hsel.2.2,
    horc.consAnonList (fun q hq => hq)
      (fun a => by simp only [Env.consAnonList, Env.hidden_consAnon, Value.hidden, List.nil_append])
      (by
        rw [show Env.consAnonList (Value.lit none ⟨false, lv⟩ :: held) Ω =
            Env.consAnon (.lit none ⟨false, lv⟩) (Env.consAnonList held Ω) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]),
    hac.consAnon rfl trivial, hp2S.consAnonList_cons rfl,
    haaS.consAnonList_cons (Value.anchorList_eq_nil_of_hidden rfl),
    Env.FrozenKillSteps2W.ofReal (hf2S.consAnon_of_noMutBorrow rfl
      fun hr => Value.NoMutOrCyclicBorrow.lit hr rfl),
    hupWfS.consAnon_of_hidden_nil rfl⟩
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
  have hvfS := hinv.varFrozen
  have hp2S := hinv.hiddenPinned2
  have haaS := hinv.anchorsAcyclic
  have hf2S := hinv.fks2
  have hkS := hinv.kitH
  have hhhS := hinv.hiddenWfHeld
  have hupWfS := hinv.upWf
  have hpin2VS := hinv.curHiddenPinned2V
  have hhpin2VS := hinv.heldHiddenPinned2V
  have hksT : Env.SimKitKS D Δ Γ (.lit none ⟨true, lv⟩ :: held) Ω :=
    Env.SimKitKS.pushPlain_kst hinv rfl
  /- The stored landing clauses (round m98I): the push keeps the frames below the current one. -/
  obtain ⟨hloT, hploT⟩ := hinv.outerPushPlain_m98I (u := .lit none ⟨true, lv⟩) rfl
  have hfvaT := Env.FksViewHidUnprot_m112D.pushNoMB_m114D (u := .lit none ⟨true, lv⟩) hinv rfl
    (Read.no_mutBorrow_of_leaf
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h))
  /- round m244B (R2 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the push -/
  have houT := Env.MembersUnexposed_m210C.pushNoHidden_m244B (u := .lit none ⟨true, lv⟩)
    hinv.outerUnexposed rfl
  /- round m354A: `outer_nf_syn` across the push -/
  have hnfT := hinv.outerNFSyn.consAnon_m354A (u := .lit none ⟨true, lv⟩)
  have hmbT := hinv.outerMbSyn.consAnon_m367B (u := .lit none ⟨true, lv⟩)
  /- round m418B: `rb_hidden_eq` across the push of a literal -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList (.lit none ⟨true, lv⟩ :: held) Ω) :=
    hinv.rbHiddenEq.consAnon .lit fun a ha => by simp [Value.hidden] at ha
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := hinv
  have hev : EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) (.lit none ⟨true, lv⟩)
      (Env.consAnonList held Ω) := EvalOp.literalValue rfl rfl rfl
  have hkT : Env.SimKitH D Δ Γ (.lit none ⟨true, lv⟩ :: held) Ω :=
    hkS.pushPlain rfl
      (fun hr => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) _ _ _ _ _ _ _ hr)
      (.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (.of_leafNode (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ h => by cases h))
  have hsel := Env.selfrefFields_pushLit (q := none) (lv := ⟨true, lv⟩) ⟨hpin, hlinks, hfks⟩
  have hhhT : Env.HeldHiddenWf (.lit none ⟨true, lv⟩ :: held) Ω :=
    hhhS.consLit rfl (by simp [Value.toBC, Literal.toBC, BC.Ty.lifetimes])
  refine ⟨Ω, .lit none ⟨true, lv⟩, hev, ?_, rfl,
    (by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Ty.substSymbolicIds])⟩
  refine Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvfS.consAnon (by simp [Call.varPayloads]))
    (hkh := hkT) (hlo := hloT) (hplo := hploT) (hhh := hhhT)
    (hks := hksT) (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hrb := hrbT) (hmb := hmbT)
    (hpin2V := hpin2VS.consAnon rfl)
    (hhpin2V := hhpin2VS.cons_of_noMutBorrow
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
      (fun P ℓ α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) P ℓ α₀ (some a) τ₀ τ w hr)) ?_
  exact ⟨⟨by simpa [Env.consAnonList] using
    wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩), fun hm hb => by
      rw [show Env.consAnonList (Value.lit none ⟨true, lv⟩ :: held) Ω =
          Env.consAnon (.lit none ⟨true, lv⟩) (Env.consAnonList held Ω) from rfl,
        Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
      exact hanon hm hb, hfrozen, hanch⟩,
    hclosed.consAnon Value.ClosedCycles.lit,
    hacyc.consAnon_noMutOrCyclicBorrow Value.NoMutOrCyclicBorrow.lit,
    hhw.consAnon rfl trivial, hsel.1, hsel.2.1, hsel.2.2,
    horc.consAnonList (fun q hq => hq)
      (fun a => by simp only [Env.consAnonList, Env.hidden_consAnon, Value.hidden, List.nil_append])
      (by
        rw [show Env.consAnonList (Value.lit none ⟨true, lv⟩ :: held) Ω =
            Env.consAnon (.lit none ⟨true, lv⟩) (Env.consAnonList held Ω) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]),
    hac.consAnon rfl trivial, hp2S.consAnonList_cons rfl,
    haaS.consAnonList_cons (Value.anchorList_eq_nil_of_hidden rfl),
    Env.FrozenKillSteps2W.ofReal (hf2S.consAnon_of_noMutBorrow rfl
      fun hr => Value.NoMutOrCyclicBorrow.lit hr rfl),
    hupWfS.consAnon_of_hidden_nil rfl⟩

theorem opLiteralValue_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) (.lit (.val lv)) Ω.toBC := by
  simpa only [OpSimHeld, Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] using
    opLiteralValue_sim_held_of_namespace (lv := lv) id hinv

theorem opMove_sim_held2_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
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
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') ∧
      Env.AnonPinned2Step Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') ∧
      (Env.SimKitP3 D Γ held Ω ∧ Env.SimKitPL D Γ held Ω →
        Env.SimKitP3 D Γ (v :: held) Ω' ∧ Env.SimKitPL D Γ (v :: held) Ω') := by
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
  have hvfS := hinv.varFrozen
  have hp2S := hinv.hiddenPinned2
  have haaS := hinv.anchorsAcyclic
  have hf2S := hinv.fks2
  have hkS := hinv.kitB
  have hhhS := hinv.hiddenWfHeld
  have hdoS := hinv.deadFormsOuter
  have hinv₀ := hinv
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_held_supported hwf hhw hclosed.tail_consAnonList hacc₀
  have hpl := place_mut_lift (held := held) hpl_base
  have hwf_v : v.WellFormed D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ true :=
    place_wellFormed_hctx (hD := hwf.declsWf) hwf.bindingsWf hclosed hpl
  have htoν : v.toBCWithSymbolicIds ν = τ := by
    simpa only [Value.toBCWithSymbolicIds, hto] using hback
  have hwτ : τ.WellFormed D Δ.toBC := by
    rw [← htoν]
    simpa only [Value.toBCWithSymbolicIds] using
      (hwf_v.weak hwf.declsWf).toBCWF.substSymbolicIds ν
  have hcompat : BC.Compat D v.toBC τ := by
    simpa only [← htoν, Value.toBCWithSymbolicIds] using hwf_v.toBC.compat_substSymbolicIds
      (BC.Ty.ClosedIn.toLCv (hwf_v.weak hwf.declsWf).toBC_closed) ν
  have hanc_v : v.AnchorsHidden := by
    cases place_envRead hpl with
    | base hl hrd =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
        exact Read.anchorsHidden hrd (BC.PathElems.bot_not_mem_toLLBCA Pi) (hhw.2.2.2 b _ hmem)
  have hmv_v : Moveable D Δ (Env.consAnonList held Ω) v :=
    toBC_moveable hwf hwf.tyVarsWf.move hclosed (place_outsideCycleContent hclosed hpl)
      (place_envRead hpl) hwf_v (Value.AllValidLifetimes.hctx_iff.mpr hal) hanc_v hto
      ((τ.isMoveable_substSymbolicIds ρ).mpr hmv)
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).2
        (Or.inr ((place_envRead hpl).hidden_subset η hη)))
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
  have hhidMoveIff : ∀ a, a ∈ (Env.consAnonList (v :: held) Ω').hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden := by
    intro a
    cases hread : place_envRead hpl with
    | base hlook hr =>
        cases hwl with
        | base hlook' hw hE =>
            have hold := Option.some.inj (hlook'.symm.trans hlook)
            subst hold
            change a ∈ (Env.consAnon v (Env.consAnonList held Ω')).hidden ↔ _
            rw [hE]
            exact Env.mem_hidden_move hlook hr hw (by simp only [Value.hidden]) a
  have hvisπ : (Env.consAnonList held Ω).VisiblePath ⟨held.length + i_l, BC.PathElems.toLLBCA Pi⟩ := by
    rw [Nat.add_comm, Env.visiblePath_consAnonList_add]
    exact Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl_base hclosed.tail_consAnonList)
      hmut hup (BC.PathElems.bot_not_mem_toLLBCA Pi)
  have hsel := Env.selfrefFields_move (place_envRead hpl) hwl hvisπ ⟨hpin, hlinks, hfks⟩
  have hstep : Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
    obtain ⟨xr, ur, hgetr, -⟩ := id hvisπ
    have hkept := hwl.anon_kept (fun w hw => by rw [hgetr] at hw; cases hw)
    intro N hN
    exact hN.push hkept.1 hkept.2 (fun a ha => (hhidMoveIff a).mp ha)
      (fun p hp => (Env.anchors_movePlace (place_envRead hpl) hwl rfl p).mpr hp)
      (Env.heldPinned_moveOut (place_envRead hpl) hwl hvisπ rfl hpin)
  have hstep2 :
      Env.AnonPinned2Step Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
    obtain ⟨xr, ur, hgetr, -⟩ := id hvisπ
    have hkept := hwl.anon_kept (fun w hw => by rw [hgetr] at hw; cases hw)
    intro N hN
    exact hN.push hkept.1 hkept.2 hhidMoveIff (Env.anchors_movePlace (place_envRead hpl) hwl rfl)
      (Env.pinned2In_moveOut hp2S.real (place_envRead hpl) hvisπ
        (fun _ _ hb => UnfoldedClean.of_wellFormed hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hb)))
        hhidMoveIff (Env.anchors_movePlace (place_envRead hpl) hwl rfl))
  have hwfT : Env.WellFormedAndLive D Δ Γ (Env.consAnonList (v :: held) Ω') :=
    wf_move_relocate hwf rfl hcompat.symm hwτ hwl
      (Env.UnfoldedPath.consAnonList (held := held) hup)
      (hmut.consAnonList (held := held)) (BC.PathElems.bot_not_mem_toLLBCA Pi)
  have hp2T := hp2S.writePush hwl
    (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ h => by cases h))
    hhidMoveIff (Env.anchors_movePlace (place_envRead hpl) hwl rfl)
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList (v :: held) Ω') :=
    hkS.movePush (place_envRead hpl) hwl hvisπ hhidMoveIff
      (Env.anchors_movePlace (place_envRead hpl) hwl rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl)
  /- The kit of the target (no bridge): the subjects of `dead_forms_outer` and `pinned_dead_forms`
     are those of the source (`Env.e2Corr_envWriteHead_cE2`: the place is overwritten by `⊥`, its
     value pushed as the held head). -/
  have hAm := Env.anchors_movePlace (place_envRead hpl) hwl rfl
  have hhead : ∃ (q : Nat) (bh : Binder) (rh : Value) (A : PathElems),
      (Env.consAnonList held Ω).bindings[q]? = some (bh, rh) ∧ Read rh A v ∧ rh.VisibleAlong A := by
    obtain ⟨xr, ur, hgetr, hvr⟩ := id hvisπ
    obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
    rw [hgetr] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact ⟨_, _, _, _, hgetr, hrd', hvr⟩
  have hcorr := Env.e2Corr_envWriteHead_cE2 (E := Env.consAnonList held Ω) (o := 0) (h' := v)
    (fun _ => rfl) rfl hwl hvisπ
    (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed)) (fun α₀ => Env.chain_congr_perm hhidMoveIff hAm α₀)
    hhead (.inr fun S ℓ α₀ τ_p_0 τ_p w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) S ℓ α₀ none τ_p_0 τ_p w)
  have hUmove : (Env.consAnonList (v :: held) Ω').upConstraints =
      (Env.consAnonList held Ω).upConstraints := by
    cases hwl with
    | base _ _ hE => simp [hE]
  have hE2 := Env.DeadFormsOuter.of_perm_w2 hdoS hhidMoveIff hAm hcorr hUmove
  have hoFm :
      (Env.consAnonList (v :: held) Ω').outFrames = (Env.consAnonList held Ω).outFrames := by
    rw [Env.outFrames_consAnonList (v :: held) Ω', ← Env.outFrames_consAnonList held Ω']
    cases hwl with
    | base _ _ hE =>
        rw [hE]
        exact Env.outFrames_update_of_lt_cur_kst _ _ _
          (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
  have hksT : Env.SimKitKS D Δ Γ (v :: held) Ω' :=
    Env.SimKitKS.of_outFramesB hinv₀ (congrArg Env.bindings hoFm) hhidMoveIff hAm (by simpa using hUmove)
  /- F‴ₕ (round m208A): the place's value is pushed as the held head, the place overwritten by a
     `⊥` leaf (`Env.fksCorr_envWriteHead_m208A`). -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList (v :: held) Ω') :=
    hinv₀.fksViewHidUnprot.of_corr_m208A hinv₀.hiddenPinned hinv₀.hiddenWf hhidMoveIff hAm
      (Env.fksCorr_envWriteHead_m208A (E := Env.consAnonList held Ω) (o := 0) (h' := v)
        (fun _ => rfl) hwl hvisπ (fun α₀ => Env.chain_congr_perm hhidMoveIff hAm α₀) (.inl hhead)
        (.inr fun S ℓ α₀ a τ_p_0 τ_p w h => absurd h (Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by cases h) S ℓ α₀ (some a) τ_p_0 τ_p w)))
      hUmove
  /- **Old-clause twin** (round m98I; plan item C of `reports/bc3-wC-m79.md`): the old landing kits
     (`loans_landed`, `promise_landed` with their held clauses) transported from the source to the
     target, as an explicit hypothesis → conclusion transport (no bridge), for the call-argument path
     where the caller's current frame is about to become an outer frame. -/
  have hcarry : Env.SimKitP3 D Γ held Ω ∧ Env.SimKitPL D Γ held Ω →
      Env.SimKitP3 D Γ (v :: held) Ω' ∧ Env.SimKitPL D Γ (v :: held) Ω' := by
    rintro ⟨hp3₀, hpl₀⟩
    /- `held_loans_landed` of the moved value: `loans_landed` at the source binding, transferred
       along the mutable, unfolded place path (`Value.LandedAt.ofMutRead`). -/
    have hhlT : Env.HeldLoansLanded D (v :: held) Ω' := by
      refine hp3₀.heldLoansLanded.push_landed hhidMoveIff (fun p hp => (hAm p).mpr hp)
        fun P a hl ha => ?_
      obtain ⟨xr, ur, hgetr, -⟩ := id hvisπ
      obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
      rw [hgetr] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      have hlk : (Env.consAnonList held Ω).lookup (held.length + i_l) = some ur := by
        simp only [Env.lookup]
        rw [hgetr]
        rfl
      exact Value.LandedAt.ofMutRead (hmut.consAnonList (held := held) ur hlk)
        (hup.consAnonList (held := held) ur hlk) (BC.PathElems.bot_not_mem_toLLBCA Pi)
        (hp3₀.loansLanded _ _ _ _ _ hgetr (hl.append hrd') (.inl ha))
    /- The landing and promise kits (round m13): the place is overwritten by a `⊥` leaf
       (`Env.LoansLanded.writeLeafEnv_tuD`, `Env.PromiseLandedInv.writeLeafEnv_pk`); the moved value's
       borrows are the source binding's along the mutable place path (`Value.MutDescentPk`). -/
    have hcurπ := Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed)
    have hbotMB : ∀ S ℓ α₀ α τ_p_0 τ_p w,
        ¬ Read (Value.bot none τ) S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h)
    have hbotL : ∀ X a, ¬ (Value.bot none τ).LandSubjectAt X a := by
      intro X a h
      obtain ⟨n, hn, hl⟩ := Value.LandSubjectAt.split_tuD h
      cases X with
      | cons e X =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hn
          cases e with
          | _ => simp [Value.childAt] at hc
      | nil =>
          obtain rfl := Read.det hn (.base rfl rfl)
          rcases hl with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) |
              ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) |
            (⟨_, _, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, hr⟩) <;>
            cases Read.det hr (.base rfl rfl)
    have hbotH : ¬ (Value.bot none τ).HoldsLiveRes := by simp [Value.HoldsLiveRes]
    have hllT : Env.LoansLanded D Γ (Env.consAnonList (v :: held) Ω') :=
      Env.LoansLanded.writeLeafEnvNH_m13 (u := v) hp3₀.loansLanded (place_envRead hpl) hwl hcurπ
        hbotL hbotH hhidMoveIff hAm
    have hplInvT : Env.PromiseLandedInv D Γ (Env.consAnonList (v :: held) Ω') :=
      Env.PromiseLandedInv.writeLeafEnvNH_m13 (u := v) hpl₀.promiseLanded (place_envRead hpl) hwl
        hcurπ hbotH hbotMB (fun X a h => absurd h (hbotL X a)) hhidMoveIff hAm
    have hCm : ∀ a, Env.chain (Env.consAnonList held Ω) a ⊆
        Env.chain (Env.consAnonList (v :: held) Ω') a := fun a =>
      (Env.chain_congr_perm hhidMoveIff hAm a).symm.subset
    have hhplT : Env.HeldPromiseLanded D (v :: held) Ω' := by
      intro k u S ℓ α₀ α' τ0 τ' w X a hk hr hsub hexp hl ha
      have hsub' : α₀ ∈ (Env.consAnonList held Ω).hidden ∨
          ∃ b, α' = some b ∧ b ∈ (Env.consAnonList held Ω).hidden := by
        rcases hsub with hh | ⟨b, hb, hbh⟩
        · exact .inl ((hhidMoveIff _).mp hh)
        · exact .inr ⟨b, hb, (hhidMoveIff _).mp hbh⟩
      cases k with
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          exact (hpl₀.heldPromiseLanded k u S ℓ α₀ α' τ0 τ' w X a hk hr hsub' hexp hl
            ((hhidMoveIff a).mp ha)).of_chain (hCm a)
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          obtain ⟨xr, ur, hgetr, -⟩ := id hvisπ
          obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
          rw [hgetr] at hb'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          have hlk : (Env.consAnonList held Ω).lookup (held.length + i_l) = some ur := by
            simp only [Env.lookup]
            rw [hgetr]
            rfl
          have hd : Value.MutDescentPk D ur _ v := Value.MutDescentPk.ofMutRead
            (hmut.consAnonList (held := held) ur hlk) (hup.consAnonList (held := held) ur hlk)
            (BC.PathElems.bot_not_mem_toLLBCA Pi)
          have hP := hpl₀.promiseLanded _ xr ur _ ℓ α₀ α' τ0 τ' w X a hgetr (hrd'.append hr)
            (.inl hsub') (hexp.ofDescent_pk hd) hl (.inl ((hhidMoveIff a).mp ha))
          exact (hP.ofDescent_pk hd).of_chain (hCm a)
    exact ⟨⟨hllT, hhlT⟩, ⟨hplInvT, hhplT⟩⟩
  /- The stored landing clauses (round m98I): the move writes in the current frame and pushes the
     moved value; the frames below are untouched, hidden lifetimes and anchor pairs are kept. -/
  obtain ⟨hloT, hploT⟩ := hinv₀.outerShift_m98I (held' := v :: held) (Ω' := Ω')
    (Env.shift_of_outFrames_m98I (congrArg Env.bindings hoFm)) hhidMoveIff
    (fun p hp => (hAm p).mpr hp)
  /- `outer_unexposed` (round m248B, R2 of `reports/bc3-wI-m238.md`): the move writes in the
     current frame and pushes the moved value; frames below and anchor pairs kept. -/
  have houT : Env.MembersUnexposed_m210C D Γ (Env.consAnonList (v :: held) Ω') :=
    hinv₀.outerUnexposed.of_outFrames_anchors_m244B hoFm subset_rfl subset_rfl hAm
  /- round m354A: `outer_nf_syn` likewise (frames below, hidden lifetimes and anchor pairs kept) -/
  have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList (v :: held) Ω') :=
    hinv₀.outerNFSyn.of_outFramesIff_m354A hoFm subset_rfl hhidMoveIff hAm
  have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList (v :: held) Ω') :=
    hinv₀.outerMbSyn.of_outFramesIff_m367B hoFm subset_rfl hhidMoveIff hAm
  /- round m418B: `rb_hidden_eq` across the move (the moved value is pushed, `⊥` written) -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList (v :: held) Ω') :=
    hinv₀.rbHiddenEq.movePush (place_envRead hpl) hwl .botNone fun a ha => (hhidMoveIff a).mp ha
  refine ⟨Ω', v,
    EvalOp.move rfl hpl hmv_v hcompat hwl, ?_, ?_, htoν, hstep, hstep2, hcarry⟩
  · refine Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := (hvfS.write hwl (BC.PathElems.var_not_mem_toLLBCA _) (by simp [Call.varPayloads])).consAnon (fun w hw => hvfS.read (place_envRead hpl) w hw)) (hk := hkT)
      (hks := hksT) (hlo := hloT) (hplo := hploT) (hfva := hfvaT) (hou := houT)
      (hnf := hnfT)
      (hrb := hrbT) (hmb := hmbT)
      (hpin2V := hinv₀.curHiddenPinned2V.writePush hwl
        (Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by cases h))
        hhidMoveIff hAm)
      (hhpin2V := hinv₀.heldHiddenPinned2V.cons hhidMoveIff hAm
        (Env.pinned2VIn_moveOut hinv₀.curHiddenPinned2V (place_envRead hpl) hvisπ
          (Nat.not_le_of_lt (Env.lt_curFrame_length_of_findVarPos
            (Place.findVarPos_of_closed hpl hclosed)))
          (fun x root hb => UnfoldedClean.of_wellFormed hwf.declsWf
            (hwf.bindingsWf _ (List.mem_of_getElem? hb)))
          hhidMoveIff hAm))
      (hkh := ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, .of_deadFormsOuter hE2⟩)
      (hhh := hhhS.push (fun a ha => (hhidMoveIff a).mp ha)
        (Env.heldHiddenFree_of_contract hhw hacc₀ (hto ▸ subset_rfl))) ⟨⟨hwfT,
      fun hm hb => by
        rw [show Env.consAnonList (v :: held) Ω' = Env.consAnon v (Env.consAnonList held Ω')
            from rfl, (Env.hctx_movePlace Γ (place_envRead hpl) hwl rfl)]
        exact (hanon.write_place hpl_base hclosed.tail_consAnonList hwl_base) hm hb,
      (hfrozen.stored.consAnonList
        (fun q hq => by rwa [Env.outFrames_write_place hpl_base hclosed.tail_consAnonList hwl_base]
          at hq)).toOuterFrozen (Env.hctx_frozen_le_of_eq
            (Env.hctx_movePlace Γ (place_envRead hpl) hwl rfl)), (hanch.stored.consAnonList
        (fun q hq => by rwa [Env.outFrames_write_place hpl_base hclosed.tail_consAnonList hwl_base]
          at hq)).toStored (Env.hctx_frozen_le_of_eq
            (Env.hctx_movePlace Γ (place_envRead hpl) hwl rfl))⟩, ?_,
      hacyc.move_relocate (hmut.consAnonList (held := held)) hwl,
      hhw.writePlace_selfref (place_envRead hpl) (hpl.cycleFreePath hclosed)
        (BC.PathElems.bot_not_mem_toLLBCA Pi) hwl (by simp only [Value.hidden, List.nil_append, List.Perm.refl])
        (fun h => ⟨trivial, h⟩) (by simp [Value.toBC, BC.Ty.lifetimes]),
      hsel.1, hsel.2.1, hsel.2.2,
      horc.consAnonList (fun q hq => by
        rwa [Env.outFrames_write_place hpl_base hclosed.tail_consAnonList hwl_base] at hq)
        hhidMoveIff
        (by
          rw [show Env.consAnonList (v :: held) Ω' = Env.consAnon v (Env.consAnonList held Ω')
              from rfl, (Env.hctx_movePlace Γ (place_envRead hpl) hwl rfl)]),
      Env.AnchorsContained.moveOut hac (place_envRead hpl) hwl trivial (fun _ => trivial)
        hhidMoveIff,
      hp2T,
      haaS.of_subset fun p hp => (Env.anchors_movePlace (place_envRead hpl) hwl rfl p).mp hp,
      Env.FrozenKillSteps2W.ofReal (hf2S.move (place_envRead hpl) hwl hvisπ hpin),
      hinv₀.upWf.congr hUmove.subset (fun a ha => (hhidMoveIff a).mpr ha)
        (fun p hp => (hAm p).mp hp) (fun x w hb β hβ => by
          rw [Env.consAnonList_cons, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · cases hwl with
            | @base v₀ v₁' hlk hW hΩ =>
                rw [hΩ] at hb
                cases hgb : (Env.consAnonList held Ω).bindings[held.length + i_l]? with
                | none =>
                    simp only [Env.lookup, hgb] at hlk
                    cases hlk
                | some q =>
                    cases q with
                    | mk b₁ v₁ =>
                        rw [Env.bindings_update _ _ _ hgb] at hb
                        rcases List.mem_or_eq_of_mem_set hb with hm | hq
                        · exact ⟨x, w, hm, hβ⟩
                        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
                          have hv₁ : v₁ = v₀ := by
                            simp only [Env.lookup, hgb, Option.map_some] at hlk
                            exact Option.some.inj hlk
                          rcases Finset.mem_union.mp (hW.toBC_lifetimes_subset hβ) with h1 | h2
                          · exact ⟨x, v₁, List.mem_of_getElem? hgb, hv₁ ▸ h1⟩
                          · simp [Value.toBC, BC.Ty.lifetimes] at h2)⟩
    exact Env.ClosedCycles.movePlace hclosed hpl hwl
      (Value.ClosedCycles.bot (by simp))
  · change Ω'.toBC.substSymbolicIds ν = Ω_r'
    have hto_env₀ : Ω'.toBC = Ω_r'.substSymbolicIds ρ := by
      simpa using hto_env
    rw [hto_env₀, henvBack]


/-- `opMove_sim_held2_of_namespace` without clause 2 (P33) of the held values. -/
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
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  obtain ⟨Ω', v, he, hi, hb, ht, hs, -⟩ := opMove_sim_held2_of_namespace hinj hinv hacc hmv hwr
  exact ⟨Ω', v, he, hi, hb, ht, hs⟩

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
  obtain ⟨Ω', v, he, hi, hb, ht, -⟩ :=
    opMove_sim_held_of_namespace Function.injective_id hinv haccν hmv hwrν
  exact ⟨Ω', v, he, hi, by simpa only [Env.toBCWithSymbolicIds_id] using hb,
    by simpa only [Value.toBCWithSymbolicIds_id] using ht⟩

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
  | pinnedMutBorrow hu _ _ => simp at hu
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
    (hwt : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hal : Value.AllValidLifetimes (Env.hctx Γ Ω)
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hmatch : ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime)
      (v_l : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧
      BC.LftLe (Env.hctx Γ Ω) (some α₀) β ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ₀) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.shrBorrow ℓ α₀ τ₀ α τ) Ω) := by
  let head := Value.shrBorrow ℓ α₀ τ₀ α τ
  have backNotHead : ∀ {π r}, r ≠ head →
      EnvRead (Env.consAnon head Ω) π r → ∃ ρ, EnvRead Ω ρ r := by
    intro π r hn hr
    rcases consAnon_shrBorrow_read hr with hzero | ⟨ρ, _, hs⟩
    · exact (hn (read_shrBorrow_self rfl hzero.2)).elim
    · exact ⟨ρ, hs⟩
  have hreserved : (Env.consAnon head Ω).ReservedPairs D Δ (Env.hctx Γ Ω) := by
    apply hwf.toWellFormed.reservedPairs_hctx.relocate
    · intro π v hid hr
      rcases consAnon_shrBorrow_read hr with hzero | ⟨ρ, hp, hsource⟩
      · have he := read_shrBorrow_self rfl hzero.2
        rw [he] at hid
        simp [Value.loanId, Value.mutBorrowId] at hid
      · exact ⟨ρ, hsource⟩
    · intro π v hid hr
      exact ⟨⟨π.pos + 1, π.projs⟩, (consAnon_envRead_succ (v := head)).mpr hr⟩
  have hhid := (by rw [Env.hidden_consAnon]; rfl : (Env.consAnon (Value.shrBorrow ℓ α₀ τ₀ α τ) Ω).hidden = Ω.hidden)
  have hW : Env.hctx Γ (Env.consAnon (Value.shrBorrow ℓ α₀ τ₀ α τ) Ω) = Env.hctx Γ Ω :=
    Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := by rw [hW]; exact hreserved.rlToRb
    rbToRlH := by rw [hW]; exact hreserved.rbToRl
    crlToCrbH := by rw [hW]; exact hreserved.crlToCrb
    crbToCrlH := by rw [hW]; exact hreserved.crbToCrl
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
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
  · rw [hW]
    intro binding hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwt
    · exact hwf.bindingsWf binding hmem
  · rw [hW]
    intro π_l vis k α_l₀ α_l τ_f τs hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_l
      obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
          hborrow, hrelated⟩ :=
        hwf.mlToMbH hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩,
        α_b₀, α_b, τ_p_0, τ_p, v_cur,
        hborrow.imp (consAnon_envRead_succ (v := head)).mpr
          (Exists.imp fun _ h => (consAnon_envRead_succ (v := head)).mpr h),
        hrelated⟩
  · rw [hW]
    intro π_b k α_b₀ α_b τ_p_0 τ_p v_cur hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_b
      obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
          hloan, hrelated⟩ :=
        hwf.mbToMlH hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
        vis, α_l₀, α_l, τ_f, τs,
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hrelated⟩
  · rw [hW]
    intro π_l vis k A α τ_f τs hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_l
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ :=
        hwf.cmlToCmbH hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
        (consAnon_envRead_succ (v := head)).mpr hborrow, htype⟩
  · rw [hW]
    intro π_b k A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · exact absurd (read_shrBorrow_self rfl hzero.2) (by simp)
    · subst π_b
      obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ :=
        hwf.cmbToCmlH hsource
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
  · rw [hW]
    intro π_b k β₀ σ₀ β σ hread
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
      | pinnedMutBorrow hv _ _ => simp at hv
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
        hwf.sbToSlH hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, visL, γ, v_l,
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hle, hshared⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro binding hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact Value.AllValidLifetimes.hctx_iff.mp hal
    · exact Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive binding hmem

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
      | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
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
  | adt _ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv'
      intro Q vis ℓ A α τ_f τs hread
      cases hread with
      | base _ hv => simp at hv
      | @fieldAdt _ _ υ_f _ _ _ _ _ υs' _ _ _ f _ _ hv hlookup hQ hinner =>
          injection hv with _ _ _ _ _ hυs
          subst hυs
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          exact ih f (by omega) (by rw [← hget] at hinner; exact hinner)
      | _ => simp only [reduceCtorEq] at *
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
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
        | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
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
    | adt hv ho hl hc _ _ _ _ _ _ _ ih =>
        subst ho
        intro Q ℓ A β₀ β f₀ f p ts hr
        cases hr with
        | fieldAdt hv hg hp hi =>
            cases hv
            obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
            exact ih _ (by omega) (he ▸ hi)
        | base hp he => cases he
        | _ => simp only [reduceCtorEq] at *
    | adtVariants hv ho hl hc _ _ _ _ _ _ _ _ _ _ ih =>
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

private theorem Values.hidden_nil_of_get :
    ∀ {vs : List Value}, (∀ i (hi : i < vs.length), vs[i].hidden = []) →
      Values.hidden vs = []
  | [], _ => rfl
  | v :: vs, h => by
      simp only [Values.hidden]
      have h0 : v.hidden = [] := h 0 (by simp)
      rw [h0, Values.hidden_nil_of_get fun i hi => h (i + 1) (by simpa using hi)]
      rfl

/-- A copy has no hidden lifetimes: `Copy-Adt` produces values with `[]` and `∅`. -/
theorem Copy.hidden_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.hidden = [] := by
  induction h with
  | var _ hv' _ _ ih => subst hv'; simpa only [Value.hidden] using ih
  | lit _ hv' => subst hv'; rfl
  | literalValue _ hv' _ => subst hv'; rfl
  | shrBorrow _ hv' _ _ => subst hv'; rfl
  | tuple _ hv' hlen _ ih =>
      subst hv'
      exact Values.hidden_nil_of_get fun i hi => ih i (by omega)
  | adt _ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv'
      simp only [Value.hidden, List.nil_append]
      exact Values.hidden_nil_of_get fun i hi => ih i (by omega)
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      exact Values.hidden_nil_of_get fun i hi => ih i (by omega)
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih | variantsSkip _ _ ih => exact ih
  | symbolicElim _ hv' _ _ => subst hv'; rfl
  | ifThenElse _ hv' _ _ _ ih => subst hv'; simpa only [Value.hidden] using ih
  | fnPtr _ hv' _ _ _ => subst hv'; rfl

/-- Round m418B: **a copy holds no reserved borrow**, so it has the value-level form of
    `rb_hidden_eq` for any list. -/
theorem Copy.rbEqOn_m418B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {H : List Lifetime}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.RbEqOn H := by
  induction h with
  | var _ hv' _ _ ih =>
      subst hv'
      refine .of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => ?_
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at he
          subst he
          exact ih
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  | lit _ hv' | literalValue _ hv' _ => subst hv'; exact .lit
  | shrBorrow _ hv' _ _ =>
      subst hv'
      exact .leafNo (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | tuple _ hv' hlen _ ih =>
      subst hv'
      refine .of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
          exact ih i (by omega)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he
  | adt _ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv'
      refine .of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
          exact ih i (by omega)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      refine .of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
          exact ih i (by omega)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih | variantsSkip _ _ ih => exact ih
  | symbolicElim _ hv' _ _ => subst hv'; exact .lit
  | ifThenElse _ hv' _ _ _ ih => subst hv'; exact ih.ite
  | fnPtr _ hv' _ _ _ =>
      subst hv'
      exact .leafNo (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        fun _ _ _ _ _ _ _ _ _ _ he => by cases he

/-- A copy has no fold anchor: `Copy-Adt` produces values with `∅`. -/
theorem Copy.anchorsHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.AnchorsHidden := by
  induction h with
  | var _ hv' _ _ ih => subst hv'; exact ih
  | lit _ hv' => subst hv'; trivial
  | literalValue _ hv' _ => subst hv'; trivial
  | shrBorrow _ hv' _ _ => subst hv'; trivial
  | tuple _ hv' hlen _ ih =>
      subst hv'
      exact Values.AnchorsHidden.of_get fun i hi => ih i (by omega)
  | adt _ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv'
      exact ⟨rfl, Values.AnchorsHidden.of_get fun i hi => ih i (by omega)⟩
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      exact Values.AnchorsHidden.of_get fun i hi => ih i (by omega)
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih | variantsSkip _ _ ih => exact ih
  | symbolicElim _ hv' _ _ => subst hv'; trivial
  | ifThenElse _ hv' _ _ _ ih => subst hv'; exact ih
  | fnPtr _ hv' _ _ _ => subst hv'; trivial

/-- A copy contains no container: it has contained fold anchors in every context. -/
theorem Copy.anchorsContained {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') (K : LftCtx) : v'.AnchorsContained K := by
  induction h with
  | var _ hv' _ _ ih => subst hv'; exact ih
  | lit _ hv' => subst hv'; trivial
  | literalValue _ hv' _ => subst hv'; trivial
  | shrBorrow _ hv' _ _ => subst hv'; trivial
  | tuple _ hv' hlen _ ih =>
      subst hv'
      exact Values.AnchorsContained.of_get fun i hi => ih i (by omega)
  | adt _ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv'
      exact Values.AnchorsContained.of_get fun i hi => ih i (by omega)
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      exact Values.AnchorsContained.of_get fun i hi => ih i (by omega)
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih | variantsSkip _ _ ih => exact ih
  | symbolicElim _ hv' _ _ => subst hv'; trivial
  | ifThenElse _ hv' _ _ _ ih => subst hv'; exact ih
  | fnPtr _ hv' _ _ _ => subst hv'; trivial

/-- `Op-Copy` keeps `hidden_pinned` of the held prefix: the copy's initial lifetimes are in its
    BC view (`Copy.initLfts_subset_toBC`), which BC's copy takes from a view of a named binding. -/
theorem EvalOp.copy_anonPinnedStep {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω Ω' : Env} {p : BC.Place} {v : Value} {τ τ'' : BC.Ty} {π : BC.Path}
    (he : EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) v (Env.consAnonList held Ω'))
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut τ π) (hcp : BC.Copy D Δ.toBC τ τ'')
    (hto : v.toBC = τ'') :
    Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  cases he with
  | copy _ _ hcopy hE =>
      intro N hN
      change Env.AnonPinnedAbove Γ N (Env.consAnon v (Env.consAnonList held Ω'))
      rw [hE]
      refine hN.push_same (Γ := Γ) hcopy.hidden_nil (fun u hu a ha hm => ?_)
      simp only [List.mem_singleton] at hu
      subst hu
      have hτ : a ∈ τ.lifetimes :=
        BC.Copy.lifetimes_subset hcp (hto ▸ hcopy.initLfts_subset_toBC ha)
      have hm' : a ∈ (Env.consAnonList held Ω).hidden := by
        change a ∈ (Env.consAnon u (Env.consAnonList held Ω)).hidden at hm
        rwa [Env.hidden_consAnon, hcopy.hidden_nil, List.nil_append] at hm
      exact (BC.EnvAccess.not_mem_hidden hhw hacc a hτ hm').elim
  | move hop | lit hop | literalValue hop | tuple hop | cons hop => cases hop

/-- Literals carry no initial lifetime. -/
theorem EvalOp.lit_anonPinnedStep {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω Ω' : Env} {lv : BC.Literal.Val} {v : Value}
    (he : EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v (Env.consAnonList held Ω')) :
    Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  cases he with
  | lit _ hv hE | literalValue _ hv hE =>
      subst hv
      intro N hN
      change Env.AnonPinnedAbove Γ N (Env.consAnon _ (Env.consAnonList held Ω'))
      rw [hE]
      exact hN.push_same (Γ := Γ) rfl (fun u hu a ha _ => by
        simp only [List.mem_singleton] at hu
        subst hu
        simp [Value.initLfts] at ha)
  | move hop | copy hop | tuple hop | cons hop => cases hop

/-- A value without mutable or cyclic borrow (a copy, a literal) carries no mutable borrow. -/
theorem Value.NoMutOrCyclicBorrow.noMB {v : Value} (h : v.NoMutOrCyclicBorrow) :
    ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
  fun _ ℓ _ _ _ _ w hr => h (ℓ := ℓ) (w_c := w) hr (by simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])

/-- `Op-Copy` keeps clause 2 (P33) of the held prefix: a copy holds no mutable borrow. -/
theorem EvalOp.copy_anonPinned2Step {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (he : EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) v (Env.consAnonList held Ω')) :
    Env.AnonPinned2Step Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  cases he with
  | copy _ _ hcopy hE =>
      intro N hN
      change Env.AnonPinned2Above Γ N (Env.consAnon v (Env.consAnonList held Ω'))
      rw [hE]
      exact hN.push_same hcopy.hidden_nil (.of_noMB (Value.NoMutOrCyclicBorrow.noMB hcopy.noMutOrCyclicBorrow))
  | move hop | lit hop | literalValue hop | tuple hop | cons hop => cases hop

/-- Literals hold no mutable borrow. -/
theorem EvalOp.lit_anonPinned2Step {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω Ω' : Env} {lv : BC.Literal.Val} {v : Value}
    (he : EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v (Env.consAnonList held Ω')) :
    Env.AnonPinned2Step Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  cases he with
  | lit _ hv hE | literalValue _ hv hE =>
      subst hv
      intro N hN
      change Env.AnonPinned2Above Γ N (Env.consAnon _ (Env.consAnonList held Ω'))
      rw [hE]
      exact hN.push_same rfl (.of_noMB (Value.NoMutOrCyclicBorrow.noMB Value.NoMutOrCyclicBorrow.lit))
  | move hop | copy hop | tuple hop | cons hop => cases hop

/-- Pushing copies keeps the hidden lifetimes of the environment. -/
theorem Env.hidden_consAnonList_copies {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {outs : List Value} {Ω : Env}
    (hcopy : ∀ j (hj : j < outs.length), ∃ u, Copy D Δ Γ u outs[j]) :
    (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden := by
  rw [Env.hidden_consAnonList]
  have hnil : outs.reverse.flatMap Value.hidden = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun w hw => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
    obtain ⟨u, hu⟩ := hcopy j hj
    exact hu.hidden_nil
  rw [hnil, List.nil_append]

/-- Folding the operand stack `vs` into one value `w` with the hidden lifetimes of `vs` permutes
    the hidden lifetimes of the environment. -/
theorem Env.hidden_consAnon_stack_perm {Ω : Env} {vs : List Value} {w : Value}
    (hhid : w.hidden = Values.hidden vs) :
    (Env.consAnon w Ω).hidden.Perm (Env.consAnonList vs.reverse Ω).hidden := by
  rw [Env.hidden_consAnon, Env.hidden_consAnonList, hhid, Values.hidden_eq_flatMap]
  exact ((List.reverse_perm vs).symm.flatMap_right Value.hidden).append_right _

/-- Folding the operand stack `vs` into one anonymous value `w` with the hidden lifetimes of
    `vs` keeps `hidden_wf`. -/
theorem Env.HiddenWf.consAnon_stack {Γ : LftCtx} {Ω : Env} {vs : List Value} {w : Value}
    (h : Env.HiddenWf Γ (Env.consAnonList vs.reverse Ω))
    (hhid : w.hidden = Values.hidden vs)
    (hanc : Values.AnchorsHidden vs → w.AnchorsHidden) :
    Env.HiddenWf Γ (Env.consAnon w Ω) := by
  have hperm := Env.hidden_consAnon_stack_perm (Ω := Ω) hhid
  have hfin : (Env.consAnon w Ω).hidden.toFinset =
      (Env.consAnonList vs.reverse Ω).hidden.toFinset :=
    Finset.ext fun a => by simp only [List.mem_toFinset, hperm.mem_iff]
  obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := h
  refine ⟨hperm.nodup_iff.mpr hnd, hfin ▸ hdisj, ?_, ?_⟩
  · intro x u hu
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
      false_and, false_or] at hu
    rw [hfin]
    exact hnamed x u (by rw [consAnonList_bindings]; exact List.mem_append_right _ hu)
  · intro b u hu
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq] at hu
    rcases hu with ⟨-, rfl⟩ | hu
    · refine hanc (Values.AnchorsHidden.of_get fun k hk => hanchors .anon vs[k] ?_)
      rw [consAnonList_bindings]
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨vs[k], List.mem_reverse.mpr (List.getElem_mem hk), rfl⟩)
    · exact hanchors b u (by rw [consAnonList_bindings]; exact List.mem_append_right _ hu)

/-- Folding the operand stack into one value keeps the frozen outer frames: the outer
    frames are untouched. -/
theorem Env.OuterFramesFrozen.consAnon_stack {Γ : LftCtx} {Ω : Env} {vs : List Value}
    {w : Value} (h : Env.OuterFramesFrozen Γ (Env.consAnonList vs.reverse Ω)) :
    Env.OuterFramesFrozen Γ (Env.consAnon w Ω) := by
  refine h.of_outFrames (fun q hq => ?_)
  rw [Env.outFrames_consAnonList]
  rwa [show (Env.consAnon w Ω).outFrames = Ω.outFrames from Env.outFrames_consAnonList [w] Ω]
    at hq

def Value.ExactCopyResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Ty) : Prop :=
  ∃ target : Value,
    Copy D Δ (Env.hctx Γ Ω) source target ∧
    target.toBC = targetTy ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

def Value.ExactCopyFrozenResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Ty) : Prop :=
  ∃ target : Value,
    Copy D Δ (Env.hctx Γ Ω) source target ∧
    target.toBC = targetTy ∧
    (source.Frozen (Env.hctx Γ Ω) → target.Frozen (Env.hctx Γ Ω)) ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

/-- The result of copying `source` through its shared view `viewTy`: in every context freezing at
    least the lifetimes frozen in `Γ`, the copy is frozen as soon as the source is and the view is
    deep frozen; and the payloads of the variable wrappers of the copy are frozen in `Γ` as soon as
    those of the source are. -/
def Value.SharedCopyFrozenResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (viewTy targetTy : BC.Ty) : Prop :=
  ∃ target : Value,
    Copy D Δ (Env.hctx Γ Ω) source target ∧
    target.toBC = targetTy ∧
    ((∀ G : LftCtx, Γ.frozen ⊆ G.frozen → source.Frozen G → BCValueAllFrozenDeep G viewTy →
      target.Frozen G) ∧
      ((∀ w ∈ Call.varPayloads source, w.Frozen Γ) →
        ∀ w ∈ Call.varPayloads target, w.Frozen Γ)) ∧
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
      refine .variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl) hWlen hlenV.symm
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
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          exact absurd hfrozen.1 (by simp [BC.LftFrozenOpt])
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
              obtain ⟨lfts, θ₀, he, hlfts, htypes, -⟩ := hfrozen.2 rfl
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
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hlenV, hfl, hcompat⟩, hυs⟩ :=
        BC.Ty.WellFormedL.variants_iff.mp hw
      have hcls := BC.Variants.LC_iff.mp hcl.2
      refine ⟨BC.Ty.WellFormedL.variants_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, by omega,
        ?_, ?_⟩, ?_⟩,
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
    (hwt : (Value.ifThenElse s b inner τ_i_0 τ).WellFormed D Δ
      (Env.hctx Γ (Env.consAnon inner Ω)) ∅)
    (hal : (Value.ifThenElse s b inner τ_i_0 τ).AllValidLifetimes
      (Env.hctx Γ (Env.consAnon inner Ω)))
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
  have pairs : (Env.consAnon (.ifThenElse s b inner τ_i_0 τ) Ω).ReservedPairs D Δ
      (Env.hctx Γ (Env.consAnon inner Ω)) := by
    apply hwf.toWellFormed.reservedPairs_hctx.relocate
    · intro π v ho hr
      obtain ⟨ρ, _, hs⟩ := back (by
        rintro rfl
        simp [Value.loanId, Value.mutBorrowId] at ho) hr
      exact ⟨ρ, hs⟩
    · intro π v ho hr
      exact ⟨shift π, up hr⟩
  have hhid := (by simp only [Env.hidden_consAnon, Value.hidden] : (Env.consAnon (Value.ifThenElse s b inner τ_i_0 τ) Ω).hidden = (Env.consAnon inner Ω).hidden)
  have hW : Env.hctx Γ (Env.consAnon (Value.ifThenElse s b inner τ_i_0 τ) Ω) =
      Env.hctx Γ (Env.consAnon inner Ω) :=
    id (Env.hctx_eq_of_folds_mem fun f => by
      simp [Env.folds_consAnon, Value.folds])
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := by rw [hW]; exact pairs.rlToRb
    rbToRlH := by rw [hW]; exact pairs.rbToRl
    crlToCrbH := by rw [hW]; exact pairs.crlToCrb
    crbToCrlH := by rw [hW]; exact pairs.crbToCrl
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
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
  · rw [hW]
    intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ifThenElse s b inner τ_i_0 τ) :: Ω.bindings from hp)
      with rfl | hp
    · exact hwt
    · exact hwf.bindingsWf p (List.mem_cons_of_mem _ hp)
  · rw [hW]
    intro π vis ℓ α₀ α f ts hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_b, β₀, β, p₀, p, c, hb, hrel⟩ := hwf.mlToMbH hs
    exact ⟨shift π_b, β₀, β, p₀, p, c, hb.imp up (Exists.imp fun _ h => up h), hrel⟩
  · rw [hW]
    intro π ℓ α₀ α p₀ p c hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_l, vis, β₀, β, f, ts, hl, hrel⟩ := hwf.mbToMlH hs
    exact ⟨shift π_l, vis, β₀, β, f, ts, up hl, hrel⟩
  · rw [hW]
    intro π vis ℓ A α f ts hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_b, β, p₀, p, c₀, c, v, hb, ht⟩ := hwf.cmlToCmbH hs
    exact ⟨shift π_b, β, p₀, p, c₀, c, v, up hb, ht⟩
  · rw [hW]
    intro π ℓ A β p₀ p c₀ c v hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := hwf.cmbToCmlH hs
    exact ⟨shift π_l, vis, α, f, ts, up hl, ht⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨ρ, rfl, hs⟩ := back (by rintro rfl; simp [Value.loanId] at hid) hr
    obtain ⟨ρ', rfl, hs'⟩ := back (by rintro rfl; simp [Value.loanId] at hid') hr'
    exact congrArg shift (hwf.loanUnique hs hs' hid hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨ρ, rfl, hs⟩ := back (by rintro rfl; simp [Value.mutBorrowId] at hid) hr
    obtain ⟨ρ', rfl, hs'⟩ := back (by rintro rfl; simp [Value.mutBorrowId] at hid') hr'
    exact congrArg shift (hwf.borrowUnique hs hs' hid hid')
  · rw [hW]
    intro π ℓ α₀ τ₀ α τ_b hr
    obtain ⟨ρ, _, hs⟩ := back (by simp) hr
    obtain ⟨π_l, vis, β, v_l, hl, hle, ht⟩ := hwf.sbToSlH hs
    exact ⟨shift π_l, vis, β, v_l, up hl, hle, ht⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro p hp
    rcases List.mem_cons.mp (show p ∈ (.anon, Value.ifThenElse s b inner τ_i_0 τ) :: Ω.bindings from hp)
      with rfl | hp
    · exact Value.AllValidLifetimes.hctx_iff.mp hal
    · exact Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive p (List.mem_cons_of_mem _ hp)

private theorem shared_scalar_view {Δ : TyVarCtx} {Γ : LftCtx}
    {lv : Literal} {ty : BC.Literal.Ty}
    (h : SharedSubtypeVT D Δ Γ (.lit none lv) (.lit ty)) :
    ty = .val lv.lit ∨ ty = lv.lit.ty := by
  cases h with
  | lit hv ht hs => cases hv; cases ht; exact hs.literal_view
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | folded hv | shrLoanLeft hv
  | deadMutBorrowEnter hv | deadShrBorrowEnter hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | fnPtr hv | variants hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht
  | resLoanDeadRight ht | resBorrowRight ht => cases ht


/-- The variable payloads of a list copied elementwise stay frozen. -/
private theorem varPayloads_flatMap_frozen_of_get {Γ : LftCtx} {vs outs : List Value}
    (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hjOut : j < outs.length),
      (∀ w ∈ Call.varPayloads vs[j], w.Frozen Γ) →
        ∀ w ∈ Call.varPayloads (outs.get ⟨j, hjOut⟩), w.Frozen Γ)
    (hvs : ∀ w ∈ vs.flatMap Call.varPayloads, w.Frozen Γ) :
    ∀ w ∈ outs.flatMap Call.varPayloads, w.Frozen Γ := by
  intro w hw
  obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  exact h j (by omega) hj
    (fun w' hw' => hvs w' (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hw'⟩)) w hw

private theorem Value.SharedCopyFrozenResult.ifThenElse
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {s : SymbolicId} {b : Bool} {inner : Value} {τ_i_0 τ τ' τ_c' ν ν' : BC.Ty}
    (hread : EnvRead Ω ρ (.ifThenElse s b inner τ_i_0 τ))
    (hcOther : BC.Compat D τ τ')
    (hwOther : τ'.WellFormed D Δ.toBC)
    (hlOther : τ'.ValidLifetimes Γ)
    (hcompat : BC.Compat D τ_c' τ')
    (hfrOther : ∀ G : LftCtx, BCValueAllFrozenDeep G ν' → BCValueAllFrozenDeep G τ')
    (hi : Value.SharedCopyFrozenResult D Δ Γ Ω inner ν τ_c') :
    Value.SharedCopyFrozenResult D Δ Γ Ω (.ifThenElse s b inner τ_i_0 τ)
      (if b then .ifThenElse s ν ν' else .ifThenElse s ν' ν)
      (if b then .ifThenElse s τ_c' τ' else .ifThenElse s τ' τ_c') := by
  obtain ⟨out, hc, hto, hfr, hw⟩ := hi
  have houtWf := hw.bindingsWf (.anon, out) (by simp [Env.consAnon])
  have houtLive := hw.allLive (.anon, out) (by simp [Env.consAnon])
  have hcompat' : CompatType D out τ' := by
    simpa only [CompatType, hto] using hcompat
  have hX : ∀ a, BC.LftLive Γ a → BC.LftLive (Env.hctx Γ (Env.consAnon out Ω)) a :=
    fun a h => BC.LftLive.hctx h
  have hwrap : (Value.ifThenElse s b out τ' τ').WellFormed D Δ
      (Env.hctx Γ (Env.consAnon out Ω)) ∅ :=
    ⟨houtWf, hwOther, hcompat', .refl, hwOther⟩
  refine ⟨.ifThenElse s b out τ' τ',
    .ifThenElse rfl rfl hc hcOther
      (BC.Ty.ValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx h) hlOther), ?_, ?_,
    wf_consAnon_ifThenElse hw hwrap ⟨(id houtLive), BC.Ty.ValidLifetimes.monoLive hX hlOther,
      BC.Ty.ValidLifetimes.monoLive hX hlOther⟩
      ⟨shiftPath ρ, inner, τ_i_0, τ, consAnon_envRead_succ.mpr hread⟩⟩
  · cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, if_false, hto]
    | true => simp only [Value.toBC, if_true, hto]
  · refine ⟨fun G hG hsource hview => ?_, fun hvs w hw => ?_⟩
    · have hviews : BCValueAllFrozenDeep G ν ∧ BCValueAllFrozenDeep G ν' := by
        cases b with
        | false =>
            simp only [Bool.false_eq_true, if_false, BCValueAllFrozenDeep] at hview
            exact ⟨hview.2, hview.1⟩
        | true =>
            simp only [if_true, BCValueAllFrozenDeep] at hview
            exact hview
      have hτ' := hfrOther G hviews.2
      simp only [Value.Frozen] at hsource ⊢
      exact ⟨hfr.1 G hG hsource.1 hviews.1, hτ', hτ'⟩
    · simp only [Call.varPayloads] at hw
      exact hfr.2 (fun w' hw' => hvs w' (by simpa only [Call.varPayloads] using hw')) w hw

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

/-- A BC value headed by the folded ADT `T`, seen through loans (the future
    field of reserved loans) and bottoms. -/
private def BC.Ty.FoldedHead (T : String) : BC.Ty → Prop
  | .adt T' _ _ => T' = T
  | .bot τ => ∃ ss, τ.shape = .adt T ss
  | .mutLoan _ τ => BC.Ty.FoldedHead T τ
  | .shrLoan _ τ => BC.Ty.FoldedHead T τ
  | .resLoan _ _ _ _ τ_f => BC.Ty.FoldedHead T τ_f
  | _ => False

/-- A well-formed folded head has the shape of the ADT. -/
private theorem BC.Ty.FoldedHead.shape {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} :
    ∀ {τ : BC.Ty}, τ.WellFormedL D Δ → BC.Ty.FoldedHead T τ → ∃ ss, τ.shape = .adt T ss
  | .adt T' _ τs, _, h => by
      simp only [BC.Ty.FoldedHead] at h
      subst h
      exact ⟨τs.map BC.Ty.shape, by simp only [BC.Ty.shape]⟩
  | .bot _, _, h => by simpa only [BC.Ty.shape, BC.Ty.FoldedHead] using h
  | .mutLoan _ τ, hw, h => by
      simpa only [BC.Ty.shape] using
        BC.Ty.FoldedHead.shape (τ := τ) (BC.Ty.WellFormedL.mutLoan_iff.mp hw) h
  | .shrLoan _ τ, hw, h => by
      simpa only [BC.Ty.shape] using
        BC.Ty.FoldedHead.shape (τ := τ) (BC.Ty.WellFormedL.shrLoan_iff.mp hw) h
  | .resLoan _ _ _ _ τ_f, hw, h => by
      obtain ⟨hpc, hpf, -, -, hwf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hw
      obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape (τ := τ_f) hwf h
      exact ⟨ss, by simp only [BC.Ty.shape, ← hpc.toShape, hpf.toShape, hss]⟩
  | .lit _, _, h | .var _, _, h | .tuple _, _, h | .mutBorrow _ _ _, _, h
  | .shrBorrow _ _, _, h | .box _, _, h | .resBorrow _ _ _ _, _, h | .cons _ _ _ _, _, h
  | .fnPtr _ _ _ _, _, h | .symbolic _ _, _, h | .ifThenElse _ _ _, _, h => (h : False).elim

/-- Subtyping keeps a folded head of an ADT with an existential constructor:
    such an ADT is not a struct without existentials, so `Subtype-Adt-Struct`
    cannot unfold it. -/
private theorem BC.SubtypeM.foldedHead {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {T : String} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hex : ∃ n, n < T_d.constructors.length ∧ T_d.ctorExists n ≠ [])
    {Γ : LftCtx} {Α : BC.LftSet} {m : BC.SubtypeMode} {v₀ v₁ : BC.Ty}
    (h : BC.SubtypeM D Δ Γ Α m v₀ v₁) (hw : v₀.WellFormedL D Δ) (hc : v₀.Closed)
    (hR : BC.Ty.FoldedHead T v₀) :
    BC.Ty.FoldedHead T v₁ := by
  refine BC.SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ =>
      v₀.WellFormedL D Δ → v₀.Closed → BC.Ty.FoldedHead T v₀ → BC.Ty.FoldedHead T v₁)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h hw hc hR
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hw hc hR
    have hc₁ : v₁.Closed := (h₀.closed_iff hD).mp hc
    exact ih₁ ((h₀.wellFormedL_compat hD hc).1.mp hw) hc₁ (ih₀ hw hc hR)
  case adtStruct =>
    intro Γ Α m v₀ v₁ T' T_d' αs τs τs' υs τf he₀ he₁ hd hlenα hone _ _ _ _ _ _ _ hex0 _ _ hR
    subst he₀
    simp only [BC.Ty.FoldedHead] at hR
    subst hR
    cases hT.unique hd
    obtain ⟨n, hn, hne⟩ := hex
    have hn0 : n = 0 := by omega
    subst hn0
    exact (hne hex0).elim
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    rename_i hR
    obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes he₀
    simp [BC.Ty.FoldedHead] at hR
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ _ hcompat _ _ hw _ hR
    subst he₀ he₁
    obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape hw hR
    exact ⟨ss, hcompat.toShape.trans hss⟩
  case sharedBot =>
    intro Γ Α m v₀ v₁ τ τ_p _ he₀ he₁ hcompat hw _ hR
    subst he₀ he₁
    obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape hw hR
    exact ⟨ss, hcompat.toShape.symm.trans hss⟩
  case mutBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ₀ τ_p τ_c he₀ _ _ _ _ _ hcompat _ hw _ hR
    subst he₀
    obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape hw hR
    have h := hcompat.toShape
    rw [hss] at h
    simp [BC.Ty.shape] at h
  case shrBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ₀ τ he₀ _ _ _ _ hcompat _ hw _ hR
    subst he₀
    obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape hw hR
    have h := hcompat.toShape
    rw [hss] at h
    simp [BC.Ty.shape] at h
  case sharedMutBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ₀ τ_p τ_c _ he₀ _ _ hcompat hw _ hR
    subst he₀
    obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape hw hR
    have h := hcompat.toShape
    rw [hss] at h
    simp [BC.Ty.shape] at h
  case sharedShrBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ₀ τ _ he₀ _ _ hcompat hw _ hR
    subst he₀
    obtain ⟨ss, hss⟩ := BC.Ty.FoldedHead.shape hw hR
    have h := hcompat.toShape
    rw [hss] at h
    simp [BC.Ty.shape] at h
  case refl | literalValue | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight
    | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft
    | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | cons | consAdt
    | symbolicElim | symbolicSubtype | ifThenElse | variants | consVariants | variantsCons
    | variantsAdt | sharedShrLoanLeft
    | sharedMutLoanRight | sharedResLoan | sharedResLoanActivate =>
    intros
    subst_vars
    simp_all [BC.Ty.FoldedHead, BC.Ty.Closed, BC.Ty.ClosedIn]
  case covariant | contravariant | invariant | fSubtype | fVar | fBox | fTuple | fLit
    | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow | fResLoan | fAdt | fCons
    | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse | fVariants =>
    intros
    trivial

/-- A value headed by the folded ADT `T` with an existential constructor is not
    copyable: `Copy-Adt` needs a copy clause, which rules existentials out. -/
private theorem BC.Copy.foldedHead_false {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String}
    {T_d : BC.TypeDecl} (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hex : ∃ n, n < T_d.constructors.length ∧ T_d.ctorExists n ≠ [])
    {τ τ' : BC.Ty} (h : BC.Copy D Δ τ τ') (hR : BC.Ty.FoldedHead T τ) : False := by
  induction h with
  | shrLoan he _ ih =>
      subst he
      exact ih hR
  | adt he _ hd hcopy =>
      subst he
      simp only [BC.Ty.FoldedHead] at hR
      subst hR
      cases hT.unique hd
      obtain ⟨-, -, -, -, hwfCopy, -⟩ := hD.typeDecl hT
      obtain ⟨n, hn, hne⟩ := hex
      exact hne (hwfCopy _ hcopy n hn).1
  | lit he | var he | shrBorrow he | tuple he | symbolic he | ifThenElse he | fnPtr he
  | cons he | variants he =>
      subst he
      simp [BC.Ty.FoldedHead] at hR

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
    (hhid : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes (Env.hctx Γ Ω) v)
    (hrel : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ)
    (halτ : BC.Ty.ValidLifetimes Γ τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    Value.SharedCopyFrozenResult D Δ Γ Ω v τ τ' := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Γ Ω ρ v τ τ'
  rename_i rank ihRank
  have recurse : ∀ {Γ₀ : LftCtx} {Ω₀ : Env} {ρ₀ : Path} {w : Value} {σ σ' : BC.Ty},
      Env.WellFormedAndLive D Δ Γ₀ Ω₀ → Ω₀.ClosedCycles → Ω₀.BorrowDepAcyclic →
      (∀ x ∈ Ω₀.hidden, x ∉ Γ₀.live) → EnvRead Ω₀ ρ₀ w →
      w.AllValidLifetimes (Env.hctx Γ₀ Ω₀) →
      SharedSubtypeVT D Δ (Env.hctx Γ₀ Ω₀) w σ →
      BC.Ty.ValidLifetimes Γ₀ σ → BC.Copy D Δ.toBC σ σ' →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      Value.SharedCopyFrozenResult D Δ Γ₀ Ω₀ w σ σ' := by
    intro Γ₀ Ω₀ ρ₀ w σ σ' hw hc ha hh hr hl hs hσ hcopy hlt
    exact ihRank _ (hmeasure ▸ hlt) hw hc ha hh hr hl hs hσ hcopy rfl
  clear ihRank hmeasure
  have hlv : ∀ α, BC.LftLive Γ α → BC.LftLive (Env.hctx Γ Ω) α :=
    fun _ h => BC.LftLive.hctx h
  obtain ⟨Α, hsourceWf⟩ := hwf.wellFormed_of_envRead_hctx hread
  have hviewWf := hrel.wellFormed hD hsourceWf
  have hviewCl := hrel.closed hD hsourceWf
  /- Copying the fields of a constructor one at a time, each through its view,
     on top of the anonymous stack. -/
  have buildFields : ∀ (vs : List Value) (τf σf : List BC.Ty),
      vs.length = τf.length → τf.length = σf.length →
      (∀ i (hi : i < vs.length), Read v [.field i] vs[i]) →
      (∀ i (hi : i < vs.length), sizeOf vs[i] < sizeOf v) →
      (∀ i (hi : i < vs.length) (hi' : i < τf.length),
        SharedSubtypeVT D Δ (Env.hctx Γ Ω) vs[i] τf[i]) →
      (∀ i (hi : i < τf.length), BC.Ty.ValidLifetimes Γ τf[i]) →
      (∀ i (hi : i < τf.length) (hi' : i < σf.length), BC.Copy D Δ.toBC τf[i] σf[i]) →
      ∃ outs : List Value, outs.length = vs.length ∧
        (∀ j (hj : j < vs.length) (hjOut : j < outs.length),
          Copy D Δ (Env.hctx Γ Ω) vs[j] outs[j]) ∧
        (∀ j (hj : j < outs.length) (hj' : j < σf.length), outs[j].toBC = σf[j]) ∧
        (∀ j (hj : j < vs.length) (hjOut : j < outs.length) (hj' : j < τf.length),
          ∀ G : LftCtx, Γ.frozen ⊆ G.frozen → vs[j].Frozen G →
            BCValueAllFrozenDeep G τf[j] → outs[j].Frozen G) ∧
        (∀ j (hj : j < vs.length) (hjOut : j < outs.length),
          (∀ w ∈ Call.varPayloads vs[j], w.Frozen Γ) →
            ∀ w ∈ Call.varPayloads (outs.get ⟨j, hjOut⟩), w.Frozen Γ) ∧
        Env.WellFormedAndLive D Δ Γ (Env.consAnonList outs.reverse Ω) := by
    intro vs τf σf hlenF hlenS hreadF hsizeF hrelF hvalF hcopyF
    have build : ∀ i, i ≤ vs.length →
        ∃ outs : List Value, outs.length = i ∧
          (∀ j (hj : j < vs.length) (hjOut : j < outs.length),
            Copy D Δ (Env.hctx Γ Ω) vs[j] outs[j]) ∧
          (∀ j (hj : j < outs.length) (hj' : j < σf.length), outs[j].toBC = σf[j]) ∧
          (∀ j (hj : j < vs.length) (hjOut : j < outs.length) (hj' : j < τf.length),
            ∀ G : LftCtx, Γ.frozen ⊆ G.frozen → vs[j].Frozen G →
              BCValueAllFrozenDeep G τf[j] → outs[j].Frozen G) ∧
          (∀ j (hj : j < vs.length) (hjOut : j < outs.length),
            (∀ w ∈ Call.varPayloads vs[j], w.Frozen Γ) →
              ∀ w ∈ Call.varPayloads (outs.get ⟨j, hjOut⟩), w.Frozen Γ) ∧
          Env.WellFormedAndLive D Δ Γ (Env.consAnonList outs.reverse Ω) := by
      intro i hi
      induction i with
      | zero =>
          exact ⟨[], rfl, (fun _ _ hj => by simp at hj), (fun _ hj _ => by simp at hj),
            (fun _ _ hj _ => by simp at hj), (fun _ _ hj => by simp at hj), by simpa using hwf⟩
      | succ i ihi =>
          have hiVs : i < vs.length := by omega
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ := ihi (by omega)
          subst hlenOut
          have hiF : outs.length < τf.length := by omega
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
          have hhidOut : (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden :=
            Env.hidden_consAnonList_copies (fun j hj => ⟨_, hcopyOut j (by omega) hj⟩)
          have hWOut : Env.hctx Γ (Env.consAnonList outs.reverse Ω) = Env.hctx Γ Ω :=
            Env.hctx_consAnonList_of_hidden_nil (by
              intro w hw
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
              exact (hcopyOut j (by omega) hj).hidden_nil)
          obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
            recurse hwfOut hclosedOut hacycOut (by rw [hhidOut]; exact hhid) hreadHeld
              (by rw [hWOut]; exact hal.read hreadField)
              (by rw [hWOut]; exact hrelF outs.length hiVs hiF)
              (hvalF outs.length hiF)
              (hcopyF outs.length hiF (by omega))
              (Prod.Lex.left _ _ (hsizeF outs.length hiVs))
          rw [hWOut] at hcopyOne
          refine ⟨outs ++ [out], by simp, ?_, ?_, ?_, ?_, ?_⟩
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
          · intro j hj hjOut hj' G hG hfrozen hview
            by_cases hji : j < outs.length
            · rw [List.getElem_append_left hji]
              exact hfrOut j hj hji hj' G hG hfrozen hview
            · have hjEq : j = outs.length := by
                simp only [List.length_append, List.length_singleton] at hjOut
                omega
              subst hjEq
              simpa using hfrOne.1 G hG hfrozen hview
          · intro j hj hjOut hvs
            by_cases hji : j < outs.length
            · have hget : (outs ++ [out]).get ⟨j, hjOut⟩ = outs.get ⟨j, hji⟩ := by
                simp only [List.get_eq_getElem]
                exact List.getElem_append_left hji
              rw [hget]
              exact hvpOut j hj hji hvs
            · have hjEq : j = outs.length := by
                simp only [List.length_append, List.length_singleton] at hjOut
                omega
              subst hjEq
              simpa using hfrOne.2 hvs
          · simpa [List.reverse_append, Env.consAnonList] using hwfOne
    exact build vs.length (Nat.le_refl _)
  /- Copying a constructor towards a set of variants (`Copy-Adt-Variants`): the
     actual constructor's fields are copied through their views, the other
     variants of the copied view keep the declared layout. -/
  have copyVariants : ∀ {T : String} {T_d : BC.TypeDecl} {n : Nat} {c : Bool}
      {αs? : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {φ : Bool}
      {V' : List (Option (List BC.Ty))} {μs : List BC.Ty},
      τ = .variants T τs' V' →
      (∀ i (hi : i < vs.length), Read v [.field i] vs[i]) →
      (∀ i (hi : i < vs.length), sizeOf vs[i] < sizeOf v) →
      D.HasTypeDecl T T_d →
      (c = false → T_d.ctorExists n = []) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = some μs →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ (Env.hctx Γ Ω) vs[k] μs[k]) →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        μs'.length = (T_d.ctor m).fields.length) →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs')
            (T_d.ctor m).fields[l]) μs'[l]) →
      ∃ target : Value,
        Copy D Δ (Env.hctx Γ Ω) (.adt T n c αs? τs vs [] none φ) target ∧ target.toBC = τ' ∧
        ((∀ G : LftCtx, Γ.frozen ⊆ G.frozen → Values.Frozen G vs →
            BCValueAllFrozenDeep G τ → target.Frozen G) ∧
          ((∀ w ∈ vs.flatMap Call.varPayloads, w.Frozen Γ) →
            ∀ w ∈ Call.varPayloads target, w.Frozen Γ)) ∧
        Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω) := by
    intro T T_d n c αs? τs τs' vs φ V' μs hτ hreadF hsizeF hd hcex hlenτ hcompatτ hlenV' hlk
      hlen hrels hlenm hcm
    subst hτ
    obtain ⟨-, ⟨T_d', hd', -, -, hflen, -⟩, hfieldsL⟩ := BC.Ty.WellFormedL.variants_iff.mp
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
        obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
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
        have hvalueWf : (Value.variants T n τs' outs (V''.set n none)).WellFormed D Δ
            (Env.hctx Γ (Env.consAnonList outs.reverse Ω)) ∅ := by
          refine ⟨hW, ⟨T_d, hd, hn, by rw [List.set_set]; exact hWF''.variants_set_decl hD hd hn,
            fun τf hτf => ?_⟩, Values.WellFormed.of_stack hwfOut⟩
          subst hτf
          obtain ⟨hlenF, hcF⟩ := BC.Ty.WellFormedL.variants_fields hviewWf hd hlk
          refine ⟨by omega, fun k hk hk' => ?_⟩
          have hkμ : k < μs.length := by omega
          unfold CompatType
          rw [htoOut k hk (by omega)]
          exact ((hcF k hkμ).symm.trans (hfieldCompat n μs μs'' hlk hlk'' k hkμ (by omega))).symm
        have hvalueLive : (Value.variants T n τs' outs (V''.set n none)).AllValidLifetimes
            (Γ.extend (Env.consAnonList outs.reverse Ω).hidden []) :=
          ⟨Values.AllValidLifetimes.of_stack hwfOut,
            BC.Ty.ValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx_iff.mp (BC.LftLive.hctx h))
              hvalidW⟩
        refine ⟨.variants T n τs' outs (V''.set n none),
          .adtVariants rfl rfl hlenOut.symm (fun k hk => hcopyOut k hk (by omega)) hd hcex hlenτ
            hcompatτ (by rw [List.length_set]; omega) hW rfl ?_ ?_
            (BC.Ty.ValidLifetimes.monoLive hlv hvalidW),
          hto, ⟨fun G hG hfrozen hview => ?_, fun hvs => ?_⟩,
          wf_variantsValue_of_stack hwfOut hvalueWf hvalueLive⟩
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
        · have hdeep := hlf.2 G hview
          simp only [Value.Frozen]
          simp only [BCValueAllFrozenDeep] at hview hdeep ⊢
          refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun υs hυs υ hυ => ?_⟩
          · exact hfrOut i (by omega) hi (by omega) G hG (Values.Frozen.get hfrozen i (by omega))
              (hview μs hμsMem _ (List.getElem_mem (by omega)))
          · rcases List.mem_or_eq_of_mem_set hυs with hm | heq
            · exact hdeep υs hm υ hυ
            · cases heq
        · simp only [Call.varPayloads]
          exact varPayloads_flatMap_frozen_of_get hlenOut hvpOut hvs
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
            (fun _ => bcCopy_frozenDeep hc₁)
            (recurse hwf hclosed hacyc hhid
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
            (fun _ => bcCopy_frozenDeep hc₀)
            (recurse hwf hclosed hacyc hhid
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
              ⟨fun _ _ _ _ => by simp only [Value.Frozen],
                fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit none ⟨false, lv.lit⟩,
              .symbolicElim rfl rfl
                (.literalValue (s := s) (vis := false) (vis' := false)
                  rfl rfl (Or.inl ⟨rfl, rfl⟩)),
              by simp only [Value.toBC, Literal.toBC],
              ⟨fun _ _ _ _ => by simp only [Value.Frozen],
                fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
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
              ⟨fun _ _ _ _ => by simp only [Value.Frozen],
                fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
              wf_consAnon_scalar_metadata hwf hread rfl
                (by intro t visible he; cases he; exact ⟨vis, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit (some (s, true)) ⟨false, lv.lit⟩,
              .literalValue rfl rfl (Or.inr ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              ⟨fun _ _ _ _ => by simp only [Value.Frozen],
                fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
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
      exact ((SharedReservedRoot.resLoan hnotDead hs).copy (BC.Ty.ValidLifetimes.monoLive hlv halτ) hcp).elim
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      exact ((SharedReservedRoot.resBorrow (current := .tuple []) hnotDead hs).copy
        (BC.Ty.ValidLifetimes.monoLive hlv halτ) hcp).elim
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      exact (BC.SharedSubtype.usableMutLoan_not_copy hnotDead hs (BC.Ty.ValidLifetimes.monoLive hlv halτ) hcp).elim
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
      obtain ⟨target, hcopy, hto, hfr, hwf'⟩ := recurse hwf hclosed hacyc hhid
        (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResLoanSkip rfl hcopy, hto,
        ⟨fun G hG hsource hview => hfr.1 G hG hsource.2.2.1 hview,
          fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩, hwf'⟩
  | activatedResBorrowSkip hv hi =>
      subst hv
      obtain ⟨target, hcopy, hto, hfr, hwf'⟩ := recurse hwf hclosed hacyc hhid
        (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hal.2.2.1 hi halτ hcp
        (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .activatedResBorrowSkip rfl hcopy, hto,
        ⟨fun G hG hsource hview => hfr.1 G hG hsource.2.2.1 hview,
          fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩, hwf'⟩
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
              ⟨fun _ _ _ _ => by simp only [Value.Frozen],
                fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
              wf_consAnon_scalar hwf (Or.inl ⟨_, rfl⟩)⟩
          · rw [he]
            exact ⟨.lit none ⟨false, _⟩,
              .literalValue (s := ⟨0⟩) (vis := false) (vis' := false)
                rfl rfl (Or.inl ⟨rfl, rfl⟩),
              by simp only [Value.toBC, Literal.toBC],
              ⟨fun _ _ _ _ => by simp only [Value.Frozen],
                fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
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
      refine ⟨.fnPtr f τs _ τ_fn_0,
        .fnPtr rfl rfl hτ' hsub
          (BC.Ty.ValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx h) hvalid),
        by simp only [Value.toBC], ?_⟩
      obtain ⟨hτs, -, hval₀⟩ := hal
      have hw : (Value.fnPtr f τs τ' τ_fn_0).WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
        (hsourceWf.fnPtr_retype hf hwτ' hsub ⟨_, _, _, _, hτ'⟩).fnPtr_toStrict
          hD ⟨hτs, BC.Ty.ValidLifetimes.monoLive hlv hvalid, hval₀⟩
      have leaf : ∀ {Q r}, Read (Value.fnPtr f τs τ' τ_fn_0) Q r →
          r = .fnPtr f τs τ' τ_fn_0 := by
        intro Q r hr
        cases Q with
        | nil => exact hr.det (.base rfl rfl)
        | cons e Q =>
            obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hc
      refine ⟨⟨fun G hG hsource hview => ?_, fun _ _ hw => by simp [Call.varPayloads] at hw⟩,
        wf_consAnon_loanFree hwf rfl rfl hw
        (Value.AllValidLifetimes.hctx_iff.mp ⟨hτs, BC.Ty.ValidLifetimes.monoLive hlv hvalid, hval₀⟩)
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
            BC.Copyable.copyResult (Δ := Δ) (Γ := Env.hctx Γ Ω) (hcopyC hconstraint) hwfτc.toL
          have hclC : τ_c.Closed := BC.Ty.WellFormed.closed _ hwfτc
          have hfrozenC := hwf.tyVarsWf.frozen hlookup
          have hrelInner : SharedSubtypeVT D Δ (Env.hctx Γ Ω) inner τ_c :=
            SharedSubtypeVT.trans hD hwfInner (hwfInner.shared_toBC hD)
              (BC.SubtypeM.toSharedAny htype)
          obtain ⟨out, hcopyOut, htoOut, hfrOut, hwfOut⟩ :=
            recurse hwf hclosed hacyc hhid (hread.append (Read.var rfl rfl (Read.base rfl rfl)))
              hal hrelInner (allValid_of_allFrozen hfrozenC) hcopyBC
              (by apply Prod.Lex.left; simp; omega)
          have houtFrozen : out.Frozen (Env.hctx Γ Ω) :=
            hfrOut.1 _ (Env.frozen_subset_hctx Γ Ω) hfrozenInner (BC.Ty.AllFrozen.toDeep τ_c hclC
              (BC.Ty.AllFrozen.mono (Env.frozen_subset_hctx Γ Ω) hfrozenC))
          have hΩout : Env.hctx Γ (Env.consAnon out Ω) = Env.hctx Γ Ω :=
            Env.hctx_consAnon_of_hidden_nil hcopyOut.hidden_nil
          have houtWf := hwfOut.bindingsWf (.anon, out) (by simp [Env.consAnon])
          have houtLive := hwfOut.allLive (.anon, out) (by simp [Env.consAnon])
          rw [hΩout] at houtWf
          have houtType : HasType D Δ (Env.hctx Γ Ω) ∅ out τ_c := by
            unfold HasType
            rw [htoOut]
            exact hback
          have houtForget : TyVarForget Δ name →
              Forgettable D Δ (Env.hctx Γ Ω) ∅ false out := by
            intro hforget
            obtain ⟨τ_f, hlookupF, hforgetC⟩ := hwf.tyVarsWf.forget hforget
            obtain rfl : τ_f = τ_c := Option.some.inj (hlookupF.symm.trans hlookup)
            exact Forgettable.of_toBC hD houtWf houtLive htoOut
              (BC.Subtype.forgettable_leftRecCS hback
                (BC.Forgettable.hctx_hidden hD
                  (fun x hx hm => hhid x hx (BC.Ty.lifetimes_allLive
                    (allValid_of_allFrozen hfrozenC) x hm))
                  hwfτc.toL hclC
                  (forget_of_frozenOnly hD (hwf.tyVarsWf.typesWf hlookup) hfrozenC hforgetC)))
              (fun η hη => by simp [hcopyOut.hidden_nil] at hη)
              hcopyOut.anchorsHidden.anchorsDead
          have htargetWf : (Value.var name out).WellFormed D Δ
              (Env.hctx Γ (Env.consAnon out Ω)) ∅ := by
            rw [hΩout]
            exact ⟨τ_c, hlookup, houtWf.to_allowDead, houtType,
              houtFrozen, hwfτc, houtForget, hcopyC⟩
          refine ⟨.var name out, .var rfl rfl hconstraint hcopyOut, by simp only [Value.toBC],
            ⟨fun G hG hsource _ => ?_, fun hvs w hw => ?_⟩, wf_consAnon_var htargetWf hwfOut⟩
          · simp only [Value.Frozen] at hsource ⊢
            exact hfrOut.1 G hG hsource
              (BC.Ty.AllFrozen.toDeep τ_c hclC (BC.Ty.AllFrozen.mono hG hfrozenC))
          · have hin : inner.Frozen Γ := hvs inner (by simp [Call.varPayloads])
            simp only [Call.varPayloads, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hfrOut.1 Γ subset_rfl hin
                (BC.Ty.AllFrozen.toDeep τ_c hclC hfrozenC)
            · exact hfrOut.2 (fun w' hw' => hvs w' (by simp [Call.varPayloads, hw'])) w hw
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
                  Copy D Δ (Env.hctx Γ Ω) (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (outs.get ⟨j, hjOut⟩).toBC =
                    τs'.get ⟨j, by omega⟩) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length), ∀ G : LftCtx,
                  Γ.frozen ⊆ G.frozen → vs[j].Frozen G →
                    BCValueAllFrozenDeep G (τs.get ⟨j, by omega⟩) →
                    (outs.get ⟨j, hjOut⟩).Frozen G) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (∀ w ∈ Call.varPayloads vs[j], w.Frozen Γ) →
                    ∀ w ∈ Call.varPayloads (outs.get ⟨j, hjOut⟩), w.Frozen Γ) ∧
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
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
                have hhidOut : (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden :=
                  Env.hidden_consAnonList_copies
                    (fun j hj => ⟨_, hcopyOut j (by omega) hj⟩)
                have hWOut : Env.hctx Γ (Env.consAnonList outs.reverse Ω) = Env.hctx Γ Ω :=
                  Env.hctx_consAnonList_of_hidden_nil (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).hidden_nil)
                obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut
                    (by rw [hhidOut]; exact hhid) hreadHeld
                    (by rw [hWOut]; exact Values.AllValidLifetimes.get hal i hiVs)
                    (by rw [hWOut]; exact hrels i hiVs)
                    (BC.Tys.ValidLifetimes.get halτ.unfoldStep i _)
                    (hcopies i _)
                    (by apply Prod.Lex.left; have hs := Values.getElem_sizeOf_lt vs i hiVs; simp; omega)
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    rw [hWOut] at hcopyOne
                    simpa [hlenOut] using hcopyOne
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert htoOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact congrArg Value.toBC (List.getElem_append_left (by omega))
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using htoOne
                · intro j hj hjOut G hG hfrozen hview
                  by_cases hji : j < i
                  · convert hfrOut j hji (by omega) G hG hfrozen hview using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne.1 G hG hfrozen hview
                · intro j hj hjOut hvs
                  by_cases hji : j < i
                  · have hget : (outs ++ [out]).get ⟨j, hjOut⟩ = outs.get ⟨j, by omega⟩ := by
                      simp only [List.get_eq_getElem]
                      exact List.getElem_append_left (by omega)
                    rw [hget]
                    exact hvpOut j hji (by omega) hvs
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne.2 hvs
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
            build vs.length (by omega)
          exact ⟨.tuple outs,
            .tuple rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)),
            (by
              simp only [Value.toBC]
              exact congrArg BC.Ty.tuple
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i (by omega) hi))),
            ⟨fun G hG hfrozen hview => by
              simp only [Value.Frozen, BCValueAllFrozenDeep] at hfrozen hview ⊢
              exact Values.Frozen.of_get (fun i hi => by
                have hiSource : i < vs.length := by omega
                exact hfrOut i hiSource hi G hG (Values.Frozen.get hfrozen i hiSource)
                  (hview _ (List.getElem_mem (by omega)))),
             fun hvs => by
              simp only [Call.varPayloads] at hvs ⊢
              exact varPayloads_flatMap_frozen_of_get hlenOut hvpOut hvs⟩,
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
          have hcopy : Copy D Δ (Env.hctx Γ Ω)
              (.shrBorrow ℓ α₀ τ₀ α τ_b) copied :=
            .shrBorrow rfl rfl hshared hge
          have hwfτb :
              BC.Ty.WellFormed D Δ.toBC τ :=
            hshared.wf_fwd hD hsourceWf.2.2.1
          have hwtCopied : copied.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            ⟨.refl, .refl, hwfτb, hwfτb⟩
          have hδlive : BC.LftLive Γ δ := BC.LftValidV_free.mp halτ.unfoldStep.1
          have halCopied : copied.AllValidLifetimes Γ :=
            ⟨hδlive, halτ.unfoldStep.2, BC.LftValid_some.mpr hδlive, halτ.unfoldStep.2⟩
          obtain ⟨π_l, visL, γ, v_l, hloan, hα₀γ, hrel₀⟩ :=
            hwf.sbToSlH hread
          have hrootLoan := hloan.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨Α_o, hwfOut⟩ :=
            hwf.wellFormed_of_envRead_hctx hrootLoan
          have hrel' : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ :=
            SharedSubtypeVT.trans hwf.declsWf hwfOut hrel₀ hshared
          have hgeH : BC.LftLe (Env.hctx Γ Ω) (some δ) (some α₀) := hge
          exact ⟨copied, hcopy, (by simp only [copied, Value.toBC]; rfl),
            ⟨fun _ _ _ hview => by
              simp only [BCValueAllFrozenDeep] at hview
              exact ⟨hview.1, hview.2, hview.1, hview.2⟩,
              fun _ _ hw => by simp [copied, Call.varPayloads] at hw⟩,
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied (halCopied.monoLive hlv)
              ⟨π_l, visL, γ, v_l, hloan,
                .trans hgeH hα₀γ, hrel'⟩⟩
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
            recurse hwf hclosed hacyc hhid hreadInner hal.2 hinner halτ.unfoldStep.2 hcpInner
              (by apply Prod.Lex.left; simp; omega)
          exact ⟨target, .shrLoan rfl hcopy,
            htoTarget, ⟨fun G hG hsource hview => by
              simp only [BCValueAllFrozenDeep] at hview
              exact hfr.1 G hG hsource.2 hview.2, fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩, hinvariant⟩
      | symbolic hsource | ifThenElse hsource
      | adt hsource | cons hsource | variants hsource => cases hsource
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | botEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc hhid
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          hal hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .botSkip rfl hcopy,
        htoTarget, ⟨fun G hG hsource hview => hfr.1 G hG hsource hview, fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩,
        hinvariant⟩
  | deadMutBorrowEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc hhid
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2.2.2.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .deadMutBorrowSkip rfl hcopy,
        htoTarget, ⟨fun G hG hsource hview => hfr.1 G hG hsource.2.2.2.2.2 hview,
          fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩,
        hinvariant⟩
  | deadShrBorrowEnter hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc hhid
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .deadShrBorrowSkip rfl hcopy,
        htoTarget, ⟨fun G hG hsource hview => hfr.1 G hG hsource.2.2.2 hview,
          fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩,
        hinvariant⟩
  | shrLoanLeft hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc hhid
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .shrLoan rfl hcopy,
        htoTarget, ⟨fun G hG hsource hview => hfr.1 G hG hsource.2 hview, fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩,
        hinvariant⟩
  | virtualMutLoanSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc hhid
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2.2.1 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .virtualMutLoanSkip rfl hcopy,
        htoTarget, ⟨fun G hG hsource hview => hfr.1 G hG hsource.2.2.1 hview, fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩,
        hinvariant⟩
  | fakeMutLoanSkip hv hinner =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
        recurse hwf hclosed hacyc hhid
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2 hinner halτ hcp (by apply Prod.Lex.left; simp; omega)
      exact ⟨target, .fakeMutLoanSkip rfl hcopy,
        htoTarget, ⟨fun G hG hsource hview => hfr.1 G hG hsource.2 hview, fun hvs => hfr.2 (fun w hw => hvs w (by simpa only [Call.varPayloads] using hw))⟩,
        hinvariant⟩
  | shrLoanRight hτ hinner =>
      subst hτ
      cases hcp with
      | fnPtr hsource _ => cases hsource
      | var hsource htarget hconstraint => simp only [reduceCtorEq] at *
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          obtain ⟨target, hcopy, htoTarget, hfr, hinvariant⟩ :=
            recurse hwf hclosed hacyc hhid hread hal hinner halτ.unfoldStep.2 hcpInner
              (by apply Prod.Lex.right; simp; omega)
          exact ⟨target, hcopy, htoTarget, ⟨fun G hG hsource hview => by
            simp only [BCValueAllFrozenDeep] at hview
            exact hfr.1 G hG hsource hview.2, hfr.2⟩, hinvariant⟩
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
          obtain ⟨Α_d, hwt⟩ := hwf.wellFormed_of_envRead_hctx hread
          have hnone :=
            hwt.deadShrBorrow_lifetime_eq_none hal
          subst hnone
          exact (LftCtxWellFormed.not_le_none
            ((Env.hctx_live_mem_iff Γ Ω _).mpr (.inl (BC.LftValidV_free.mp halτ.unfoldStep.1)))
            hge).elim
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
        hnotDead hshared (BC.Ty.ValidLifetimes.monoLive hlv halτ) hcp).elim
  | @virtualMutLoan _ _ _ α₀ α β v_inner
      τ_f τ_view τ_seq hv hle hmem hshared =>
      subst hv
      have hα₀live : BC.LftLive (Env.hctx Γ Ω) α₀ := by
        simpa [BC.LftValid] using hal.1
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hα₀live hle
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        hnotDead hshared (BC.Ty.ValidLifetimes.monoLive hlv halτ) hcp).elim
  | cyclicMutLoan hv hmem hshared =>
      /- `SharedSubtype-CyclicMutableLoan` puts no lower bound on the shared
         view's lifetime, so — unlike `mutLoan`/`virtualMutLoan` above — it
         cannot be refuted through `usableMutLoan_not_copy`. WF-CYCLE plus the
         counted invariant rule the case out instead: were the shared view
         copyable, the retained value of the loan's partner cyclic mutable
         borrow would have nothing behind an indirection, while `BorrowDep-Loan`
         makes the pair depend on itself at a positive count. -/
      subst hv
      exact (sharedView_not_copyable_hctx hwf hclosed hacyc hread hmem hshared
        (hviewWf.toWF hviewCl) (BC.Ty.ValidLifetimes.monoLive hlv halτ)
        (copyable_of_copy hcp)).elim
  | mutBorrow hv hτ hge hcompat hinner
  | cyclicMutBorrow hv hτ hge hcompat hshared | pinnedMutBorrow hv hτ hge hcompat hshared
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
              exact (hdead.not_live (hlv _ hlive)).elim
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
      | symbolic hs | ifThenElse hs => subst_vars; simp_all
      | fnPtr _ _ => simp_all
      | adt _ _ _ _ _ _ => simp_all
      | cons _ _ _ _ => simp_all
      | variants _ _ _ _ _ _ => simp_all
  | @adt _ _ _ T T_d n c αs? τs αs' τs' σf vs φ hv hτ hd hlenα hlenτ hcompatτ hn hex hσf hlen₀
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
          SharedSubtypeVT D Δ (Env.hctx Γ Ω) vs[k] τf[k] := by
        intro k hk hk'
        subst hτf hσf
        rw [BC.TypeDecl.getElem_fieldTypes]
        exact hrels₀ k hk
      clear hrels₀
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hτsWf⟩ := hsourceWf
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
                  Copy D Δ (Env.hctx Γ Ω) (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  HasType D Δ (Env.hctx Γ Ω) ∅ (outs.get ⟨j, hjOut⟩)
                    (τf.get ⟨j, by omega⟩) ∧
                  CompatType D (outs.get ⟨j, hjOut⟩) (τf.get ⟨j, by omega⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length), ∀ G : LftCtx,
                  Γ.frozen ⊆ G.frozen → vs[j].Frozen G →
                    BCValueAllFrozenDeep G (τf.get ⟨j, by omega⟩) →
                    (outs.get ⟨j, hjOut⟩).Frozen G) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (∀ w ∈ Call.varPayloads vs[j], w.Frozen Γ) →
                    ∀ w ∈ Call.varPayloads (outs.get ⟨j, hjOut⟩), w.Frozen Γ) ∧
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                have hiF : i < τf.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htyOut, hfrOut, hvpOut, hwfOut⟩ :=
                  ihi (by omega)
                have hreadField : Read (.adt T n c αs? τs vs [] none φ) [.field i] vs[i] :=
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
                  BC.Copyable.copyResult (Δ := Δ) (Γ := Env.hctx Γ Ω) (hcopyF i hiF) (hwfF i hiF).1
                have hhidOut : (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden :=
                  Env.hidden_consAnonList_copies
                    (fun j hj => ⟨_, hcopyOut j (by omega) hj⟩)
                have hWOut : Env.hctx Γ (Env.consAnonList outs.reverse Ω) = Env.hctx Γ Ω :=
                  Env.hctx_consAnonList_of_hidden_nil (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).hidden_nil)
                obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut
                    (by rw [hhidOut]; exact hhid) hreadHeld
                    (by rw [hWOut]; exact hal.read hreadField)
                    (by rw [hWOut]; exact hrels i hiVs hiF)
                    (hvalidF i hiF)
                    hcopyF'
                    (by
                      apply Prod.Lex.left
                      have hs := Values.getElem_sizeOf_lt vs i hiVs
                      simp
                      omega)
                have htyOne : HasType D Δ (Env.hctx Γ Ω) ∅ out τf[i] := by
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
                  ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    rw [hWOut] at hcopyOne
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
                · intro j hj hjOut G hG hfrozen hview
                  by_cases hji : j < i
                  · convert hfrOut j hji (by omega) G hG hfrozen hview using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne.1 G hG hfrozen hview
                · intro j hj hjOut hvs
                  by_cases hji : j < i
                  · have hget : (outs ++ [out]).get ⟨j, hjOut⟩ = outs.get ⟨j, by omega⟩ := by
                      simp only [List.get_eq_getElem]
                      exact List.getElem_append_left (by omega)
                    rw [hget]
                    exact hvpOut j hji (by omega) hvs
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne.2 hvs
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htyOut, hfrOut, hvpOut, hwfOut⟩ :=
            build vs.length (by omega)
          have hτs'Wf : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact (hcompatτ j (by omega)).wf_fwd hD (hτsWf _ (List.getElem_mem (by omega)))
          have hfieldsTy : ∀ k (hk : k < outs.length) (hk' : k < τf.length),
              HasType D Δ (Env.hctx Γ Ω) ∅ outs[k] τf[k] ∧
                CompatType D outs[k] τf[k] := by
            intro k hk hk'
            simpa only [List.get_eq_getElem] using htyOut k (by omega) hk
          have hΩout : (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden :=
            Env.hidden_consAnonList_copies fun j hj => ⟨_, hcopyOut j (by omega) hj⟩
          have hvsWf : Values.WellFormed D Δ (Env.hctx Γ (Env.consAnonList outs.reverse Ω))
              ∅ outs := Values.WellFormed.of_stack hwfOut
          have hWO : Env.hctx Γ (Env.consAnonList outs.reverse Ω) = Env.hctx Γ Ω :=
            Env.hctx_consAnonList_of_hidden_nil (by
              intro w hw
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
              exact (hcopyOut j (by omega) hj).hidden_nil)
          have hvsLive₀ := Values.AllValidLifetimes.of_stack hwfOut
          rw [hΩout] at hvsLive₀
          have hvsLive : Values.AllValidLifetimes (Env.hctx Γ Ω) outs :=
            Values.AllValidLifetimes.of_get fun i hi =>
              Value.AllValidLifetimes.hctx_iff.mpr (Values.AllValidLifetimes.get hvsLive₀ i hi)
          rw [hWO] at hvsWf
          have hvalueWf : (Value.adt T n false (some (αs₀.map some, .adt T ((αs₀.map some).map BC.LftVar.ofOpt) τs')) τs' outs [] none φ).WellFormed
              D Δ (Env.hctx Γ (Env.consAnonList outs.reverse Ω)) ∅ := by
            rw [hWO]
            refine ⟨T_d, hd, by simp, (fun a t h => by
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨by simpa using hlenα, ⟨_, τs', rfl, by simpa using hlenα, hlenC⟩,
                  adtHeader_wellFormed hd (by simpa using hlenα) hlenC hτs'Wf, BC.SubtypeM.reflOld rfl⟩),
              hlenC, hn,
              (fun h => by cases h), (fun _ => ⟨by simp [hex], List.nodup_nil, fun h => (h rfl).elim⟩),
              ?_, ?_, ?_, hvsWf, hτs'Wf⟩
            · have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d n (αs₀.map some) τs' 0
              simp only [List.replicate_zero] at e
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.map_nil,
                e, hτf]
              omega
            · have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d n (αs₀.map some) τs' 0
              simp only [List.replicate_zero] at e
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.map_nil,
                e, hτf]
              exact fun k hk hk' => (hfieldsTy k hk hk').2
            · have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d n (αs₀.map some) τs' 0
              simp only [List.replicate_zero] at e
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.map_nil,
                e, hτf]
              exact fun _ k hk hk' => (hfieldsTy k hk hk').1
          have hopt : ∀ α : Option Lifetime, BC.LftValid Γ α →
              BC.LftValid (Env.hctx Γ Ω) α := by
            intro α hα
            cases α with
            | none => exact hα
            | some a => exact BC.LftValid_some.mpr (hlv a (BC.LftValid_some.mp hα))
          have hvalueLive : (Value.adt T n false (some (αs₀.map some, .adt T ((αs₀.map some).map BC.LftVar.ofOpt) τs')) τs' outs [] none φ).AllValidLifetimes
              (Env.hctx Γ (Env.consAnonList outs.reverse Ω)) := by
            rw [hWO]
            refine ⟨fun α hα => ?_, fun τ hτ => ?_, ?_, Or.inl rfl, hvsLive⟩
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
              exact hopt _ (hαlive i hi)
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              exact BC.Ty.ValidLifetimes.monoLive hlv (hτlive j hj)
            · simpa [coe_list_ofOpt] using BC.Ty.ValidLifetimes.monoLive hlv halτ
          refine ⟨.adt T n false (some (αs₀.map some, .adt T ((αs₀.map some).map BC.LftVar.ofOpt) τs')) τs' outs [] none φ,
            .adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) (fun _ => hex) (by simp)
              hlenτ hcompatτ
              (fun _ => ⟨αs₀.map some, rfl, hlenα, hn,
                BC.Ty.ValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx h) halτ,
                fun σ' hσ' k hk hk' => by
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
            ⟨fun G hG hfrozen hview => ?_, fun hvs => by
              simp only [Call.varPayloads] at hvs ⊢
              exact varPayloads_flatMap_frozen_of_get hlenOut hvpOut hvs⟩,
            wf_adtValue_of_stack hwfOut hvalueWf (Value.AllValidLifetimes.hctx_iff.mp hvalueLive)⟩
          have hfields := BCValueAllFrozenDeep.fieldTypes hD hd hn (by simpa using hlenα.symm)
            hex hview
          rw [hτf] at hfields
          have hview₀ := hview
          simp only [BCValueAllFrozenDeep] at hview
          simp only [Value.Frozen] at hfrozen ⊢
          refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun _ => ⟨αs₀.map some, _, rfl, ?_, hview.2,
            by simpa [coe_list_ofOpt] using hview₀⟩⟩
          · have hiSource : i < vs.length := by omega
            exact hfrOut i hiSource hi G hG (Values.Frozen.get hfrozen.1 i hiSource)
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
  | folded hv hne hs =>
      /- A folded value with a fold anchor also hides lifetimes (well-formedness), so its hidden
         list is non-empty: its declaration has existentials, hence is not copyable. -/
      subst hv
      obtain ⟨a₀, t₀, rfl⟩ := hsourceWf.pinnedHeader_adt
      obtain ⟨T_d, hd, -, -, -, hn, -, hcons, -⟩ := hsourceWf
      obtain ⟨hlenη, -, hζη⟩ := hcons rfl
      have hηs : _ ≠ [] := hne.elim id hζη
      have hex : ∃ n, n < T_d.constructors.length ∧ T_d.ctorExists n ≠ [] :=
        ⟨_, hn, fun he => hηs (List.eq_nil_of_length_eq_zero (by rw [hlenη, he]; rfl))⟩
      have hθc := (BC.SubtypeM.closed_iff hD hs).mpr hviewCl
      have hθw := ((BC.SubtypeM.wellFormedL_compat hD hs hθc).1).mpr hviewWf
      exact (BC.Copy.foldedHead_false hD hd hex hcp
        (BC.SubtypeM.foldedHead hD hd hex hs hθw hθc (by simp [BC.Ty.FoldedHead]))).elim
  | @cons _ _ _ T n c αs? τs τs' vs μs φ hv hτ hlenτ hcompatτ hlenShared hrels =>
      /- The copy is a constructor application re-annotated with the view's type
         arguments (`Copy-Adt`); its fields are copied through the field views. -/
      subst hv
      subst hτ
      obtain ⟨T_d, hd, -, -, -, -, -, hnc, -, -, -, -, hτsWf⟩ := hsourceWf
      have hex : c ≠ true → T_d.ctorExists n = [] := fun hc =>
        (List.eq_nil_of_length_eq_zero (hnc (by simpa using hc)).1.symm)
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
                  Copy D Δ (Env.hctx Γ Ω) (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (outs.get ⟨j, hjOut⟩).toBC =
                    μs'.get ⟨j, by omega⟩) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length), ∀ G : LftCtx,
                  Γ.frozen ⊆ G.frozen → vs[j].Frozen G →
                    BCValueAllFrozenDeep G (μs.get ⟨j, by omega⟩) →
                    (outs.get ⟨j, hjOut⟩).Frozen G) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  (∀ w ∈ Call.varPayloads vs[j], w.Frozen Γ) →
                    ∀ w ∈ Call.varPayloads (outs.get ⟨j, hjOut⟩), w.Frozen Γ) ∧
                Env.WellFormedAndLive D Δ Γ
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
                  ihi (by omega)
                have hreadField : Read (.adt T n c αs? τs vs [] none φ) [.field i] vs[i] :=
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
                have hhidOut : (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden :=
                  Env.hidden_consAnonList_copies
                    (fun j hj => ⟨_, hcopyOut j (by omega) hj⟩)
                have hWOut : Env.hctx Γ (Env.consAnonList outs.reverse Ω) = Env.hctx Γ Ω :=
                  Env.hctx_consAnonList_of_hidden_nil (by
                    intro w hw
                    obtain ⟨j, hj, rfl⟩ :=
                      List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
                    exact (hcopyOut j (by omega) hj).hidden_nil)
                obtain ⟨out, hcopyOne, htoOne, hfrOne, hwfOne⟩ :=
                  recurse hwfOut hclosedOut hacycOut
                    (by rw [hhidOut]; exact hhid) hreadHeld
                    (by rw [hWOut]; exact hal.read hreadField)
                    (by rw [hWOut]; exact hrels i hiVs)
                    (BC.Tys.ValidLifetimes.get halτ.unfoldStep i _)
                    (hcopies i _)
                    (by
                      apply Prod.Lex.left
                      have hs := Values.getElem_sizeOf_lt vs i hiVs
                      simp
                      omega)
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    rw [hWOut] at hcopyOne
                    simpa [hlenOut] using hcopyOne
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert htoOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact congrArg Value.toBC (List.getElem_append_left (by omega))
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using htoOne
                · intro j hj hjOut G hG hfrozen hview
                  by_cases hji : j < i
                  · convert hfrOut j hji (by omega) G hG hfrozen hview using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne.1 G hG hfrozen hview
                · intro j hj hjOut hvs
                  by_cases hji : j < i
                  · have hget : (outs ++ [out]).get ⟨j, hjOut⟩ = outs.get ⟨j, by omega⟩ := by
                      simp only [List.get_eq_getElem]
                      exact List.getElem_append_left (by omega)
                    rw [hget]
                    exact hvpOut j hji (by omega) hvs
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hfrOne.2 hvs
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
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
          exact ⟨.adt T n true none τs' outs [] none false,
            .adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) hex (by simp) hlenτ hcompatτ
              (fun h => by cases h),
            (by
              simp only [Value.toBC]
              exact congrArg (BC.Ty.cons T n τs')
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i (by omega) hi))),
            ⟨fun G hG hfrozen hview => by
              simp only [Value.Frozen, BCValueAllFrozenDeep] at hfrozen hview ⊢
              refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun h => by cases h⟩
              have hiSource : i < vs.length := by omega
              exact hfrOut i hiSource hi G hG (Values.Frozen.get hfrozen.1 i hiSource)
                (hview _ (List.getElem_mem (by omega))),
             fun hvs => by
              simp only [Call.varPayloads] at hvs ⊢
              exact varPayloads_flatMap_frozen_of_get hlenOut hvpOut hvs⟩,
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

  | @consVariants _ _ _ T T_d n c αs? τs τs' vs V' μs σ φ hv hτ hd hlenτ hcompatτ hlenV' hlk
      hlen hrels hσ hlenm hcm =>
      subst hv hσ
      obtain ⟨T_d', hd', -, -, -, -, -, hnc, -⟩ := hsourceWf
      obtain rfl := hd.unique hd'
      obtain ⟨target, hc, hto, hfr, hw⟩ := copyVariants hτ
        (fun i hi => Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (Read.base rfl rfl))
        (fun i hi => by
          have hs := Values.getElem_sizeOf_lt vs i hi
          simp
          omega)
        hd (fun hc => (List.eq_nil_of_length_eq_zero (hnc hc).1.symm)) hlenτ hcompatτ hlenV' hlk
        hlen hrels hlenm hcm
      refine ⟨target, hc, hto, ⟨fun G hG hfrozen hview => hfr.1 G hG hfrozen.1 hview,
        fun hvs => hfr.2 ?_⟩, hw⟩
      simpa only [Call.varPayloads] using hvs
  | @variants _ _ _ T T_d n τs τs' vs V V' μs σ hv hτ hd hlenτ hcompatτ hlenV' hlk hlen hrels hσ
      hlenm hcm =>
      subst hv hσ
      obtain ⟨target, hc, hto, hfr, hw⟩ :=
        copyVariants (c := true) (αs? := none) (φ := false) hτ
          (fun i hi => Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl
            (Read.base rfl rfl))
          (fun i hi => by
            have hs := Values.getElem_sizeOf_lt vs i hi
            simp
            omega)
          hd (fun h => by cases h) hlenτ hcompatτ hlenV' hlk hlen hrels hlenm hcm
      refine ⟨target, .variantsSkip rfl hc, hto,
        ⟨fun G hG hfrozen hview => hfr.1 G hG hfrozen.1 hview, fun hvs => hfr.2 ?_⟩, hw⟩
      simpa only [Call.varPayloads] using hvs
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
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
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
          exact ⟨.adt T n true none τs' outs [] none false,
            .variantsSkip rfl (.adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) (fun h => (h rfl).elim) rfl
              hlenτ hcompatτ (fun h => by cases h)),
            (by
              simp only [Value.toBC]
              exact congrArg (BC.Ty.cons T n τs')
                (Values.toBC_map_eq (by omega) (fun i hi => htoOut i hi (by omega)))),
            ⟨fun G hG hfrozen hview => by
              simp only [Value.Frozen, BCValueAllFrozenDeep] at hfrozen hview ⊢
              refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun h => by cases h⟩
              have hiSource : i < vs.length := by omega
              exact hfrOut i hiSource hi (by omega) G hG (Values.Frozen.get hfrozen.1 i hiSource)
                (hview _ (List.getElem_mem (by omega))),
             fun hvs => by
              simp only [Call.varPayloads] at hvs ⊢
              exact varPayloads_flatMap_frozen_of_get hlenOut hvpOut hvs⟩,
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
  | @variantsAdt _ _ _ T T_d n τs V αs' τs' σf vs hv hτ hd hlenα hlenτ hcompatτ hn hex hσf
      hlen₀ hrels₀ =>
      /- As `SharedSubtype-Adt`, through the actual constructor of the set of
         variants (`Copy-Variants-Skip`). -/
      subst hv
      subst hτ
      obtain ⟨τf, hτf⟩ : ∃ τf, T_d.fieldTypes n αs' τs' = τf := ⟨_, rfl⟩
      have hlen : vs.length = τf.length := by
        rw [← hτf, BC.TypeDecl.length_fieldTypes]
        exact hlen₀
      have hrels : ∀ k (hk : k < vs.length) (hk' : k < τf.length),
          SharedSubtypeVT D Δ (Env.hctx Γ Ω) vs[k] τf[k] := by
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
              BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ σ' τf[k] := fun k =>
            BC.Copyable.copyResult (Δ := Δ) (Γ := Env.hctx Γ Ω) (hcopyF k k.2) (hwfF k k.2).1
          choose σfn hσfn using hres
          have hσlen : (List.ofFn σfn).length = τf.length := List.length_ofFn
          have hσget : ∀ k (hk : k < (List.ofFn σfn).length) (hk' : k < τf.length),
              (List.ofFn σfn)[k] = σfn ⟨k, hk'⟩ := by
            intro k hk hk'
            simp
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hfrOut, hvpOut, hwfOut⟩ :=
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
              HasType D Δ (Env.hctx Γ Ω) ∅ outs[k] τf[k] ∧ CompatType D outs[k] τf[k] := by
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
          have hΩout : (Env.consAnonList outs.reverse Ω).hidden = Ω.hidden :=
            Env.hidden_consAnonList_copies fun j hj => ⟨_, hcopyOut j (by omega) hj⟩
          have hvsWf : Values.WellFormed D Δ (Env.hctx Γ (Env.consAnonList outs.reverse Ω))
              ∅ outs := Values.WellFormed.of_stack hwfOut
          have hWO : Env.hctx Γ (Env.consAnonList outs.reverse Ω) = Env.hctx Γ Ω :=
            Env.hctx_consAnonList_of_hidden_nil (by
              intro w hw
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hw)
              exact (hcopyOut j (by omega) hj).hidden_nil)
          have hvsLive₀ := Values.AllValidLifetimes.of_stack hwfOut
          rw [hΩout] at hvsLive₀
          have hvsLive : Values.AllValidLifetimes (Env.hctx Γ Ω) outs :=
            Values.AllValidLifetimes.of_get fun i hi =>
              Value.AllValidLifetimes.hctx_iff.mpr (Values.AllValidLifetimes.get hvsLive₀ i hi)
          rw [hWO] at hvsWf
          have hvalueWf : (Value.adt T n false
              (some (αs₀.map some, .adt T ((αs₀.map some).map BC.LftVar.ofOpt) τs')) τs' outs
              [] none false).WellFormed
              D Δ (Env.hctx Γ (Env.consAnonList outs.reverse Ω)) ∅ := by
            rw [hWO]
            refine ⟨T_d, hd, by simp, (fun a t h => by
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨by simpa using hlenα, ⟨_, τs', rfl, by simpa using hlenα, hlenC⟩,
                  adtHeader_wellFormed hd (by simpa using hlenα) hlenC hτs'Wf,
                  BC.SubtypeM.reflOld rfl⟩),
              hlenC, hn,
              (fun h => by cases h),
              (fun _ => ⟨by simp [hex], List.nodup_nil, fun h => (h rfl).elim⟩),
              ?_, ?_, ?_, hvsWf, hτs'Wf⟩
            · have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d n (αs₀.map some) τs' 0
              simp only [List.replicate_zero] at e
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
                List.map_nil, e, hτf]
              omega
            · have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d n (αs₀.map some) τs' 0
              simp only [List.replicate_zero] at e
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
                List.map_nil, e, hτf]
              exact fun k hk hk' => (hfieldsTy k hk hk').2
            · have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d n (αs₀.map some) τs' 0
              simp only [List.replicate_zero] at e
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
                List.map_nil, e, hτf]
              exact fun _ k hk hk' => (hfieldsTy k hk hk').1
          have hopt : ∀ α : Option Lifetime, BC.LftValid Γ α →
              BC.LftValid (Env.hctx Γ Ω) α := by
            intro α hα
            cases α with
            | none => exact hα
            | some a => exact BC.LftValid_some.mpr (hlv a (BC.LftValid_some.mp hα))
          have hvalueLive : (Value.adt T n false
              (some (αs₀.map some, .adt T ((αs₀.map some).map BC.LftVar.ofOpt) τs')) τs' outs
              [] none false).AllValidLifetimes
              (Env.hctx Γ (Env.consAnonList outs.reverse Ω)) := by
            rw [hWO]
            refine ⟨fun α hα => ?_, fun τ hτ => ?_, ?_, Or.inl rfl, hvsLive⟩
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
              exact hopt _ (hαlive i hi)
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              exact BC.Ty.ValidLifetimes.monoLive hlv (hτlive j hj)
            · simpa [coe_list_ofOpt] using BC.Ty.ValidLifetimes.monoLive hlv halτ
          refine ⟨.adt T n false
              (some (αs₀.map some, .adt T ((αs₀.map some).map BC.LftVar.ofOpt) τs')) τs' outs
              [] none false,
            .variantsSkip rfl (.adt rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)) hd (by simp) (fun _ => hex) rfl
              hlenτ hcompatτ
              (fun _ => ⟨αs₀.map some, rfl, hlenα, hn,
                BC.Ty.ValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx h) halτ,
                fun σ' hσ' k hk hk' => by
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
            ⟨fun G hG hfrozen hview => ?_, fun hvs => by
              simp only [Call.varPayloads] at hvs ⊢
              exact varPayloads_flatMap_frozen_of_get hlenOut hvpOut hvs⟩,
            wf_adtValue_of_stack hwfOut hvalueWf (Value.AllValidLifetimes.hctx_iff.mp hvalueLive)⟩
          have hfields := BCValueAllFrozenDeep.fieldTypes hD hd hn (by simpa using hlenα.symm)
            hex hview
          rw [hτf] at hfields
          have hview₀ := hview
          simp only [BCValueAllFrozenDeep] at hview
          simp only [Value.Frozen] at hfrozen ⊢
          refine ⟨Values.Frozen.of_get (fun i hi => ?_), fun _ => ⟨αs₀.map some, _, rfl, ?_,
            hview.2, by simpa [coe_list_ofOpt] using hview₀⟩⟩
          · have hiSource : i < vs.length := by omega
            exact hfrOut i hiSource hi (by omega) G hG (Values.Frozen.get hfrozen.1 i hiSource)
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
    (hhid : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes (Env.hctx Γ Ω) v)
    (hrel : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ)
    (halτ : BC.Ty.ValidLifetimes Γ τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    Value.ExactCopyResult D Δ Γ Ω v τ' := by
  obtain ⟨target, hcopy, hto, -, hinv⟩ :=
    Value.sharedCopyFrozen hD hwf hclosed hacyc hhid hread hal hrel halτ hcp
  exact ⟨target, hcopy, hto, hinv⟩

/-- `Value.sharedCopy`, also carrying the variable payloads: when those of the
    source are frozen in `Γ`, so are those of the copy. -/
theorem Value.sharedCopy_varFrozen (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path}
    {v : Value} {τ τ' : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhid : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes (Env.hctx Γ Ω) v)
    (hrel : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ)
    (halτ : BC.Ty.ValidLifetimes Γ τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    ∃ target : Value,
      Copy D Δ (Env.hctx Γ Ω) v target ∧ target.toBC = τ' ∧
      ((∀ w ∈ Call.varPayloads v, w.Frozen Γ) →
        ∀ w ∈ Call.varPayloads target, w.Frozen Γ) ∧
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω) := by
  obtain ⟨target, hcopy, hto, hfr, hinv⟩ :=
    Value.sharedCopyFrozen hD hwf hclosed hacyc hhid hread hal hrel halτ hcp
  exact ⟨target, hcopy, hto, hfr.2, hinv⟩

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
    (hhid : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllValidLifetimes Γ v)
    (hto : v.toBC = τ)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  subst hto
  obtain ⟨Α, hsourceWf⟩ := hwf.wellFormed_of_envRead_hctx hread
  obtain ⟨target, hcopy, htoTarget, hfr, hinv⟩ :=
    Value.sharedCopyFrozen hD hwf hclosed hacyc hhid hread
      (hal.monoLive fun _ h => BC.LftLive.hctx h) (hsourceWf.shared_toBC hD)
      (toBC_allLive (hsourceWf.weak hD) hal rfl) hcp
  exact ⟨target, hcopy, htoTarget,
    fun hfrozen => hfr.1 _ (Env.frozen_subset_hctx Γ Ω) hfrozen (ToBC.frozenDeep rfl hfrozen), hinv⟩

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

/-- Copy depends on semantic lifetime order, not on the frozen-set field. -/
theorem copy_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {v v' : Value} (hΓ : BC.Ctx.Le Γ Γ') (hlive : Γ.live ⊆ Γ'.live)
    (h : Copy D Δ Γ v v') :
    Copy D Δ Γ' v v' := by
  induction h with
  | lit hs ht => exact .lit hs ht
  | literalValue hs ht htags => exact .literalValue hs ht htags
  | symbolicElim hs ht hc ih => exact .symbolicElim hs ht ih
  | ifThenElseSkip hs hc ih => exact .ifThenElseSkip hs ih
  | ifThenElse hs ht hc hcompat hvalid ih =>
      exact .ifThenElse hs ht ih hcompat
        (BC.Ty.ValidLifetimes.monoLive hlive hvalid)
  | var hs ht hc h ih => exact .var hs ht hc ih
  | shrBorrow hs ht hsub hle => exact .shrBorrow hs ht (hsub.mono hΓ) (hΓ.lftLe hle)
  | tuple hs ht hl h ih => exact .tuple hs ht hl ih
  | adt hs ht hl h hd hshape hex hφ hlenτ hcompat hfold ih =>
      refine .adt hs ht hl ih hd hshape hex hφ hlenτ hcompat fun hc => ?_
      obtain ⟨αs', hαs', hlenα, hn, hvalid, hfields⟩ := hfold hc
      exact ⟨αs', hαs', hlenα, hn, BC.Ty.ValidLifetimes.monoLive hlive hvalid,
        fun τf hτf k hk hk' => HasType.mono hΓ (hfields τf hτf k hk hk')⟩
  | adtVariants hs ht hl h hd hcex hlenτ hcompat hV hlk hσ hlens hcomps hvalid ih =>
      exact .adtVariants hs ht hl ih hd hcex hlenτ hcompat hV hlk hσ hlens hcomps
        (BC.Ty.ValidLifetimes.monoLive hlive hvalid)
  | variantsSkip hs h ih => exact .variantsSkip hs ih
  | shrLoan hs h ih => exact .shrLoan hs ih
  | virtualMutLoanSkip hs h ih => exact .virtualMutLoanSkip hs ih
  | fakeMutLoanSkip hs h ih => exact .fakeMutLoanSkip hs ih
  | botSkip hs h ih => exact .botSkip hs ih
  | deadMutBorrowSkip hs h ih => exact .deadMutBorrowSkip hs ih
  | deadShrBorrowSkip hs h ih => exact .deadShrBorrowSkip hs ih
  | activatedResBorrowSkip hs h ih => exact .activatedResBorrowSkip hs ih
  | activatedResLoanSkip hs h ih => exact .activatedResLoanSkip hs ih
  | fnPtr hs ht hshape hsub hvalid =>
      exact .fnPtr hs ht hshape (hsub.mono hΓ) (BC.Ty.ValidLifetimes.monoLive hlive hvalid)

/-- Pushing a copy preserves the self-referential invariants: a copy has no hidden lifetime,
    no mutable borrow and no pinned mutable borrow. -/
theorem Env.selfrefFields_pushCopy {Δ : TyVarCtx} {Γ Γc : LftCtx} {Ω : Env} {v v' : Value}
    {h : Nat} (hcopy : Copy D Δ Γc v v')
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    (Env.consAnon v' Ω).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v' Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnon v' Ω) :=
  Env.selfrefFields_consAnon_of_noMutBorrow hcopy.hidden_nil
    (fun hr => hcopy.noMutOrCyclicBorrow hr rfl) hcopy.noPinnedMutBorrow hsel

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view. -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_op {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

theorem opCopy_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Ty}
    {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy D Δ.toBC τ τ') :
    OpSimHeld D Δ Γ held Ω (.copy p) τ' Ω.toBC := by
  have hvfS := hinv.varFrozen
  have hp2S := hinv.hiddenPinned2
  have haaS := hinv.anchorsAcyclic
  have hf2S := hinv.fks2
  have hkS := hinv.kitH
  have hhidS := hinv.hiddenWf.2.1
  have hhhS := hinv.hiddenWfHeld
  have hinv₀ := hinv
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := hinv
  have haccFull :
      BC.Env.PlaceProj Γ (Env.consAnonList held Ω).toBC
        p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hpl, hrel, hread, hal⟩ :=
    access_shared_hctx hwf hhw hacyc haccFull
  obtain ⟨i, Pi⟩ := π
  have halτ : BC.Ty.ValidLifetimes Γ τ :=
    access_toBC_allLive hwf hhw haccFull
  obtain ⟨target, hcopy, htoTarget, hfrT, hwfTarget⟩ :=
    Value.sharedCopy_varFrozen hwf.declsWf hwf hclosed hacyc hhw.not_live hread hal hrel halτ hcp
  /- The other variants of the copy are valid in `Γ`: its BC view is the copy `τ'` of the
     view `τ`, valid in `Γ`. -/
  have hvv : target.VariantsValid Γ := by
    intro P T n τs vs V hvis hr
    have hτ'valid : BC.Ty.ValidLifetimes Γ τ' := (bcCopy_live_frozen hcp).1 Γ halτ
    rw [← htoTarget] at hτ'valid
    rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hτ'valid ⊢
    exact fun a ha => hτ'valid a (Read.toBC_lifetimes_subset hr hvis
      (Value.lifetimes_variants_set_none_subset_toBC_op ha))
  have hsel := Env.selfrefFields_pushCopy hcopy ⟨hpin, hlinks, hfks⟩
  have hkT : Env.SimKitH D Δ Γ (target :: held) Ω :=
    hkS.pushPlain hcopy.hidden_nil (fun hr => hcopy.noMutOrCyclicBorrow hr rfl)
      (hcopy.phiFoldExists ((Env.phiFoldExists_iff_in.mp hkS.phiFoldExists).envRead hread))
      (fun _ _ _ _ _ _ _ _ hr _ => absurd hr hcopy.noPinnedMutBorrow)
  have hcopyH : Copy D Δ (Env.hctx Γ (Env.consAnonList held Ω)) v target :=
    copy_mono (Env.hctx_le_hctx Γ _)
      (fun x hx => (Env.hctx_live_iff Γ _ x).mpr
        ((BC.LftCtx.extend_nil_live _ _ x).mpr ((Env.hctx_live_mem_iff _ _ x).mp hx))) hcopy
  refine ⟨Ω, target,
    EvalOp.copy rfl hpl hcopyH rfl hvv,
    ?_, rfl, htoTarget⟩
  refine Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvfS.consAnon (hfrT (hvfS.read hread))) (hkh := hkT)
    (hks := Env.SimKitKS.pushPlain_kst hinv₀ hcopy.hidden_nil)
    (hfva := Env.FksViewHidUnprot_m112D.pushNoMB_m114D hinv₀ hcopy.hidden_nil
      fun _ _ _ _ _ _ _ hr => hcopy.noMutOrCyclicBorrow hr rfl)
    (hou := Env.MembersUnexposed_m210C.pushNoHidden_m244B hinv₀.outerUnexposed hcopy.hidden_nil)
    (hnf := hinv₀.outerNFSyn.consAnon_m354A)
    /- round m418B: `rb_hidden_eq` (a copy holds no reserved borrow and no hidden lifetime) -/
    (hrb := hinv₀.rbHiddenEq.consAnon hcopy.rbEqOn_m418B fun a ha => by
      rw [hcopy.hidden_nil] at ha
      cases ha)
    (hmb := hinv₀.outerMbSyn.consAnon_m367B)
    (hpin2V := hinv₀.curHiddenPinned2V.consAnon hcopy.hidden_nil)
    (hhpin2V := hinv₀.heldHiddenPinned2V.cons_of_noMutBorrow
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, hcopy.hidden_nil])
      (fun p => by
        simp [Env.consAnonList, Env.anchors_consAnon,
          Value.anchorList_eq_nil_of_hidden hcopy.hidden_nil])
      (fun _ _ _ _ _ _ _ hr => hcopy.noMutOrCyclicBorrow hr rfl))
    (hlo := (hinv₀.outerPushPlain_m98I hcopy.hidden_nil).1)
    (hplo := (hinv₀.outerPushPlain_m98I hcopy.hidden_nil).2)
    (hhh := hhhS.push (fun a ha => by
        rwa [show Env.consAnonList (target :: held) Ω = Env.consAnon target (Env.consAnonList held Ω)
          from rfl, Env.hidden_consAnon, hcopy.hidden_nil, List.nil_append] at ha)
      (Env.heldHiddenFree_of_contract hhw hacc
        (htoTarget ▸ BC.Copy.lifetimes_subset hcp))) ⟨⟨by simpa [Env.consAnonList] using hwfTarget,
    fun hm hb => by
      rw [show Env.consAnonList (target :: held) Ω = Env.consAnon target (Env.consAnonList held Ω)
          from rfl, Env.hctx_consAnon_of_hidden_nil hcopy.hidden_nil]
      exact hanon hm hb,
    (hfrozen.stored.consAnonList (held' := target :: held) (fun q hq => hq)).toOuterFrozen
      (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil hcopy.hidden_nil)), (hanch.stored.consAnonList (held' := target :: held) (fun q hq => hq)).toStored
      (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil hcopy.hidden_nil))⟩,
    ?_,
    hacyc.consAnon_noMutOrCyclicBorrow hcopy.noMutOrCyclicBorrow,
    hhw.consAnon hcopy.hidden_nil hcopy.anchorsHidden, hsel.1, hsel.2.1, hsel.2.2,
    horc.consAnonList (fun q hq => hq) (fun a => by
      simp only [Env.consAnonList, Env.hidden_consAnon, hcopy.hidden_nil, List.nil_append])
      (by
        rw [show Env.consAnonList (target :: held) Ω = Env.consAnon target (Env.consAnonList held Ω)
            from rfl, Env.hctx_consAnon_of_hidden_nil hcopy.hidden_nil]),
    hac.consAnon hcopy.hidden_nil (hcopy.anchorsContained _),
    hp2S.consAnonList_cons hcopy.hidden_nil,
    haaS.consAnonList_cons (Value.anchorList_eq_nil_of_hidden hcopy.hidden_nil),
    Env.FrozenKillSteps2W.ofReal (hf2S.consAnon_of_noMutBorrow hcopy.hidden_nil
      fun hr => hcopy.noMutOrCyclicBorrow hr rfl),
    hinv₀.upWf.consAnon_of_hidden_nil hcopy.hidden_nil⟩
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
opaque `lit` choice alone does not preserve an arbitrary output property.
Round m106I: stated for a held-indexed property `Q held Ω` (`OperandRealizationWithNamespaceH`);
`operand_sim_held_realization_of_namespace` is the instance at `Q held Ω := P (consAnonList held Ω)`. -/
theorem operand_sim_held_realization_of_namespaceH_m106I
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env} {ν : SymbolicId → SymbolicId}
    {Q : List Value → Env → Prop} (hchoices : OperandRealizationWithNamespaceH D Δ Γ ν Q)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBCWithSymbolicIds ν = Ω_r →
      Q held Ω →
      OpSimHeldWithNamespaceH D Δ Γ ν Q held Ω op τ Ω_r' := by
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
            Q (vals.reverse ++ held) cur := by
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
      have hvfF := hinvFinal.varFrozen
      have hp2F := hinvFinal.hiddenPinned2
      have haaF := hinvFinal.anchorsAcyclic
      have hf2F := hinvFinal.fks2
      have hhhF := hinvFinal.hiddenWfHeld
      have hkF : Env.SimKitB D Δ Γ (Env.consAnonList vals.reverse (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hinvFinal.kitB
      have hdoF := hinvFinal.deadFormsOuter
      have hinvF₀ := hinvFinal
      have hhidF : (Env.consAnonList vals.reverse (Env.consAnonList held cur)).hidden.toFinset ∩
          Γ.lifetimes = ∅ := by
        simpa only [consAnonList_append] using hinvFinal.hiddenWf.2.1
      obtain ⟨⟨hwfStack, hanon, hfrozen, hanch⟩, hclosedStack, hacycFinal, hhwStack, hpin, hlinks,
        hfks, horc, hac⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      have hwfTuple := wf_tuple_of_stack hwfPrefix
      have hhwTuple : Env.HiddenWf Γ (Env.consAnon (.tuple vals) (Env.consAnonList held cur)) :=
        Env.HiddenWf.consAnon_stack (by simpa only [consAnonList_append] using hhwStack) rfl id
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
      · have hp := Env.hidden_consAnon_stack_perm (Ω := Env.consAnonList held cur)
          (w := .tuple vals) (vs := vals) rfl
        rw [← consAnonList_append] at hp
        have hp2T := Env.HiddenPinned2W.consAnonList_swap (A := vals.reverse ++ held)
          (B := Value.tuple vals :: held) hp2F
            (fun a => hp.mem_iff) (fun q => by
              simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_tuple,
                List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse])
        have hkT : Env.SimKitB D Δ Γ (Env.consAnonList (Value.tuple vals :: held) cur) :=
          hkF.consAnon_stack (.inl rfl)
        have hAT : ∀ q, q ∈ (Env.consAnonList (Value.tuple vals :: held) cur).anchors ↔
            q ∈ (Env.consAnonList (vals.reverse ++ held) cur).anchors := fun q => by
          simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_tuple,
            List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse]
        have hkhT : Env.SimKitH D Δ Γ (Value.tuple vals :: held) cur :=
          Env.SimKitH.stack_w2 hdoF (consAnonList_append _ _ _) hkT (fun e c hc => by
              cases e with
              | field i =>
                  simp only [Value.childAt] at hc
                  exact ⟨List.mem_of_getElem? hc, ⟨c, hc, trivial⟩⟩
              | _ => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ h => by cases h) (fun a => hp.mem_iff) hAT
        /- F‴ₕ (round m208A): the stack collapse keeps its subjects (`Env.fksCorr_stack_m208A`). -/
        have hfvaT := Env.FksViewHidUnprot_m112D.stack_m208A hinvF₀.fksViewHidUnprot
          hinvF₀.hiddenPinned hinvF₀.hiddenWf (consAnonList_append _ _ _) (fun e c hc => by
              cases e with
              | field i =>
                  simp only [Value.childAt] at hc
                  exact ⟨List.mem_of_getElem? hc, ⟨c, hc, trivial⟩⟩
              | _ => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ h => by cases h) (fun a => hp.mem_iff) hAT
        refine Env.SimInvariant.PreFlip.toSimBO_m90I (hk := hkT) (hkh := hkhT) (hfva := hfvaT)
          /- round m248B: `outer_unexposed` across the stack collapse (frames below and anchor
             pairs kept) -/
          (hou := hinvF₀.outerUnexposed.of_outFrames_anchors_m244B
            (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl subset_rfl
            hAT)
          (hnf := hinvF₀.outerNFSyn.of_outFramesIff_m354A
            (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl
            (fun a => hp.mem_iff) hAT)
          (hrb := by
            refine Env.RbHiddenEq.pack_m418B (vs := vals) (by
              simpa only [consAnonList_append] using hinvF₀.rbHiddenEq)
              (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
              fun a ha => hp.mem_iff.mp ha
            cases e with
            | field i =>
                simp only [Value.childAt] at he
                exact List.mem_of_getElem? he
            | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he)
          (hmb := hinvF₀.outerMbSyn.of_outFramesIff_m367B
            (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl
            (fun a => hp.mem_iff) hAT)
          (hpin2V := hinvF₀.curHiddenPinned2V.consAnonList_swap (fun a => hp.mem_iff) hAT)
          (hhpin2V := hinvF₀.heldHiddenPinned2V.pack
            (fun _ _ _ _ _ _ h => by cases h)
            (fun e c hc => by
              cases e with
              | field _ => simp only [Value.childAt] at hc; exact List.mem_of_getElem? hc
              | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc)
            (fun a => hp.mem_iff) hAT)
          (hks := Env.SimKitKS.of_outFramesB hinvF₀
            (by
              rw [Env.outFrames_consAnonList (Value.tuple vals :: held),
                Env.outFrames_consAnonList])
            (fun a => hp.mem_iff) hAT)
          (hhh := hhhF.pack hp fun a ha => Value.toBC_lifetimes_tuple ha)
          (hlo := (hinvF₀.outerHeld_m98I _ (fun a => hp.mem_iff)
            (fun q hq => (hAT q).mpr hq)).1)
          (hplo := (hinvF₀.outerHeld_m98I _ (fun a => hp.mem_iff)
            (fun q hq => (hAT q).mpr hq)).2) (hvf := (by
          have hvfP : Env.VarPayloadsFrozen Γ (Env.consAnonList vals.reverse (Env.consAnonList held cur)) := by
            simpa only [consAnonList_append] using hvfF
          refine hvfP.of_consAnonList.consAnon fun w hw => ?_
          simp only [Call.varPayloads, List.mem_flatMap] at hw
          obtain ⟨v, hv, hw⟩ := hw
          exact hvfP.held v (List.mem_reverse.mpr hv) w hw)) ⟨⟨?_, fun hm hb => by
            rw [show Env.consAnonList (Value.tuple vals :: held) cur =
                Env.consAnon (.tuple vals) (Env.consAnonList held cur) from rfl,
              (Env.hctx_consAnon_tuple Γ vals (Env.consAnonList held cur)),
              ← consAnonList_append]
            exact hanon hm hb,
          (Env.OuterFramesFrozen.consAnon_stack
          (by simpa only [consAnonList_append] using hfrozen.stored)).toOuterFrozen
            (by simpa only [consAnonList_append] using
              Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_tuple Γ vals (Env.consAnonList held cur))), (Env.OuterAnchAtP_m160A.consAnon_stack
          (by simpa only [consAnonList_append] using hanch.stored)).toStored
            (by simpa only [consAnonList_append] using
              Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_tuple Γ vals (Env.consAnonList held cur)))⟩,
          ?_, ?_, ?_,
          (Env.selfrefFields_consAnon_stack (.inl rfl) ⟨hpin, hlinks, hfks⟩).1,
          (Env.selfrefFields_consAnon_stack (.inl rfl) ⟨hpin, hlinks, hfks⟩).2.1,
          (Env.selfrefFields_consAnon_stack (.inl rfl) ⟨hpin, hlinks, hfks⟩).2.2,
          horc.consAnonList (held := vals.reverse ++ held) (held' := .tuple vals :: held)
            (fun q hq => hq) (fun a => hp.mem_iff)
            (by
              rw [show Env.consAnonList (Value.tuple vals :: held) cur =
                  Env.consAnon (.tuple vals) (Env.consAnonList held cur) from rfl,
                (Env.hctx_consAnon_tuple Γ vals (Env.consAnonList held cur)),
                ← consAnonList_append]),
          Env.AnchorsContained.consAnon_stack (vals := vals)
            (by simpa only [consAnonList_append] using hac) (fun a => by
              rw [← consAnonList_append]; exact hp.mem_iff)
            (fun p ⟨u, hu, hp⟩ => by
              rw [Value.anchorList_tuple]; exact List.mem_flatMap.mpr ⟨u, hu, hp⟩)
            fun _ h => h,
          hp2T,
          haaF.of_subset fun q hq => by
            simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_tuple,
              List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse] at hq ⊢
            tauto,
          Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.consAnon_stack (.inl rfl) hf2F),
          hinvF₀.upWf.congr (by simp) (fun a ha => hp.mem_iff.mpr ha) (fun p hp' => (hAT p).mp hp')
            (fun x w hb _ hβ => by
              rw [Env.bindings_consAnonList, List.mem_append] at hb
              rcases hb with hleft | hright
              · obtain ⟨u, _, hu⟩ := List.mem_map.mp hleft
                cases hu
              · exact ⟨x, w, by
                  rw [Env.bindings_consAnonList]
                  exact List.mem_append_right _ hright, hβ⟩)⟩
        · simpa [Env.consAnonList] using hwfTuple
        · exact hclosedTuple
        · exact Env.BorrowDepAcyclic.tuple_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
        · simpa [Env.consAnonList] using hhwTuple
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
      · exact hchoices.tuple hPFinal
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
            Q (vals.reverse ++ held) cur := by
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
      have hvfF := hinvFinal.varFrozen
      have hp2F := hinvFinal.hiddenPinned2
      have haaF := hinvFinal.anchorsAcyclic
      have hf2F := hinvFinal.fks2
      have hhhF := hinvFinal.hiddenWfHeld
      have hkF : Env.SimKitB D Δ Γ (Env.consAnonList vals.reverse (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hinvFinal.kitB
      have hdoF := hinvFinal.deadFormsOuter
      have hinvF₀ := hinvFinal
      have hhidF : (Env.consAnonList vals.reverse (Env.consAnonList held cur)).hidden.toFinset ∩
          Γ.lifetimes = ∅ := by
        simpa only [consAnonList_append] using hinvFinal.hiddenWf.2.1
      obtain ⟨⟨hwfStack, hanon, hfrozen, hanch⟩, hclosedStack, hacycFinal, hhwStack, hpin, hlinks,
        hfks, horc, hac⟩ := hinvFinal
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
              (Value.adt T n true none τargs vals [] none false)
              (Env.consAnonList held cur)) := by
        exact Env.ClosedCycles.consAnon
          (w := Value.adt T n true none τargs vals [] none false)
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
          (rfl.trans hfieldTypes)
          (by omega) hcompat hτargsWf
      refine ⟨cur,
        .adt T n true none τargs vals [] none false,
        ?_, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.cons rfl rfl hlenEnvs henvFirst.symm hd hn hlenτ
          (fun j hj => hτargsWf _ (List.getElem_mem hj)) rfl (by omega)
          (fun k hk => by
            have hck := hcompat k hk (by omega)
            subst hfieldTypes
            rw [BC.TypeDecl.getElem_fieldTypes] at hck
            exact hck)
          hlenVals hevals (by simp [henvLast])
      · have hp := Env.hidden_consAnon_stack_perm (Ω := Env.consAnonList held cur)
          (w := .adt T n true none τargs vals [] none false) (vs := vals)
          (by simp only [Value.hidden, List.nil_append])
        rw [← consAnonList_append] at hp
        have hp2T := Env.HiddenPinned2W.consAnonList_swap (A := vals.reverse ++ held)
          (B := Value.adt T n true none τargs vals [] none false :: held) hp2F
            (fun a => hp.mem_iff) (fun q => by
              simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_cons,
                List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse])
        have hkT : Env.SimKitB D Δ Γ
            (Env.consAnonList (Value.adt T n true none τargs vals [] none false :: held) cur) :=
          hkF.consAnon_stack (.inr ⟨_, _, _, rfl⟩)
        have hAT : ∀ q, q ∈ (Env.consAnonList
              (Value.adt T n true none τargs vals [] none false :: held) cur).anchors ↔
            q ∈ (Env.consAnonList (vals.reverse ++ held) cur).anchors := fun q => by
          simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_cons,
            List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse]
        have hkhT : Env.SimKitH D Δ Γ (Value.adt T n true none τargs vals [] none false :: held) cur :=
          Env.SimKitH.stack_w2 hdoF (consAnonList_append _ _ _) hkT (fun e c hc => by
              cases e with
              | field i =>
                  simp only [Value.childAt] at hc
                  exact ⟨List.mem_of_getElem? hc, ⟨c, hc, trivial⟩⟩
              | _ => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ h => by cases h) (fun a => hp.mem_iff) hAT
        /- F‴ₕ (round m208A): the stack collapse keeps its subjects (`Env.fksCorr_stack_m208A`). -/
        have hfvaT := Env.FksViewHidUnprot_m112D.stack_m208A hinvF₀.fksViewHidUnprot
          hinvF₀.hiddenPinned hinvF₀.hiddenWf (consAnonList_append _ _ _) (fun e c hc => by
              cases e with
              | field i =>
                  simp only [Value.childAt] at hc
                  exact ⟨List.mem_of_getElem? hc, ⟨c, hc, trivial⟩⟩
              | _ => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ h => by cases h) (fun a => hp.mem_iff) hAT
        refine Env.SimInvariant.PreFlip.toSimBO_m90I (hk := hkT) (hkh := hkhT) (hfva := hfvaT)
          /- round m248B: `outer_unexposed` across the stack collapse (frames below and anchor
             pairs kept) -/
          (hou := hinvF₀.outerUnexposed.of_outFrames_anchors_m244B
            (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl subset_rfl
            hAT)
          (hnf := hinvF₀.outerNFSyn.of_outFramesIff_m354A
            (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl
            (fun a => hp.mem_iff) hAT)
          (hrb := by
            refine Env.RbHiddenEq.pack_m418B (vs := vals) (by
              simpa only [consAnonList_append] using hinvF₀.rbHiddenEq)
              (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
              fun a ha => hp.mem_iff.mp ha
            cases e with
            | field i =>
                simp only [Value.childAt] at he
                exact List.mem_of_getElem? he
            | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he)
          (hmb := hinvF₀.outerMbSyn.of_outFramesIff_m367B
            (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl
            (fun a => hp.mem_iff) hAT)
          (hpin2V := hinvF₀.curHiddenPinned2V.consAnonList_swap (fun a => hp.mem_iff) hAT)
          (hhpin2V := hinvF₀.heldHiddenPinned2V.pack
            (fun _ _ _ _ _ _ h => by cases h)
            (fun e c hc => by
              cases e with
              | field _ => simp only [Value.childAt] at hc; exact List.mem_of_getElem? hc
              | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc)
            (fun a => hp.mem_iff) hAT)
          (hks := Env.SimKitKS.of_outFramesB hinvF₀ (by
            rw [Env.outFrames_consAnonList
                (Value.adt T n true none τargs vals [] none false :: held),
              Env.outFrames_consAnonList])
            (fun a => hp.mem_iff) hAT)
          (hhh := hhhF.pack hp fun a ha => Value.toBC_lifetimes_cons ha)
          (hlo := (hinvF₀.outerHeld_m98I _ (fun a => hp.mem_iff)
            (fun q hq => (hAT q).mpr hq)).1)
          (hplo := (hinvF₀.outerHeld_m98I _ (fun a => hp.mem_iff)
            (fun q hq => (hAT q).mpr hq)).2) (hvf := (by
          have hvfP : Env.VarPayloadsFrozen Γ (Env.consAnonList vals.reverse (Env.consAnonList held cur)) := by
            simpa only [consAnonList_append] using hvfF
          refine hvfP.of_consAnonList.consAnon fun w hw => ?_
          simp only [Call.varPayloads, List.mem_flatMap] at hw
          obtain ⟨v, hv, hw⟩ := hw
          exact hvfP.held v (List.mem_reverse.mpr hv) w hw)) ⟨⟨?_, fun hm hb => by
            rw [show Env.consAnonList (Value.adt T n true none τargs vals [] none false :: held) cur =
                Env.consAnon (.adt T n true none τargs vals [] none false)
                  (Env.consAnonList held cur) from rfl,
              (Env.hctx_consAnon_adt_nil Γ T n true none τargs vals none false
                (Env.consAnonList held cur)),
              ← consAnonList_append]
            exact hanon hm hb,
          (Env.OuterFramesFrozen.consAnon_stack
          (w := .adt T n true none τargs vals [] none false)
          (by simpa only [consAnonList_append] using hfrozen.stored)).toOuterFrozen
            (by simpa only [consAnonList_append] using
              Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_adt_nil Γ T n true none τargs vals none
                false (Env.consAnonList held cur))), (Env.OuterAnchAtP_m160A.consAnon_stack
          (w := .adt T n true none τargs vals [] none false)
          (by simpa only [consAnonList_append] using hanch.stored)).toStored
            (by simpa only [consAnonList_append] using
              Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_adt_nil Γ T n true none τargs vals none
                false (Env.consAnonList held cur)))⟩,
          ?_, ?_, ?_,
          (Env.selfrefFields_consAnon_stack (.inr ⟨_, _, _, rfl⟩) ⟨hpin, hlinks, hfks⟩).1,
          (Env.selfrefFields_consAnon_stack (.inr ⟨_, _, _, rfl⟩) ⟨hpin, hlinks, hfks⟩).2.1,
          (Env.selfrefFields_consAnon_stack (.inr ⟨_, _, _, rfl⟩) ⟨hpin, hlinks, hfks⟩).2.2,
          horc.consAnonList (held := vals.reverse ++ held)
            (held' := .adt T n true none τargs vals [] none false :: held)
            (fun q hq => hq) (fun a => hp.mem_iff)
            (by
              rw [show Env.consAnonList (Value.adt T n true none τargs vals [] none false :: held)
                  cur = Env.consAnon (.adt T n true none τargs vals [] none false)
                    (Env.consAnonList held cur) from rfl,
                (Env.hctx_consAnon_adt_nil Γ T n true none τargs vals none false
                  (Env.consAnonList held cur)),
                ← consAnonList_append]),
          Env.AnchorsContained.consAnon_stack (vals := vals)
            (by simpa only [consAnonList_append] using hac) (fun a => by
              rw [← consAnonList_append]; exact hp.mem_iff)
            (fun p ⟨u, hu, hp⟩ => by
              rw [Value.anchorList_cons]; exact List.mem_flatMap.mpr ⟨u, hu, hp⟩)
            fun _ h => h,
          hp2T,
          haaF.of_subset fun q hq => by
            simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_cons,
              List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse] at hq ⊢
            tauto,
          Env.FrozenKillSteps2W.ofReal
            (Env.FrozenKillStepsHeld2.consAnon_stack (.inr ⟨_, _, _, rfl⟩) hf2F),
          hinvF₀.upWf.congr (by simp) (fun a ha => hp.mem_iff.mpr ha) (fun p hp' => (hAT p).mp hp')
            (fun x w hb _ hβ => by
              rw [Env.bindings_consAnonList, List.mem_append] at hb
              rcases hb with hleft | hright
              · obtain ⟨u, _, hu⟩ := List.mem_map.mp hleft
                cases hu
              · exact ⟨x, w, by
                  rw [Env.bindings_consAnonList]
                  exact List.mem_append_right _ hright, hβ⟩)⟩
        · simpa [Env.consAnonList] using hwfCons
        · exact hclosedAdt
        · exact Env.BorrowDepAcyclic.cons_of_stack
            (by rw [← consAnonList_append]; exact hacycFinal)
        · simpa [Env.consAnonList] using
            (Env.HiddenWf.consAnon_stack (w := .adt T n true none τargs vals [] none false)
              (by simpa only [consAnonList_append] using hhwStack)
              (by simp only [Value.hidden, List.nil_append]) (fun h => ⟨rfl, h⟩))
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
      · exact hchoices.cons hPFinal

/-- A stack property is a held-indexed one (round m106I). -/
theorem OperandRealizationWithNamespace.toH_m106I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ν : SymbolicId → SymbolicId} {P : Env → Prop}
    (h : OperandRealizationWithNamespace D Δ Γ ν P) :
    OperandRealizationWithNamespaceH D Δ Γ ν (fun held Ω => P (Env.consAnonList held Ω)) where
  move := h.move
  copy := h.copy
  lit := h.lit
  literalValue := h.literalValue
  tuple := fun {held Ω vals} hP => by
    rw [consAnonList_append] at hP
    exact h.tuple (Ω := Env.consAnonList held Ω) hP
  cons := fun {held Ω vals T n τargs} hP => by
    rw [consAnonList_append] at hP
    exact h.cons (Ω := Env.consAnonList held Ω) hP

/-- Build composite witnesses from a complete primitive-choice certificate (stack property). -/
theorem operand_sim_held_realization_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env} {ν : SymbolicId → SymbolicId}
    {P : Env → Prop} (hchoices : OperandRealizationWithNamespace D Δ Γ ν P)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBCWithSymbolicIds ν = Ω_r →
      P (Env.consAnonList held Ω) →
      OpSimHeldWithNamespace D Δ Γ ν P held Ω op τ Ω_r' :=
  fun hinv hΩ hP => operand_sim_held_realization_of_namespaceH_m106I hchoices.toH_m106I hbc hinv hΩ hP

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

/-- The anchor pairs of the held values are among those of a value packing them. -/
theorem Env.anchors_consAnonList_reverse_sub {Ω : Env} {vals : List Value} {w : Value}
    (hw : ∀ p, (∃ u ∈ vals, p ∈ u.anchorList) → p ∈ w.anchorList) :
    ∀ p ∈ (Env.consAnonList vals.reverse Ω).anchors, p ∈ (Env.consAnon w Ω).anchors := by
  intro p hp
  rw [Env.anchors_consAnonList, List.mem_append, List.mem_flatMap] at hp
  rw [Env.anchors_consAnon, List.mem_append]
  rcases hp with ⟨u, hu, hp⟩ | hp
  · exact .inl (hw p ⟨u, List.mem_reverse.mp hu, hp⟩)
  · exact .inr hp

/-- Packing held values into a tuple or a constructor application. -/
theorem Env.AnonPinnedAbove.pack_tuple {N : Nat} {Ω : Env} {vals : List Value}
    (h : Env.AnonPinnedAbove Γ N (Env.consAnonList vals.reverse Ω)) :
    Env.AnonPinnedAbove Γ N (Env.consAnon (.tuple vals) Ω) :=
  h.pack (fun a ha => Values.mem_initLfts.mp (by simpa only [Value.initLfts] using ha))
    (fun a ha => Values.mem_hidden.mp (by simpa only [Value.hidden] using ha))
    (Env.anchors_consAnonList_reverse_sub fun p ⟨u, hu, hp⟩ => by
      rw [Value.anchorList_tuple]; exact List.mem_flatMap.mpr ⟨u, hu, hp⟩)

theorem Env.AnonPinnedAbove.pack_cons {N : Nat} {Ω : Env} {vals : List Value} {T : String}
    {n : Nat} {αs : Option AdtHeader} {τargs : List BC.Ty}
    (h : Env.AnonPinnedAbove Γ N (Env.consAnonList vals.reverse Ω)) :
    Env.AnonPinnedAbove Γ N (Env.consAnon (.adt T n true αs τargs vals [] none false) Ω) :=
  h.pack (fun a ha => Values.mem_initLfts.mp (by simpa only [Value.initLfts] using ha))
    (fun a ha => Values.mem_hidden.mp (by simpa only [Value.hidden, List.nil_append] using ha))
    (Env.anchors_consAnonList_reverse_sub fun p ⟨u, hu, hp⟩ => by
      have e : (Value.adt T n true αs τargs vals [] none false).anchorList =
          vals.flatMap Value.anchorList := by
        simp [Value.anchorList, Value.folds, Values.folds_eq_flatMap, List.flatMap_assoc,
          foldAnchors]
        rfl
      rw [e]; exact List.mem_flatMap.mpr ⟨u, hu, hp⟩)

/-- Packing held values into a tuple keeps clause 2 (P33). -/
theorem Env.AnonPinned2Above.pack_tuple {N : Nat} {Ω : Env} {vals : List Value}
    (h : Env.AnonPinned2Above Γ N (Env.consAnonList vals.reverse Ω)) :
    Env.AnonPinned2Above Γ N (Env.consAnon (.tuple vals) Ω) :=
  h.pack (fun _ _ _ _ _ _ h => by cases h)
    (fun e c hc => by
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
      | field => ?_
      simp [Value.childAt] at hc
      exact List.mem_of_getElem? hc)
    (fun a => (Env.hidden_consAnon_stack_perm (Ω := Ω) (w := .tuple vals) (vs := vals)
      rfl).mem_iff)
    (fun q => by
      simp only [Env.anchors_consAnon, Env.anchors_consAnonList, Value.anchorList_tuple,
        List.mem_append, List.mem_flatMap, List.mem_reverse])

/-- Packing held values into a constructor application keeps clause 2 (P33). -/
theorem Env.AnonPinned2Above.pack_cons {N : Nat} {Ω : Env} {vals : List Value} {T : String}
    {n : Nat} {αs : Option AdtHeader} {τargs : List BC.Ty}
    (h : Env.AnonPinned2Above Γ N (Env.consAnonList vals.reverse Ω)) :
    Env.AnonPinned2Above Γ N (Env.consAnon (.adt T n true αs τargs vals [] none false) Ω) :=
  h.pack (fun _ _ _ _ _ _ h => by cases h)
    (fun e c hc => by
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
      | field => ?_
      simp [Value.childAt] at hc
      exact List.mem_of_getElem? hc)
    (fun a => (Env.hidden_consAnon_stack_perm (Ω := Ω)
      (w := .adt T n true αs τargs vals [] none false) (vs := vals)
      (by simp [Value.hidden])).mem_iff)
    (fun q => by
      have e : (Value.adt T n true αs τargs vals [] none false).anchorList =
          vals.flatMap Value.anchorList := by
        simp [Value.anchorList, Value.folds, Values.folds_eq_flatMap, List.flatMap_assoc,
          foldAnchors]
        rfl
      simp only [Env.anchors_consAnon, Env.anchors_consAnonList, e,
        List.mem_append, List.mem_flatMap, List.mem_reverse])

/-- The copy branch of the held-prefix realization: the base view of the copied place. -/
theorem opCopy_anonPinnedStep_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω Ω' : Env} {p : BC.Place} {v : Value} {τ τ' : BC.Ty} {π : BC.Path}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (he : EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) v (Env.consAnonList held Ω'))
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .immut τ π) (hc : BC.Copy D Δ.toBC τ τ')
    (ht : v.toBCWithSymbolicIds ν = τ') :
    Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.Env.PlaceProj Γ Ω.toBC p .immut (τ.substSymbolicIds ρ) π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hacc.substSymbolicIds ρ
  have hto₀ : v.toBC = τ'.substSymbolicIds ρ := by
    rw [← ht]
    simp only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id]
  exact EvalOp.copy_anonPinnedStep he hhw hacc₀ (hc.substSymbolicIds ρ) hto₀

/-- `operand_sim_held_of_namespace`, also keeping `hidden_pinned` of the held values: the result
    carries no hidden initial lifetime. -/
theorem operand_sim_held_pinned_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') {held : List Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω) (hΩ : Ω.toBCWithSymbolicIds ν = Ω_r)
    (hp : Env.HeldPinned Γ held Ω) :
    ∃ Ω' v, EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Env.HeldPinned Γ (v :: held) Ω' := by
  have hchoices : OperandRealizationWithNamespace D Δ Γ ν
      (Env.AnonPinnedAbove Γ Ω.bindings.length) := by
    constructor
    · intro held' Ω'' p τ π Ω_r' hinv' hP hacc hm hw
      obtain ⟨Ω₂, v, he, hi, hb, ht, hstep⟩ := opMove_sim_held_of_namespace hinj hinv' hacc hm hw
      exact ⟨Ω₂, v, he, hi, hb, ht, hstep _ hP⟩
    · intro held' Ω'' p τ τ' π hinv' hP hacc hc
      obtain ⟨Ω₂, v, he, hi, hb, ht⟩ := opCopy_sim_held_of_namespace hinj hinv' hacc hc
      exact ⟨Ω₂, v, he, hi, hb, ht,
        opCopy_anonPinnedStep_of_namespace hinj he hinv'.hiddenWf hacc hc ht _ hP⟩
    · intro held' Ω'' lv hinv' hP
      obtain ⟨Ω₂, v, he, hi, hb, ht⟩ := opLit_sim_held_of_namespace (lv := lv) ν hinv'
      exact ⟨Ω₂, v, he, hi, hb, ht, EvalOp.lit_anonPinnedStep he _ hP⟩
    · intro held' Ω'' lv hinv' hP
      obtain ⟨Ω₂, v, he, hi, hb, ht⟩ := opLiteralValue_sim_held_of_namespace (lv := lv) ν hinv'
      exact ⟨Ω₂, v, he, hi, hb, ht, EvalOp.lit_anonPinnedStep he _ hP⟩
    · intro Ω₀ vals hP
      exact hP.pack_tuple
    · intro Ω₀ vals T n αs τargs hP
      exact hP.pack_cons
  obtain ⟨Ω', v, he, hi, hb, ht, hP⟩ :=
    operand_sim_held_realization_of_namespace hchoices hbc hinv hΩ
      (Env.AnonPinnedAbove.of_heldPinned hp)
  have hlen : Ω'.bindings.length = Ω.bindings.length := by
    have h := EvalOp.bindings_length he
    simp only [Env.bindings_consAnonList, List.length_append] at h
    omega
  refine ⟨Ω', v, he, hi, hb, ht, ?_⟩
  rw [← hlen] at hP
  exact hP.heldPinned

/-- `operand_sim_held_pinned_of_namespace`, also keeping clause 2 (P33, `Env.HeldPinned2`) of the
    held values: moved values from L7.2 of the source, copies and literals without mutable
    borrow, packing field by field. -/
theorem operand_sim_held_pinned2_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') {held : List Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω) (hΩ : Ω.toBCWithSymbolicIds ν = Ω_r)
    (hp : Env.HeldPinned Γ held Ω) (hp2 : Env.HeldPinned2 Γ held Ω) :
    ∃ Ω' v, EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Env.HeldPinned Γ (v :: held) Ω' ∧ Env.HeldPinned2 Γ (v :: held) Ω' := by
  have hchoices : OperandRealizationWithNamespace D Δ Γ ν
      (fun E => Env.AnonPinnedAbove Γ Ω.bindings.length E ∧
        Env.AnonPinned2Above Γ Ω.bindings.length E) := by
    constructor
    · intro held' Ω'' p τ π Ω_r' hinv' hP hacc hm hw
      obtain ⟨Ω₂, v, he, hi, hb, ht, hstep, hstep2, -⟩ :=
        opMove_sim_held2_of_namespace hinj hinv' hacc hm hw
      exact ⟨Ω₂, v, he, hi, hb, ht, hstep _ hP.1, hstep2 _ hP.2⟩
    · intro held' Ω'' p τ τ' π hinv' hP hacc hc
      obtain ⟨Ω₂, v, he, hi, hb, ht⟩ := opCopy_sim_held_of_namespace hinj hinv' hacc hc
      exact ⟨Ω₂, v, he, hi, hb, ht,
        opCopy_anonPinnedStep_of_namespace hinj he hinv'.hiddenWf hacc hc ht _ hP.1,
        EvalOp.copy_anonPinned2Step he _ hP.2⟩
    · intro held' Ω'' lv hinv' hP
      obtain ⟨Ω₂, v, he, hi, hb, ht⟩ := opLit_sim_held_of_namespace (lv := lv) ν hinv'
      exact ⟨Ω₂, v, he, hi, hb, ht, EvalOp.lit_anonPinnedStep he _ hP.1,
        EvalOp.lit_anonPinned2Step he _ hP.2⟩
    · intro held' Ω'' lv hinv' hP
      obtain ⟨Ω₂, v, he, hi, hb, ht⟩ := opLiteralValue_sim_held_of_namespace (lv := lv) ν hinv'
      exact ⟨Ω₂, v, he, hi, hb, ht, EvalOp.lit_anonPinnedStep he _ hP.1,
        EvalOp.lit_anonPinned2Step he _ hP.2⟩
    · intro Ω₀ vals hP
      exact ⟨hP.1.pack_tuple, hP.2.pack_tuple⟩
    · intro Ω₀ vals T n αs τargs hP
      exact ⟨hP.1.pack_cons, hP.2.pack_cons⟩
  obtain ⟨Ω', v, he, hi, hb, ht, hP⟩ :=
    operand_sim_held_realization_of_namespace hchoices hbc hinv hΩ
      ⟨Env.AnonPinnedAbove.of_heldPinned hp, Env.AnonPinned2Above.of_heldPinned2 hp2⟩
  have hlen : Ω'.bindings.length = Ω.bindings.length := by
    have h := EvalOp.bindings_length he
    simp only [Env.bindings_consAnonList, List.length_append] at h
    omega
  refine ⟨Ω', v, he, hi, hb, ht, ?_, ?_⟩
  · have h1 := hP.1
    rw [← hlen] at h1
    exact h1.heldPinned
  · have h2 := hP.2
    rw [← hlen] at h2
    exact h2.heldPinned2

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
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := opMove_sim_held_of_namespace hinj hinv hacc hm hw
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
