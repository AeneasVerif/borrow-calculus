/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnContext — the caller context after a return

  Lemma L-R1 of the frame-check redesign (`reports/selfref-frozen-avoidance.md`, §5.6): the
  lifetimes live in the final context `Γ'` of a callee stay live in `Γ ◁ Γ'`, and the
  lifetime orders derivable in `Γ'` stay derivable in `Γ ◁ Γ'`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Retake
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Under the first point of `hidden_wf`, the BC view `toBC(Γ)` derives every order
    derivable in `Γ`: same constraints, and the lifetimes dead in `Γ` are dead in it. -/
theorem LftCtx.HiddenCtxWf.ctxLe_toBC {Γ : LftCtx} (hw : Γ.HiddenCtxWf) :
    BC.Ctx.Le Γ.toLftCtx Γ.toBC :=
  ⟨fun c hc => .assum (by rw [hw.toBC_constraints]; exact hc),
    fun x hx => .mem fun hl => hx (hw.live hl)⟩

/-- **L-R1 (i).** A lifetime live in the final context `Γ'` of a callee is live in the
    caller's context `Γ ◁ Γ'` after the return, when `toBC(Γ') ≤ toBC(freeze(Γ))`. -/
theorem LftCtx.retake_live_of_callee {Γ Γ' : LftCtx} (hw : Γ.HiddenCtxWf)
    (hw' : Γ'.HiddenCtxWf) (hle : BC.LftCtx.Le Γ'.toBC Γ.freeze.toBC) {α : Lifetime}
    (hα : α ∈ Γ'.live) : α ∈ (Γ.retake Γ').live := by
  rw [(LftCtx.retake_sets Γ' hw).1]
  by_cases hh : α ∈ Γ'.hidden
  · exact Finset.mem_union_right _ hh
  · refine Finset.mem_union_left _ ?_
    have hbc : BC.LftLive Γ.freeze.toBC α :=
      hle.1 α (hw'.toBC_live_iff.mpr ⟨hα, hh⟩)
    obtain ⟨hl, hnh⟩ := hw.freeze.toBC_live_iff.mp hbc
    exact Finset.mem_sdiff.mpr ⟨hl, hnh⟩

/-- **L-R1 (ii).** An order derivable in the final context `Γ'` of a callee is derivable
    in the caller's context `Γ ◁ Γ'` after the return, when `toBC(Γ') ≤ toBC(freeze(Γ))`
    and the hidden lifetimes of `Γ'` are not visible in `Γ`. A hidden lifetime of `Γ'` is
    unconstrained, so it only outlives itself; any other order goes through
    `toBC(Γ') ≤ toBC(freeze(Γ))`, whose constraints are those of `Γ ◁ Γ'`. -/
theorem LftCtx.retake_lftLe_of_callee {Γ Γ' : LftCtx} (hw : Γ.HiddenCtxWf)
    (hw' : Γ'.HiddenCtxWf) (hle : BC.LftCtx.Le Γ'.toBC Γ.freeze.toBC)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) {a b : Option Lifetime}
    (hab : BC.LftLe Γ'.toLftCtx a b) : BC.LftLe (Γ.retake Γ').toLftCtx a b := by
  rcases a with _ | x
  · exact .deadLe .empty
  by_cases hx : x ∈ Γ'.hidden
  · have hb : b = some x :=
      LftCtx.le_eq_of_unconstrained (hw'.1 hx) (fun α β hc he => (hw'.2.2 α β hc).1 (he ▸ hx))
        hab
    subst hb
    exact .refl rfl
  · have hfreeze : BC.LftLe Γ.freeze.toBC (some x) b :=
      hle.2.2 _ _ (hw'.ctxLe_toBC.lftLe hab)
    have hf := hw.freeze
    have hto : BC.Ctx.Le Γ.freeze.toBC Γ.toBC :=
      ⟨fun c hc => .assum (by
          rw [hf.toBC_constraints] at hc
          rw [hw.toBC_constraints]
          exact hc),
        fun y hy => .mem fun hl => hy (by
          rw [hw.toBC_live] at hl
          rw [BC.LftLive, hf.toBC_live]
          exact hl)⟩
    have hΓ := hto.lftLe hfreeze
    rw [← LftCtx.retake_toBC Γ' hw hdisj] at hΓ
    refine (LftCtx.retake_hiddenCtxWf Γ' hw hdisj).lftLe hΓ ?_
    intro z hz he
    cases he
    exact hx hz

/-- `Γ ◁ Γ'` is a weakening of the final context `Γ'` of a callee (the BC `Ctx.Le` used by
    `Value.WellFormed.mono_aux` to lift the well-formedness of the values back to the
    caller), when moreover the visible lifetimes of `Γ`, which `freeze(Γ)` freezes, are still
    live in `Γ'`. -/
theorem LftCtx.retake_ctxLe_of_callee {Γ Γ' : LftCtx} (hw : Γ.HiddenCtxWf)
    (hw' : Γ'.HiddenCtxWf) (hle : BC.LftCtx.Le Γ'.toBC Γ.freeze.toBC)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) (hkeep : Γ.live \ Γ.hidden ⊆ Γ'.live) :
    BC.Ctx.Le Γ'.toLftCtx (Γ.retake Γ').toLftCtx := by
  refine ⟨fun c hc => LftCtx.retake_lftLe_of_callee hw hw' hle hdisj (.assum hc),
    fun x hx => .mem fun hl => hx ?_⟩
  rw [(LftCtx.retake_sets Γ' hw).1] at hl
  rcases Finset.mem_union.mp hl with hl | hl
  · exact hkeep hl
  · exact hw'.1 hl

/-- A lifetime dead in `Γ ◁ Γ'` is dead in the final context `Γ'` of the callee
    (`hDeadBack` of `Value.WellFormed.mono_aux`). -/
theorem LftCtx.retake_dead_of_callee {Γ Γ' : LftCtx} (hw : Γ.HiddenCtxWf)
    (hw' : Γ'.HiddenCtxWf) (hle : BC.LftCtx.Le Γ'.toBC Γ.freeze.toBC) {α : Option Lifetime}
    (hd : BC.LftDead (Γ.retake Γ').toLftCtx α) : BC.LftDead Γ'.toLftCtx α := by
  cases hd with
  | empty => exact .empty
  | mem hn => exact .mem fun hl => hn (LftCtx.retake_live_of_callee hw hw' hle hl)

/-- **The well-formedness of a value lifted back to the caller after a return**
    (`reports/selfref-frozen-avoidance.md`, §5.6). `Γ ◁ Γ'` is a weakening of the final
    context `Γ'` of the callee (L-R1), which kills nothing more; the hidden lists of the value
    are hidden in `Γ'`, hence unconstrained in `Γ ◁ Γ'` (whose hidden set is that of `Γ'`), so
    `Forgettable` transports; and the payload check transports by `hP`, since the frozen set
    of `Γ ◁ Γ'` (that of `Γ`) does not contain that of `Γ'` in general. -/
theorem Value.WellFormed.retake_of_callee {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hw : Γ.HiddenCtxWf) (hw' : Γ'.HiddenCtxWf) (hle : BC.LftCtx.Le Γ'.toBC Γ.freeze.toBC)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) (hkeep : Γ.live \ Γ.hidden ⊆ Γ'.live)
    (hlists : v.hiddenLists ⊆ Γ'.hidden)
    (hP : ∀ (P : PathElems) (name : String) (u : Value), Read v P (.var name u) →
      u.FrozenValue Γ' → u.FrozenValue (Γ.retake Γ'))
    (hwf : v.WellFormed D Δ Γ' Α allowDead) :
    v.WellFormed D Δ (Γ.retake Γ') Α allowDead := by
  have hΓΓ' := LftCtx.retake_ctxLe_of_callee hw hw' hle hdisj hkeep
  have hwr := LftCtx.retake_hiddenCtxWf Γ' hw hdisj
  have hU : v.ListsUnconstrained (Γ.retake Γ').toLftCtx := by
    intro x hx
    have hxh : x ∈ (Γ.retake Γ').hidden := hlists hx
    exact .of_ne (hwr.1 hxh) fun c hc he => (hwr.2.2 c.shorter c.longer hc).1 (he ▸ hxh)
  exact Value.WellFormed.mono_aux_payload hD hΓΓ'
    (fun _ α hd => LftCtx.retake_dead_of_callee hw hw' hle hd)
    (fun hs h => Forgettable.mono_aux hΓΓ' (Or.inr (hU.of_subset hs)) h) hP hwf

end BorrowCheck.LLBCA

end
