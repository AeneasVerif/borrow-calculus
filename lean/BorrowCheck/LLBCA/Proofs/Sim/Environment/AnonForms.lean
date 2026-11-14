module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBValues
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorClosed
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # `anonDroppable_forms`: the forms of the mutable borrows of persistent anonymous bindings

`reports/bc3-hcs-design-v17.md` R27.16 item 2; adopted from `reports/bc3-inv-anon-phi.md` §4
(R-ANON-φ, TRUE, kernel-checked). Replaces the planned `anonDroppable_headerGood`: no header is used.

A mutable borrow read in a persistent anonymous binding along a path that enters no type-variable
payload is reached by the binding's LLBCα `Forgettable` derivation (`Env.AnonDroppable`):
Forgettable-Adt's field premises hold whatever `φ`, and the field context of an anchored
(Forget-MB, `φ = true`) fold is `Γ^Ω` itself (`Value.AnchorClosed.extend_eq`). The form is then the
premise of the borrow's own Forgettable-MutableBorrow node: the kill-step at its view
(`Env.CoreSimInvariant.anonDroppable_forms`), the full form when dead
(`…anonDroppable_deadForm`), and the kill-step at its initial lifetime (`…anonDroppable_killInit`,
the view is below it).

**Not covered:** borrows inside a type-variable payload (`.var` steps): Forgettable-Var has no
premise on the payload. BC headers do not exist there either (R27.10 F7). -/

theorem Env.mem_bindings_consAnonList {held : List Value} {Ω : Env} {p : Binder × Value}
    (h : p ∈ Ω.bindings) : p ∈ (Env.consAnonList held Ω).bindings := by
  induction held with
  | nil => exact h
  | cons u us ih =>
      simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons]
      exact .inr ih

/-- **`anonDroppable_forms`** (R27.16 item 2, R-ANON-φ TRUE): a mutable borrow read in a persistent
    anonymous binding along a path entering no type-variable payload has the kill-step at its view
    in `Γ^Ω`, whatever the folds above it. -/
theorem Env.CoreSimInvariant.anonDroppable_forms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) {v : Value}
    (hmem : (BC.Binder.anon, v) ∈ Ω.bindings)
    {P : PathElems} (hnv : ∀ e ∈ P, e ≠ .var)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).kill α) ∅ w τ_p := by
  have hwf := h.wellFormedAndLive.toWellFormed
  have hm0 := Env.mem_bindings_consAnonList (held := held) hmem
  obtain ⟨_, _, hmb⟩ := Forgettable.anonDescend hwf.declsWf (h.anonDroppable hmem rfl)
    (hwf.bindingsWf _ hm0)
    (fun η hη => by
      rw [Env.hctx_live_mem_iff]
      exact .inr (List.mem_flatMap.mpr ⟨_, hm0, hη⟩))
    (Env.anchorClosed_of_mem hm0) hnv hr
  exact (Forgettable.mutBorrow_inv hmb).1

/-- `anonDroppable_forms` for a dead borrow: its full form in `Γ^Ω` (the dead full form of
    `frozen_kill_steps`). -/
theorem Env.CoreSimInvariant.anonDroppable_deadForm {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω)
    {v : Value} (hmem : (BC.Binder.anon, v) ∈ Ω.bindings)
    {P : PathElems} (hnv : ∀ e ∈ P, e ≠ .var)
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ w τ_p :=
  h.anonDroppable_forms hmem hnv hr

/-- `anonDroppable_forms` at the initial lifetime: the kill-step at `α₀` (the live clause of
    `frozen_kill_steps`), since the view is below `α₀` (local well-formedness) and killing a longer
    lifetime is a weakening (`BC.Ctx.Le.kill_le`). -/
theorem Env.CoreSimInvariant.anonDroppable_killInit {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω)
    {v : Value} (hmem : (BC.Binder.anon, v) ∈ Ω.bindings)
    {P : PathElems} (hnv : ∀ e ∈ P, e ≠ .var)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).kill (some α₀)) ∅ w τ_p := by
  have hwf := h.wellFormedAndLive.toWellFormed
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (Env.mem_bindings_consAnonList (held := held) hmem)
  have hle := hwf.view_le_init (π_b := ⟨i, P⟩) (EnvRead.iff_bindings.mpr ⟨_, v, hi, hr⟩)
  exact HasType.mono (BC.Ctx.Le.kill_le hle) (h.anonDroppable_forms hmem hnv hr)

/-! ### `dead_forms_anon` (R27.23 §5 item 4, R27.26 §3)

No dead plain borrow sits under a type-variable payload: `var_frozen` makes every payload frozen, and
a plain dead borrow (view `∅`) is not frozen (`Read.frozen_var_ancestor`). -/

/-! ### Item 4: persistent anonymous bindings -/

/-- **`anonDeadForm`** (R27.23 §5 item 4, from `anon_droppable` and `var_frozen`): a dead plain
    mutable borrow read in a persistent anonymous binding (not a held value) of
    `Env.consAnonList held Ω` has its form in `Γ^Ω`. No IFHC or frame premise is needed. -/
theorem Env.CoreSimInvariant.anonDeadForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω))
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hge : held.length ≤ π.pos)
    (hanon : ∃ u, (Env.consAnonList held Ω).bindings[π.pos]? = some (BC.Binder.anon, u)) :
    HasType D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ w τ_p := by
  obtain ⟨b, v, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨u, hu⟩ := hanon
  rw [hb] at hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
  have hnv := hvf.deadMB_varFree (List.mem_of_getElem? hb) hrd
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simpa using hge)] at hb
  exact h.anonDroppable_deadForm (List.mem_of_getElem? hb) hnv hrd

/-- **`dead_forms_anon` is a theorem of the core invariant and `var_frozen`** (R27.22 §1,
    R27.23 §2, R27.26 §3). -/
theorem Env.CoreSimInvariant.deadFormsAnon {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)) : Env.DeadFormsAnon D Δ Γ held Ω :=
  fun _ _ _ _ _ _ hr hpa _ => h.anonDeadForm hvf hr hpa.1 hpa.2.2

/-- `Env.CoreSimInvariant.anonDeadForm` from the simulation invariant. -/
theorem Env.SimInvariant.anonDeadForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hge : held.length ≤ π.pos)
    (hanon : ∃ u, (Env.consAnonList held Ω).bindings[π.pos]? = some (BC.Binder.anon, u)) :
    HasType D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ w τ_p :=
  h.core.anonDeadForm h.varFrozen hr hge hanon

/-- **`dead_forms_anon` at a `sim_inv` state** (R27.26 §3): derived from the forgettability of the
    anonymous bindings and `var_frozen`; not a field of `Env.SimInvariant`. -/
theorem Env.SimInvariant.deadFormsAnon {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.DeadFormsAnon D Δ Γ held Ω :=
  h.core.deadFormsAnon h.varFrozen

end BorrowCheck.LLBCA

end
