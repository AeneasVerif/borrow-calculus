module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinsPending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LiveFullVacuity
public import BorrowCheck.BC.Proofs.Tactics.Lemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FrzPersistSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

/-!
# The invariant kit through the End exit (KI-b)

Between Reorg-EndLifetimes and the end of policy P's exit pins the simulation carries `sim_inv`
with pins pending (`Env.SimInvariantPending`), which has no field of the invariant kit
(`Env.SimKitH`). The stored half of the kit (`Env.SimKitB`) is carried alongside, in the
form the exit steps keep (`Env.ExitKit`): `pmb_anchors_hidden` and `phi_fold_exists`, which give
`Env.SimKitB` at the exit (`Env.ExitKit.toSimKit`). The dead-form conjuncts of the kit are not carried (R27.26 R2b: no exit step reads them). `pinned_dead_forms` and `dead_forms` are derived conjuncts of the invariant
(`Env.SimInvariant.pinnedDeadForms`; the derivation of `dead_forms`, unreached, was deleted in
round m215B), so the exit owes neither.

This file has the kit, its exit form, and its preservation by one pin
(Reorg-PinDeadMutableBorrow). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The stored half of the invariant kit in the form the End exit carries**
    (`reports/bc3-hcs-design-v17.md` R27.16, KI-b): `pmb_anchors_hidden`, `phi_fold_exists`.
    Proof-side. -/
structure Env.ExitKit (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ Ω
  phiFoldExists : Env.PhiFoldExists Ω

/-- The End-exit kit as the post-phase wrap walk carries it from the closing drop. Proof-side. -/
structure Env.ExitKitRest (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ Ω
  phiFoldExists : Env.PhiFoldExists Ω

/-- The End-exit kit from the wrap walk's form. -/
theorem Env.ExitKitRest.toExitKit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ExitKitRest D Δ Γ Ω) : Env.ExitKit D Δ Γ Ω :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩

/-- The kit gives its End-exit form. -/
theorem Env.SimKitH.toExitKit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimKitH D Δ Γ [] Ω) : Env.ExitKit D Δ Γ Ω :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩

/-- **The stored half of the kit at the End exit** from its exit form. -/
theorem Env.ExitKit.toSimKit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ExitKit D Δ Γ Ω) : Env.SimKitB D Δ Γ Ω :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩

/-! ### `phi_fold_exists` across a write -/

/-- A write into a folded value keeps its constructor data. -/
theorem Write.adt_target_inv {old nv : Value} {S : PathElems} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : Write old S nv (.adt T n cons hdr τs vs ηs ζ φ))
    (hS : S ≠ []) : ∃ vs₀, old = .adt T n cons hdr τs vs₀ ηs ζ φ := by
  cases h with
  | base hp _ => exact absurd hp hS
  | fieldAdt hv _ _ hout _ =>
      subst hv
      simp only [Value.adt.injEq] at hout
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hout
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- **A write keeps `phi_fold_exists`** when every Forget-MutableBorrow fold read in the written
    value hides a lifetime: an ancestor of the written position keeps its constructor data
    (`Write.adt_target_inv`). -/
theorem Env.PhiFoldExists.envWrite_reads {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Ω.PhiFoldExists) (hw : EnvWrite Ω π nt Ω')
    (hnt : ∀ {Q : PathElems} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime},
      Read nt Q (.adt T n cons hdr τs vs ηs ζ true) → ηs ≠ []) :
    Ω'.PhiFoldExists := by
  intro ρ T n cons hdr τs vs ηs ζ hr
  obtain ⟨hl, hwv, rfl⟩ := hw
  cases hr with
  | base hl' hr' =>
      by_cases hpos : π.pos = ρ.pos
      · rw [← hpos, Env.lookup_update_self hl] at hl'
        cases hl'
        rcases hwv.read_cases hr' with ⟨-, hs⟩ | ⟨S, -, hn⟩ | ⟨S, -, hSne, old, hold, hwo⟩
        · exact h (.base (hpos ▸ hl) hs)
        · exact hnt hn
        · obtain ⟨vs₀, rfl⟩ := hwo.adt_target_inv hSne
          exact h (.base (hpos ▸ hl) hold)
      · rw [Env.lookup_update_ne hpos] at hl'
        exact h (.base hl' hr')

/-- **A write of a node with the same children keeps `phi_fold_exists`**, when the node, if it is
    a Forget-MutableBorrow fold, hides a lifetime. -/
theorem Env.PhiFoldExists.envWrite_sameChildren {Ω Ω' : Env} {π : Path} {old nt : Value}
    (h : Ω.PhiFoldExists) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hch : ∀ e, nt.childAt e = old.childAt e)
    (hroot : ∀ {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime},
      nt = .adt T n cons hdr τs vs ηs ζ true → ηs ≠ []) :
    Ω'.PhiFoldExists := by
  refine h.envWrite hw fun {Q} T n cons hdr τs vs ηs ζ hq => ?_
  cases Q with
  | nil => exact hroot (Read.det (.base rfl rfl) hq)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hq
      cases hr with
      | base hl hro =>
          exact h (π := π ++ (e :: Q))
            (.base hl (hro.append (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hrc⟩)))

/-! ### Headers across a write -/

/-- A path visible up to folded values enters no type-variable payload. -/
theorem Value.VisibleAlongUpToFolded.var_not_mem : ∀ {v : Value} {P : PathElems},
    v.VisibleAlongUpToFolded P → PathElem.var ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlongUpToFolded.var_not_mem (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨c, -, hc⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlongUpToFolded.var_not_mem hc

/-- **A BC header's path enters no type-variable payload.** -/
theorem Env.BCHeaderAt.var_not_mem {D : BC.DeclCtx} {Ω : Env} {π : Path} {β : Option Lifetime}
    {P C : BC.Ty} (h : Ω.BCHeaderAt D π β P C) : PathElem.var ∉ π.projs := by
  cases h with
  | visible hvp _ _ =>
      obtain ⟨x, v, -, hv⟩ := hvp
      exact Value.VisibleAlong.var_not_mem _ hv
  | folded _ hpr hvf _ _ hvis =>
      obtain ⟨x, v, -, hv⟩ := hvf
      rw [hpr]
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hv.var_not_mem, Value.VisibleAlong.var_not_mem _ hvis⟩

/-- **A write keeps the BC headers of the positions disjoint from it** (the read, visibility and
    folded field types there are kept: `Value.HeaderAt.retype_fwd_np`). -/
theorem Env.BCHeaderAt.write_fwd_disjoint {D : BC.DeclCtx} {Ω Ω' : Env} {π ρ : Path}
    {old nt : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hd : Path.Disjoint π ρ)
    {β : Option Lifetime} {P C : BC.Ty} (h : Ω.BCHeaderAt D ρ β P C) :
    Ω'.BCHeaderAt D ρ β P C := by
  obtain ⟨b, v, hb, hh⟩ := Env.bcHeaderAt_iff_value.mp h
  by_cases hpos : ρ.pos = π.pos
  · obtain ⟨hl, hwr, hΩ⟩ := hw
    rename_i root out
    subst hΩ
    have hl' : Ω.lookup π.pos = some v := by simp [Env.lookup, ← hpos, hb]
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    have hro : Read root π.projs old := by
      cases hr with
      | base hl₂ hr₂ =>
          rw [hl] at hl₂
          cases hl₂
          exact hr₂
    have hS : ∀ T, ρ.projs ≠ π.projs ++ T := fun T hT => hd.1 ⟨hpos.symm, T, hT.symm⟩
    have hP : ∀ T, π.projs ≠ ρ.projs ++ T := fun T hT => hd.2 ⟨hpos, T, hT.symm⟩
    refine Env.bcHeaderAt_iff_value.mpr ⟨b, out, ?_,
      hh.retype_fwd_np hwr hro hS hP⟩
    rw [hpos, Env.bindings_update Ω π.pos out (by rw [← hpos]; exact hb),
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp (by rw [← hpos]; exact hb)).1]
  · exact Env.bcHeaderAt_iff_value.mpr ⟨b, v, by rw [hw.bindings_getElem?_ne hpos]; exact hb, hh⟩

end BorrowCheck.LLBCA

end

