module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsHeader
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.BC.Proofs.WeakenExcept

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # DF⁺ discharge lemmas: header-derived forms and the `hCP` lift (proof layer)

`reports/bc3-hcs-design-v17.md` R27.11 §1.1, R27.12 §1 and §4 (`reports/bc3-refute-r276.md` F1, F4).
Proof-only; no rule, invariant or theorem statement is changed.

* `Env.hCP_lift`, `Env.hCP_lift_killSet` (F4): a subtyping between hidden-free types in a context
  `Γ'` in which no hidden lifetime is live lifts to `Env.hctx Γ' Ω`. The source of `hCP` at an End is
  BC's `Endable` in `Γ.kill Α`, which is not above `Env.hctx Γ Ω`.
* `Env.headerTyping'` (live and dead): a mutable borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` under its BC
  header `&β mut (P | C)` has `P ≤ τ_p` at `∅` and `w ≤ C` at an index `filterLe α Α`, in
  `Env.hctx Γ Ω` (F1: not at `∅` for a live `α`), or (Dead-Right) its kill-step form.
* `Env.headerForm`: the give-back form `Ξ ⊢ w : τ_p` in every `Ξ ≥ Env.hctx Γ Ω` that kills the view
  `α` and in which the header is good (`C ≤ P`): the kill-step and view-kill-step clauses, and every
  clause of a dead borrow. The `_initDead` and `_killSet` corollaries cover the kill-step context
  and the consumer's killed context `Env.hctx (Γ.kill Α) Ω`. -/

/-! ### The `hCP` lift (R27.12 §4) -/

/-- A BC type naming no hidden lifetime of `Ω` (`C.HiddenFree Ω` in R27.12 §4). -/
def _root_.BorrowCheck.BC.Ty.HiddenFree (τ : BC.Ty) (Ω : Env) : Prop :=
  ∀ z ∈ Ω.hidden, z ∉ τ.fullLifetimes

/-- **The `hCP` lift** (R27.12 §4, refutation r276 F4). If no hidden lifetime of `Ω` is live in
    `Γ'`, a subtyping between hidden-free types in `Γ'` holds in `Env.hctx Γ' Ω`: `Env.hctx` only
    adds the hidden lifetimes, live, and anchor constraints (`BC.subtypeBlock_leExcept` with
    `Z = hidden(Ω)`). -/
theorem Env.hCP_lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {C P : BC.Ty}
    (hΓ' : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) (hC : C.HiddenFree Ω) (hP : P.HiddenFree Ω)
    (hΑ : ∀ z ∈ Ω.hidden, z ∉ Α.lifetimes)
    (h : BC.Subtype D Δ Γ' Α C P) :
    BC.Subtype D Δ (Env.hctx Γ' Ω) Α C P :=
  BC.subtypeBlock_leExcept.2.1 h _ _ (Env.hctx_leExcept_hidden Γ' Ω)
    (fun z hz => hΓ' z (List.mem_toFinset.mp hz))
    (fun z hz => hC z (List.mem_toFinset.mp hz))
    (fun z hz => hP z (List.mem_toFinset.mp hz))
    (fun z hz => hΑ z (List.mem_toFinset.mp hz))

open Classical in
/-- `Env.hCP_lift` for BC's End target `Γ.kill Α` (R27.12 §4): `hCP` from BC's `Endable` in the
    killed context lifts to `Env.hctx (Γ.kill Α) Ω`. -/
theorem Env.hCP_lift_killSet {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Alpha : Finset Lifetime} {C P : BC.Ty}
    (hhw : Env.HiddenWf Γ Ω) (hC : C.HiddenFree Ω) (hP : P.HiddenFree Ω)
    (h : BC.Subtype D Δ (Γ.kill Alpha) ∅ C P) :
    BC.Subtype D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ C P :=
  Env.hCP_lift (fun z hz hl => hhw.not_live z hz (Finset.mem_filter.mp hl).1) hC hP
    (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) h

open Classical in
/-- The killed context's hidden extension is above the hidden extension (`hidden_wf`). -/
theorem Env.hctx_le_hctx_killSet {Γ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (Alpha : Finset Lifetime)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∈ (Γ.kill Alpha).live) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
  Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
    (fun z hz hl => hhw.not_live z hz (Finset.mem_filter.mp hl).1) hup_live

/-- `Env.headerTypingB'` (with the Dead-Right outcome, the kill-step form) for a well-formed
    environment. -/
theorem Env.headerTyping' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C) :
    (∃ Α : BC.LftSet, BC.LftGe (Env.hctx Γ Ω) α β ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α) w.toBC C ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ P τ_p) ∨
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p :=
  Env.headerTypingB' hwf.declsWf hwf.bindingsWf hr hh

/-- `Env.headerFormB` for a well-formed environment. -/
theorem Env.headerForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ) (hdead : BC.LftDead Ξ α)
    (hCP : BC.Subtype D Δ.toBC Ξ ∅ C P) :
    HasType D Δ Ξ ∅ w τ_p :=
  Env.headerFormB hwf.declsWf hwf.bindingsWf hr hh hle hdead hCP

/-- `Env.headerForm_of_targetB` for a well-formed environment. -/
theorem Env.headerForm_of_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {P C : BC.Ty} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hh : Ω.BCHeaderAt D π_b β P C)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γ') (hCP : BC.Subtype D Δ.toBC Γ' ∅ C P) :
    HasType D Δ Γ' ∅ w τ_p :=
  Env.headerForm_of_targetB hwf.declsWf hwf.bindingsWf hr hh hle hCP

/-- The view of a mutable borrow is below its initial lifetime in `Γ^Ω` (local well-formedness). -/
theorem Env.WellFormed.view_le_init {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.LftLe (Env.hctx Γ Ω) α (some α₀) :=
  (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf).1

/-- **The derived kill-step** (FKS v1 conjunct 1, second clause, header-ful): in every context
    above `Γ^Ω` killing the initial lifetime `α₀` and in which the header is good, the kill-step
    form holds (the view is below `α₀`). With `Ξ = (Γ^Ω).killOpt α₀` this is the stored kill-step. -/
theorem Env.headerForm_initDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ) (hα₀ : BC.LftDead Ξ (some α₀))
    (hCP : BC.Subtype D Δ.toBC Ξ ∅ C P) :
    HasType D Δ Ξ ∅ w τ_p :=
  Env.headerForm hwf hr hh hle (hα₀.leDead (hle.lftLe (hwf.view_le_init hr))) hCP

/-- `Env.headerForm_initDead` at the stored kill-step context `(Γ^Ω).killOpt α₀`. -/
theorem Env.headerForm_killInit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hCP : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ C P) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p :=
  Env.headerForm_initDead hwf hr hh (BC.Ctx.Le.kill_self _ _) (BC.LftDead.killed _ _) hCP

/-- `Env.headerForm` at the stored view-kill-step context `(Γ^Ω).killOpt α` (FKS v1 conjunct 2,
    `CallerKillStepsV`). -/
theorem Env.headerForm_killView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hCP : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt α) ∅ C P) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p :=
  Env.headerForm hwf hr hh (BC.Ctx.Le.kill_self _ _) (BC.LftDead.killed _ _) hCP

/-- **End consumers** (R27.11 §1.3 row 1, R27.12 §4): BC's `Endable` in `Γ.kill Α` gives `C ≤ P`
    there; for hidden-free header types it lifts to `Env.hctx (Γ.kill Α) Ω` (`Env.hCP_lift_killSet`),
    which is above `Γ^Ω` (`hidden_wf`). So, whenever the view dies in the killed context, the form
    holds in `Env.hctx (Γ.kill Α) Ω`. Going down to `Γ.kill Α` itself is the existing
    anchor-closure route (`EnvRead.anchor_lftLe`). -/
theorem Env.headerForm_killSet {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    {Alpha : Finset Lifetime}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α)
    (hC : C.HiddenFree Ω) (hP : P.HiddenFree Ω)
    (hCP : BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ C P)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∈ (Γ.kill Alpha).live) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p :=
  Env.headerForm hwf hr hh (Env.hctx_le_hctx_killSet hhw Alpha hup_live) hdead
    (Env.hCP_lift_killSet hhw hC hP hCP)

end BorrowCheck.LLBCA

end
