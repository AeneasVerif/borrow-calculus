module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc

/-!
# The reservation layer: KILL-FILTER and WRAP-V-RES at a focused activation (X2)

Round m449B (R3 of `reports/bc3-wI-m444.md`, as corrected by `reports/bc3-wC-m445.md` cp. 2–5).
A live reservation `RL(true, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs)` with BC view
`resLoan α τ_p v_c.toBC β τ_f*` (`τ_f*` the latest future) is crossed by a stored BC judgement `J`
(a fold field's typing, an activated node's stored typing) by one of three heads (m444I cp. 4):
(X1) the reserved-loan congruence, (X2) the FOCUSED ACTIVATION — trans-free `resLoanLeft`: the
current relaxed in CORE `Subtype` at the reservation's filter `filterLe α Α` to an intermediate `e`
carrying the activation guard `Forgettable ∅ false (&∅ mut (τ_p | e))`, then the continuation
`mut_loan β τ_f* ≤ t` — or (X3) a forget leaf / peel at or above it.

At an X2 crossing the reservation's node is wrapped as the virtual mutable loan
`VML(b, b, u, τ_f*, [])` with `β = some b` (WRAP-V-RES, m445C's correction: `ρ = b`, the
reservation's OWN loan lifetime, and `τ_N = τ_f*`):

* the self-typing `u.toBC ≤ τ_f*` in `kill b` comes from X2's premises alone
  (`BC.SubtypeTF.ResLeftAt_m449B.selfTyping`: KILL-FILTER on the core premise
  `BC.Subtype.killFilterLe_m449B`, Subtype-ReservedLoan-Activate with `α ≤ b` dead, then
  MutableLoan-Dead-Left) — no index alignment;
* the re-check of the container is the continuation VERBATIM (the VML's BC view is
  `mut_loan b τ_f*`, `BC.SubtypeTF.ResLeftAt_m449B.recheck`), for every head of the continuation;
* the node's forgettability inside comes from the guard and the core premise at its own index
  (`BC.SubtypeTF.ResLeftAt_m449B.forgettable`), GIVEN the side condition that the future `τ_f*` is
  forgettable inside (m445C's `Forgettable.resLoan_future_m445C`: necessary, not implied).

The target peels above the focused activation (MutableLoan-Right, SharedLoan-Right,
ReservedLoan-Right, …) are kept as a closure (`BC.SubtypeTF.ResLeftAt_m449B`'s last conjunct).
Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **KILL-FILTER** (m444I's `killFilter_m444I`, m445C's (K1) at any `ρ ≥ α`): a trans-free
    judgement at the filter `filterLe α Α` holds in `kill ρ` at the empty index, for `α ≤ ρ`
    (every filter member is `≤ α ≤ ρ`, dead in `kill ρ`). -/
theorem SubtypeTF.killFilterLe_m449B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α ρ : Option Lifetime} {Α : LftSet} {τ τ' : Ty}
    (h : SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ τ') (hle : LftLe Γ α ρ) :
    SubtypeTF D Δ (Γ.killOpt ρ) ∅ τ τ' :=
  (h.mono (Ctx.Le.kill_self Γ ρ)).retarget_alpha fun _ hβ =>
    Or.inl (LftDead.of_le_kill ((LftLe.trans (LftSet.le_of_mem_filterLe hβ) hle).kill_mono ρ))

/-- **KILL-FILTER for core `Subtype`** (m445C's (K2)): the premise of `resLoanLeft` is a core
    judgement; no `toTransFree`, no well-formedness of the intermediate. -/
theorem Subtype.killFilterLe_m449B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α ρ : Option Lifetime} {Α : LftSet} {τ τ' : Ty}
    (h : Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ τ') (hle : LftLe Γ α ρ) :
    Subtype D Δ (Γ.killOpt ρ) ∅ τ τ' :=
  (h.mono (Ctx.Le.kill_self Γ ρ)).change_alpha fun _ hβ =>
    Or.inr (LftDead.of_le_kill ((LftLe.trans (LftSet.le_of_mem_filterLe hβ) hle).kill_mono ρ))

/-- Proof-only (round m449B, X2 of `reports/bc3-wI-m444.md`): **the judgement `resLoan α τ_p τ_c β
    τ_f ≤ t` is a focused activation below target peels** — the premises of the trans-free
    `resLoanLeft` (the core relaxation of the current `τ_c` to `e` at the reservation's filter,
    the activation guard, the compatibilities, `τ_p` well formed) with its continuation
    `mut_loan β τ_f ≤ t'`, and the target peels from `t'` to `t` as a closure (every source below
    `t'` is below `t`). -/
def SubtypeTF.ResLeftAt_m449B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (α : Option Lifetime) (τ_p τ_c : Ty) (β : Option Lifetime) (τ_f t : Ty) : Prop :=
  ∃ (e t' : Ty), Compat D τ_p τ_c ∧ Compat D τ_c τ_f ∧
    Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e ∧ Compat D τ_c e ∧
    Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) ∧
    SubtypeTF D Δ Γ Α (.mutLoan β τ_f) t' ∧ Ty.WellFormed D Δ τ_p ∧
    ∀ s, SubtypeTF D Δ Γ Α s t' → SubtypeTF D Δ Γ Α s t

namespace SubtypeTF.ResLeftAt_m449B

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {α β : Option Lifetime}
  {τ_p τ_c τ_f t : Ty}

/-- A `resLoanLeft` head is a focused activation (no peel). -/
theorem of_resLoanLeft {e : Ty} (hpc : Compat D τ_p τ_c) (hcf : Compat D τ_c τ_f)
    (hsub : Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e) (hce : Compat D τ_c e)
    (hg : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))
    (hk : SubtypeTF D Δ Γ Α (.mutLoan β τ_f) t) (hw : Ty.WellFormed D Δ τ_p) :
    SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t :=
  ⟨e, t, hpc, hcf, hsub, hce, hg, hk, hw, fun _ h => h⟩

/-- Through a target peel (any rule turning every `s ≤ t'` into `s ≤ t`). -/
theorem peel {t' : Ty} (h : SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t')
    (hp : ∀ s, SubtypeTF D Δ Γ Α s t' → SubtypeTF D Δ Γ Α s t) :
    SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t := by
  obtain ⟨e, t'', hpc, hcf, hsub, hce, hg, hk, hw, hcl⟩ := h
  exact ⟨e, t'', hpc, hcf, hsub, hce, hg, hk, hw, fun s hs => hp s (hcl s hs)⟩

/-- **The re-check of the container is the continuation**: the VML's BC view `mut_loan β τ_f` is
    below the target. -/
theorem recheck (h : SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t) :
    SubtypeTF D Δ Γ Α (.mutLoan β τ_f) t := by
  obtain ⟨-, t', -, -, -, -, -, hk, -, hcl⟩ := h
  exact hcl _ hk

/-- **The WRAP-V-RES self-typing at any `ρ ≥ β`** (m445C's (K3) / (K3')): the view is below its
    future in `kill ρ` at the EMPTY index — KILL-FILTER on the core premise,
    Subtype-ReservedLoan-Activate (`α ≤ β ≤ ρ` dead in `kill ρ`), MutableLoan-Dead-Left. With
    `ρ = β` the reservation's own loan lifetime (the fold arm); a target loan lifetime above it in
    the activated arm. -/
theorem selfTypingLe {ρ : Option Lifetime}
    (h : SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t)
    (hab : LftLe Γ α β) (hbρ : LftLe Γ β ρ) :
    Subtype D Δ (Γ.killOpt ρ) ∅ (.resLoan α τ_p τ_c β τ_f) τ_f := by
  obtain ⟨e, -, -, hcf, hsub, -, hg, -, -, -⟩ := h
  have haρ : LftLe Γ α ρ := LftLe.trans hab hbρ
  have hda : LftDead (Γ.killOpt ρ) α := LftDead.of_le_kill (haρ.kill_mono ρ)
  have hdb : LftDead (Γ.killOpt ρ) β := LftDead.of_le_kill (hbρ.kill_mono ρ)
  have hsubk : Subtype D Δ (Γ.killOpt ρ) ∅ τ_c e := Subtype.killFilterLe_m449B hsub haρ
  have hmb : Subtype D Δ (Γ.killOpt ρ) ∅
      (.mutBorrow α τ_p τ_c) (.mutBorrow none τ_p e) :=
    SubtypeM.mutBorrow (α := α) (β := none) rfl rfl (LftLe.deadLe (.emptyDead rfl)) .refl
      (hsubk.mono_alpha (Finset.empty_subset _))
  have hfg : Forgettable D Δ (Γ.killOpt ρ) ∅ false (.mutBorrow α τ_p τ_c) :=
    .subtype hmb (hg.mono (Ctx.Le.kill_self Γ ρ))
  exact .trans (SubtypeM.resLoanActivate (α := α) (β := β) rfl rfl (by decide) hda hcf hfg)
    (SubtypeM.mutLoanDeadLeft (α := β) rfl (by decide) hdb .refl)

/-- **The WRAP-V-RES self-typing at `ρ = β`** (m445C's (K3), the fold arm). -/
theorem selfTyping (h : SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t)
    (hab : LftLe Γ α β) :
    Subtype D Δ (Γ.killOpt β) ∅ (.resLoan α τ_p τ_c β τ_f) τ_f :=
  h.selfTypingLe hab LftLe.refl

/-- **The view is forgettable inside** (m445C's (K4) + (K5)): the activated half from the guard and
    the core premise at its own index, the loan half from the future's forgettability (the side
    condition). Inside, the index is inert. -/
theorem forgettable {Α' : LftSet}
    (h : SubtypeTF.ResLeftAt_m449B D Δ Γ Α α τ_p τ_c β τ_f t)
    (hf : Forgettable D Δ Γ Α' true τ_f) :
    Forgettable D Δ Γ Α' true (.resLoan α τ_p τ_c β τ_f) := by
  obtain ⟨e, -, -, -, hsub, -, hg, -, -, -⟩ := h
  have hact : Forgettable D Δ Γ Α true (.mutBorrow α τ_p τ_c) :=
    .subtype (.mutBorrow rfl rfl (LftLe.deadLe (.emptyDead rfl)) .refl hsub)
      (hg.inside_true.mono_alpha (Finset.empty_subset _))
  have hres : Forgettable D Δ Γ Α true (.resLoan α τ_p τ_c β τ_f) :=
    Forgettable.resLoan (α := α) (β := β) rfl hact
      (Forgettable.mutLoan (β := β) rfl (hf.change_alpha_inside) (.inl rfl))
  exact hres.change_alpha_inside

end SubtypeTF.ResLeftAt_m449B

end BorrowCheck.BC

end
