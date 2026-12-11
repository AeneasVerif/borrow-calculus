module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact88
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepAnchored
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype

@[expose] public section

/-! # Repair P of `fks_view_all`: what it misses, and what needs no conjunct (round m93B)

Proof-only (`reports/bc3-wB-m93.md`). Repair P of round m88B weakens `Env.FksViewAll` by the
premise `¬ Ω.VisiblePathUpToFolded π_b` (`Env.FksViewAllP_m93B`).

* `Env.FksViewAllP_m93B.false_of_subject_m93B`: one subject with a false kill-step refutes it.
* `Env.not_visiblePathUpToFolded_of_anon_m93B`, `Env.not_visiblePathUpToFolded_of_pinned_m93B`,
  `Env.not_visiblePathUpToFolded_of_cyclic_m93B`, `Env.not_visiblePathUpToFolded_of_var_m93B`: a
  position of an anonymous binding (the held values of a step in flight) and a position inside
  the content of a pinned or cyclic mutable borrow or inside the payload of a type variable are
  not visible up to folded values: they are subjects of P. Crates VF2 (held), PIN (pinned
  content) and VAR (payload) of the report reach such subjects with a false kill-step.
* `Env.SimInvariant.killStep_forgetContext_m93B`: a mutable borrow below a *forgettability
  source* (an anonymous binding of the persistent environment, the content of a bottom, of a
  dead borrow, of a virtual mutable loan, of a cyclic reserved loan or of a reserved loan that
  is not reserved) has its kill-step at its view in `Γ^Ω`, by well-formedness alone
  (`Forgettable.killStep_or_pinnedAnchored`), up to the two residues of that lemma (a var
  payload; an anchored fold with a live anchor below the content of a pinned mutable borrow).
  `Env.SimInvariant.fksViewAllF_m93B` states it as the clause of `fks_view_all` restricted to
  these subjects (`Env.FksViewAllF_m93B`): **no conjunct is needed for them**.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Repair P** (`reports/bc3-wB-m88.md` §6): `Env.FksViewAll` with the premise "not visible up
    to folded values" in place of "not visible". -/
def Env.FksViewAllP_m93B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePathUpToFolded π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- A visible path is visible up to folded values. -/
theorem Env.VisiblePath.upToFolded_m93B {Ω : Env} {π : Path} (h : Ω.VisiblePath π) :
    Ω.VisiblePathUpToFolded π := by
  obtain ⟨x, v, hb, hv⟩ := h
  exact ⟨x, v, hb, hv.upToFolded⟩

/-- `fks_view_all` implies its repair P. -/
theorem Env.FksViewAll.toP_m93B {Γ : BC.LftCtx} {Ω : Env} (h : Env.FksViewAll D Δ Γ Ω) :
    Env.FksViewAllP_m93B D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh ha hex =>
    h π ℓ α₀ a τ_p_0 τ_p w hr (fun hv => hnv hv.upToFolded_m93B) hh ha hex

/-- One subject of repair P with a false kill-step refutes it. -/
theorem Env.FksViewAllP_m93B.false_of_subject_m93B {Γ : BC.LftCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnv : ¬ Ω.VisiblePathUpToFolded π) (hh : α₀ ∈ Ω.hidden) (ha : a ≠ α₀)
    (hex : ¬ Ω.InsideFoldedHidingChain π α₀)
    (hk : ¬ HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p) :
    ¬ Env.FksViewAllP_m93B D Δ Γ Ω :=
  fun h => hk (h π ℓ α₀ a τ_p_0 τ_p w hr hnv (List.mem_toFinset.mpr hh) ha hex)

/-- A position of an anonymous binding is not visible up to folded values. -/
theorem Env.not_visiblePathUpToFolded_of_anon_m93B {Ω : Env} {π : Path} {v : Value}
    (h : Ω.bindings[π.pos]? = some (BC.Binder.anon, v)) : ¬ Ω.VisiblePathUpToFolded π := by
  rintro ⟨x, v', h', -⟩
  rw [h] at h'
  cases h'

/-- A position strictly inside a pinned mutable borrow at the root of a binding is not visible up
    to folded values. -/
theorem Env.not_visiblePathUpToFolded_of_pinned_m93B {Ω : Env} {i : Nat} {b : BC.Binder}
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {w : Value}
    {e : PathElem} {S : PathElems}
    (h : Ω.bindings[i]? = some (b, .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c w)) :
    ¬ Ω.VisiblePathUpToFolded ⟨i, e :: S⟩ := by
  rintro ⟨x, v', h', hv⟩
  rw [h] at h'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
  simp [Value.VisibleAlongUpToFolded] at hv

/-- A position strictly inside a cyclic mutable borrow at the root of a binding is not visible up
    to folded values. -/
theorem Env.not_visiblePathUpToFolded_of_cyclic_m93B {Ω : Env} {i : Nat} {b : BC.Binder}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {w : Value} {e : PathElem} {S : PathElems}
    (h : Ω.bindings[i]? = some (b, .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w)) :
    ¬ Ω.VisiblePathUpToFolded ⟨i, e :: S⟩ := by
  rintro ⟨x, v', h', hv⟩
  rw [h] at h'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
  simp [Value.VisibleAlongUpToFolded] at hv

/-- A position strictly inside the payload of a type variable at the root of a binding is not
    visible up to folded values. -/
theorem Env.not_visiblePathUpToFolded_of_var_m93B {Ω : Env} {i : Nat} {b : BC.Binder}
    {name : String} {w : Value} {e : PathElem} {S : PathElems}
    (h : Ω.bindings[i]? = some (b, .var name w)) :
    ¬ Ω.VisiblePathUpToFolded ⟨i, e :: S⟩ := by
  rintro ⟨x, v', h', hv⟩
  rw [h] at h'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
  simp [Value.VisibleAlongUpToFolded] at hv

/-- A hidden initial lifetime that BC sees in a named binding is protected (`hidden_pinned`): a
    mutable borrow at the root of a named binding whose initial lifetime is hidden and not
    protected is excluded, whatever its view. (At a hide, the dead-viewed borrows of the hidden
    lifetime must be pinned.) -/
theorem Env.HiddenPinned.root_mutBorrow_prot_m93B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HiddenPinned Γ Ω) {x : String} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : (BC.Binder.named x, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∈ Ω.bindings)
    (hh : α₀ ∈ Ω.hidden) : α₀ ∈ Env.prot Γ Ω := by
  refine h x _ hm (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ?_⟩)
  simp [Value.initLfts]

/-! ### Below a forgettability source the clause needs no conjunct -/

/-- The forgettability contexts of `RetargetedBindings.ForgetContextKillSteps`: the path `P` of
    the value `v` of a binding `b` starts in an anonymous binding, or crosses the content of a
    bottom, of a dead borrow, of a virtual mutable loan or of a cyclic reserved loan
    (`Value.ForgetBlockedAlong`), or the content of a reserved loan that is not reserved. -/
def Value.ForgetContextAlong_m93B (b : BC.Binder) (v : Value) (P : PathElems) : Prop :=
  b = .anon ∨ v.ForgetBlockedAlong P ∨
    ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
      P = Q ++ e :: R ∧ Read v Q u ∧ u.resLoanFlag = some (r, false)

/-- The child of a forgettability context node is its content (a copy of the private
    `Value.forgetContext_child` of `Reorg/Subtype.lean`). -/
theorem Value.forgetContext_child_m93B {u c : Value} {e : PathElem}
    (hc : u.childAt e = some c)
    (hb : u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) :
    (∃ α₀ α τ_f τs, u = .virtualMutLoan α₀ α c τ_f τs) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
      (∃ τ, u = .bot (some c) τ) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
      (∃ α τ₀ τ, u = .deadShrBorrow α τ₀ τ (some c)) := by
  cases u with
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl ⟨_, _, _, _, rfl⟩
      | _ => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | true => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | false =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
          | _ => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))
      | _ => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
          | _ => simp [Value.childAt] at hc
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
          | _ => simp [Value.childAt] at hc
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))
          | _ => simp [Value.childAt] at hc
  | _ => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb

/-- The residue of `Forgettable.killStep_or_pinnedAnchored` at the path `P` of the value `v`: the
    borrow lies below a var payload, or below an anchored fold with a live anchor reached only
    through the content of a pinned mutable borrow (`Value.PinnedAnchoredAt`, G-7). -/
def Value.ForgetResidueAt_m93B (K : BC.LftCtx) (v : Value) (P : PathElems) (mb : Value) : Prop :=
  ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
    P = Q ++ e :: R ∧ Read v Q y ∧ y.childAt e = some d ∧ Read d R mb ∧
      ((∃ name, y = .var name d) ∨ Value.PinnedAnchoredAt K v Q y)

/-- **Below a forgettability source the kill-step at the view follows from well-formedness**
    (no hypothesis on the initial lifetime, the view or the frame): a mutable borrow of a binding
    of a `sim_inv` state at a path in a forgettability context
    (`Value.ForgetContextAlong_m93B`) has its kill-step at its view in `Γ^Ω`, or lies at one of
    the two residues of `Forgettable.killStep_or_pinnedAnchored`. -/
theorem Env.SimInvariant.killStep_forgetContext_m93B {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {pos : Nat} {b : BC.Binder} {v : Value}
    (hget : Ω.bindings[pos]? = some (b, v)) {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hctx : Value.ForgetContextAlong_m93B b v P) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∨
      Value.ForgetResidueAt_m93B (Env.hctx Γ Ω) v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf := (hconsΩ₀ ▸ hinv.core.wellFormedAndLive).mono_allowDead
  have hmem : (b, v) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfv : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ true := hwf.bindingsWf _ hmem
  have hlv : ∀ η ∈ v.hidden, η ∈ (Env.hctx Γ Ω).live := fun η hη => by
    rw [Env.hctx_live]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨(b, v), hmem, hη⟩))
  have hcv : v.AnchorsContained (Env.hctx Γ Ω) :=
    (hconsΩ₀ ▸ hinv.anchorsContained) b v hmem
  have hacl : v.AnchorClosed (Env.hctx Γ Ω) := Env.anchorClosed_of_mem (Γ := Γ) hmem
  have hforget : ∀ {Q R : PathElems} {c : Value}, Read v Q c →
      (∃ Α inside, Forgettable D Δ (Env.hctx Γ Ω) Α inside c) →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → P = Q ++ R →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∨
        Value.ForgetResidueAt_m93B (Env.hctx Γ Ω) v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro Q R c hQ hf hR hP
    rcases Forgettable.killStep_or_pinnedAnchored hD hwfv hlv hacl hcv hQ (.inl hf) hR with
      hk | ⟨Q', e, R', y, d, hP', hy, hyd, hdR, hres⟩
    · exact .inl hk
    · exact .inr ⟨Q', e, R', y, d, hP.trans hP', hy, hyd, hdR, hres⟩
  have hblk : ∀ {Q : PathElems} {e : PathElem} {R : PathElems} {u : Value},
      P = Q ++ e :: R → Read v Q u →
      (u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∨
        Value.ForgetResidueAt_m93B (Env.hctx Γ Ω) v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro Q e R u hP hu hb
    subst hP
    obtain ⟨u', hu', huR⟩ := Read.split hr
    obtain rfl := Read.det hu hu'
    obtain ⟨c, huc, hcR⟩ := Read.cons_iff.mp huR
    obtain ⟨Α', hwfu⟩ := hwfv.read hu hD
    have hQc : Read v (Q ++ [e]) c := hu.append (Read.cons_iff.mpr ⟨c, huc, .base rfl rfl⟩)
    have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
    rcases Value.forgetContext_child_m93B huc hb with ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
    · exact hforget hQc ⟨_, _, (hwfu.2.2.2.2.2.2.2.1 rfl).2.2⟩ hcR hP
    · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
    · exact hforget hQc ⟨_, _, hwfu.1⟩ hcR hP
    · obtain ⟨-, -, -, -, -, -, -, hfc, -⟩ := hwfu
      exact hforget hQc ⟨_, _, hfc⟩ hcR hP
    · obtain ⟨-, -, -, -, hfc, -⟩ := hwfu
      exact hforget hQc ⟨_, _, hfc⟩ hcR hP
  rcases hctx with rfl | ⟨Q, e, R, u, hP, hu, hb⟩ | ⟨Q, e, R, u, r, hP, hu, hrl⟩
  · exact hforget (Q := []) (.base rfl rfl)
      ⟨_, _, (hconsΩ₀ ▸ hinv.core.anonDroppable) hmem rfl⟩ hr rfl
  · exact hblk hP hu (.inl hb)
  · exact hblk hP hu (.inr ⟨r, hrl⟩)

/-- **The clause of `fks_view_all` restricted to the forgettability contexts** (the subjects
    that are left once every typed container — the positions visible up to folded values, the
    held values, the contents of pinned and cyclic mutable borrows — is excluded), with the two
    residues of `Forgettable.killStep_or_pinnedAnchored` excluded. No premise on the initial
    lifetime or the view. -/
def Env.FksViewAllF_m93B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (pos : Nat) (b : BC.Binder) (v : Value), Ω.bindings[pos]? = some (b, v) →
    ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Value.ForgetContextAlong_m93B b v P →
      ¬ Value.ForgetResidueAt_m93B (Env.hctx Γ Ω) v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p

/-- **`Env.FksViewAllF_m93B` holds at every state of the simulation invariant**: it is not a
    conjunct. -/
theorem Env.SimInvariant.fksViewAllF_m93B {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.FksViewAllF_m93B D Δ Γ Ω :=
  fun _ _ _ hget _ _ _ _ _ _ _ hr hctx hres =>
    (hinv.killStep_forgetContext_m93B hget hr hctx).resolve_right hres

end BorrowCheck.LLBCA
