module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHiddenEnlarge
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenFold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenG7
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBStep

/-!
# `Env.PmbAnchorsHidden`: establishment, preservation, and the G-7 discharge

Proof-only (`reports/bc3-hcs-design-v17.md` R27.7 §2.4 item 4, R27.9 §3 row 7 and §4;
`reports/bc3-refute-r272.md` F6). Standalone lemmas, one per LLBCα step kind, each with explicit
hypotheses for the invariant facts it needs; `Env.PmbAnchorsHidden` is not yet threaded through the
simulation invariant.

* **Established at PIN** (`Env.PmbAnchorsHidden.pinDeadMutBorrow`): the simulation pins along
  `Value.PinAlong`, never through a `⊥` (`Value.PinAlong.bot_not_mem`), and `hidden_wf` puts every
  anchored fold of a binding below a `⊥` (`Value.AnchorsHidden`).
* **Reorg-Subtype and retargetings** (`Env.PmbAnchorsHidden.envSubtype`, `.retarget`):
  `Subtype-PinnedMutableBorrow` keeps the content (`Subtype.pmbExactOrigins`).
* **Writes** (`Env.PmbAnchorsHidden.envWrite`), hence Reorg-EndDeadSharedBorrow,
  Reorg-FreshSymbolic, Reorg-AddIfThenElse; every single `ReorgEnd` step, give-backs included, is
  in `PmbAnchorsHiddenReorgEnd.lean` (`Env.PmbAnchorsHidden.reorgEndStep`).
* **Context-only steps**: fewer live lifetimes (`Env.PmbAnchorsHidden.mono`).
* **G-7** (`RetargetedBindings.forgetContextPinnedAnchored_of_pmbAnchorsHidden`): the open case
  `Value.PinnedAnchoredAt` of `RetargetedBindings.ForgetContextPinnedAnchored` is excluded.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Subtyping -/

/-- **Reorg-Subtype keeps `Env.PmbAnchorsHidden`**: environment subtyping keeps `Γ^Ω` (the hidden
    lifetimes and the anchor pairs) and, binding by binding, the pinned contents
    (`Value.PmbAnchorsHidden.subtype`). -/
theorem Env.PmbAnchorsHidden.envSubtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : EnvSubtype D Δ Γ Ω Ω') (h : Env.PmbAnchorsHidden Γ Ω) : Env.PmbAnchorsHidden Γ Ω' := by
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [Call.EnvSubtype.hidden_eq hs])
      (fun p => by rw [Call.EnvSubtype.anchors_eq hs]) hs.2
  refine Env.PmbAnchorsHidden.of_bindings (Γ := Γ) (Ω := Ω) (by rw [hW]) ?_
  intro b v' hm
  obtain ⟨⟨b₀, v⟩, hm₀, -, hsub⟩ := forall₂_exists_left_of_mem (EnvSubtype.forall₂_hctx hs) hm
  exact (Env.pmbAnchorsHidden_iff.mp h b₀ v hm₀).subtype hsub

/-- **A retargeting keeps `Env.PmbAnchorsHidden`** (the retargetings of `Reorg/Subtype.lean`,
    including the forget contexts of G-7). -/
theorem Env.PmbAnchorsHidden.retarget {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (h : Env.PmbAnchorsHidden Γ Ω) (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.PmbAnchorsHidden Γ Ω' :=
  h.of_retarget (hbindings.hctx_eq hU) hbindings.forall₂

/-! ### G-7 -/

/-! ### PIN (establishment): `Env.PmbAnchorsHidden.pinDeadMutBorrow`, in `Pin.lean` -/

/-! ### Writes keeping the fold anchors and the pinned contents -/

/-- **A write of a leaf** (Reorg-EndDeadSharedBorrow, Reorg-FreshSymbolic, the ReorgEnd resets of
    leaves) keeps `Env.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHidden.envWrite_leaf {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {nt old : Value} (h : Env.PmbAnchorsHidden Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hr : EnvRead Ω π old) (hf : nt.folds = old.folds)
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch : ∀ e, nt.childAt e = none)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), π.projs = R ++ .deref :: S ∧
        EnvRead Ω ⟨π.pos, R⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead (Env.hctx Γ Ω) → nt.AnchorsDead (Env.hctx Γ Ω)) :
    Env.PmbAnchorsHidden Γ Ω' :=
  h.envWrite hw hr (by rw [hw.hctx_eq hr hf]) (Value.PmbAnchorsHidden.of_leaf hroot hch) hnd

/-- Reorg-EndDeadSharedBorrow keeps `Env.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHidden.endDeadShrBorrow {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty} (h : Env.PmbAnchorsHidden Γ Ω)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ none τ))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') : Env.PmbAnchorsHidden Γ Ω' :=
  h.envWrite_leaf hw hr (by simp [Value.folds]) (by intros; simp)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
    (fun _ _ => trivial)

/-- Reorg-FreshSymbolic keeps `Env.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHidden.freshSymbolic {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {q : Option (SymbolicId × Bool)} {q' : Option (SymbolicId × Bool)} {v_lit : Literal}
    (h : Env.PmbAnchorsHidden Γ Ω) (hr : EnvRead Ω π (.lit q v_lit))
    (hw : EnvWrite Ω π (.lit q' v_lit) Ω') : Env.PmbAnchorsHidden Γ Ω' :=
  h.envWrite_leaf hw hr (by simp [Value.folds]) (by intros; simp)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
    (fun _ _ => trivial)

/-- **A write that keeps the content of every pinned mutable borrow it writes** (the ReorgEnd
    resets, which rewrite only lifetimes of a header): the written value has the value-level form
    as soon as the overwritten one has, and the same folds. -/
theorem Env.PmbAnchorsHidden.envWrite_sameContent {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {nt old : Value} (h : Env.PmbAnchorsHidden Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hr : EnvRead Ω π old) (hf : nt.folds = old.folds)
    (hkeep : Value.PmbAnchorsHidden (Env.hctx Γ Ω) old →
      Value.PmbAnchorsHidden (Env.hctx Γ Ω) nt)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), π.projs = R ++ .deref :: S ∧
        EnvRead Ω ⟨π.pos, R⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead (Env.hctx Γ Ω) → nt.AnchorsDead (Env.hctx Γ Ω)) :
    Env.PmbAnchorsHidden Γ Ω' :=
  h.envWrite hw hr (by rw [hw.hctx_eq hr hf]) (hkeep (h.envRead hr)) hnd

/-- `ReorgEnd-PinnedMutableBorrow-Reset` keeps `Env.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHidden.pinnedMutBorrowReset {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (h : Env.PmbAnchorsHidden Γ Ω) (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) Ω') :
    Env.PmbAnchorsHidden Γ Ω' := by
  refine h.envWrite_sameContent hw hr (by simp [Value.folds]) ?_
    (fun _ => by simp only [Value.AnchorsDead]; exact id)
  intro hold Q ℓ' α₀' β' τ_p_0' τ_p' τ_c' u hread hα
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      injection heq with h₁ h₂ _ _ _ _ h₇
      subst h₁ h₂ h₇
      exact hold [] ℓ' α₀' β τ_p_0 τ_p τ_c u (Read.base rfl rfl) hα
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hread
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hold (.deref :: Q) ℓ' α₀' β' τ_p_0' τ_p' τ_c' u
            (Read.pinnedMutBorrow rfl rfl hrc) hα
      | var | loan | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `ReorgEnd-MutableBorrow-Keep` keeps `Env.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHidden.mutBorrowKeep {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : Env.PmbAnchorsHidden Γ Ω) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') :
    Env.PmbAnchorsHidden Γ Ω' := by
  refine h.envWrite_sameContent hw hr (by simp [Value.folds]) ?_
    (fun _ => by simp only [Value.AnchorsDead]; exact id)
  intro hold Q ℓ' α₀' β' τ_p_0' τ_p' τ_c' u hread hα
  cases Q with
  | nil => cases Read.det hread (Read.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hread
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hold (.deref :: Q) ℓ' α₀' β' τ_p_0' τ_p' τ_c' u
            (Read.derefMutBorrow rfl rfl hrc) hα
      | var | loan | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hc

/-! ### Folds -/

end BorrowCheck.LLBCA

end
