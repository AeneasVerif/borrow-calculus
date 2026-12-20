module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubtypeInside
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.WalkCarry
public import BorrowCheck.LLBCA.Proofs.Typing.ResKept
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes

/-!
# The outer-frame P7d′ step

Stage 8's outer-frame P7d′ (`reports/bc3-hcs-design-v16.md` §6.3 and §6.7, with G3's fix F2,
`reports/bc3-assess-g3-item7.md`). After a callee End, an `End {γ}`, or the T1γ steps of
`callPtr_return`, a mutable borrow given back into a loan of a frame outside the current one may
break `frozen_kill_steps`. One Reorg-Subtype in that frame restores it: it rewrites the content
`c` of a typed container `K` of a named binding into `c'` by the walk `t : Value.WalkTree c c'`
(`BC.Subtype.retargetValue`), keeping every BC view.

`Env.SimInvariant.outerSubtypeWalk` is that step. `outer_revealed_covered` of the result comes
from `Env.OuterRevealedCovered.walk` (P37 (b), `hP37b`, a hypothesis: paper, stage 8).
`frozen_kill_steps` of the result comes from the source's at the kept borrows; the residual
borrows (`hres`) are the step's purpose, as chosen by its trigger. F2's trigger is every
given-back borrow with a live view. The carried form is `Env.KillCarry.outerSubtypeWalk`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The outer-frame P7d′ step keeps `sim_inv`.** The named binding `x` at `i` holds `root`. Its
    typed container `K` at `Q` has the content `c` at `e`, which the walk `t` rewrites into `c'`.
    The result `out` is an LLBCα subtype of `root` that is valid, well formed and linked, and keeps
    its unreserved reserved loans (`Value.ResKept`, as the transport does); its BC view is
    `root`'s (`Write.toBC_through`). Given P37 (b) for the walk and the kill-steps of the residual
    borrows of the subtyping (`Env.RetargetResidual`, `hres`) and their outer-view kill-steps
    (`hres3`, as in `Env.SimInvariant.outerSubtypeWalk_v2`: the walk may lower a borrow's view, so
    the outer class is the step's obligation, `reports/bc3-hcs-design-v17.md` R24.2 (ii)), the
    step is a Reorg
    keeping `sim_inv` and the BC image: `frozen_kill_steps` of the kept borrows comes from the
    source's (`RetargetedBindings.frozenKillSteps_of_residual`). `outer_prot_forms` of the result
    comes from the source's at the kept borrows (`RetargetedBindings.outerProtForms_of_residualOn`);
    at the residual borrows with a hidden protected `α₀` and no view it is the step's obligation
    `hresO` (`reports/bc3-w2-r21.md` Part 3.3, UNKNOWN; no caller yet). The per-root step of
    `outer_anchor` (`hanch`, round m166A) is asked of the caller: the walk may rewrite the content
    of an anchor (`reports/bc3-wI-m158.md`, Checkpoint 4). Round m223A: the kill-step kit of the
    result (`hks`) is asked of the caller (no caller yet), formerly the default of
    `Env.SimInvariant.subtypeNamed_resOnO`, the deleted row `Env.SimKitOpen.subtypeRetargetKS`.
    Round m227A: likewise the two stored landing clauses of the result (`hlpo`), formerly that
    default's row `Env.SimKitOpen.subtypeRetarget` (deleted). Round m258B: likewise
    `outer_unexposed` of the result (`hou`), formerly the builder default (the temporary row
    `outerUnexposed_m238I`, deleted round m268B). -/
theorem Env.SimInvariant.outerSubtypeWalk {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out K c c' : Value}
    {Q : PathElems} {e : PathElem}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hK : Read root Q K)
    (hctK : K.IsContentContainer) (hKc : K.childAt e = some c)
    (hw : Write root (Q ++ [e]) c' out) (t : Value.WalkTree c c')
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hresk : root.ResKept out) (hac : root.ACKept out) (hvk : root.ViewKept (Env.hctx Γ Ω) out)
    (hanch : root.AnchStep_m155I out)
    (hP37b : ∀ P x, t.Crossed P → Read c P x → c.ForgetFreeAlong P →
      ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hres : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath π' →
      (α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) ∨
        ((Ω.update i out).OutsideCurFrame π' ∧
          α₀ ∉ Γ.frozen ∪ (Ω.update i out).hidden.toFinset)) →
      (¬ (Ω.update i out).InsideFoldedHidingChain π' α₀) →
      Env.RetargetResidual D Δ Γ Ω (Ω.update i out) π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      (α = none ∨ (Ω.update i out).InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ w' τ_p) ∧
        (α ≠ none →
          HasType D Δ ((Env.hctx Γ (Ω.update i out)).killOpt (some α₀)) ∅ w' τ_p))
    (hres3 : ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath π' → (Ω.update i out).OutsideCurFrame π' →
      α₀ ∉ (Ω.update i out).hidden.toFinset → a ∉ (Ω.update i out).hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      Env.RetargetResidual D Δ Γ Ω (Ω.update i out) π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ ((Env.hctx Γ (Ω.update i out)).killOpt (some a)) ∅ w' τ_p)
    (hresO : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      π'.pos ∈ ({i} : Finset Nat) →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') →
      ¬ (Ω.update i out).InsideFoldedHidingChain π' α₀ → (Ω.update i out).OutsideCurFrame π' →
      ¬ (Ω.update i out).VisiblePath π' → α₀ ∈ (Ω.update i out).hidden.toFinset →
      α₀ ∈ Env.prot Γ (Ω.update i out) → α₀ ∉ Γ.frozen ∪ Env.frz Γ (Ω.update i out) →
      Env.RetargetResidual D Δ Γ Ω (Ω.update i out) π' ⟨ℓ, α₀, none, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ w' τ_p)
    (hks : Env.SimKitKS D Δ Γ [] (Ω.update i out))
    (hlpo : Env.LoansLandedOuter D Γ (Env.consAnonList [] (Ω.update i out)) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] (Ω.update i out)))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] (Ω.update i out)))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] (Ω.update i out)))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] (Ω.update i out))) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have horc₀ : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hbindings := RetargetedBindings.updateNamed hwf hget rfl hsub halOut hwfOut hmutOut
    hsharedOut hac
  have hheq : (Ω.update i out).hidden = Ω.hidden := hbindings.hidden_eq
  have haeq : (Ω.update i out).anchors = Ω.anchors := hbindings.anchors_eq
  have hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hheq]) (fun p => by rw [haeq])
  have hto : out.toBC = root.toBC := Write.toBC_through hw hK hctK
  have hinit : out.initLfts ⊆ root.initLfts := by
    obtain ⟨K₀, K', hK₀, hwK, hwo⟩ := Write.split hw
    obtain rfl : K = K₀ := Read.det hK hK₀
    have hctK' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hctK
    exact Call.Write.initLfts_mono hwo hK (by rw [hctK'.initLfts_eq, hctK.initLfts_eq])
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) :=
    Env.OuterRevealedCovered.walk horc₀ hwf hhw hl hK hctK hKc hw t hP37b
      (fun a => by rw [hheq]) hW
  have hD : D.WellFormed := hwf.declsWf
  have hfks : Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out) :=
    hbindings.frozenKillSteps_of_residual hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hinv.frozenKillSteps.1
      (fun a ha => by rw [hheq] at ha; exact ha) (Env.curFrame_bindings_length_update _ _ _) hres
  have houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω (Ω.update i out) {i} := by
    intro π' ℓ α₀ α τ_p_0 τ_p w' _ hout hr hnv hα₀ hkres
    refine ⟨fun hfr hch => hres π' ℓ α₀ α τ_p_0 τ_p w' hr hnv
      (.inr ⟨hout, fun hm => (Finset.mem_union.mp hm).elim hfr hα₀⟩) hch hkres, ?_⟩
    rintro a rfl hah hfr
    exact hres3 π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hα₀ hah hfr hkres
  have hrest' : ∀ j ∉ ({i} : Finset Nat), (Ω.update i out).bindings[j]? = Ω.bindings[j]? :=
    fun j hj => by
      rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne
        (fun he => hj (Finset.mem_singleton.mpr he.symm))]
  exact Env.SimInvariant.subtypeNamed_resOnO hinv hget hsub halOut hwfOut hmutOut hsharedOut hto
    hinit (fun _ => hanch) hfks horc hresk hac hvk houtcls
    (hbindings.outerProtForms_of_residualOn hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp)) hinv.core.anonDroppable
      (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
      (fun a ha => by rw [hheq] at ha; exact ha) (Env.curFrame_bindings_length_update _ _ _)
      {i} hrest' hresO) (hlpo := fun _ => hlpo) (hksf := fun _ _ => hks) (houo := fun _ => hou)
      (hnfo := fun _ => hnf)
      (hmbo := fun _ => hmb)

end BorrowCheck.LLBCA

end
