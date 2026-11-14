module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenReorgEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitAPS
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PhiFoldEnd

/-!
# The End-exit kit from Reorg-EndLifetimes to the pins (KI-b)

The kit (`Env.ExitKit`) at the start of policy P's exit pins: from the source's `sim_inv` through
the phase (`ReorgEnd` steps and the closing lifetime-ending judgement), the closing drop of the
hidden shared loans at `∅` (`Env.dropDeadHidden`), and the post-phase wrap walk
(`Env.PostWalkStep`, `Env.ExitKitRest.walkStable` in `Cleanup/PostWalkKit.lean`). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The post-phase wrap walk -/

/-- **A WRAP keeps the End-exit kit but its outer half**: the wrapped value keeps its hidden
    lifetimes, fold anchors and pinned contents below the `⊥`, and a `⊥` is no fold. -/
theorem Env.ExitKitRest.botWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitKitRest D Δ Γ Ω) {π : Path} {c : Value} {τ_b : BC.Value}
    (hr : EnvRead Ω π c) (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') :
    Env.ExitKitRest D Δ Γ Ω' := by
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp [Value.folds])
  have hpc := h.pmbAnchorsHidden.envRead hr
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hw.hctx_eq hr (by simp [Value.folds])]) ?_
      (fun _ _ => by simp [Value.AnchorsDead]),
    Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw ?_⟩
  · intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    cases Q with
    | nil => cases Read.det (.base rfl rfl) hq
    | cons e Q =>
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hq
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact hpc Q ℓ α₀ β τ_p_0 τ_p τ_c u hrd hα
        | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
  · intro Q T n cons hdr τs vs ηs ζ hq
    cases Q with
    | nil => cases Read.det (.base rfl rfl) hq
    | cons e Q =>
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hq
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            cases hr with
            | base hl hrc => exact h.phiFoldExists (π := π ++ Q) (.base hl (hrc.append hrd))
        | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hd

/-! ### The closing drop -/

/-- A pinned mutable borrow found in the image of the drop is one of the source, with the same
    content, up to a stack of erased hidden shared loans (the drop leaves pinned contents
    untouched). -/
theorem Value.dropDeadHidden_eq_pinned :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Value} {c : Value},
      v.dropDeadHidden = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c →
      ∃ Q : PathElems, Read v Q (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, _, _, _, _, _, h => by
      simp only [Value.dropDeadHidden] at h
      rw [h]
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, _, _, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_pinned w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .resLoan .., _, _, _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, _, _, h
  | .lit .., _, _, _, _, _, _, _, h | .fnPtr .., _, _, _, _, _, _, _, h
  | .var _ _, _, _, _, _, _, _, _, h | .tuple _, _, _, _, _, _, _, _, h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, _, _, h
  | .mutBorrow _ _ _ _ _ _, _, _, _, _, _, _, _, h
  | .deadMutBorrow _ _ _ _ _, _, _, _, _, _, _, _, h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, _, _, h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, _, _, h
  | .fakeMutLoan _ _, _, _, _, _, _, _, _, h
  | .shrLoan false _ (some _) _, _, _, _, _, _, _, _, h
  | .shrLoan true _ _ _, _, _, _, _, _, _, _, h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, _, _, h
  | .deadShrBorrow _ _ _, _, _, _, _, _, _, _, h
  | .box _, _, _, _, _, _, _, _, h | .adt _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, h
  | .bot none _, _, _, _, _, _, _, _, h | .bot (some _) _, _, _, _, _, _, _, _, h
  | .ifThenElse .., _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h

/-- An ADT value found in the image of the drop is one of the source with the same constructor
    data, up to a stack of erased hidden shared loans. -/
theorem Value.dropDeadHidden_eq_adt :
    ∀ (v : Value) {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool},
      v.dropDeadHidden = .adt T n cons hdr τs vs ηs ζ φ →
      ∃ (Q : PathElems) (vs₀ : List Value), Read v Q (.adt T n cons hdr τs vs₀ ηs ζ φ)
  | .adt _ _ _ _ _ vs₀ _ _ _, _, _, _, _, _, _, _, _, _, h => by
      simp only [Value.dropDeadHidden, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := h
      exact ⟨[], vs₀, .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, _, _, _, _, h => by
      obtain ⟨Q, vs₀, hread⟩ := Value.dropDeadHidden_eq_adt w h
      exact ⟨.loan :: Q, vs₀, .shrLoan rfl rfl hread⟩
  | .resLoan .., _, _, _, _, _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, _, _, _, _, h
  | .activatedResBorrow .., _, _, _, _, _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, _, _, _, _, h
  | .cyclicResBorrow .., _, _, _, _, _, _, _, _, _, h
  | .lit .., _, _, _, _, _, _, _, _, _, h | .fnPtr .., _, _, _, _, _, _, _, _, _, h
  | .var _ _, _, _, _, _, _, _, _, _, _, h | .tuple _, _, _, _, _, _, _, _, _, _, h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .mutBorrow _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .deadMutBorrow _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .fakeMutLoan _ _, _, _, _, _, _, _, _, _, _, h
  | .shrLoan false _ (some _) _, _, _, _, _, _, _, _, _, _, h
  | .shrLoan true _ _ _, _, _, _, _, _, _, _, _, _, h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, _, _, _, _, h
  | .deadShrBorrow _ _ _, _, _, _, _, _, _, _, _, _, h
  | .box _, _, _, _, _, _, _, _, _, _, h
  | .bot none _, _, _, _, _, _, _, _, _, _, h | .bot (some _) _, _, _, _, _, _, _, _, _, _, h
  | .ifThenElse .., _, _, _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h

/-- The drop keeps the value-level `pmb_anchors_hidden`: its pinned borrows are the source's. -/
theorem Value.PmbAnchorsHidden.dropDeadHidden {K : BC.LftCtx} {v : Value}
    (h : Value.PmbAnchorsHidden K v) : Value.PmbAnchorsHidden K v.dropDeadHidden := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v hr
  rcases hd with hd | hd
  · obtain ⟨Qp, hp⟩ := Value.dropDeadHidden_eq_pinned u' hd.symm
    exact h _ ℓ α₀ β τ_p_0 τ_p τ_c u (hread.append hp) hα
  · subst hd
    exact h _ ℓ α₀ β τ_p_0 τ_p τ_c u hread hα

/-- The drop keeps `pmb_anchors_hidden`: it keeps `Γ^Ω` and the pinned borrows. -/
theorem Env.PmbAnchorsHidden.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PmbAnchorsHidden Γ Ω) : Env.PmbAnchorsHidden Γ Ω.dropDeadHidden := by
  rw [Env.pmbAnchorsHidden_iff_in, Env.hctx_dropDeadHidden]
  intro b v hm
  rw [Env.bindings_dropDeadHidden] at hm
  obtain ⟨⟨b₀, v₀⟩, hm₀, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact (Env.pmbAnchorsHidden_iff_in.mp h b₀ v₀ hm₀).dropDeadHidden

/-- The drop keeps `phi_fold_exists`: its folds are the source's. -/
theorem Env.PhiFoldExists.dropDeadHidden {Ω : Env} (h : Ω.PhiFoldExists) :
    Ω.dropDeadHidden.PhiFoldExists := by
  intro π T n cons hdr τs vs ηs ζ hr
  cases hr with
  | base hl hrd =>
      simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map,
        Option.map_map, Function.comp_def, Option.map_eq_some_iff] at hl
      obtain ⟨⟨b₀, v₀⟩, hget, rfl⟩ := hl
      have hl₀ : Ω.lookup π.pos = some v₀ := by simp [Env.lookup, hget]
      obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v₀ hrd
      rcases hd with hd | hd
      · obtain ⟨Qp, vs₀, hp⟩ := Value.dropDeadHidden_eq_adt u' hd.symm
        exact h (π := ⟨π.pos, Q' ++ Qp⟩) (.base hl₀ (hread.append hp))
      · subst hd
        exact h (π := ⟨π.pos, Q'⟩) (.base hl₀ hread)

/-! ### `pmb_anchors_hidden` across the phase -/

open Classical in
/-- **Reorg-EndLifetimes keeps `pmb_anchors_hidden`** in the killed context: the batch of
    shared-borrow ends writes leaves (`Env.PmbAnchorsHidden.endDeadShrBorrow`); each step of the
    checked trace keeps it (`Env.PmbAnchorsHidden.reorgEndStep`, with `hidden_wf_end` from the
    step's `Env.ReorgInvariant`, in the context fixed along the trace,
    `Env.PmbAnchorsHiddenIn`); the closing judgement keeps it
    (`Env.PmbAnchorsHidden.endLifetimes`). -/
theorem Env.PmbAnchorsHidden.endPhase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} (h : Env.PmbAnchorsHidden Γ Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.killSet Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω₀) Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) :
    Env.PmbAnchorsHidden (Γ.killSet Alpha) Ω := by
  have hk : Env.PmbAnchorsHidden (Γ.killSet Alpha) Ω₀ := h.mono fun x hx => by
    rw [Env.hctx_live] at hx ⊢
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hx).1
    · exact Finset.mem_union_right _ hx
  have hb : Env.PmbAnchorsHidden (Γ.killSet Alpha) Ω_b := by
    clear hsteps hend
    induction hbatch with
    | refl => exact hk
    | tail _ hlast ih =>
        cases hlast with
        | kill hr _ hw =>
            exact ih.envWrite_leaf hw hr (by simp [Value.folds]) (by intros; simp)
              (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
              (fun _ _ => trivial)
  have hbK : Env.hctx (Γ.killSet Alpha) Ω_b = Env.hctx (Γ.killSet Alpha) Ω₀ :=
    ReorgEnd.hctx_eq (hbatch.reorgEnd (D := D) (Δ := Δ))
  have hin : Env.PmbAnchorsHiddenIn (Env.hctx (Γ.killSet Alpha) Ω₀) Ω_f := by
    have hb' := Env.pmbAnchorsHidden_iff_in.mp hb
    rw [hbK] at hb'
    clear hend
    induction hsteps with
    | refl => exact hb'
    | @tail s t _ hlast ih =>
        obtain ⟨-, -, hdir, Γ₀, A₀, Ωr, heq, hri⟩ := hlast
        have hs : Env.PmbAnchorsHidden (Γ₀.killSet A₀) s :=
          Env.pmbAnchorsHidden_iff_in.mpr (heq ▸ ih)
        have ht := Env.PmbAnchorsHidden.reorgEndStep (fun x => by rw [heq]) hri.hiddenWf hdir hs
        have hK : Env.hctx (Γ₀.killSet A₀) t = Env.hctx (Γ₀.killSet A₀) s :=
          ReorgEnd.hctx_eq (Relation.ReflTransGen.single hdir)
        have := Env.pmbAnchorsHidden_iff_in.mp ht
        rwa [hK, ← heq] at this
  have hfK : Env.hctx (Γ.killSet Alpha) Ω_f = Env.hctx (Γ.killSet Alpha) Ω₀ :=
    (ReorgEnd.hctx_eq hsteps.toReorgEnd).trans hbK
  have hf : Env.PmbAnchorsHidden (Γ.killSet Alpha) Ω_f := by
    rw [Env.pmbAnchorsHidden_iff_in, hfK]
    exact hin
  exact Env.PmbAnchorsHidden.endLifetimes hf hend

/-! ### The phase and the closing drop -/

/-- **`phi_fold_exists` across the phase** (#19, closed in R2c): no step creates a fold with
    `φ = true` and no hidden lifetime. Each `ReorgEnd` step of the batch and of the checked trace
    writes a leaf, a node with the overwritten one's children, or a value obtained by subtyping
    (`Env.PhiFoldExists.reorgEnd`, `Subtype.phiOk`); the closing judgement keeps `η⃗` and `φ`
    (`Env.PhiFoldExists.endLifetimes`). (The drop is `Env.PhiFoldExists.dropDeadHidden`.) -/
theorem Env.ExitKit.endPhaseRest {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.killSet Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω₀) Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) :
    Env.PhiFoldExists Ω := by
  have h₀ : Env.PhiFoldExists Ω₀ := hinv.phiFoldExists
  have hb : Env.PhiFoldExists Ω_b := h₀.reorgEnd (hbatch.reorgEnd (D := D) (Δ := Δ))
  have hf : Env.PhiFoldExists Ω_f := hb.reorgEnd hsteps.toReorgEnd
  exact @Env.PhiFoldExists.endLifetimes D _ Ω_f Ω hf hend

/-- **The End-exit kit but its outer half, after Reorg-EndLifetimes and the closing drop**:
    `pmb_anchors_hidden` is `Env.PmbAnchorsHidden.endPhase`, and the drop keeps it and
    `phi_fold_exists` (`Env.PmbAnchorsHidden.dropDeadHidden`, `Env.PhiFoldExists.dropDeadHidden`);
    `phi_fold_exists` after the phase is `Env.ExitKit.endPhaseRest`. -/
theorem Env.ExitKitRest.endPhase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.killSet Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω₀) Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) :
    Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden := by
  have hpmb : Env.PmbAnchorsHidden (Γ.killSet Alpha) Ω :=
    Env.PmbAnchorsHidden.endPhase (show Env.PmbAnchorsHidden Γ Ω₀ from hinv.pmbAnchorsHidden)
      hbatch hsteps hend
  exact ⟨hpmb.dropDeadHidden,
    Env.PhiFoldExists.dropDeadHidden (Env.ExitKit.endPhaseRest hinv hbatch hsteps hend)⟩

end BorrowCheck.LLBCA

end
