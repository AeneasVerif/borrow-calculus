module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDOpen
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SkelKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ExitP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKillCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkP3D

/-!
# P3D across the End exit's pins and live steps (round 41)

The transports of `Env.P3D` (design R27.36 §2.6) across the steps of the End's exit pass: the pins
of policy P (`Env.P3D.pinStable`), the steps of the live cascade (`Env.exitCascadeStep_p3D`), the
terminal WRAP (`Env.ExitWrapStep.p3D`) and WRAP-V (`Env.ExitWrapVStep.p3D`). The cascade's LOWER
and ActLOWER go through the open value-level obligations (`Env.P3DTransportOpen.exitLower`,
`exitActLower`).

With them, the exit pass threads P3D (`Env.ExitLiveStepCarryD`, `Env.EndPinsExitCarryD`): its
kill-step carry takes P3D at the pass's entry, so that its outer WRAP arm is
`Env.exitStep_outerKillCarry` (under P3D) and only the cascade arm of
`Env.exitStep_outerKillCarry_TODO` remains. Not wired into B8: P3D at the pass's entry has no
source there (round m9, `reports/bc3-w4-m9.md`; `Env.exitStep_outerKillCarry_TODO`'s docstring).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The node rewrites -/

/-- An environment rewrite of a node of a binding keeping the hidden lifetimes and the folds of
    the node keeps the anchor chains at every depth. -/
theorem Env.ChainSubTuD.iterate_of_update_tuD {Ω : Env} {i : Nat} {b : Binder}
    {root out old new : Value} {W : PathElems} (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root W old) (hw : Write root W new out) (hh : new.hidden = old.hidden)
    (hf : new.folds = old.folds) (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Env.ChainSubTuD.iterate_of_envWrite (π := ⟨i, W⟩) (.base hl hr) (.base hl hw rfl) hh hf k

/-- **P3D is kept by the pins of policy P** (`Env.PinStable`): the pinned borrow has the content
    of the mutable borrow it replaces, no folded spine enters it and it is no loan. -/
theorem Env.P3D.pinStable (D : BC.DeclCtx) (Γ : BC.LftCtx) (L Φ : Nat → Finset Lifetime) :
    Env.PinStable Γ (Env.P3D D L Φ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  refine hk.envWrite_kill_tuD hw (fun e he => ?_) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ he => by cases he)
    (Env.ChainSubTuD.iterate_of_envWrite (.base hl hrr) hw rfl rfl)
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at he

/-- **P3D across the write of a mutable borrow's view to `∅`** (NORM, ActNORM): same content and
    walk head, and the new view is not tracked. -/
theorem Env.P3D.mbNone_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (h : Env.P3D D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) :
    Env.P3D D L Φ (Ω.update i out) := by
  refine h.update_same_tuD hget hw hr Value.walkHeadEq_mutBorrow_tuD
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he))
    Value.walkHeadEq_mutBorrow_tuD
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he))
    (fun k ℓ' a₀ a τ₁ τ₂ w' he htr => ?_)
    (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
      (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
    (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  refine ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, ?_⟩
  rcases htr with h₀ | ⟨a, ha, -⟩
  · exact .inl h₀
  · cases ha

/-- **A crossable borrow after the write of a dead end with a loan child was crossable before**
    (I-P3DRES `InvPRS.crossable_back_lc`, `reports/bc3-inv-p3dres.md` PRS-6): the twin of
    `Value.CrossableD.write_back_deadEnd_tuD` (round 48, fix N: the loan child of the written node
    is no longer read). -/
theorem Value.CrossableD.write_back_lc_tuD {root root' x u : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
  rcases Value.CrossableD.write_back_tuD hw hr hc hm
      (fun h => absurd h (Value.not_holdsLiveRes_of_noSpine_tuD hxS)) with
    h | ⟨Q, v, τ, R, P₂, A, -, hanc, hst, hbad⟩
  · exact h
  · exfalso
    have hrx := hw.readback
    rcases hbad with hWQ | ⟨Z, e, Y, rfl, hZ⟩
    · obtain rfl := hanc.eq_of_deadEnd_tuD hrx hxS hWQ
      obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain rfl := Read.det hrQ hrx
      cases R with
      | nil => exact hxW _ _ _ _ hst
      | cons r R => exact hxW _ _ _ _ hst
    · obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain ⟨n, hrn, hrest⟩ := Read.split hrx
      obtain rfl := Read.det hrn hrQ
      obtain ⟨τ', hst'⟩ := hst.split_tuD hZ hrest
      exact hxW _ _ _ _ hst'

/-- **P3D across the write of a deactivated reservation `RL(false)`** at a binding, any
    visibility (I-P3DRES `InvPRS.p3D_resFalse`): `RL(false)` is passed by no folded spine (so it
    is a crossing dead end) and is no hard loan; it has a loan child. -/
theorem Env.P3D.resFalse_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} {W : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {τ_f : BC.Ty} {τs_l : List BC.Ty}
    (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W (.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) out)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out))) :
    Env.P3D D L Φ (Ω.update i out) := by
  have hxS : ∀ e Y, ¬ (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).FoldedSpineAlong
      (e :: Y) := fun e Y hs => by simp [Value.FoldedSpineAlong] at hs
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  refine h.update_tuD hget (fun k S ℓ' a₀ a τ_p_0 τ_p' w hm htr hcr => ?_)
    (fun k P a₀ hl hn => ?_) hC
  · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_lc_tuD hw hr hxS
      (fun _ _ _ _ => Value.StructAtD.not_of_noSpine_tuD hxS) hcr hm
    exact ⟨S, ℓ', a₀, a, τ_p_0, τ_p', w₀, hm₀, htr, hcr₀⟩
  · rcases Value.HardLoanAt.write_back_deadEnd_tuD hw hr hxS
      Value.inert_resLoan_tuD.2.2.2.2.2.2.2.1 hl with hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, a₀, hl₀, hn, hlift⟩

/-- **P3D across a demotion of a reserved loan** (P-DEMOTE): the demoted loan is entered by no
    folded spine and is no mutable loan (`Env.P3D.resFalse_tuD`). -/
theorem Env.P3D.demote_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} {W : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {τ_f : BC.Ty} {τs_f : List BC.Ty}
    (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root W (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f))
    (hw : Write root W (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) out) :
    Env.P3D D L Φ (Ω.update i out) :=
  h.resFalse_tuD hget hw (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)

/-- **P3D across a step of the End exit's live cascade**, in any frame: NORM and ActNORM by
    `Env.P3D.mbNone_tuD`, DEMOTE by `Env.P3D.demote_tuD`, LOWER and ActLOWER: landing half by the
    ⊥-skeleton kit (`Value.landingBack_skel_tuD`, round 51), crossing half through the open
    obligations `Env.P3DTransportOpen.exitLower`, `exitActLower`. -/
theorem Env.exitCascadeStep_p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm⟩ := h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, hα, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    obtain ⟨hH, hH', hA, hL⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    refine hP3.update_back_tuD hget
      ⟨Env.P3DTransportOpen.residue_TODO (.exitLower hr hw hlen₁ fun j hj => ?_),
        Value.landingBack_skel_tuD hw hr hH hA hH' hL⟩
      (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
    rcases hα j hj with he | ⟨-, he⟩
    · exact .inl he
    · exact .inr he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, rfl⟩ := hN
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.mbNone_tuD hget hr hw
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP, hrc, hwP, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP3.mbNone_tuD hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, hsub, -, -, -, -, -, -, herase, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', hA, hL⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    exact hP3.update_back_tuD hget
      ⟨Env.P3DTransportOpen.residue_TODO (.exitActLower hr hw hsub herase),
        Value.landingBack_skel_tuD hw hr hH hA hH' hL⟩
      (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.demote_tuD hget hr hw

/-- **P3D along the End exit's live cascade.** -/
theorem Env.exitCascade_p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω₁ := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih => exact Env.exitCascadeStep_p3D hs L Φ ih

/-- **P3D across the End exit's terminal WRAP**: the wrapped node `n` becomes `⊥(n)`, a dead end
    with the hidden lifetimes and folds of `n` (`Env.P3D.envWrite_bot`). -/
theorem Env.ExitWrapStep.p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  rcases h with hA | hF
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)
      (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)
      (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)

/-- **A loan after the write of a dead end whose own loan is landed** (the twin of
    `Value.HardLoanAt.write_back_deadEnd_tuD` for a written loan node, `hxL`): landed at or below
    the written node, or a hard loan before whose landing carries over. -/
theorem Value.HardLoanAt.write_back_deadEndL_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxL : ∀ α, x.HardLoanAt [] α → root'.LandedAt D E W α) (h : root'.HardLoanAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.HardLoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := h.split_tuD
        rw [List.append_nil] at hrn ⊢
        obtain rfl := Read.det hrn hw.readback
        exact hxL α₀ hn
    | cons e Y =>
        exact .inl fun hs => hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
  · exact .inr ⟨h.write_tuD (Write.reverse_tuD hw hr) hWP, fun hl => hl.write_tuD hw hr hWP⟩

/-- **P3D across WRAP-V** (`reports/bc3-inv-actlower.md` §3): the new `VML(ρ, ρ, n, τ_N, [])` is
    a dead end for the folded spines and the crossing walk (F4), so a crossable borrow after was
    crossable before (`Value.CrossableD.write_back_deadEnd_tuD`); the loans below it are off every
    spine, the VML itself lies in the content of the activated node at `Q`
    (`Value.InArlArbContent`), and the other loans keep their landing. -/
theorem Env.P3D.vmlWrap_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out u c' n : Value} {Q P : PathElems} {τ_s : BC.Ty} {ρ : Lifetime}
    {τ_N : BC.Ty} (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hs : u.actStored = some τ_s) (hwK : Write root Q (u.actSet c') out)
    (hr : Read root (Q ++ .loan :: P) n)
    (hw : Write root (Q ++ .loan :: P) (.virtualMutLoan ρ ρ n τ_N []) out) :
    Env.P3D D L Φ (Ω.update i out) := by
  have harl : ∀ (E : Env) (α : Lifetime), out.LandedAt D E (Q ++ .loan :: P) α := by
    intro E α
    refine .inr (.inr (.inl ⟨Q, P, u.actSet c', rfl, hwK.readback, ?_⟩))
    cases u with
    | activatedResBorrow α₁ τ_p β τ_f c₀ => exact .inl ⟨α₁, τ_p, β, τ_f, c', rfl⟩
    | activatedResLoan α₁ τ_p τ_c β τ_f c₀ => exact .inr ⟨α₁, τ_p, τ_c, β, τ_f, c', rfl⟩
    | _ => simp [Value.actStored] at hs
  refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
    (fun k P' α₀ hl hn => ?_) (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
  · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_deadEnd_tuD hw hr
      (fun _ _ => Value.virtualMutLoan_not_spine_ws)
      (fun _ _ _ _ => Value.virtualMutLoan_not_cross_ws) hcr hm
    exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hm₀, htr, hcr₀⟩
  · rcases Value.HardLoanAt.write_back_deadEndL_tuD hw hr
      (fun _ _ => Value.virtualMutLoan_not_spine_ws) (fun α _ => harl _ α) hl with
      hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P', α₀, hl₀, hn, hlift⟩

/-- **P3D across WRAP-V** (`Env.P3D.vmlWrap_tuD`). -/
theorem Env.ExitWrapVStep.p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact hP3.vmlWrap_tuD hget hs hwK hr hw

/-- **P3D across WRAP-DR** (W-DR, `Env.ExitWrapDRStep`): the new dead borrow
    (`DMB(β, …, some n)` or `DSB(β, …, some n)`) is entered by no folded spine and is no loan
    (`Env.P3D.envWrite_kill_tuD`). -/
theorem Env.ExitWrapDRStep.p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  have hS : ∀ (d M : Value) (e : PathElem), d.DeadWrapOf M → ¬ d.FoldedSpineAlong [e] := by
    intro d M e hd hs
    rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
    · cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hS' : ∀ e, ¬ d.FoldedSpineAlong [e] := fun e => hS _ _ e hdw
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hP3.envWrite_kill_tuD (π := ⟨i, _⟩) (.base hl hw rfl) hS'
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
    · exact hP3.envWrite_kill_tuD (π := ⟨i, _⟩) (.base hl hw rfl) hS'
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
  · obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrM hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hS' : ∀ e, ¬ d.FoldedSpineAlong [e] := fun e => hS _ _ e hdw
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hP3.envWrite_kill_tuD (π := ⟨i, _⟩) (.base hl hw rfl) hS'
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)
    · exact hP3.envWrite_kill_tuD (π := ⟨i, _⟩) (.base hl hw rfl) hS'
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (Env.ChainSubTuD.iterate_of_update_tuD hget hr hw rfl rfl)

/-! ### The terminal WRAP's carries -/

/-- **The terminal WRAP carries the outer forms** of every family, without P3D: when it keeps the
    outer frames by `Call.Env.KillCarry.of_outFrames_eq`; the activated arm by
    `Call.Env.OuterFormsCarry.outerActWrap_oft`, the field arm by
    `Env.ExitWrapStepField.killCarry`. -/
theorem Env.ExitWrapStep.outerFormsCarry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (L : Nat → Finset Lifetime) :
    Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := h.facts hinv hpre
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact (Call.Env.KillCarry.of_outFrames_eq (Φ := fun _ => ∅) hout
      (fun a ha' => by rw [hh] at ha'; exact ha') (fun p hp => by rw [ha]; exact hp)).outer
  rcases h with hA | hF
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, hcH, rfl⟩ := hA
    have hi : Ω.curFrame.bindings.length ≤ i := by
      by_contra hlt
      exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact Call.Env.OuterFormsCarry.outerActWrap_oft hl hrK hwK hs hc hrc hwP hh ha (hcH hi)
  · exact (hF.killCarry hinv hpre L (fun _ => ∅) Γ).outer

/-- **The terminal WRAP carries the caller kill-steps under P3D at its source**: when it keeps
    the outer frames by `Call.Env.KillCarry.of_outFrames_eq`, otherwise by
    `Env.exitStep_outerKillCarry` (the WRAP arm, under P3D; no
    `Env.exitStep_outerKillCarry_TODO`). -/
theorem Env.ExitWrapStep.killCarryD {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen) {Z : Env.EntryFrozen} (hZ : Z.Grows)
    (hlev : Env.CarryLevels Z L) (hP3 : Env.P3D D L Φ Ω) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · obtain ⟨-, -, -, -, -, hh, ha, -⟩ := h.facts hinv hpre
    exact Call.Env.KillCarry.of_outFrames_eq hout (fun a ha' => by rw [hh] at ha'; exact ha')
      (fun p hp => by rw [ha]; exact hp)
  · exact Env.exitStep_outerKillCarry hinv hpre h hout L Φ hL hZ hlev hP3

/-! ### The live step threading P3D -/

/-- **The live step of P-NP at the End exit, threading P3D** (round 41; w3's proposed restatement
    of `Env.ExitLiveStepCarryE`, `reports/bc3-w3-r40.md` item (4)): as `Env.ExitLiveStepCarryE` at
    `Ar := True`, but the caller kill-steps are carried **under P3D at the step's source** (the
    outer WRAP arm needs it, design R27.36 §3.2), the outer forms of every frozen-tracked family
    are carried unconditionally (the final kit reads them), and P3D is transported. Round m34:
    P3 at exposed borrows (`Env.TrackedUncrossableX`) is transported as well (`ExitP3X.lean`). -/
def Env.ExitLiveStepCarryD (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (E : String → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitEndable D Δ Γ E Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
    Env.OuterProtForms D Δ Γ Ω →
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Env.WalkLt Ω' Ω ∧ (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ L : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        ∀ Z : Env.EntryFrozen, Z.Grows → Env.CarryLevels Z L → Env.P3D D L Φ Ω →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω'

/-- **Every End-exit live step threads P3D**: `Env.exitLiveStepCarryE_all`'s live step, with the
    terminal WRAP's kill-step carry under P3D (`Env.ExitWrapStep.killCarryD`) and P3D transported
    by `Env.exitCascade_p3D`, `Env.P3D.pinStable`, `Env.ExitWrapStep.p3D`,
    `Env.ExitWrapVStep.p3D`, `Env.ExitWrapDRStep.p3D` (W-DR, round m4); round m34: P3-X by
    `Env.exitCascade_tuX`, `Env.TrackedUncrossableX.pinStable`, `Env.ExitWrapStep.tuX`,
    `Env.ExitWrapVStep.tuX`, `Env.ExitWrapDRStep.tuX`. The cascade's outer-frame steps stay the residue
    `Env.exitStep_outerKillCarry_TODO` (its cascade arm). -/
theorem Env.exitLiveStepCarryD_all {Δ : TyVarCtx} {Γ : BC.LftCtx} (E : String → Prop) :
    Env.ExitLiveStepCarryD D Δ Γ E := by
  intro Ω hinv hpre hend hdead hod hstar Fz hfz hopf
  have hadr : Env.ArlDeadRegionProtOn (fun _ => False) Γ Ω :=
    Env.ArlDeadRegionProtOn.of_false fun _ h => h
  obtain ⟨Ω₁, hch, hfr, -, hM⟩ :=
    Env.exitLiveWalkDR Ω hinv hpre hend hdead hod hstar hadr hfz hopf
  obtain ⟨hr, hinv₁, hpre₁, hto, hft, hhid, hanc, hvar, hom⟩ :=
    Env.exitCascade_simInvariantPending hch hinv hpre hfr
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hrl := Env.exitCascade_rlTrueCount_le hD hch
  have hkc₁ : ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
      Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ := fun L Φ hL =>
    (Call.Env.exitCascade_killCarry hch hinv.toCore hpre L Φ hL).1
  have hp₁ : ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω₁ :=
    fun L Φ h => Env.exitCascade_p3D hch L Φ h
  have htu₁ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁ :=
    (Call.Env.exitCascade_killCarry hch hinv.toCore hpre (fun _ => ∅) (fun _ => ∅)
      (fun _ _ ha => absurd ha (Finset.notMem_empty _))).2.2.2
  have htx₁ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁ :=
    fun L Φ h => Env.exitCascade_tuX hch L Φ h
  rcases hM with ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, hpa, hnv, hpin⟩ |
    ⟨Ω₂, hw, hfr₂⟩ | hlt | ⟨Ω₂, hwv⟩ | ⟨Ω₂, hwd⟩
  rotate_right
  · -- WRAP-DR (W-DR): `Env.ExitWrapDRStep.facts`, the measure, P3D
    obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, htu₂⟩ :=
      hwd.1.facts hinv₁ hpre₁ hwd.2
    obtain ⟨hom₂, hrl₂⟩ := hwd.1.measure
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun L hL => (hkc₁ L (fun _ => ∅) hL).outer.trans (hkc₂ L (fun _ => ∅) hL).outer,
      fun L Φ hL _ _ _ _ => (hkc₁ L Φ hL).trans (hkc₂ L Φ hL),
      fun L Φ h => htu₂ L Φ (htu₁ L Φ h), fun L Φ h => hwd.1.tuX L Φ (htx₁ L Φ h),
      fun L Φ h => hwd.1.p3D L Φ (hp₁ L Φ h)⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩
  · obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hK₂, hkc₂⟩ :=
      Env.exitLivePin hinv₁ hpre₁ hget hrr hpa hnv hpin
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount :=
      hK₂ _ (Env.rlTrueCount_pinStable Γ Ω₁.rlTrueCount) rfl
    exact ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      hanc₂.trans (hanc ▸ List.Perm.refl _), fun hx => ⟨_, hvar (hvar₂ hx)⟩,
      Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hK₂ _ (Env.ExitKit.pinStable D Δ Γ) (hk.exitCascade hD hch),
      fun L hL => (hkc₁ L (fun _ => ∅) hL).outer.trans (hkc₂ L (fun _ => ∅) Γ).outer,
      fun L Φ hL _ _ _ _ => (hkc₁ L Φ hL).trans (hkc₂ L Φ Γ),
      fun L Φ h => hK₂ _ (Env.TrackedUncrossable.pinStable D Γ L Φ) (htu₁ L Φ h),
      fun L Φ h => hK₂ _ (Env.TrackedUncrossableX.pinStable D Γ L Φ) (htx₁ L Φ h),
      fun L Φ h => hK₂ _ (Env.P3D.pinStable D Γ L Φ) (hp₁ L Φ h)⟩
  · obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hk₂⟩ :=
      Env.exitWrap_simInvariantPending hw hinv₁ hpre₁ hfr₂
    obtain ⟨-, -, -, -, -, -, -, -, -, π, x, root, c, τ_b, Α, hget, hrw, hww, -, -, -,
      -⟩ := hw.facts hinv₁.toCore hpre₁
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount := EnvWrite.rlTrueCount_wrap hrw hww
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun L hL => (hkc₁ L (fun _ => ∅) hL).outer.trans
        (hw.outerFormsCarry hinv₁.toCore hpre₁ L),
      fun L Φ hL Z hZ hlev hP => (hkc₁ L Φ hL).trans
        (hw.killCarryD hinv₁.toCore hpre₁ L Φ hL hZ hlev (hp₁ L Φ hP)),
      fun L Φ h => (htu₁ L Φ h).envWrite_bot hww, fun L Φ h => hw.tuX L Φ (htx₁ L Φ h),
      fun L Φ h => hw.p3D L Φ (hp₁ L Φ h)⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩
  · exact ⟨Ω₁, hr, hinv₁, hpre₁, hto, hft, hhid, hanc ▸ List.Perm.refl _,
      fun hx => ⟨_, hvar hx⟩, Env.WalkLt.of_rl hlt, fun hk => hk.exitCascade hD hch,
      fun L hL => (hkc₁ L (fun _ => ∅) hL).outer, fun L Φ hL _ _ _ _ => hkc₁ L Φ hL, htu₁, htx₁,
      hp₁⟩
  · obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, htu₂⟩ :=
      hwv.facts hinv₁ hpre₁
    have hom₂ := hwv.openMbCount_lt
    have hrl₂ := hwv.rlTrueCount_eq
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun L hL => (hkc₁ L (fun _ => ∅) hL).outer.trans (hkc₂ L (fun _ => ∅) hL).outer,
      fun L Φ hL _ _ _ _ => (hkc₁ L Φ hL).trans (hkc₂ L Φ hL),
      fun L Φ h => htu₂ L Φ (htu₁ L Φ h), fun L Φ h => hwv.tuX L Φ (htx₁ L Φ h),
      fun L Φ h => hwv.p3D L Φ (hp₁ L Φ h)⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩

/-! ### The exit pass threading P3D -/

/-- **The End exit's pass threading P3D** (the twin of `end_pins_exit_carry_with`): the pins, then
    the live steps `Env.ExitLiveStepCarryD` until no live hidden view is pending. The caller
    kill-steps are carried under P3D at the pass's entry, the outer forms unconditionally (the
    final kit `hkh` reads them), and P3D is transported. -/
theorem end_pins_exit_carry_D {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    (hlc : Env.ExitLiveStepCarryD D Δ Γ E) :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω → Env.ExitKit D Δ Γ Ω →
      Env.ExitEndable D Δ Γ E Ω →
      ∀ {Fz : Finset Lifetime}, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
      (∀ Ω' : Env, (∀ L : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
          Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω') →
        Env.SimInvariantPending D Δ Γ Ω' → Env.ExitKit D Δ Γ Ω' → Env.SimKitH D Δ Γ [] Ω') →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
        Ω₁.anchors.Perm Ω.anchors ∧
        (∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
        (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
          ∀ Z : Env.EntryFrozen, Z.Grows → Env.CarryLevels Z L → Env.P3D D L Φ Ω →
          Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁) ∧
        ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω₁ := by
  intro n Ω hn
  clear hn n
  induction Ω using Env.walkLt_wf.induction with
  | h Ω ih =>
  intro hinv hpre hk hend Fz hfz hkh
  obtain ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hhid₁, hanc₁, hod₁, -, -, hom₁, hft₁, hvar₁, hkc₁, hK₁⟩ :=
    end_pins_outer _ Ω rfl hinv hpre
  obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hout₂, hhid₂, hanc₂, hvar₂, hdead₂, -, hom₂, hod₂, hK₂⟩ :=
    end_pins_dead_pending _ Ω₁ rfl hinv₁ hpre₁
  have hrl₂ : Ω₂.rlTrueCount = Ω.rlTrueCount :=
    hK₂ _ (Env.rlTrueCount_pinStable Γ Ω.rlTrueCount)
      (hK₁ _ (Env.rlTrueCount_pinStable Γ Ω.rlTrueCount) rfl)
  have hk₂ : Env.ExitKit D Δ Γ Ω₂ :=
    hK₂ _ (Env.ExitKit.pinStable D Δ Γ) (hK₁ _ (Env.ExitKit.pinStable D Δ Γ) hk)
  have hod := hod₂ hod₁
  have hft₂ : Call.FrameTransport Ω.outFrames Ω₂.outFrames :=
    hft₁.trans (Call.FrameTransport.of_outFrames_eq hout₂)
  have hkc₂ : ∀ L Φ : Nat → Finset Lifetime, Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₂ :=
    fun L Φ => (hkc₁ L Φ Γ).trans (Call.Env.KillCarry.of_outFrames_eq hout₂
      (fun a ha => by rwa [hhid₂] at ha) fun q hq => hanc₂.mem_iff.mpr hq)
  have htu₂ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₂ := fun L Φ h =>
    hK₂ _ (Env.TrackedUncrossable.pinStable D Γ L Φ)
      (hK₁ _ (Env.TrackedUncrossable.pinStable D Γ L Φ) h)
  have htx₂ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₂ := fun L Φ h =>
    hK₂ _ (Env.TrackedUncrossableX.pinStable D Γ L Φ)
      (hK₁ _ (Env.TrackedUncrossableX.pinStable D Γ L Φ) h)
  have hp₂ : ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω₂ := fun L Φ h =>
    hK₂ _ (Env.P3D.pinStable D Γ L Φ) (hK₁ _ (Env.P3D.pinStable D Γ L Φ) h)
  by_cases hstar : Env.ExitLiveHiddenViewAll Γ Ω₂
  · have hp2 : Env.HiddenPinned2Pending Γ Ω₂ :=
      Env.HiddenPinned2Pending.of_outerPending hinv₂.hiddenPinnedPending hinv₂.varFrozen
        hinv₂.hiddenWf hod (hinv₂.outerLivePending hstar)
    exact ⟨Ω₂, hr₁.trans hr₂, hinv₂.toSimInvariant_exit hp2 hdead₂ (hinv₂.exitLivePinned hstar.cur)
        hk₂.toSimKit (hkh Ω₂ (fun L _ => (hkc₂ L fun _ => ∅).outer) hinv₂ hk₂),
      hto₂.trans hto₁, hft₂, hhid₂.trans hhid₁, hanc₂.trans hanc₁,
      fun hx => ⟨_, hvar₁ (hvar₂ hx)⟩, fun L Φ _ _ _ _ _ => hkc₂ L Φ, htu₂, htx₂, hp₂⟩
  · have hfz₂ : ∀ a ∈ Fz, a ∈ Ω₂.hidden → a ∈ Env.prot Γ Ω₂ := fun a ha hh => by
      rw [Env.prot_congr_perm rfl fun p => (hanc₂.trans hanc₁).mem_iff]
      exact hfz a ha (by rwa [hhid₂, hhid₁] at hh)
    obtain ⟨Ω₃, hr₃, hinv₃, hpre₃, hto₃, hft₃, hhid₃, hanc₃, hvar₃, hom₃, hK₃, hof₃, hkc₃, htu₃,
      htx₃, hp₃⟩ := hlc Ω₂ hinv₂ hpre₂ (hend.of_toBC (hto₂.trans hto₁)) hdead₂ hod hstar Fz hfz₂
        (by simpa only [Env.consAnonList_nil] using
          (hkh Ω₂ (fun L _ => (hkc₂ L fun _ => ∅).outer) hinv₂ hk₂).outerProtForms)
    have hfz₃ : ∀ a ∈ Fz, a ∈ Ω₃.hidden → a ∈ Env.prot Γ Ω₃ := fun a ha hh => by
      rw [Env.prot_congr_perm rfl fun p => hanc₃.mem_iff]
      exact hfz₂ a ha (by rwa [hhid₃] at hh)
    obtain ⟨Ω₄, hr₄, hinv₄, hto₄, hft₄, hhid₄, hanc₄, hvar₄, hkc₄, htu₄, htx₄, hp₄⟩ :=
      ih Ω₃ (hom₃.trans_le (by omega) (by omega)) hinv₃ hpre₃ (hK₃ hk₂)
        (hend.of_toBC (hto₃.trans (hto₂.trans hto₁))) hfz₃
        (fun Ω' hc => hkh Ω' fun L hL =>
          ((hkc₂ L fun _ => ∅).outer.trans (hof₃ L hL)).trans (hc L hL))
    refine ⟨Ω₄, hr₁.trans (hr₂.trans (hr₃.trans hr₄)), hinv₄,
      hto₄.trans (hto₃.trans (hto₂.trans hto₁)), (hft₂.trans hft₃).trans hft₄,
      hhid₄.trans (hhid₃.trans (hhid₂.trans hhid₁)),
      hanc₄.trans (hanc₃.trans (hanc₂.trans hanc₁)), fun hx => ?_,
      fun L Φ hL Z hZ hlev hP => ((hkc₂ L Φ).trans (hkc₃ L Φ hL Z hZ hlev (hp₂ L Φ hP))).trans
        (hkc₄ L Φ hL Z hZ hlev (hp₃ L Φ (hp₂ L Φ hP))),
      fun L Φ h => htu₄ L Φ (htu₃ L Φ (htu₂ L Φ h)),
      fun L Φ h => htx₄ L Φ (htx₃ L Φ (htx₂ L Φ h)),
      fun L Φ h => hp₄ L Φ (hp₃ L Φ (hp₂ L Φ h))⟩
    obtain ⟨ρ₃, h₃⟩ := hvar₄ hx
    obtain ⟨ρ₂, h₂⟩ := hvar₃ h₃
    exact ⟨ρ₂, hvar₁ (hvar₂ h₂)⟩

namespace Call

/-- **The End-exit pins threading P3D** (round 41; the restatement of `Env.EndPinsExitCarry`
    proposed in `reports/bc3-w3-r40.md` item (4)): as `Env.EndPinsExitCarry`, but the caller
    kill-steps of a tracked family bounded by `F` are carried **under P3D at the pass's entry**
    (`Env.exitStep_outerKillCarry`'s premise at the outer WRAP), and P3D is transported. -/
def Env.EndPinsExitCarryD (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (F : Finset Lifetime)
    (Γ : BC.LftCtx) (E : String → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitKit D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
    (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
    ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      FrameTransport Ω.outFrames Ω₁.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ F) →
        ∀ Z : Env.EntryFrozen, Z.Grows → Env.CarryLevels Z L → Env.P3D D L Φ Ω →
        Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁) ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁) ∧
      ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω₁

/-- `Env.EndPinsExitCarryD` from the live steps threading P3D (the twin of
    `Env.EndPinsExitCarry.of_stepCarry`): the final kit from the outer forms carried from the
    pass's entry (`Env.ExitKit.toSimKitH_of_outerForms`). -/
theorem Env.EndPinsExitCarryD.of_stepCarry {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {F : Finset Lifetime} {E : String → Prop} (hlc : Env.ExitLiveStepCarryD D Δ Γ E)
    (hF : F ⊆ Γ.frozen) : Env.EndPinsExitCarryD D Δ Γ₀ F Γ E := by
  intro Ω hpend hpre hk hend hvars hof Fz hfz
  obtain ⟨Ω₁, hr, hs, hto, hft, -, -, hvar, hkc, htu, htx, hp⟩ :=
    end_pins_exit_carry_D hlc _ Ω rfl hpend hpre hk hend hfz fun _ hc hinv' hk' =>
      hk'.toSimKitH_of_outerForms hinv' hF
        (hc (fun _ => F) (fun _ _ ha => hF ha) 0 F subset_rfl hof)
  exact ⟨Ω₁, hr, hs, hto, hft,
    binding_var_frozen_iff.mpr fun hx =>
      (hvar hx).elim fun _ h => binding_var_frozen_iff.mp hvars h,
    fun L Φ hL Z hZ hlev hP => hkc L Φ (fun k _ ha => hF (hL k ha)) Z hZ hlev hP, htu, htx, hp⟩

/-- **Every End-exit pass threads P3D** (`Env.exitLiveStepCarryD_all`). -/
theorem Env.endPinsExitCarryD_all {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {F : Finset Lifetime}
    (E : String → Prop) (hF : F ⊆ Γ.frozen) : Env.EndPinsExitCarryD D Δ Γ₀ F Γ E :=
  Env.EndPinsExitCarryD.of_stepCarry (Env.exitLiveStepCarryD_all E) hF

end Call

end BorrowCheck.LLBCA
