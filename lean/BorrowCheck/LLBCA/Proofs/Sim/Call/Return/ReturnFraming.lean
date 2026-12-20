module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.ReturnReorg
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchCarry

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem popFrame_outFrames (Ω : Env) :
    Ω.popFrame.outFrames = Ω.outFrames.outFrames := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem popFrame_var_frozen_held {Γ₀ : BC.LftCtx} {held : List Value} {Ω : Env}
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Env.consAnonList held Ω.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  have he : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    simpa [Env.bindings_consAnonList, List.map_map] using
      congrArg (fun vs => held ++ vs) (popFrame_values Ω)
  intro p hp P name w hr
  have hm : p.2 ∈ (Env.consAnonList held Ω).bindings.map Prod.snd := by
    rw [← he]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hval⟩ := List.mem_map.mp hm
  rw [← hval] at hr
  exact hvars q hq hr

private theorem forall₂_exists_left {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons x y' xs ys hxy _ ih =>
      rcases List.mem_cons.mp hy with he | ht
      · subst he
        exact ⟨x, List.mem_cons_self .., hxy⟩
      · obtain ⟨z, hz, hr⟩ := ih ht
        exact ⟨z, List.mem_cons_of_mem _ hz, hr⟩

/-- **The return carry of `frz`** (`reports/bc3-assess-frzcarry.md` §1): at the return, the
    initial lifetimes of the outer named bindings of the caller are frozen in the caller's context
    or frozen hidden lifetimes of the caller's environment — the initial-lifetime half of the
    caller's `outer_frozen`. (The BC views of the outer named bindings meet no hidden lifetime,
    `hidden_wf`, and are kept by the transport.) -/
def Env.ReturnFrzCarry (Γ : BC.LftCtx) (held : List Value) (Ω_r : Env) : Prop :=
  ∀ x v', (BC.Binder.named x, v') ∈ Ω_r.popFrame.outFrames.bindings →
    v'.initLfts ⊆ Γ.frozen ∪ Env.frz Γ (Env.consAnonList held Ω_r.popFrame)

/-- A call keeps the outer frames of the caller frozen in `Γ^Ω`: the transport keeps the BC view of
    every outer binding, hidden-free at the call (`hidden_wf`); the initial lifetimes are carried
    (`Env.ReturnFrzCarry`). -/
private theorem call_outerFrozen {Γ Γ_src : BC.LftCtx} {args held : List Value}
    {saved Ω_r : Env} {F : Finset Lifetime} (hframe : FrameTransportOn F saved Ω_r.outFrames)
    (houter : Env.OuterFrozen Γ (Env.consAnonList args saved))
    (hhw : Env.HiddenWf Γ_src (Env.consAnonList args saved))
    (hcarry : Env.ReturnFrzCarry Γ held Ω_r) :
    Env.OuterFrozen Γ (Env.consAnonList held Ω_r.popFrame) := by
  have ht : FrameTransportOn F saved.outFrames Ω_r.popFrame.outFrames := by
    rw [popFrame_outFrames]
    exact hframe.outFrames
  obtain ⟨ρ, hρ, hb⟩ := ht.bindings
  intro x v hp
  rw [Env.outFrames_consAnonList] at hp
  have hcar := hcarry x v hp
  obtain ⟨p, hp₀, hname, hnamed⟩ := forall₂_exists_left hb hp
  have hmem : (BC.Binder.named x, p.2) ∈ saved.outFrames.bindings := by
    have hp' : (p.1, p.2) ∈ saved.outFrames.bindings := hp₀
    rwa [hname] at hp'
  obtain ⟨hto, -⟩ := hnamed (by rw [hname]; simp)
  have hsrc := houter x p.2 (by rw [Env.outFrames_consAnonList]; exact hmem)
  intro b hb'
  rcases Finset.mem_union.mp hb' with hb' | hb'
  · rw [BC.Ty.lifetimes_eq_of_skel hto.skel] at hb'
    rcases Finset.mem_union.mp (hsrc (Finset.mem_union_left _ hb')) with hf | hf
    · exact Finset.mem_union_left _ hf
    · have hm₀ : b ∈ (Env.consAnonList args saved).hidden.toFinset ∩ p.2.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨Env.frz_subset_hidden Γ _ hf, hb'⟩
      rw [hhw.2.2.1 x p.2 (Env.mem_bindings_of_mem_outFrames
        (by rw [Env.outFrames_consAnonList]; exact hmem))] at hm₀
      simp at hm₀
  · exact hcar hb'

private theorem mem_hidden_iff {a : Lifetime} {Ω : Env} :
    a ∈ Ω.hidden ↔ ∃ v ∈ Ω.bindings.map Prod.snd, a ∈ v.hidden := by
  simp only [Env.hidden, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, ha⟩
    exact ⟨p.2, ⟨p, hp, rfl⟩, ha⟩
  · rintro ⟨v, ⟨p, hp, rfl⟩, ha⟩
    exact ⟨p, hp, ha⟩

/-- The return value, widened and moved out of the callee's frame, carries no hidden lifetime
    that the callee's final environment did not have. -/
theorem return_hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {Ω Ω_w Ω_r : Env} {i : Nat} {old out : Value} {τ : BC.Ty}
    (hread : EnvRead Ω ⟨i, []⟩ old) (hs : Subtype D Δ Γ Α Λ old out)
    (hw : EnvWrite Ω ⟨i, []⟩ out Ω_w) (hr : Ω_r = Ω_w.update i (.bot none τ)) :
    ∀ a ∈ (Env.consAnonList [out] Ω_r.popFrame).hidden, a ∈ Ω.hidden := by
  have hΩw : Ω_w.hidden = Ω.hidden :=
    hidden_eq_of_forall₂ (EnvWrite.forall₂_hidden hw hread hs.hidden_eq)
  intro a ha
  rw [mem_hidden_iff, Env.bindings_consAnonList, List.map_append, popFrame_values] at ha
  obtain ⟨v, hv, hav⟩ := ha
  rcases List.mem_append.mp hv with hv | hv
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
    subst hv
    rw [hs.hidden_eq] at hav
    obtain ⟨hl, hr₀⟩ := hread
    have he : old = _ := (Read.det hr₀ (.base rfl rfl))
    subst he
    obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
    exact mem_hidden_iff.mpr ⟨p.2, List.mem_map_of_mem (List.mem_of_getElem? hp),
      hpv ▸ hav⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    subst hr
    rcases Env.mem_bindings_update Ω_w i _ p hp with hp' | ⟨hpv, -⟩
    · rw [← hΩw]
      exact mem_hidden_iff.mpr ⟨p.2, List.mem_map_of_mem hp', hav⟩
    · rw [hpv] at hav
      simp [Value.hidden] at hav

/-- The return keeps every anchor pair of the callee's environment: the output, widened by a
    subtyping that keeps its anchor pairs, is moved into a held binding, and the popped frame keeps
    every value as an anonymous binding. -/
theorem return_anchors_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {Ω Ω_w Ω_r : Env} {i : Nat} {old out : Value} {τ : BC.Ty}
    (hread : EnvRead Ω ⟨i, []⟩ old) (hs : Subtype D Δ Γ Α Λ old out)
    (hw : EnvWrite Ω ⟨i, []⟩ out Ω_w) (hr : Ω_r = Ω_w.update i (.bot none τ)) :
    ∀ p ∈ Ω.anchors, p ∈ (Env.consAnonList [out] Ω_r.popFrame).anchors := by
  have hΩw : Ω_w.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw hread (Subtype.anchorList_eq hs)
  have hlw : Ω_w.lookup i = some out := by
    cases hw with
    | base hl hwv hΩ =>
        subst hΩ
        have he := Read.det hwv.readback (.base rfl rfl)
        subst he
        exact Env.lookup_update_self hl
  intro p hp
  have hp₁ := (Env.anchors_update_perm (v' := .bot none τ) hlw).mem_iff.mpr
    (List.mem_append_left _ (hΩw.mem_iff.mpr hp))
  rw [Env.anchors_consAnonList, anchors_of_values_eq (popFrame_values _), hr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp₁ ⊢
  tauto

/-- The caller views, restored before the callee's `return` (`Env.restoreCallerLayout`), give the
exact popped image (`hexact`); the constructed caller transport supplies the original
older-frame validity. Restore the unchanged full caller invariant while retaining every held
result and its already-counted dependency graph. -/
theorem restore_call_return_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_src Γ_b : BC.LftCtx}
    {held args : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    {F : Finset Lifetime} (hframe : FrameTransportOn F saved Ω_r.outFrames)
    (hexact : Ω_r.outFrames.toBC = saved.toBC)
    (houter : Env.OuterFrozen Γ (Env.consAnonList args saved))
    (hhw : Env.HiddenWf Γ_src (Env.consAnonList args saved))
    (hcarry : Env.ReturnFrzCarry Γ held Ω_r) (hcarryA : Env.ReturnAnchCarryP_m167B Γ held Ω_r)
    {Θ : BC.LftCtx} (hkill : Env.CallerKillSteps D Δ Γ Γ_b.frozen Θ Ω_r.outFrames)
    (hrevc : Env.RevealPayload D Δ Θ (Γ_b.frozen \ Γ.frozen) Ω_r.outFrames)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Γ (Env.consAnonList held Ω_r.popFrame)))
    (hkillV : Env.CallerKillStepsV D Δ (fun α₀ a =>
        α₀ ∉ (Env.consAnonList held Ω_r.popFrame).hidden ∧ a ∈ Γ_b.frozen ∧ α₀ ∈ Γ_b.frozen ∧
          (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen)) Θ Ω_r.outFrames)
    (hkillB : Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ_b.frozen \ Γ.frozen) Θ Ω_r.outFrames)
    (hRS : Env.RFormsS_m297A D Δ
      ((Env.consAnonList held Ω_r.popFrame).reach (Γ_b.frozen \ Γ.frozen))
      (Env.consAnonList held Ω_r.popFrame).hidden.toFinset
      (Env.hctx Γ (Env.consAnonList held Ω_r.popFrame)) (Env.consAnonList held Ω_r.popFrame))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ (Env.consAnonList held Ω_r.popFrame)) Γ.frozen 1
      (Env.consAnonList held Ω_r.popFrame))
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings,
      Forgettable D Δ (Env.hctx Γ_b (Env.consAnonList held Ω_r)) ∅ false p.2)
    (hgap : Env.RestoreLandedGap_m21w3 D Γ.live Γ.frozen
      (Env.consAnonList held Ω_r.popFrame))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω_r.popFrame))
    (hnfR : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω_r.popFrame))
    (hmbR : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω_r.popFrame)) :
    Env.SimInvariant D Δ Γ held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      FrameTransportOn F saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hvΓ : ∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ := by
    intro b hb P name w hr
    exact Value.Frozen.mono hf (hv b hb hr)
  have ho : Env.OuterFrozen Γ (Env.consAnonList held Ω_r.popFrame) :=
    call_outerFrozen hframe houter hhw hcarry
  /- The carried caller copy of `outer_revealed_covered` (`reports/bc3-hcs-design-v16.md` §5.10):
     the hard initial lifetimes frozen in the callee's context `Γ_b` but not in the caller's `Γ`
     are caller lifetimes, whose covers the callee's invariant drops; they are carried step by step
     through the callee body (`Env.RevealCarry`, within `Env.KillCarry`), with a transfer from the
     callee's own invariant at a collapse onto a frozen name (`Env.KillCarry.collapse`). -/
  have hrev : Env.CallerRevealedCovered D Δ Γ Γ_b.frozen
      (Env.consAnonList held Ω_r.popFrame).hidden (Env.hctx Γ (Env.consAnonList held Ω_r.popFrame))
      (Env.consAnonList held Ω_r.popFrame) :=
    hrevc.callerRevealedCovered (by rw [Env.outFrames_consAnonList, popFrame_outFrames]) hΘ
  /- `outer_anchor` of the caller after the pop: the return carry of the anchor half (the field
     `anch` of the body's `Env.KillCarry` at depth 1, rounds m161I / m167B). -/
  have hoA : Env.OuterAnchStoredP_m155I Γ (Env.consAnonList held Ω_r.popFrame) :=
    hcarryA.outerAnch
  have hi' := return_restore_held hΓ hcon hty hvΓ ho hoA
    (hkill.popFrame.mono_ctx hΘ fun _ ha hfr => ⟨ha, hfr⟩)
    hrev (hkillV.popFrame.mono (fun _ _ h => h) hΘ) (hkillB.popFrame.mono (fun _ _ h => h) hΘ)
    hRS hdo hi hgap hou hnfR hmbR
  refine ⟨hi', (popFrame_image Ω_r).trans hexact, ?_, hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames

end BorrowCheck.LLBCA.Call
