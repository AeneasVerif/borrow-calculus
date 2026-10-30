module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataChoice

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem binding_images_of_transport
    {xs ys : List (Binder × Value)}
    (h : List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
        ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) xs ys) :
    ∀ i : Nat, Option.Rel (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC) xs[i]? ys[i]? := by
  induction h with
  | nil =>
      intro i
      simp only [List.getElem?_nil]
      exact .none
  | cons hp ht ih =>
      intro i
      cases i with
      | zero => exact .some ⟨hp.1, hp.2.1⟩
      | succ i => exact ih i

theorem FrameTransport.toBC_eq {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    Ω'.toBC = Ω.toBC :=
  (bindingImages_frame_images Ω.elems Ω'.elems h.frames
    (binding_images_of_transport h.bindings)).1

theorem FrameTransport.outerFramesFrozen {Ω Ω' : Env} (h : FrameTransport Ω Ω')
    {Ξ : LftCtx} (hf : Env.OuterFramesFrozen Ξ Ω) :
    Env.OuterFramesFrozen Ξ Ω' :=
  binding_validity_outer_frozen h.frames
    (h.bindings.imp (fun _ _ hp => hp.2.2)) hf

private theorem merge_binding_support {xs ys : List (Binder × Value)}
    (hv : List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) xs ys)
    (hi : ∀ i : Nat, Option.Rel (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC) xs[i]? ys[i]?) :
    List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
        ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) xs ys := by
  induction hv with
  | nil => exact .nil
  | cons hp ht ih =>
      have hhead := hi 0
      cases hhead with
      | some hhead =>
          exact .cons ⟨hhead.1, hhead.2, hp⟩ (ih (fun i => hi (i + 1)))

theorem preparation_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : SupportedMatchPreparation D Δ Γ Ω Ω') :
    FrameTransport Ω Ω' :=
  ⟨(refine_frames h.preparation.refinement).symm,
    merge_binding_support h.support.lifetimes (preparation_bindingImages h.preparation)⟩

theorem FrameTransport.dropDeadHidden (Ω : Env) :
    FrameTransport Ω Ω.dropDeadHidden := by
  refine ⟨(Env.frames_dropDeadHidden Ω).symm, ?_⟩
  rw [Env.bindings_dropDeadHidden]
  have h : ∀ bs : List (Binder × Value),
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
        bs (bs.map (fun p => (p.1, p.2.dropDeadHidden))) := by
    intro bs
    induction bs with
    | nil => exact .nil
    | cons p ps ih =>
        exact .cons ⟨rfl, Value.toBC_dropDeadHidden p.2,
          fun _ hv => Value.AllValidLifetimes.erase_dropDeadHidden hv⟩ ih
  exact h Ω.bindings

theorem cleanup_frameTransport {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.dropDeadHidden Ω.outFrames

theorem FrameTransport.of_hiddenEq {Ω Ω' : Env} (h : HiddenEq Ω Ω') :
    FrameTransport Ω Ω' := by
  refine ⟨h.1, h.2.imp ?_⟩
  intro p q hpq
  refine ⟨hpq.1, ?_, fun Ξ hv => hpq.2 ▸ hv⟩
  have h := congrArg Value.toBC hpq.2
  simp only [Value.toBC_eraseCyclicSets, Value.toBC_eraseHidden] at h
  first
  | exact h
  | exact h.symm

theorem reorganization_endLifetimes_frameTransport_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Γ' Ω', (Γ.killSet Alpha).HiddenExt Γ' ∧ Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  obtain ⟨Γ', Ω', hext, he, hi, hb, hv, Ω₁, hhidden, hframe⟩ :=
    reorganization_endLifetimes_caller_framed_of hf hinv hgroup hhid hendable hend hvars
  refine ⟨Γ', Ω', hext, he, hi, hb, hv, (FrameTransport.of_hiddenEq hhidden).trans ?_⟩
  rw [hframe]
  exact FrameTransport.dropDeadHidden Ω₁

theorem reorganization_endLifetimes_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Γ' Ω', (Γ.killSet Alpha).HiddenExt Γ' ∧ Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      FrameTransport Ω.outFrames Ω'.outFrames :=
  reorganization_endLifetimes_frameTransport_of hf hinv hgroup hhid
    (hinv.toReorgInvariant hgroup hhid hall hend).endable hend hvars

end BorrowCheck.LLBCA.Call
