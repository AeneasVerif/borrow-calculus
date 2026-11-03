module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataChoice

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem merge_binding_support {xs ys : List (Binder × Value)}
    (hv : List.Forall₂ (fun p q : Binder × Value => InitsTransport p.2 q.2) xs ys)
    (hi : ∀ i : Nat, Option.Rel (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC) xs[i]? ys[i]?) :
    List.Forall₂ BindingTransport xs ys := by
  induction hv with
  | nil => exact .nil
  | cons hp ht ih =>
      have hhead := hi 0
      cases hhead with
      | some hhead =>
          exact .cons ⟨hhead.1, fun _ _ => ⟨hhead.2, hp⟩⟩ (ih (fun i => hi (i + 1)))

theorem preparation_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : SupportedMatchPreparation D Δ Γ Ω Ω') :
    FrameTransport Ω Ω' :=
  ⟨(refine_frames h.preparation.refinement).symm,
    merge_binding_support h.support.inits (preparation_bindingImages h.preparation)⟩

theorem cleanup_frameTransport {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.dropDeadHidden Ω.outFrames

theorem reorganization_endLifetimes_frameTransport_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames :=
  reorganization_endLifetimes_caller_framed_of hf hinv hgroup hdisj hendable hend hvars

theorem reorganization_endLifetimes_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames :=
  reorganization_endLifetimes_frameTransport_of hf hinv hgroup hdisj
    (hinv.toReorgInvariant hgroup hdisj hall hend).endable hend hvars

end BorrowCheck.LLBCA.Call
