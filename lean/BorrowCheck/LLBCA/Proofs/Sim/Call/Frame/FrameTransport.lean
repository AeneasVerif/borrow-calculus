module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataChoice

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-only certificate for chosen endpoints, not a simulation invariant
or an operational rule. Representation may change, but every frame image and
every original binding-validity context can be recovered. -/
structure FrameTransport (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : List.Forall₂ (fun p q : Binder × Value =>
    p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
      ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ)
    Ω.bindings Ω'.bindings

theorem FrameTransport.refl (Ω : Env) : FrameTransport Ω Ω := by
  refine ⟨rfl, ?_⟩
  have h : ∀ bs : List (Binder × Value),
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) bs bs := by
    intro bs
    induction bs with
    | nil => exact .nil
    | cons p ps ih => exact .cons ⟨rfl, rfl, fun _ h => h⟩ ih
  exact h Ω.bindings

private theorem forall₂_trans_of {A : Type} {R : A → A → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {xs ys zs : List A} (h : List.Forall₂ R xs ys) (h' : List.Forall₂ R ys zs) :
    List.Forall₂ R xs zs := by
  induction h generalizing zs with
  | nil =>
      cases h' with
      | nil => exact .nil
  | cons hp ht ih =>
      cases h' with
      | cons hq htail =>
          exact .cons (htrans _ _ _ hp hq) (ih htail)

theorem FrameTransport.trans {Ω Ω₁ Ω₂ : Env}
    (h₁ : FrameTransport Ω Ω₁) (h₂ : FrameTransport Ω₁ Ω₂) :
    FrameTransport Ω Ω₂ :=
  ⟨h₁.frames.trans h₂.frames,
    forall₂_trans_of (fun _ _ _ hp hq =>
      ⟨hp.1.trans hq.1, hq.2.1.trans hp.2.1,
        fun Ξ hv => hq.2.2 Ξ (hp.2.2 Ξ hv)⟩) h₁.bindings h₂.bindings⟩

theorem FrameTransport.outFrames {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames :=
  let ⟨hf, hb⟩ := related_outFrames h.frames h.bindings
  ⟨hf, hb⟩

private theorem binding_images_of_transport
    {xs ys : List (Binder × Value)}
    (h : List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
        ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) xs ys) :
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
    {Ξ : BC.LftCtx} (hf : Env.OuterFramesFrozen Ξ Ω) :
    Env.OuterFramesFrozen Ξ Ω' :=
  binding_validity_outer_frozen h.frames
    (h.bindings.imp (fun _ _ hp => hp.2.2)) hf

private theorem merge_binding_support {xs ys : List (Binder × Value)}
    (hv : List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) xs ys)
    (hi : ∀ i : Nat, Option.Rel (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC) xs[i]? ys[i]?) :
    List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
        ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) xs ys := by
  induction hv with
  | nil => exact .nil
  | cons hp ht ih =>
      have hhead := hi 0
      cases hhead with
      | some hhead =>
          exact .cons ⟨hhead.1, hhead.2, hp⟩ (ih (fun i => hi (i + 1)))

theorem preparation_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : SupportedMatchPreparation D Δ Γ S Ω Ω') :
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
          ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ)
        bs (bs.map (fun p => (p.1, p.2.dropDeadHidden))) := by
    intro bs
    induction bs with
    | nil => exact .nil
    | cons p ps ih =>
        exact .cons ⟨rfl, Value.toBC_dropDeadHidden p.2,
          fun _ hv => Value.AllValidLifetimes.dropDeadHidden hv⟩ ih
  exact h Ω.bindings

theorem cleanup_frameTransport {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.dropDeadHidden Ω.outFrames

theorem reorganization_endLifetimes_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ S Ω (Γ.endLifetimes Alpha) S Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) S [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  obtain ⟨Ω', he, hi, hb, hv, hframe⟩ :=
    reorganization_endLifetimes_caller_framed hf hinv hgroup hall hend hvars
  exact ⟨Ω', he, hi, hb, hv, cleanup_frameTransport hframe⟩

end BorrowCheck.LLBCA.Call
