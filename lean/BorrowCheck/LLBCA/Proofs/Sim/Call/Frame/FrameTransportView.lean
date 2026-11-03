/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransportView — the frame relation of the
  framing rule

  The relation between the environments of a caller before and after a callee step that the
  framing rule (`doc/Proofs/llbca.typ`, § Environments; Lean `Env.OuterFramesViewFrozen`)
  needs: the frames are kept, and every named binding keeps its BC view up to layout and its
  `inits_frozen` up to the renaming `σ` of the step (the identity for non-renaming steps). It
  replaces the validity-monotone `FrameTransport`, which a renaming of hidden lifetimes breaks.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.ExtSubtypingLayout

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The binding relation of `FrameTransportView`. -/
def BindingTransportView (D : BC.DeclCtx) (Φ : Finset Lifetime) (σ : Lifetime → Lifetime)
    (p q : Binder × Value) : Prop :=
  p.1 = q.1 ∧ ∀ x : String, p.1 = .named x →
    BC.Value.LayoutEquivalent D q.2.toBC p.2.toBC ∧
      ∀ (F : BC.LftCtx) (X : Finset Lifetime), F.frozen ⊆ Φ →
        p.2.InitsFrozen F X → q.2.InitsFrozen F (X.image σ)

/-- **The frame relation of the framing rule**: the frames are kept, and every named binding
    keeps its BC view up to layout and its `inits_frozen` up to the renaming `σ`, for every
    frozen set inside `Φ` (the frozen lifetimes of the caller, which every renaming of the
    callee fixes). Proof-only. -/
structure FrameTransportView (D : BC.DeclCtx) (Φ : Finset Lifetime) (σ : Lifetime → Lifetime)
    (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : List.Forall₂ (BindingTransportView D Φ σ) Ω.bindings Ω'.bindings

theorem BindingTransportView.refl (D : BC.DeclCtx) (Φ : Finset Lifetime) (p : Binder × Value) :
    BindingTransportView D Φ id p p :=
  ⟨rfl, fun _ _ => ⟨.refl rfl, fun _ _ _ h => by rwa [Finset.image_id]⟩⟩

theorem BindingTransportView.trans {D : BC.DeclCtx} {Φ : Finset Lifetime}
    {σ₁ σ₂ : Lifetime → Lifetime}
    {p q r : Binder × Value} (h₁ : BindingTransportView D Φ σ₁ p q)
    (h₂ : BindingTransportView D Φ σ₂ q r) :
    BindingTransportView D Φ (σ₂ ∘ σ₁) p r := by
  refine ⟨h₁.1.trans h₂.1, fun x hx => ?_⟩
  obtain ⟨hl₁, hi₁⟩ := h₁.2 x hx
  obtain ⟨hl₂, hi₂⟩ := h₂.2 x (h₁.1 ▸ hx)
  refine ⟨hl₂.trans hl₁, fun F X hF h => ?_⟩
  rw [← Finset.image_image]
  exact hi₂ F _ hF (hi₁ F X hF h)

theorem FrameTransportView.refl (D : BC.DeclCtx) (Φ : Finset Lifetime) (Ω : Env) :
    FrameTransportView D Φ id Ω Ω :=
  ⟨rfl, List.forall₂_same.mpr fun p _ => BindingTransportView.refl D Φ p⟩

private theorem forall₂_comp {A : Type} {R S T : A → A → Prop}
    (hRST : ∀ a b c, R a b → S b c → T a c)
    {xs ys zs : List A} (h : List.Forall₂ R xs ys) (h' : List.Forall₂ S ys zs) :
    List.Forall₂ T xs zs := by
  induction h generalizing zs with
  | nil =>
      cases h' with
      | nil => exact .nil
  | cons hp _ ih =>
      cases h' with
      | cons hq htail => exact .cons (hRST _ _ _ hp hq) (ih htail)

theorem FrameTransportView.trans {D : BC.DeclCtx} {Φ : Finset Lifetime}
    {σ₁ σ₂ : Lifetime → Lifetime}
    {Ω Ω₁ Ω₂ : Env} (h₁ : FrameTransportView D Φ σ₁ Ω Ω₁)
    (h₂ : FrameTransportView D Φ σ₂ Ω₁ Ω₂) :
    FrameTransportView D Φ (σ₂ ∘ σ₁) Ω Ω₂ :=
  ⟨h₁.frames.trans h₂.frames,
    forall₂_comp (fun _ _ _ hp hq => hp.trans hq) h₁.bindings h₂.bindings⟩

theorem FrameTransportView.outFrames {D : BC.DeclCtx} {Φ : Finset Lifetime}
    {σ : Lifetime → Lifetime}
    {Ω Ω' : Env} (h : FrameTransportView D Φ σ Ω Ω') :
    FrameTransportView D Φ σ Ω.outFrames Ω'.outFrames :=
  let ⟨hf, hb⟩ := related_outFrames h.frames h.bindings
  ⟨hf, hb⟩

/-- A binding of the target of a `Forall₂` has a related binding in the source. -/
private theorem forall₂_exists_left {A : Type} {R : A → A → Prop} {xs ys : List A}
    (h : List.Forall₂ R xs ys) {y : A} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons x y' xs ys hxy _ ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, hxy⟩
      · obtain ⟨z, hz, hzy⟩ := ih hy
        exact ⟨z, List.mem_cons_of_mem x hz, hzy⟩

/-- **The framing rule transports along `FrameTransportView`** when `frozen` does not shrink
    and the renamed set `hidden(Γ) ∖ lists(Ω)` stays inside `hidden(Γ') ∖ lists(Ω')`. -/
theorem _root_.BorrowCheck.LLBCA.Env.OuterFramesViewFrozen.of_frameTransportView {D : BC.DeclCtx}
    {Φ : Finset Lifetime} {σ : Lifetime → Lifetime} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω) (ht : FrameTransportView D Φ σ Ω Ω')
    (hΦ : Γ.frozen ⊆ Φ) (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hX : (Γ.hidden \ Ω.hiddenLists).image σ ⊆ Γ'.hidden \ Ω'.hiddenLists) :
    Env.OuterFramesViewFrozen Γ' Ω' := by
  intro x v' hm
  obtain ⟨⟨b, v⟩, hp, hrel⟩ := forall₂_exists_left ht.outFrames.bindings hm
  obtain ⟨hb, hnamed⟩ := hrel
  simp only at hb
  subst hb
  obtain ⟨hlayout, hinits⟩ := hnamed x rfl
  obtain ⟨hview, hiv⟩ := h x v hp
  refine ⟨?_, ?_⟩
  · rw [hlayout.lifetimes_eq]
    exact hview.trans hfrozen
  · exact (hinits _ _ hΦ hiv).mono hfrozen hX

end BorrowCheck.LLBCA.Call

end
