module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Scope

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem write_frames {Ω Ω' : Env} {π : Path} {v : Value}
    (h : EnvWrite Ω π v Ω') : Ω'.frames = Ω.frames := by
  cases h with
  | base hl hw he =>
      subst Ω'
      exact Env.frames_update ..

theorem refine_frames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') : Ω'.frames = Ω.frames := by
  induction h with
  | refl he => rw [he]
  | step hd ht ih =>
      apply ih.trans
      cases hd with
      | physical hl hs _ _ hc hw => exact write_frames hw
      | initial hl hr hs hs' hv hc hw => exact write_frames hw
      | current hl hr hn hs hs' hv hc hw => exact write_frames hw
      | cyclic hl hr hc hp hob hinit hw => exact write_frames hw

theorem bindingImages_trans {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.BindingImages Ω Ω₁) (h₂ : Env.BindingImages Ω₁ Ω₂) :
    Env.BindingImages Ω Ω₂ := by
  intro i
  have hi₁ := h₁ i
  have hi₂ := h₂ i
  generalize Ω.bindings[i]? = a at hi₁ ⊢
  generalize Ω₁.bindings[i]? = b at hi₁ hi₂
  generalize Ω₂.bindings[i]? = c at hi₂ ⊢
  cases hi₁ with
  | none =>
      cases hi₂ with
      | none => exact .none
  | some hr =>
      cases hi₂ with
      | some hr' => exact .some ⟨hr.1.trans hr'.1, hr'.2.trans hr.2⟩

theorem preparation_bindingImages {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : MatchPreparation D Δ Γ Ω Ω') :
    Env.BindingImages Ω Ω' := by
  induction h with
  | initial h => exact h.views.bindingImages
  | cyclic h => exact h.images
  | trans h₁ h₂ ih₁ ih₂ => exact bindingImages_trans ih₁ ih₂

/-- Equal complete binding images and actual frame layout fix both the active
BC image and the next caller image. No physical equality of payloads is used. -/
theorem bindingImages_frame_images :
    ∀ (es es' : List EnvElem) (U U' : Finset BC.LftConstraint),
      (Env.mk es U).frames = (Env.mk es' U').frames →
      Env.BindingImages ⟨es, U⟩ ⟨es', U'⟩ →
      (Env.mk es' U').toBC = (Env.mk es U).toBC ∧
        (Env.mk es' U').outFrames.toBC = (Env.mk es U).outFrames.toBC := by
  intro es
  induction es with
  | nil =>
      intro es' U U' hf hi
      cases es' with
      | nil => exact ⟨rfl, rfl⟩
      | cons e es' =>
          cases e with
          | frame => simp [Env.frames] at hf
          | binding b v => simp [Env.frames] at hf
  | cons e es ih =>
      intro es' U U' hf hi
      cases es' with
      | nil =>
          cases e with
          | frame => simp [Env.frames] at hf
          | binding b v => simp [Env.frames] at hf
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | binding b v => simp [Env.frames] at hf
              | frame =>
                  simp only [Env.frames_cons_frame, List.cons.injEq, true_and] at hf
                  have him : Env.BindingImages ⟨es, U⟩ ⟨es', U'⟩ := hi
                  exact ⟨rfl, (ih es' U U' hf him).1⟩
          | binding b v =>
              cases e' with
              | frame => simp [Env.frames] at hf
              | binding b' v' =>
                  simp only [Env.frames_cons_binding, List.cons.injEq, true_and] at hf
                  have hh := hi 0
                  change Option.Rel _ (some (b, v)) (some (b', v')) at hh
                  cases hh with
                  | some hh =>
                      obtain ⟨hb, hv⟩ := hh
                      change b = b' at hb
                      change v'.toBC = v.toBC at hv
                      subst b'
                      have him : Env.BindingImages ⟨es, U⟩ ⟨es', U'⟩ := fun i => hi (i + 1)
                      obtain ⟨he, ho⟩ := ih es' U U' hf him
                      refine ⟨?_, ho⟩
                      cases b with
                      | anon => exact he
                      | named x =>
                          change BC.Env.mk ((x, v'.toBC) :: _) =
                            BC.Env.mk ((x, v.toBC) :: _)
                          rw [hv]
                          exact congrArg
                            (fun Ω : BC.Env => BC.Env.mk ((x, v.toBC) :: Ω.bindings)) he

/-- Actual finite shared-access preparation preserves the caller's BC image,
even when it changes hidden cyclic representation or initial shared views. -/
theorem preparation_caller_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : MatchPreparation D Δ Γ Ω Ω') :
    Ω'.outFrames.toBC = Ω.outFrames.toBC :=
  (bindingImages_frame_images Ω.elems Ω'.elems Ω.upConstraints Ω'.upConstraints
    (refine_frames h.refinement).symm (preparation_bindingImages h)).2

end BorrowCheck.LLBCA.Call

end
