module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem related_outFrames {R : (Binder × Value) → (Binder × Value) → Prop}
    {Ω Ω' : Env} (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ R Ω.bindings Ω'.bindings) :
    Ω.outFrames.frames = Ω'.outFrames.frames ∧
      List.Forall₂ R Ω.outFrames.bindings Ω'.outFrames.bindings := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω' with
      | nil =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => exact ⟨rfl, .nil⟩
              | cons e es => simp [Env.frames] at hf
      | cons e es ih =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => simp [Env.frames] at hf
              | cons e' es' =>
                  cases e with
                  | frame =>
                      cases e' with
                      | frame =>
                          exact ⟨by simpa [Env.frames] using hf, hr⟩
                      | binding b' v' => simp [Env.frames] at hf
                  | binding b v =>
                      cases e' with
                      | frame => simp [Env.frames] at hf
                      | binding b' v' =>
                          cases hr with
                          | cons hhead htail =>
                              exact ih (Ω' := ⟨es'⟩) (by simpa [Env.frames] using hf) htail

private theorem related_forall {A : Type} {P : A → Prop} {xs ys : List A}
    (h : List.Forall₂ (fun x y => P x → P y) xs ys)
    (hx : ∀ x ∈ xs, P x) : ∀ y ∈ ys, P y := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy hrest ih =>
      intro z hz
      rcases List.mem_cons.mp hz with he | ht
      · subst z
        exact hxy (hx x (by simp))
      · exact ih (fun w hw => hx w (List.mem_cons_of_mem x hw)) z ht

theorem binding_validity_outer_frozen {Ω Ω' : Env}
    (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) Ω.bindings Ω'.bindings)
    {Γ₀ : BC.LftCtx} (h : Env.OuterFramesFrozen Γ₀ Ω) :
    Env.OuterFramesFrozen Γ₀ Ω' := by
  have houter := (related_outFrames hf hr).2
  exact related_forall (houter.imp (fun _ _ hp => hp Γ₀.frozenOnly)) h

theorem binding_validity_caller_frozen {Ω Ω' : Env}
    (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) Ω.bindings Ω'.bindings)
    {Γ₀ : BC.LftCtx} (h : Env.OuterFramesFrozen Γ₀ Ω.outFrames) :
    Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  obtain ⟨hf', hr'⟩ := related_outFrames hf hr
  exact binding_validity_outer_frozen hf' hr' h

end BorrowCheck.LLBCA.Call
