module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem popFrame_outFrames (Ω : Env) :
    Ω.popFrame.outFrames = Ω.outFrames.outFrames := by
  cases Ω with
  | mk es =>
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

private theorem forall₂_and {A B : Type} {R S : A → B → Prop} {xs : List A} {ys : List B}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S xs ys) :
    List.Forall₂ (fun x y => R x y ∧ S x y) xs ys := by
  induction h₁ with
  | nil => exact .nil
  | cons hxy _ ih =>
      cases h₂ with
      | cons hs hrest => exact .cons ⟨hxy, hs⟩ (ih hrest)

/-- A call keeps the outer frames of the caller frozen: the transport keeps the BC view and the
    initial lifetimes of every outer binding. -/
private theorem call_outerFrozen {Γ : BC.LftCtx} {args held : List Value}
    {saved Ω_r : Env} (hframe : FrameTransport saved Ω_r.outFrames)
    (houter : Env.OuterFramesFrozen Γ (Env.consAnonList args saved)) :
    Env.OuterFramesFrozen Γ (Env.consAnonList held Ω_r.popFrame) := by
  have ht : FrameTransport saved.outFrames Ω_r.popFrame.outFrames := by
    rw [popFrame_outFrames]
    exact hframe.outFrames
  intro x v hp
  rw [Env.outFrames_consAnonList] at hp
  obtain ⟨p, hp₀, ⟨hname, hto, -⟩, hinit⟩ :=
    forall₂_exists_left (forall₂_and ht.bindings ht.initLfts) hp
  have hmem : (BC.Binder.named x, p.2) ∈ saved.outFrames.bindings := by
    have hp' : (p.1, p.2) ∈ saved.outFrames.bindings := hp₀
    rwa [hname] at hp'
  have hsrc := houter x p.2 (by rw [Env.outFrames_consAnonList]; exact hmem)
  rw [hto, hinit]
  exact hsrc

/-- The constructed caller transport supplies the exact popped image and
original older-frame validity. Restore the unchanged full caller invariant
while retaining every held result and its already-counted dependency graph. -/
theorem restore_call_return_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_b : BC.LftCtx}
    {held args : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hframe : FrameTransport saved Ω_r.outFrames)
    (houter : Env.OuterFramesFrozen Γ (Env.consAnonList args saved))
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings,
      Forgettable D Δ (Γ_b.extend (Env.consAnonList held Ω_r).hidden []) ∅ false p.2) :
    Env.SimInvariant D Δ Γ held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      FrameTransport saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hvΓ : ∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ := by
    intro b hb P name w hr
    exact Value.Frozen.mono hf (hv b hb hr)
  have ho : Env.OuterFramesFrozen Γ (Env.consAnonList held Ω_r.popFrame) :=
    call_outerFrozen hframe houter
  have hi' := return_restore_held hΓ hcon hty hvΓ ho hi
  refine ⟨hi', (popFrame_image Ω_r).trans hframe.toBC_eq, ?_, hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames

end BorrowCheck.LLBCA.Call
