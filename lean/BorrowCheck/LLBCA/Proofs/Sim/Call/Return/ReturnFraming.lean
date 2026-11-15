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

theorem popFrame_var_frozen_held {Γ₀ : LftCtx} {held : List Value} {Ω : Env}
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀) :
    ∀ b ∈ (Env.consAnonList held Ω.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀ := by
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

/-- Restoring the caller's invariant at a context `Γ` after a call, given the frozen
provenance of the opaque payloads and the frozen outer frames directly at `Γ`.
The caller may resume in a context other than its own (`Γ ◁ Γ_b`). -/
private theorem forall₂_exists_left' {A : Type} {R : A → A → Prop} {xs ys : List A}
    (h : List.Forall₂ R xs ys) {y : A} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons x y' xs ys hxy _ ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, hxy⟩
      · obtain ⟨z, hz, hzy⟩ := ih hy
        exact ⟨z, List.mem_cons_of_mem x hz, hzy⟩

/-- **The framing rule at the return of a call** (`Γ ◁ Γ_b`), for the caller's outer frames:
    the BC view of an outer named binding is the call-time one (`FrameTransport`), hence frozen;
    its initial-lifetime checks combine the call-time ones (transported) with the callee's final
    ones (`Value.Inits*.meet`): a lifetime hidden at the call and not listed is not frozen in the
    callee's final context. -/
theorem _root_.BorrowCheck.LLBCA.Env.OuterFrames.return_framing {Γ Γ_b Γt : LftCtx} {E E_b E_t : Env}
    (hview₀ : Env.OuterFramesViewFrozen Γ E) (hkept₀ : Env.OuterFramesInitsKept Γ E)
    (hviewB : Env.OuterFramesViewFrozen Γ_b E_b) (hkeptB : Env.OuterFramesInitsKept Γ_b E_b)
    (ht : FrameTransport E.outFrames E_t.outFrames)
    (hsubB : ∀ (x : String) (v : Value), (.named x, v) ∈ E_t.outFrames.bindings →
      (.named x, v) ∈ E_b.outFrames.bindings)
    (hfr : Γt.frozen = Γ.frozen)
    (hdisX : (Γ.hidden \ E.hiddenLists) ∩ Γ_b.frozen = ∅)
    (hdisL : ∀ (x : String) (v : Value), (.named x, v) ∈ E_b.outFrames.bindings →
      v.hiddenLists ∩ Γ_b.frozen = ∅)
    (hX : Γ_b.hidden \ E_b.hiddenLists ⊆ Γt.hidden \ E_t.hiddenLists) :
    Env.OuterFramesViewFrozen Γt E_t ∧ Env.OuterFramesInitsKept Γt E_t := by
  have hcorr : ∀ (x : String) (v' : Value), (.named x, v') ∈ E_t.outFrames.bindings →
      ∃ v, (.named x, v) ∈ E.outFrames.bindings ∧ v'.toBC = v.toBC ∧ InitsTransport v v' := by
    intro x v' hm
    obtain ⟨⟨b, v⟩, hp, hb, hn⟩ := forall₂_exists_left' ht.bindings hm
    simp only at hb
    subst hb
    exact ⟨v, hp, hn x rfl⟩
  have hfr' : Γ.frozen ⊆ Γt.frozen := by rw [hfr]
  refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
  · obtain ⟨v, hp, hto, hin⟩ := hcorr x v' hm
    obtain ⟨hv, hi⟩ := hview₀ x v hp
    refine ⟨by rw [hto, hfr]; exact hv, ?_⟩
    have h₁ := (hin.inits _ _).1 hi
    exact (Value.InitsFrozen.meet h₁ hdisX ((hviewB x v' (hsubB x v' hm)).2)).mono hfr' hX
  · obtain ⟨v, hp, -, hin⟩ := hcorr x v' hm
    have h₁ := (hin.inits _ _).2 (hkept₀ x v hp)
    have hdis : ((Γ.hidden \ E.hiddenLists) ∪ v'.hiddenLists) ∩ Γ_b.frozen = ∅ := by
      rw [Finset.union_inter_distrib_right, hdisX, hdisL x v' (hsubB x v' hm),
        Finset.empty_union]
    exact (Value.InitsKept.meet h₁ hdis (hkeptB x v' (hsubB x v' hm))).mono hfr' hX

/-- The values of a popped environment are those of the environment. -/
theorem _root_.BorrowCheck.LLBCA.Env.hiddenLists_popFrame_subset (Ω : Env) : Ω.popFrame.hiddenLists ⊆ Ω.hiddenLists := by
  have key : ∀ (es : List EnvElem) (p : Binder × Value),
      p ∈ (Env.mk (Env.popFrameElems es)).bindings → ∃ b, (b, p.2) ∈ (Env.mk es).bindings := by
    intro es
    induction es with
    | nil => intro p hp; simp [Env.popFrameElems, Env.bindings] at hp
    | cons e es ih =>
        intro p hp
        cases e with
        | frame => exact ⟨p.1, by simpa [Env.popFrameElems, Env.bindings] using hp⟩
        | binding b v =>
            simp only [Env.popFrameElems, Env.bindings, List.filterMap_cons,
              List.mem_cons] at hp ⊢
            rcases hp with rfl | hp
            · exact ⟨b, Or.inl rfl⟩
            · obtain ⟨b', h'⟩ := ih p hp
              exact ⟨b', Or.inr h'⟩
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  obtain ⟨b, hb⟩ := key Ω.elems p hp
  exact Env.mem_hiddenLists.mpr ⟨(b, p.2), hb, hηp⟩

theorem restore_call_return_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_b : LftCtx}
    {held : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hvΓ : ∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ)
    (hframe : FrameTransport saved Ω_r.outFrames)
    (hview : Env.OuterFramesViewFrozen Γ (Env.consAnonList held Ω_r.popFrame))
    (hkept : Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω_r.popFrame))
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings, Forgettable D Δ Γ_b ∅ false p.2)
    (hhid : Env.HiddenWf Γ (Env.consAnonList held Ω_r.popFrame)) :
    Env.SimInvariant D Δ Γ held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      FrameTransport saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.FrozenValue Γ₀) := by
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hi' := return_restore_held hΓ hcon hty hvΓ hview hkept hhid hi
  refine ⟨hi', (popFrame_image Ω_r).trans hframe.toBC_eq, ?_, hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames

end BorrowCheck.LLBCA.Call
