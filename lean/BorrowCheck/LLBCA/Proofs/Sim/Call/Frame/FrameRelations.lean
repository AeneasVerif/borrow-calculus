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

/-- Related environments with the same frame shape have related current frames. -/
theorem related_curFrameBindings {R : (Binder × Value) → (Binder × Value) → Prop}
    {Ω Ω' : Env} (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ R Ω.bindings Ω'.bindings) :
    List.Forall₂ R Ω.curFrame.bindings Ω'.curFrame.bindings := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω' with
      | nil =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => exact .nil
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
                      | frame => exact .nil
                      | binding b' v' => simp [Env.frames] at hf
                  | binding b v =>
                      cases e' with
                      | frame => simp [Env.frames] at hf
                      | binding b' v' =>
                          cases hr with
                          | cons hhead htail =>
                              exact .cons hhead
                                (ih (Ω' := ⟨es'⟩) (by simpa [Env.frames] using hf) htail)

/-- Proof-only: `inits_frozen` and `inits_kept` of `u` carry over to `u'`, at every context
    and every set; so does every bound on the head lifetimes met along the kept paths
    (`Value.KeptHeadsIn`), which `Eval-CallPtr-Body-Return` needs for the caller's named
    bindings. -/
structure InitsTransport (u u' : Value) : Prop where
  inits : ∀ (F : BC.LftCtx) (X : Finset Lifetime),
    (u.InitsFrozen F X → u'.InitsFrozen F X) ∧ (u.InitsKept F X → u'.InitsKept F X)
  heads : ∀ S : Set Lifetime, u.KeptHeadsIn S → u'.KeptHeadsIn S

theorem InitsTransport.refl (u : Value) : InitsTransport u u := ⟨fun _ _ => ⟨id, id⟩, fun _ => id⟩

theorem InitsTransport.trans {u u' u'' : Value} (h : InitsTransport u u')
    (h' : InitsTransport u' u'') : InitsTransport u u'' :=
  ⟨fun F X => ⟨fun hu => (h'.inits F X).1 ((h.inits F X).1 hu),
    fun hu => (h'.inits F X).2 ((h.inits F X).2 hu)⟩, fun S hu => h'.heads S (h.heads S hu)⟩

/-- The binding relation of `FrameTransport`: the binder is kept, and a named binding keeps its
    BC view and its initial-lifetime checks (`InitsTransport`). Anonymous bindings are not
    protected by the framing rule (`doc/Proofs/llbca.typ`, § Environments). -/
def BindingTransport (p q : Binder × Value) : Prop :=
  p.1 = q.1 ∧ ∀ x : String, p.1 = .named x → q.2.toBC = p.2.toBC ∧ InitsTransport p.2 q.2

theorem BindingTransport.refl (p : Binder × Value) : BindingTransport p p :=
  ⟨rfl, fun _ _ => ⟨rfl, InitsTransport.refl _⟩⟩

theorem BindingTransport.trans {p q r : Binder × Value} (h : BindingTransport p q)
    (h' : BindingTransport q r) : BindingTransport p r := by
  refine ⟨h.1.trans h'.1, fun x hx => ?_⟩
  obtain ⟨hv, hi⟩ := h.2 x hx
  obtain ⟨hv', hi'⟩ := h'.2 x (h.1 ▸ hx)
  exact ⟨hv'.trans hv, hi.trans hi'⟩

/-- A proof-only certificate for chosen endpoints, not a simulation invariant or an operational
    rule: the frames are kept, and every named binding keeps its BC view and its
    initial-lifetime checks (`BindingTransport`), which is what the framing rule reads. -/
structure FrameTransport (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : List.Forall₂ BindingTransport Ω.bindings Ω'.bindings

theorem FrameTransport.refl (Ω : Env) : FrameTransport Ω Ω :=
  ⟨rfl, List.forall₂_same.mpr fun p _ => BindingTransport.refl p⟩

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
    forall₂_trans_of (fun _ _ _ hp hq => hp.trans hq) h₁.bindings h₂.bindings⟩

theorem FrameTransport.outFrames {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames :=
  let ⟨hf, hb⟩ := related_outFrames h.frames h.bindings
  ⟨hf, hb⟩

theorem FrameTransport.of_outFrames_eq {Ω Ω' : Env} (h : Ω'.outFrames = Ω.outFrames) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.refl _

private theorem bindingsToBC_of_forall₂ {xs ys : List (Binder × Value)}
    (h : List.Forall₂ BindingTransport xs ys) : bindingsToBC ys = bindingsToBC xs := by
  induction h with
  | nil => rfl
  | @cons p q xs ys hpq _ ih =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', v'⟩ := q
      obtain ⟨hb, hn⟩ := hpq
      simp only at hb
      subst hb
      cases b with
      | anon => simpa [bindingsToBC] using ih
      | named x =>
          have hv := (hn x rfl).1
          simp only at hv
          simp only [bindingsToBC, List.filterMap_cons, hv] at ih ⊢
          rw [ih]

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

/-- A frame transport keeps the BC image of the current frame. -/
theorem FrameTransport.toBC_eq {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    Ω'.toBC = Ω.toBC := by
  unfold Env.toBC
  rw [bindingsToBC_of_forall₂ (related_curFrameBindings h.frames h.bindings)]

/-- **The framing rule is transported by a frame transport** from `Γ` to `Γ'` when the frozen
    set does not shrink and the set `hidden(Γ) ∖ lists(Ω)` stays inside
    `hidden(Γ') ∖ lists(Ω')`. -/
theorem Env.OuterFramesViewFrozen.of_frameTransport {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω) (ht : FrameTransport Ω Ω')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ'.hidden \ Ω'.hiddenLists) :
    Env.OuterFramesViewFrozen Γ' Ω' := by
  intro x v' hm
  obtain ⟨⟨b, v⟩, hp, hrel⟩ := forall₂_exists_left ht.outFrames.bindings hm
  obtain ⟨hb, hnamed⟩ := hrel
  simp only at hb
  subst hb
  obtain ⟨hto, hinits⟩ := hnamed x rfl
  obtain ⟨hview, hiv⟩ := h x v hp
  simp only at hto
  refine ⟨?_, ?_⟩
  · rw [hto]
    exact hview.trans hfrozen
  · exact ((hinits.inits _ _).1 hiv).mono hfrozen hX

/-- `Env.OuterFramesViewFrozen.of_frameTransport` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.of_frameTransport {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesInitsKept Γ Ω) (ht : FrameTransport Ω Ω')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ'.hidden \ Ω'.hiddenLists) :
    Env.OuterFramesInitsKept Γ' Ω' := by
  intro x v' hm
  obtain ⟨⟨b, v⟩, hp, hrel⟩ := forall₂_exists_left ht.outFrames.bindings hm
  obtain ⟨hb, hnamed⟩ := hrel
  simp only at hb
  subst hb
  exact (((hnamed x rfl).2.inits _ _).2 (h x v hp)).mono hfrozen hX

end BorrowCheck.LLBCA.Call
