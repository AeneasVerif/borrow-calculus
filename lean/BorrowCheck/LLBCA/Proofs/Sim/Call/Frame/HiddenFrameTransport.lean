module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ValidityIntersection

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The BC lifetime context `Ξ` in which the lifetimes `H` are live as well. -/
def liveWith (Ξ : BC.LftCtx) (H : Finset Lifetime) : BC.LftCtx where
  live := Ξ.live ∪ H
  frozen := Ξ.frozen
  constraints := Ξ.constraints
  frozenLive := fun _ h => Finset.mem_union_left _ (Ξ.frozenLive h)
  liveValid := fun c hc =>
    ⟨Finset.mem_union_left _ (Ξ.liveValid c hc).1, Finset.mem_union_left _ (Ξ.liveValid c hc).2⟩

/-- The BC images of a binding along a hidden-relative frame transport: equal for a named
    binding (`Env.toBC` reads only those), and with no new symbol for an anonymous one (a
    renaming of the hidden lifetimes may change the BC image of an anonymous caller binding,
    which `hidden_wf` does not constrain). -/
def HBindingImage (p q : Binder × Value) : Prop :=
  (∀ x, p.1 = .named x → q.2.toBC = p.2.toBC) ∧ q.2.toBC.symbols ⊆ p.2.toBC.symbols

/-- One binding of a hidden-relative frame transport. -/
def HBindingTransport (H H' : Finset Lifetime) (p q : Binder × Value) : Prop :=
  p.1 = q.1 ∧ HBindingImage p q ∧
    ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes (liveWith Ξ H) →
      q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes (liveWith Ξ H')

/-- **Frame transport relative to hidden sets.** As `FrameTransport`, but the validity of the
    erased views is transported from contexts in which the hidden lifetimes `H` of the source
    are live to contexts in which the hidden lifetimes `H'` of the target are live: a hidden
    lifetime of the caller frames may be renamed (Reorg-RenameHidden, Reorg-SubstLifetimes)
    along with the hidden set. Only the BC images of the named bindings are kept
    (`HBindingImage`). -/
structure HFrameTransport (H H' : Finset Lifetime) (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : List.Forall₂ (HBindingTransport H H') Ω.bindings Ω'.bindings

theorem HBindingImage.of_eq {p q : Binder × Value} (h : q.2.toBC = p.2.toBC) :
    HBindingImage p q :=
  ⟨fun _ _ => h, by rw [h]⟩

theorem HBindingImage.trans {p q r : Binder × Value} (hpq₁ : p.1 = q.1)
    (h₁ : HBindingImage p q) (h₂ : HBindingImage q r) : HBindingImage p r :=
  ⟨fun x hx => (h₂.1 x (hpq₁ ▸ hx)).trans (h₁.1 x hx), h₂.2.trans h₁.2⟩

private theorem forall₂_trans_rel {A : Type} {R S T : A → A → Prop}
    (htrans : ∀ a b c, R a b → S b c → T a c)
    {xs ys zs : List A} (h : List.Forall₂ R xs ys) (h' : List.Forall₂ S ys zs) :
    List.Forall₂ T xs zs := by
  induction h generalizing zs with
  | nil =>
      cases h' with
      | nil => exact .nil
  | cons hp ht ih =>
      cases h' with
      | cons hq htail => exact .cons (htrans _ _ _ hp hq) (ih htail)

private theorem forall₂_imp_mem {A : Type} {R S : A → A → Prop} {P : A → Prop}
    (himp : ∀ a b, P b → R a b → S a b)
    {xs ys : List A} (h : List.Forall₂ R xs ys) (hP : ∀ b ∈ ys, P b) :
    List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | @cons a b xs ys hab _ ih =>
      exact .cons (himp a b (hP b (List.mem_cons_self ..)) hab)
        (ih (fun c hc => hP c (List.mem_cons_of_mem _ hc)))

theorem liveWith_mono {Ξ : BC.LftCtx} {H H' : Finset Lifetime} (hH : H ⊆ H') :
    ∀ x, BC.LftLive (liveWith Ξ H) x → BC.LftLive (liveWith Ξ H') x :=
  fun _ hx => Finset.union_subset_union (subset_refl _) hH hx

/-- A plain frame transport is a hidden-relative one when the hidden lifetimes only grow. -/
theorem HFrameTransport.of_plain {H H' : Finset Lifetime} {Ω Ω' : Env}
    (h : FrameTransport Ω Ω') (hH : H ⊆ H') : HFrameTransport H H' Ω Ω' :=
  ⟨h.frames, h.bindings.imp (fun _ _ hpq =>
    ⟨hpq.1, HBindingImage.of_eq hpq.2.1, fun _ hv =>
      Value.AllValidLifetimes.monoLive (liveWith_mono hH) (hpq.2.2 _ hv)⟩)⟩

theorem HFrameTransport.refl (H : Finset Lifetime) (Ω : Env) : HFrameTransport H H Ω Ω :=
  HFrameTransport.of_plain (FrameTransport.refl Ω) (subset_refl H)

theorem HFrameTransport.trans {H H₁ H₂ : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (h₁ : HFrameTransport H H₁ Ω Ω₁) (h₂ : HFrameTransport H₁ H₂ Ω₁ Ω₂) :
    HFrameTransport H H₂ Ω Ω₂ :=
  ⟨h₁.frames.trans h₂.frames,
    forall₂_trans_rel (fun _ _ _ hp hq =>
      ⟨hp.1.trans hq.1, hp.2.1.trans hp.1 hq.2.1, fun Ξ hv => hq.2.2 Ξ (hp.2.2 Ξ hv)⟩)
      h₁.bindings h₂.bindings⟩

/-- A plain frame transport is a hidden-relative one when the target bindings are valid in a
    context `K` whose live lifetimes from `H` are in `H'` (in practice `K` is the frozen-or-hidden
    view of the target context, and `H` the source's hidden lifetimes, none of which is frozen
    in the target). -/
theorem HFrameTransport.of_plain_valid {H H' : Finset Lifetime} {Ω Ω' : Env} (K : BC.LftCtx)
    (h : FrameTransport Ω Ω')
    (hK : ∀ q ∈ Ω'.bindings, q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes K)
    (hHK : ∀ x ∈ H, x ∈ K.live → x ∈ H') : HFrameTransport H H' Ω Ω' := by
  refine ⟨h.frames, forall₂_imp_mem (P := fun q : Binder × Value =>
    q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes K) ?_ h.bindings hK⟩
  intro p q hq hpq
  refine ⟨hpq.1, HBindingImage.of_eq hpq.2.1, fun Ξ hv => ?_⟩
  have hi := runtime_valid_intersection _ (hpq.2.2 _ hv) hq
  refine Value.AllValidLifetimes.monoLive (fun x hx => ?_) hi
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_union.mp hx₁ with hΞ | hH
  · exact Finset.mem_union_left _ hΞ
  · exact Finset.mem_union_right _ (hHK x hH hx₂)

/-- `of_plain_valid` with the frozen-or-hidden view of the target context `Γ'` and the hidden
    lifetimes of a source context `Γ` whose frozen lifetimes contain those of `Γ'`. -/
theorem HFrameTransport.of_plain_ctx {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : FrameTransport Ω Ω') (hfr : Γ'.frozen ⊆ Γ.frozen)
    (hK : ∀ q ∈ Ω'.bindings, Value.FrozenLifetimes Γ' q.2) :
    HFrameTransport Γ.hidden Γ'.hidden Ω Ω' := by
  refine HFrameTransport.of_plain_valid Γ'.frozenOrHidden h hK ?_
  intro x hx hxK
  rcases Finset.mem_union.mp hxK with hf | hh
  · have hm := Finset.mem_inter.mpr ⟨hx, hfr hf⟩
    rw [Γ.hiddenFrozen] at hm
    exact absurd hm (Finset.notMem_empty x)
  · exact hh

theorem HFrameTransport.outFrames {H H' : Finset Lifetime} {Ω Ω' : Env}
    (h : HFrameTransport H H' Ω Ω') : HFrameTransport H H' Ω.outFrames Ω'.outFrames :=
  let ⟨hf, hb⟩ := related_outFrames h.frames h.bindings
  ⟨hf, hb⟩

/-- `bindingImages_frame_images` when only the named bindings keep their BC images. -/
theorem namedImages_frame_images :
    ∀ (es es' : List EnvElem),
      (Env.mk es).frames = (Env.mk es').frames →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ ∀ x, p.1 = .named x → q.2.toBC = p.2.toBC)
        (Env.mk es).bindings (Env.mk es').bindings →
      (Env.mk es').toBC = (Env.mk es).toBC ∧
        (Env.mk es').outFrames.toBC = (Env.mk es).outFrames.toBC := by
  intro es
  induction es with
  | nil =>
      intro es' hf hi
      cases es' with
      | nil => exact ⟨rfl, rfl⟩
      | cons e es' =>
          cases e with
          | frame => simp at hf
          | binding b v => simp at hf
  | cons e es ih =>
      intro es' hf hi
      cases es' with
      | nil =>
          cases e with
          | frame => simp at hf
          | binding b v => simp at hf
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | binding b v => simp at hf
              | frame =>
                  simp only [Env.frames_cons_frame, List.cons.injEq, true_and] at hf
                  exact ⟨rfl, (ih es' hf hi).1⟩
          | binding b v =>
              cases e' with
              | frame => simp at hf
              | binding b' v' =>
                  simp only [Env.frames_cons_binding, List.cons.injEq, true_and] at hf
                  change List.Forall₂ _ ((b, v) :: (Env.mk es).bindings)
                    ((b', v') :: (Env.mk es').bindings) at hi
                  cases hi with
                  | cons hh htail =>
                      obtain ⟨hb, hv⟩ := hh
                      change b = b' at hb
                      subst b'
                      obtain ⟨he, ho⟩ := ih es' hf htail
                      refine ⟨?_, ho⟩
                      cases b with
                      | anon => exact he
                      | named x =>
                          have hv' : v'.toBC = v.toBC := hv x rfl
                          change BC.Env.mk ((x, v'.toBC) :: _) =
                            BC.Env.mk ((x, v.toBC) :: _)
                          rw [hv']
                          exact congrArg
                            (fun Ω : BC.Env => BC.Env.mk ((x, v.toBC) :: Ω.bindings)) he

theorem HFrameTransport.toBC_eq {H H' : Finset Lifetime} {Ω Ω' : Env}
    (h : HFrameTransport H H' Ω Ω') : Ω'.toBC = Ω.toBC :=
  (namedImages_frame_images Ω.elems Ω'.elems h.frames
    (h.bindings.imp (fun _ _ hpq => ⟨hpq.1, hpq.2.1.1⟩))).1

/-- The outer frames stay frozen up to hidden lifetimes along a hidden-relative transport. -/
theorem HFrameTransport.outerFramesFrozen {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : HFrameTransport Γ.hidden Γ'.hidden Ω Ω') (hfr : Γ.frozen ⊆ Γ'.frozen)
    (hf : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ' Ω' := by
  have houter := (related_outFrames h.frames h.bindings).2
  have key : ∀ {ps qs : List (Binder × Value)},
      List.Forall₂ (HBindingTransport Γ.hidden Γ'.hidden) ps qs →
      (∀ p ∈ ps, Value.FrozenLifetimes Γ p.2) → ∀ q ∈ qs, Value.FrozenLifetimes Γ' q.2 := by
    intro ps qs hr
    induction hr with
    | nil => intro _ q hq; cases hq
    | @cons p q ps qs hpq _ ih =>
        intro hps q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · have hp := hps p (List.mem_cons_self ..)
          have hv := hpq.2.2 Γ.toLftCtx.frozenOnly
            (Value.AllValidLifetimes.monoLive (fun x hx => hx) hp)
          refine Value.AllValidLifetimes.monoLive (fun x hx => ?_) hv
          rcases Finset.mem_union.mp hx with hf | hh
          · exact Finset.mem_union_left _ (hfr hf)
          · exact Finset.mem_union_right _ hh
        · exact ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) q' hq'
  exact key houter hf

end BorrowCheck.LLBCA.Call
