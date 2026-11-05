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

/-- A frame transport keeps the hidden lifetimes of the transported frames. -/
theorem FrameTransport.hidden_subset {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden := by
  rw [h.hidden_eq]
  exact fun _ ha => ha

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

/-- A checked root replacement keeps the hidden list of every binding. -/
theorem CheckBinding.forall₂_hidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings (Ω.update i v').bindings := by
  obtain ⟨b, old, hget, -, -, -, -, -, -, hh, -, -⟩ := h
  rw [Env.bindings_update Ω i v' hget]
  exact forall₂_hidden_set hget hh

/-- A checked refinement step keeps the hidden list of every binding. -/
theorem DirectRefine.forall₂_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings Ω'.bindings := by
  cases h with
  | physical hlook _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck
  | initial hlook _ _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck
  | current hlook _ _ _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck
  | cyclic hlook _ hcheck _ _ _ hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck

/-- Checked refinement keeps the hidden list of every binding. -/
theorem Refine.forall₂_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings Ω'.bindings := by
  induction h with
  | refl he =>
      rw [he]
      exact forall₂_hidden_refl _
  | step hd _ ih => exact forall₂_hidden_trans (DirectRefine.forall₂_hidden hd) ih

private theorem forall₂_of_getElem?_rel {R : Binder × Value → Binder × Value → Prop} :
    ∀ {xs ys : List (Binder × Value)}, (∀ i : Nat, Option.Rel R xs[i]? ys[i]?) →
      List.Forall₂ R xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, h => by
      have h0 := h 0
      simp only [List.getElem?_cons_zero] at h0
      cases h0 with
      | some hxy => exact .cons hxy (forall₂_of_getElem?_rel fun i => h (i + 1))
  | [], y :: ys, h => by
      have h0 := h 0
      simp only [List.getElem?_nil, List.getElem?_cons_zero] at h0
      cases h0
  | x :: xs, [], h => by
      have h0 := h 0
      simp only [List.getElem?_nil, List.getElem?_cons_zero] at h0
      cases h0

private theorem optionRel_map {α : Type} {R S : α → α → Prop} {a b : Option α}
    (h : Option.Rel R a b) (f : ∀ x y, R x y → S x y) : Option.Rel S a b := by
  cases h with
  | none => exact .none
  | some hr => exact .some (f _ _ hr)

private theorem optionRel_zip₃ {α : Type} {R₁ R₂ R₃ S : α → α → Prop} {a b : Option α}
    (h₁ : Option.Rel R₁ a b) (h₂ : Option.Rel R₂ a b) (h₃ : Option.Rel R₃ a b)
    (f : ∀ x y, R₁ x y → R₂ x y → R₃ x y → S x y) : Option.Rel S a b := by
  cases h₁ with
  | none => exact .none
  | some hr₁ =>
      cases h₂ with
      | some hr₂ =>
          cases h₃ with
          | some hr₃ => exact .some (f _ _ hr₁ hr₂ hr₃)

private theorem optionRel_trans {α : Type} {R₁ R₂ S : α → α → Prop} {a b c : Option α}
    (h₁ : Option.Rel R₁ a b) (h₂ : Option.Rel R₂ b c)
    (f : ∀ x y z, R₁ x y → R₂ y z → S x z) : Option.Rel S a c := by
  cases h₁ with
  | none =>
      cases h₂ with
      | none => exact .none
  | some hr₁ =>
      cases h₂ with
      | some hr₂ => exact .some (f _ _ _ hr₁ hr₂)

/-- A match preparation keeps the initial lifetimes of every binding: initial-view refinement
    only lowers shared-borrow initial views, and cyclic refinement keeps the BC view and the
    shared-loan visibility along the spines (`CyclicRepr.initLfts_eq`). -/
theorem preparation_initLfts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : MatchPreparation D Δ Γ Ω Ω') :
    ∀ i : Nat, Option.Rel (fun p q : Binder × Value => q.2.initLfts = p.2.initLfts)
      Ω.bindings[i]? Ω'.bindings[i]? := by
  induction h with
  | initial h =>
      exact fun i => optionRel_map (h.views i) fun _ _ hr => InitialViews.initLfts_eq hr.2
  | cyclic h =>
      exact fun i => optionRel_zip₃ (h.views i) (h.spineVis i) (h.images i)
        fun _ _ hr hs hi => CyclicRepr.initLfts_eq hr.2 hs hi.2
  | trans h₁ h₂ ih₁ ih₂ =>
      exact fun i => optionRel_trans (ih₁ i) (ih₂ i) fun _ _ _ hr hr' => hr'.trans hr

theorem preparation_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : SupportedMatchPreparation D Δ Γ Ω Ω') :
    FrameTransport Ω Ω' :=
  ⟨(refine_frames h.preparation.refinement).symm,
    merge_binding_support h.support.lifetimes (preparation_bindingImages h.preparation),
    Refine.forall₂_hidden h.preparation.refinement,
    forall₂_of_getElem?_rel (preparation_initLfts h.preparation)⟩

theorem FrameTransport.dropDeadHidden (Ω : Env) :
    FrameTransport Ω Ω.dropDeadHidden := by
  refine ⟨(Env.frames_dropDeadHidden Ω).symm, ?_, ?_, ?_⟩
  rotate_right
  · rw [Env.bindings_dropDeadHidden]
    have hh : ∀ bs : List (Binder × Value),
        List.Forall₂ (fun p q : Binder × Value => q.2.initLfts = p.2.initLfts)
          bs (bs.map (fun p => (p.1, p.2.dropDeadHidden))) := by
      intro bs
      induction bs with
      | nil => exact .nil
      | cons p ps ih => exact .cons (Value.initLfts_dropDeadHidden p.2) ih
    exact hh Ω.bindings
  swap
  · rw [Env.bindings_dropDeadHidden]
    have hh : ∀ bs : List (Binder × Value),
        List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
          bs (bs.map (fun p => (p.1, p.2.dropDeadHidden))) := by
      intro bs
      induction bs with
      | nil => exact .nil
      | cons p ps ih => exact .cons (Value.hidden_dropDeadHidden p.2) ih
    exact hh Ω.bindings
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
  refine ⟨h.1, h.2.imp ?_, h.2.imp ?_, h.2.imp ?_⟩
  rotate_right
  · intro p q hpq
    have h := congrArg Value.initLfts hpq.2
    simp only [Value.initLfts_eraseCyclicSets, Value.initLfts_eraseHiddenLoanLifetimes] at h
    exact h.symm
  swap
  · intro p q hpq
    have h := congrArg Value.hidden hpq.2
    simp only [Value.hidden_eraseCyclicSets, Value.hidden_eraseHiddenLoanLifetimes] at h
    exact h.symm
  intro p q hpq
  refine ⟨hpq.1, ?_, fun Ξ hv => hpq.2 ▸ hv⟩
  have h := congrArg Value.toBC hpq.2
  simp only [Value.toBC_eraseCyclicSets, Value.toBC_eraseHidden] at h
  first
  | exact h
  | exact h.symm

theorem reorganization_endLifetimes_frameTransport_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  obtain ⟨Ω', he, hi, hb, hv, Ω₁, hhidden, hframe⟩ :=
    reorganization_endLifetimes_caller_framed_of hf hinv hgroup hendable hend hvars
  refine ⟨Ω', he, hi, hb, hv, (FrameTransport.of_hiddenEq hhidden).trans ?_⟩
  rw [hframe]
  exact FrameTransport.dropDeadHidden Ω₁

theorem reorganization_endLifetimes_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames :=
  reorganization_endLifetimes_frameTransport_of hf hinv hgroup
    (hinv.toReorgInvariant hgroup hall hend).endable hend hvars

end BorrowCheck.LLBCA.Call
