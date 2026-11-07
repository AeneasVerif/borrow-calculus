module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LayoutView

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

private theorem forall₂_exists_left {A : Type} {R : A → A → Prop} {xs ys : List A}
    (h : List.Forall₂ R xs ys) {y : A} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons x y' xs ys hxy hrest ih =>
      rcases List.mem_cons.mp hy with he | ht
      · subst he
        exact ⟨x, List.mem_cons_self .., hxy⟩
      · obtain ⟨z, hz, hzy⟩ := ih ht
        exact ⟨z, List.mem_cons_of_mem x hz, hzy⟩

/-- The *outer frames are frozen* invariant transports along a binding relation that keeps the
    binders and does not add lifetimes to the BC views or to the initial lifetimes BC sees. -/
theorem binding_validity_outer_frozen {Ω Ω' : Env}
    (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ (p.1 ≠ .anon →
        q.2.toBC.lifetimes ∪ q.2.initLfts ⊆ p.2.toBC.lifetimes ∪ p.2.initLfts))
      Ω.bindings Ω'.bindings)
    {Γ₀ : BC.LftCtx} (h : Env.OuterFramesFrozen Γ₀ Ω) :
    Env.OuterFramesFrozen Γ₀ Ω' := by
  have houter := (related_outFrames hf hr).2
  intro x v hp
  obtain ⟨⟨b, w⟩, hmem, hb, hsub⟩ := forall₂_exists_left houter hp
  simp only at hb
  subst hb
  exact (hsub (by simp)).trans (h x w hmem)

theorem binding_validity_caller_frozen {Ω Ω' : Env}
    (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ (p.1 ≠ .anon →
        q.2.toBC.lifetimes ∪ q.2.initLfts ⊆ p.2.toBC.lifetimes ∪ p.2.initLfts))
      Ω.bindings Ω'.bindings)
    {Γ₀ : BC.LftCtx} (h : Env.OuterFramesFrozen Γ₀ Ω.outFrames) :
    Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  obtain ⟨hf', hr'⟩ := related_outFrames hf hr
  exact binding_validity_outer_frozen hf' hr' h

mutual
/-- Erasing hidden loan lifetimes keeps the initial lifetimes: it only rewrites the lifetime
    of a hidden shared loan, which has those of its content. -/
theorem Value.initLfts_eraseHiddenLoanLifetimes :
    ∀ v : Value, v.eraseHiddenLoanLifetimes.initLfts = v.initLfts
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .cyclicMutLoan ..
  | .shrBorrow .. | .deadMutBorrow .. | .deadShrBorrow .. | .bot none _ => rfl
  | .var .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan ..
  | .activatedResBorrow .. | .activatedResLoan .. | .cyclicResLoan .. | .bot (some _) _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts]
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Value.initLfts_eraseHiddenLoanLifetimes c]
  | .fakeMutLoan _ c | .shrLoan _ _ _ c | .box c | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Value.initLfts_eraseHiddenLoanLifetimes c]
  | .resLoan res _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Value.initLfts_eraseHiddenLoanLifetimes c]
  | .tuple vs => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Values.initLfts_eraseHiddenLoanLifetimes vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons <;> simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Values.initLfts_eraseHiddenLoanLifetimes vs]

theorem Values.initLfts_eraseHiddenLoanLifetimes :
    ∀ vs : List Value, Values.initLfts (Values.eraseHiddenLoanLifetimes vs) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseHiddenLoanLifetimes, Values.initLfts,
        Value.initLfts_eraseHiddenLoanLifetimes v, Values.initLfts_eraseHiddenLoanLifetimes vs]
end

/-- Proof-only: the BC view `τ'` is `τ` with lifetimes renamed by a map fixing the lifetimes of
    `τ` (`BC.Value.lifetimes`, outside the layout annotations): `τ'` differs from `τ` in its
    layout annotations only, by a renaming. -/
def ViewImage (τ τ' : BC.Value) : Prop :=
  ∃ f : Lifetime → Lifetime, (∀ a ∈ τ.lifetimes, f a = a) ∧ τ' = τ.substLifetimes f

theorem ViewImage.refl (τ : BC.Value) : ViewImage τ τ :=
  ⟨id, fun _ _ => rfl, (BorrowCheck.BC.Value.substLifetimes_id τ).symm⟩

theorem ViewImage.of_eq {τ τ' : BC.Value} (h : τ' = τ) : ViewImage τ τ' := h ▸ ViewImage.refl τ

theorem ViewImage.skel {τ τ' : BC.Value} (h : ViewImage τ τ') :
    BC.Value.skel τ' = BC.Value.skel τ := by
  obtain ⟨f, hf, rfl⟩ := h
  exact BC.Value.skel_substLifetimes_of_fix hf

theorem ViewImage.trans {τ τ' τ'' : BC.Value} (h₁ : ViewImage τ τ') (h₂ : ViewImage τ' τ'') :
    ViewImage τ τ'' := by
  have hl := BC.Value.lifetimes_eq_of_skel h₁.skel
  obtain ⟨f, hf, rfl⟩ := h₁
  obtain ⟨g, hg, rfl⟩ := h₂
  refine ⟨g ∘ f, fun a ha => ?_, ?_⟩
  · simp only [Function.comp_apply, hf a ha]
    exact hg a (hl ▸ ha)
  · rw [BorrowCheck.BC.Value.substLifetimes_comp]

/-- Proof-only: a binding keeps its binder and, when it is named, its BC view up to a renaming of
    its layout annotations (`ViewImage`) and the initial lifetimes BC sees. -/
def NamedImage (p q : Binder × Value) : Prop :=
  p.1 = q.1 ∧ (p.1 ≠ .anon → ViewImage p.2.toBC q.2.toBC ∧ q.2.initLfts = p.2.initLfts)

theorem NamedImage.refl (p : Binder × Value) : NamedImage p p :=
  ⟨rfl, fun _ => ⟨ViewImage.refl _, rfl⟩⟩

theorem NamedImage.trans {p q r : Binder × Value} (h₁ : NamedImage p q)
    (h₂ : NamedImage q r) : NamedImage p r := by
  refine ⟨h₁.1.trans h₂.1, fun hp => ?_⟩
  obtain ⟨hto₁, hi₁⟩ := h₁.2 hp
  obtain ⟨hto₂, hi₂⟩ := h₂.2 (h₁.1 ▸ hp)
  exact ⟨hto₁.trans hto₂, hi₂.trans hi₁⟩

/-- A binding whose BC view and initial lifetimes are kept is a named image of itself. -/
theorem NamedImage.of_eq {b : Binder} {v w : Value} (hto : w.toBC = v.toBC)
    (hi : w.initLfts = v.initLfts) : NamedImage (b, v) (b, w) :=
  ⟨rfl, fun _ => ⟨ViewImage.of_eq hto, hi⟩⟩

/-- A proof-only certificate for chosen endpoints, not a simulation invariant
or an operational rule. The frame layout and the binders are kept, and so are the BC view up to
its layout annotations and the initial lifetimes BC sees of every named binding
(`doc/Proofs/llbca.typ`, § Environments). Anonymous bindings and the positions BC does not see
may change: a callee may reveal, rename and end its own lifetimes there
(`reports/bc3-phase2-design.md` § 2.5); a reveal may also rename the lifetimes of the layout
annotations. -/
structure FrameTransport (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : List.Forall₂ NamedImage Ω.bindings Ω'.bindings

mutual
theorem _root_.BorrowCheck.LLBCA.Value.hidden_eraseHiddenLoanLifetimes :
    ∀ (v : Value), v.eraseHiddenLoanLifetimes.hidden = v.hidden
  | .var _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .tuple vs => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Values.hidden_eraseHiddenLoanLifetimes vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .box v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Values.hidden_eraseHiddenLoanLifetimes vs]
  | .bot (some v) _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .deadMutBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.eraseHiddenLoanLifetimes]

theorem _root_.BorrowCheck.LLBCA.Values.hidden_eraseHiddenLoanLifetimes :
    ∀ (vs : List Value),
      Values.hidden (Values.eraseHiddenLoanLifetimes vs) = Values.hidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseHiddenLoanLifetimes, Values.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v, Values.hidden_eraseHiddenLoanLifetimes vs]
end

/-- Bindings related by equal hidden lists give environments with the same hidden list. -/
theorem hidden_eq_of_forall₂ {xs ys : List (Binder × Value)}
    (h : List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden) xs ys) :
    ys.flatMap (fun bv => bv.2.hidden) = xs.flatMap (fun bv => bv.2.hidden) := by
  induction h with
  | nil => rfl
  | cons hp _ ih => simp only [List.flatMap_cons, hp, ih]

/-- Every binding keeps its hidden list in its own image. -/
theorem forall₂_hidden_refl (bs : List (Binder × Value)) :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden) bs bs := by
  induction bs with
  | nil => exact .nil
  | cons p ps ih => exact .cons rfl ih

/-- Replacing a binding's value by one with the same hidden list keeps every hidden list. -/
theorem forall₂_hidden_set : ∀ {bs : List (Binder × Value)} {i : Nat} {b : Binder}
    {v v' : Value}, bs[i]? = some (b, v) → v'.hidden = v.hidden →
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden) bs (bs.set i (b, v'))
  | [], _, _, _, _, h, _ => by simp at h
  | p :: ps, 0, _, _, _, h, hh => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact .cons hh (forall₂_hidden_refl ps)
  | p :: ps, i + 1, _, _, _, h, hh => by
      simp only [List.getElem?_cons_succ] at h
      exact .cons rfl (forall₂_hidden_set h hh)

/-- An environment write of a value with the hidden list of the overwritten one keeps the
    hidden list of every binding. -/
theorem EnvWrite.forall₂_hidden {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hnt : new.hidden = old.hidden) :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings Ω'.bindings := by
  cases hw with
  | @base root root' hl hw hΩ =>
      subst hΩ
      have hroot : root'.hidden = root.hidden := by
        refine hw.hidden_eq fun r hr' => ?_
        cases hr with
        | base hl' hinner =>
            have he := Option.some.inj (hl'.symm.trans hl)
            subst he
            rw [Read.det hr' hinner, hnt]
      obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, w⟩ := q
      change w = root at hqv
      subst hqv
      rw [Env.bindings_update Ω π.pos root' (b := b) (w := w) (by simpa using hq)]
      exact forall₂_hidden_set (by simpa using hq) hroot

theorem FrameTransport.refl (Ω : Env) : FrameTransport Ω Ω :=
  ⟨rfl, List.forall₂_same.mpr fun p _ => NamedImage.refl p⟩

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

theorem forall₂_hidden_trans {xs ys zs : List (Binder × Value)}
    (h : List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden) xs ys)
    (h' : List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden) ys zs) :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden) xs zs :=
  forall₂_trans_of (fun _ _ _ hp hq => hq.trans hp) h h'

theorem FrameTransport.trans {Ω Ω₁ Ω₂ : Env}
    (h₁ : FrameTransport Ω Ω₁) (h₂ : FrameTransport Ω₁ Ω₂) :
    FrameTransport Ω Ω₂ :=
  ⟨h₁.frames.trans h₂.frames,
    forall₂_trans_of (fun _ _ _ hp hq => hp.trans hq) h₁.bindings h₂.bindings⟩

theorem FrameTransport.outFrames {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames :=
  let ⟨hf, hb⟩ := related_outFrames h.frames h.bindings
  ⟨hf, hb⟩

theorem FrameTransport.outerFramesFrozen {Ω Ω' : Env} (h : FrameTransport Ω Ω')
    {Γ₀ : BC.LftCtx} (hf : Env.OuterFramesFrozen Γ₀ Ω) : Env.OuterFramesFrozen Γ₀ Ω' := by
  refine binding_validity_outer_frozen h.frames ?_ hf
  have key : ∀ {bs bs' : List (Binder × Value)},
      List.Forall₂ NamedImage bs bs' →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ (p.1 ≠ .anon →
          q.2.toBC.lifetimes ∪ q.2.initLfts ⊆ p.2.toBC.lifetimes ∪ p.2.initLfts))
        bs bs' := by
    intro bs bs' hb
    induction hb with
    | nil => exact .nil
    | cons hp _ ih =>
        refine .cons ⟨hp.1, fun hn => ?_⟩ ih
        obtain ⟨hto, hi⟩ := hp.2 hn
        rw [BC.Value.lifetimes_eq_of_skel hto.skel, hi]
  exact key h.bindings

theorem FrameTransport.of_outFrames_eq {Ω Ω' : Env} (h : Ω'.outFrames = Ω.outFrames) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.refl _

end BorrowCheck.LLBCA.Call
