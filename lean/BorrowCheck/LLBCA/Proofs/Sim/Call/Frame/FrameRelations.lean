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
  | mk es _ =>
      induction es generalizing Ω' with
      | nil =>
          cases Ω' with
          | mk es' _ =>
              cases es' with
              | nil => exact ⟨rfl, .nil⟩
              | cons e es => simp [Env.frames] at hf
      | cons e es ih =>
          cases Ω' with
          | mk es' _ =>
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
                              exact ih (Ω' := ⟨es', ∅⟩) (by simpa [Env.frames] using hf) htail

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
  | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .bot none _ => rfl
  | .var .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan ..
  | .activatedResBorrow .. | .activatedResLoan .. | .cyclicResLoan .. | .bot (some _) _
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) => by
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
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Values.initLfts_eraseHiddenLoanLifetimes vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with | false | true => simp only [Value.eraseHiddenLoanLifetimes, Value.initLfts,
        Values.initLfts_eraseHiddenLoanLifetimes vs]

theorem Values.initLfts_eraseHiddenLoanLifetimes :
    ∀ vs : List Value, Values.initLfts (Values.eraseHiddenLoanLifetimes vs) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseHiddenLoanLifetimes, Values.initLfts,
        Value.initLfts_eraseHiddenLoanLifetimes v, Values.initLfts_eraseHiddenLoanLifetimes vs]
end

/-- Proof-only: the BC view `τ'` is `τ` with lifetimes renamed by a map fixing the lifetimes of
    `τ` (`BC.Ty.lifetimes`, outside the layout annotations): `τ'` differs from `τ` in its
    layout annotations only, by a renaming. -/
def ViewImage (τ τ' : BC.Ty) : Prop :=
  ∃ f : Lifetime → Lifetime, (∀ a ∈ τ.lifetimes, f a = a) ∧ τ' = τ.substLifetimes f

theorem ViewImage.refl (τ : BC.Ty) : ViewImage τ τ :=
  ⟨id, fun _ _ => rfl, (BorrowCheck.BC.Ty.substLifetimes_id τ).symm⟩

theorem ViewImage.of_eq {τ τ' : BC.Ty} (h : τ' = τ) : ViewImage τ τ' := h ▸ ViewImage.refl τ

theorem ViewImage.skel {τ τ' : BC.Ty} (h : ViewImage τ τ') :
    BC.Ty.skel τ' = BC.Ty.skel τ := by
  obtain ⟨f, hf, rfl⟩ := h
  exact BC.Ty.skel_substLifetimes_of_fix hf

theorem ViewImage.trans {τ τ' τ'' : BC.Ty} (h₁ : ViewImage τ τ') (h₂ : ViewImage τ' τ'') :
    ViewImage τ τ'' := by
  have hl := BC.Ty.lifetimes_eq_of_skel h₁.skel
  obtain ⟨f, hf, rfl⟩ := h₁
  obtain ⟨g, hg, rfl⟩ := h₂
  refine ⟨g ∘ f, fun a ha => ?_, ?_⟩
  · simp only [Function.comp_apply, hf a ha]
    exact hg a (hl ▸ ha)
  · rw [BorrowCheck.BC.Ty.substLifetimes_comp]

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
  | .variants _ _ _ vs _ => by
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
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.hidden,
        Value.hidden_eraseHiddenLoanLifetimes v]
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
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
        rw [BC.Ty.lifetimes_eq_of_skel hto.skel, hi]
  exact key h.bindings

theorem FrameTransport.of_outFrames_eq {Ω Ω' : Env} (h : Ω'.outFrames = Ω.outFrames) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.refl _

/-! ### Transport up to a renaming of the initial lifetimes

`FrameTransport` keeps the initial lifetimes BC sees. Under `outer_frozen` in `Γ^Ω` an outer
initial lifetime may be a frozen hidden one (`Env.frz`), which a renaming fixing only the frozen
lifetimes of the stored context may move (`reports/bc3-assess-subst-shrink.md` Q4).
`FrameTransportOn F` allows a renaming `ρ` of the initial lifetimes that fixes `F`. -/

/-- Proof-only: `NamedImage` with the initial lifetimes renamed along `ρ`. -/
def NamedImageR (ρ : Lifetime → Lifetime) (p q : Binder × Value) : Prop :=
  p.1 = q.1 ∧ (p.1 ≠ .anon → ViewImage p.2.toBC q.2.toBC ∧ q.2.initLfts = p.2.initLfts.image ρ)

theorem NamedImage.toR {p q : Binder × Value} (h : NamedImage p q) : NamedImageR id p q :=
  ⟨h.1, fun hn => ⟨(h.2 hn).1, by rw [(h.2 hn).2, Finset.image_id]⟩⟩

theorem NamedImageR.trans {ρ₁ ρ₂ : Lifetime → Lifetime} {p q r : Binder × Value}
    (h₁ : NamedImageR ρ₁ p q) (h₂ : NamedImageR ρ₂ q r) : NamedImageR (ρ₂ ∘ ρ₁) p r := by
  refine ⟨h₁.1.trans h₂.1, fun hp => ?_⟩
  obtain ⟨hto₁, hi₁⟩ := h₁.2 hp
  obtain ⟨hto₂, hi₂⟩ := h₂.2 (h₁.1 ▸ hp)
  exact ⟨hto₁.trans hto₂, by rw [hi₂, hi₁, Finset.image_image]⟩

/-- Proof-only: `ρ` only moves lifetimes outside `F`, to lifetimes outside `F` (it fixes `F`, and
    no lifetime outside `F` is moved into it). -/
def MovesOutside (F : Finset Lifetime) (ρ : Lifetime → Lifetime) : Prop :=
  ∀ a, ρ a ≠ a → a ∉ F ∧ ρ a ∉ F

theorem MovesOutside.id (F : Finset Lifetime) : MovesOutside F id :=
  fun _ h => absurd rfl h

theorem MovesOutside.fix {F : Finset Lifetime} {ρ : Lifetime → Lifetime} (h : MovesOutside F ρ)
    {a : Lifetime} (ha : a ∈ F) : ρ a = a := by
  by_contra hne
  exact (h a hne).1 ha

/-- A lifetime moved into `F` was already there. -/
theorem MovesOutside.mem_of_image {F : Finset Lifetime} {ρ : Lifetime → Lifetime}
    (h : MovesOutside F ρ) {a : Lifetime} (ha : ρ a ∈ F) : ρ a = a := by
  by_contra hne
  exact (h a hne).2 ha

theorem MovesOutside.comp {F : Finset Lifetime} {ρ₁ ρ₂ : Lifetime → Lifetime}
    (h₁ : MovesOutside F ρ₁) (h₂ : MovesOutside F ρ₂) : MovesOutside F (ρ₂ ∘ ρ₁) := by
  intro a hne
  simp only [Function.comp_apply] at hne ⊢
  by_cases h₁a : ρ₁ a = a
  · rw [h₁a] at hne ⊢
    exact h₂ a hne
  · refine ⟨(h₁ a h₁a).1, ?_⟩
    by_cases h₂a : ρ₂ (ρ₁ a) = ρ₁ a
    · rw [h₂a]
      exact (h₁ a h₁a).2
    · exact (h₂ _ h₂a).2

theorem MovesOutside.mono {F F' : Finset Lifetime} {ρ : Lifetime → Lifetime} (hF : F' ⊆ F)
    (h : MovesOutside F ρ) : MovesOutside F' ρ :=
  fun a hne => ⟨fun ha => (h a hne).1 (hF ha), fun ha => (h a hne).2 (hF ha)⟩

/-- A proof-only certificate as `FrameTransport`, up to a renaming of the initial lifetimes that
    only moves lifetimes outside `F`. -/
structure FrameTransportOn (F : Finset Lifetime) (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : ∃ ρ : Lifetime → Lifetime, MovesOutside F ρ ∧
    List.Forall₂ (NamedImageR ρ) Ω.bindings Ω'.bindings

theorem FrameTransport.toOn {Ω Ω' : Env} (h : FrameTransport Ω Ω') (F : Finset Lifetime) :
    FrameTransportOn F Ω Ω' :=
  ⟨h.frames, id, MovesOutside.id F, h.bindings.imp fun _ _ hp => hp.toR⟩

theorem FrameTransportOn.refl {F : Finset Lifetime} (Ω : Env) : FrameTransportOn F Ω Ω :=
  (FrameTransport.refl Ω).toOn F

theorem FrameTransportOn.trans {F : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (h₁ : FrameTransportOn F Ω Ω₁) (h₂ : FrameTransportOn F Ω₁ Ω₂) :
    FrameTransportOn F Ω Ω₂ := by
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := h₁.bindings
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := h₂.bindings
  refine ⟨h₁.frames.trans h₂.frames, ρ₂ ∘ ρ₁, hρ₁.comp hρ₂, ?_⟩
  clear hρ₁ hρ₂
  have key : ∀ {xs ys zs : List (Binder × Value)}, List.Forall₂ (NamedImageR ρ₁) xs ys →
      List.Forall₂ (NamedImageR ρ₂) ys zs → List.Forall₂ (NamedImageR (ρ₂ ∘ ρ₁)) xs zs := by
    intro xs ys zs h h'
    induction h generalizing zs with
    | nil => cases h'; exact .nil
    | cons hp _ ih =>
        cases h' with
        | cons hq ht => exact .cons (hp.trans hq) (ih ht)
  exact key hb₁ hb₂

theorem FrameTransportOn.mono {F F' : Finset Lifetime} {Ω Ω' : Env} (hF : F' ⊆ F)
    (h : FrameTransportOn F Ω Ω') : FrameTransportOn F' Ω Ω' :=
  let ⟨ρ, hρ, hb⟩ := h.bindings
  ⟨h.frames, ρ, hρ.mono hF, hb⟩

theorem FrameTransportOn.outFrames {F : Finset Lifetime} {Ω Ω' : Env}
    (h : FrameTransportOn F Ω Ω') : FrameTransportOn F Ω.outFrames Ω'.outFrames :=
  let ⟨ρ, hρ, hb⟩ := h.bindings
  let ⟨hf, hb'⟩ := related_outFrames h.frames hb
  ⟨hf, ρ, hρ, hb'⟩

end BorrowCheck.LLBCA.Call
