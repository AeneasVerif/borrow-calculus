module

public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Expand

/-!
# Preservation of `up_wf(Γ, Ω)` (`Env.UpWf`)

Proof-only preservation kit for the upward hidden constraint well-formedness invariant
`Env.UpWf Γ Ω` (`doc/Proofs/llbca.typ`, § Self-referential values).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe LftDead LftLive)

/-! ### Context helpers -/

/-- A `BC.LftLe` derivation between contexts with equal `live` and `constraints` transfers. -/
theorem BC.LftLe.of_live_constraints_eq {Γ₁ Γ₂ : LftCtx}
    (hl : Γ₁.live = Γ₂.live) (hc : Γ₁.constraints = Γ₂.constraints)
    {a b : Option Lifetime} (h : LftLe Γ₁ a b) : LftLe Γ₂ a b := by
  induction h with
  | refl heq => exact .reflOld heq
  | assum hm => exact .assum (hc ▸ hm)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | dead he hn => exact .deadLe (.dead he (hl ▸ hn))
      | emptyDead he => exact .deadLe (.emptyDead he)

/-- `Env.UpWf` depends only on `Γ.live` and `Γ.constraints` (not `Γ.frozen`). -/
theorem Env.UpWf.of_live_constraints_eq {Γ₁ Γ₂ : LftCtx} {Ω : Env}
    (hl : Γ₁.live = Γ₂.live) (hc : Γ₁.constraints = Γ₂.constraints)
    (h : Env.UpWf Γ₁ Ω) : Env.UpWf Γ₂ Ω := by
  refine ⟨fun c hc' => ?_, fun c hc' β hle x v hb => ?_, fun β hβ c hc' hr => ?_⟩
  · have h1 := h.1 c hc'
    exact ⟨h1.1, hl ▸ h1.2⟩
  · exact h.2.1 c hc' β (BC.LftLe.of_live_constraints_eq hl.symm hc.symm hle) x v hb
  · exact BC.LftLe.of_live_constraints_eq hl hc (h.2.2 β (hl ▸ hβ) c hc' hr)

/-- `Γ.freeze` has the same `live` and `constraints` as `Γ`, so `Env.UpWf` is invariant. -/
theorem Env.UpWf.freeze {Γ : LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω) :
    Env.UpWf Γ.freeze Ω :=
  Env.UpWf.of_live_constraints_eq (Γ₁ := Γ) (Γ₂ := Γ.freeze) rfl rfl h

theorem Env.UpWf.of_freeze {Γ : LftCtx} {Ω : Env} (h : Env.UpWf Γ.freeze Ω) :
    Env.UpWf Γ Ω :=
  Env.UpWf.of_live_constraints_eq (Γ₁ := Γ.freeze) (Γ₂ := Γ) rfl rfl h

/-- `Γ.unfreezeTo F` has the same `live` and `constraints` as `Γ`, so `Env.UpWf` is invariant. -/
theorem Env.UpWf.unfreezeTo {Γ : LftCtx} {F : Finset Lifetime} {Ω : Env} (h : Env.UpWf Γ Ω) :
    Env.UpWf (Γ.unfreezeTo F) Ω :=
  Env.UpWf.of_live_constraints_eq (Γ₁ := Γ) (Γ₂ := Γ.unfreezeTo F) rfl rfl h

theorem Env.UpWf.of_unfreezeTo {Γ : LftCtx} {F : Finset Lifetime} {Ω : Env}
    (h : Env.UpWf (Γ.unfreezeTo F) Ω) : Env.UpWf Γ Ω :=
  Env.UpWf.of_live_constraints_eq (Γ₁ := Γ.unfreezeTo F) (Γ₂ := Γ) rfl rfl h

/-- General congruence transport across both context and environment changes. -/
theorem Env.UpWf.of_congr {Γ₁ Γ₂ : LftCtx} {Ω₁ Ω₂ : Env} (h : Env.UpWf Γ₁ Ω₁)
    (hu : Ω₂.upConstraints ⊆ Ω₁.upConstraints)
    (hh : ∀ c ∈ Ω₂.upConstraints, c.shorter ∈ Ω₂.hidden)
    (hl : ∀ c ∈ Ω₂.upConstraints, c.longer ∈ Γ₂.live)
    (hinv : ∀ c ∈ Ω₂.upConstraints, ∀ β,
      LftLe Γ₂ (some c.longer) (some β) → LftLe Γ₁ (some c.longer) (some β))
    (hnamed : ∀ x v₂, (BC.Binder.named x, v₂) ∈ Ω₂.bindings →
      ∀ β ∈ v₂.toBC.lifetimes, ∃ x' v₁, (BC.Binder.named x', v₁) ∈ Ω₁.bindings ∧
        β ∈ v₁.toBC.lifetimes)
    (hreach : ∀ β ∈ Γ₂.live, ∀ c ∈ Ω₂.upConstraints,
      c.shorter ∈ Env.reach Ω₂ {β} → LftLe Γ₂ (some β) (some c.longer)) :
    Env.UpWf Γ₂ Ω₂ := by
  refine ⟨fun c hc => ⟨List.mem_toFinset.mpr (hh c hc), hl c hc⟩,
    fun c hc β hle x v₂ hb hβ => ?_, hreach⟩
  obtain ⟨x', v₁, hb₁, hβ₁⟩ := hnamed x v₂ hb β hβ
  exact h.2.1 c (hu hc) β (hinv c hc β hle) x' v₁ hb₁ hβ₁

/-- Equivalence of contexts (`Γ₁ ≤ Γ₂` and `Γ₂ ≤ Γ₁`) preserves `Env.UpWf`. -/
theorem Env.UpWf.of_equiv {Γ₁ Γ₂ : LftCtx} {Ω : Env}
    (h12 : Γ₁.Le Γ₂) (h21 : Γ₂.Le Γ₁) (h : Env.UpWf Γ₁ Ω) : Env.UpWf Γ₂ Ω := by
  refine ⟨fun c hc => ⟨(h.1 c hc).1, h12.1 _ (h.1 c hc).2⟩,
    fun c hc β hle x v hb => h.2.1 c hc β (h21.2.2 _ _ hle) x v hb,
    fun β hβ c hc hr => h12.2.2 _ _ (h.2.2 β (h21.1 _ hβ) c hc hr)⟩

/-- Adding a live lifetime `α` that starts no anchor chain reaching `Ω.upConstraints`. -/
theorem Env.UpWf.addLive {Γ : LftCtx} {Ω : Env} {α : Lifetime} (h : Env.UpWf Γ Ω)
    (hα : ∀ c ∈ Ω.upConstraints, c.shorter ∉ Env.reach Ω {α}) :
    Env.UpWf (Γ.addLive α) Ω := by
  refine ⟨fun c hc => ⟨(h.1 c hc).1, Finset.mem_insert_of_mem (h.1 c hc).2⟩,
    fun c hc β hle x v hb => ?_, fun β hβ c hc hr => ?_⟩
  · have hle₁ : LftLe Γ (some c.longer) (some β) :=
      BC.LftLe.of_constraints_live (K := Γ.addLive α) (K' := Γ) (Finset.Subset.refl _) hle
        c.longer rfl (Finset.mem_insert_of_mem (h.1 c hc).2)
    exact h.2.1 c hc β hle₁ x v hb
  · rcases Finset.mem_insert.mp hβ with rfl | hβ'
    · exact absurd hr (hα c hc)
    · exact BC.LftLe.of_constraints_live (K := Γ) (K' := Γ.addLive α) (Finset.Subset.refl _)
        (h.2.2 β hβ' c hc hr) β rfl hβ'

/-- Adding a live lifetime fresh from all anchors of `Ω`. -/
theorem Env.UpWf.addLive_of_not_anchor {Γ : LftCtx} {Ω : Env} {α : Lifetime} (h : Env.UpWf Γ Ω)
    (hα : ∀ η, (α, η) ∉ Ω.anchors) :
    Env.UpWf (Γ.addLive α) Ω := by
  refine h.addLive fun c _ hr => ?_
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hr
  rw [Finset.mem_singleton.mp hζ] at ht
  cases ht with
  | single hs => exact hα _ hs.1
  | tail hab _ =>
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hab
      exact hα b hb.1

/-- Adding a constraint `d` whose endpoints are live in `Γ`: any derivation in `Γ.addConstraint d`
    from a live lifetime `a` either holds in `Γ`, or passes through `d`. -/
theorem BC.LftLe.addConstraint_cases {Γ : LftCtx} {d : BC.LftConstraint}
    {hα : d.shorter ∈ Γ.live} {hβ : d.longer ∈ Γ.live}
    {a b : Option Lifetime} (h : LftLe (Γ.addConstraint d hα hβ) a b) :
    ∀ x, a = some x → x ∈ Γ.live →
    LftLe Γ a b ∨ (LftLe Γ a (some d.shorter) ∧ LftLe Γ (some d.longer) b) := by
  induction h with
  | refl heq => exact fun _ _ _ => .inl (.reflOld heq)
  | @assum u v hm =>
      intro x hx _
      cases hx
      rcases Finset.mem_insert.mp hm with heq | hm
      · cases heq
        exact .inr ⟨.reflOld rfl, .reflOld rfl⟩
      · exact .inl (.assum hm)
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hxl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hxl
      rcases ih₁ x hx hxl with h₁Γ | ⟨h₁s, h₁l⟩
      · rcases ih₂ y hy hyl with h₂Γ | ⟨h₂s, h₂l⟩
        · exact .inl (.trans h₁Γ h₂Γ)
        · exact .inr ⟨.trans h₁Γ h₂s, h₂l⟩
      · rcases ih₂ y hy hyl with h₂Γ | ⟨_, h₂l⟩
        · exact .inr ⟨h₁s, .trans h₁l h₂Γ⟩
        · exact .inr ⟨h₁s, h₂l⟩
  | deadLe hd =>
      intro x hx hxl
      subst hx
      exact absurd (show BC.LftLive (Γ.addConstraint d hα hβ) x from hxl) (BC.LftDead.not_live hd)

/-- Adding a constraint `d` already derivable in `Γ` preserves `Env.UpWf`. -/
theorem Env.UpWf.addConstraint_of_le {Γ : LftCtx} {Ω : Env} {d : BC.LftConstraint}
    {hα : d.shorter ∈ Γ.live} {hβ : d.longer ∈ Γ.live}
    (hle : LftLe Γ (some d.shorter) (some d.longer)) (h : Env.UpWf Γ Ω) :
    Env.UpWf (Γ.addConstraint d hα hβ) Ω := by
  refine ⟨h.1, fun c hc β hle' x v hb => ?_, fun β hβ c hc hr => ?_⟩
  · rcases BC.LftLe.addConstraint_cases hle' c.longer rfl (h.1 c hc).2 with hΓ | ⟨hs, hl⟩
    · exact h.2.1 c hc β hΓ x v hb
    · exact h.2.1 c hc β (.trans hs (.trans hle hl)) x v hb
  · exact BC.LftLe.of_constraints_live (Finset.subset_insert d Γ.constraints)
      (h.2.2 β hβ c hc hr) β rfl hβ

/-- Adding a constraint `d` preserves `Env.UpWf` when no upward target is below `d.shorter`, or
    nothing above `d.longer` appears in a named binding's BC view. -/
theorem Env.UpWf.addConstraint {Γ : LftCtx} {Ω : Env} {d : BC.LftConstraint}
    {hα : d.shorter ∈ Γ.live} {hβ : d.longer ∈ Γ.live} (h : Env.UpWf Γ Ω)
    (hguard : (∀ c ∈ Ω.upConstraints, ¬ LftLe Γ (some c.longer) (some d.shorter)) ∨
      (∀ β, LftLe Γ (some d.longer) (some β) →
        ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)) :
    Env.UpWf (Γ.addConstraint d hα hβ) Ω := by
  refine ⟨h.1, fun c hc β hle' x v hb => ?_, fun β hβ c hc hr => ?_⟩
  · rcases BC.LftLe.addConstraint_cases hle' c.longer rfl (h.1 c hc).2 with hΓ | ⟨hs, hl⟩
    · exact h.2.1 c hc β hΓ x v hb
    · rcases hguard with hno | hnb
      · exact absurd hs (hno c hc)
      · exact hnb β hl x v hb
  · exact BC.LftLe.of_constraints_live (Finset.subset_insert d Γ.constraints)
      (h.2.2 β hβ c hc hr) β rfl hβ

/-! ### Environment structural operations -/

private theorem hidden_consAnon_eq (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hidden = v.hidden ++ Ω.hidden := by
  simp [Env.hidden, Env.bindings_consAnon]

theorem Env.UpWf.withUp_subset {Γ : LftCtx} {Ω : Env} {U : Finset BC.LftConstraint}
    (h : Env.UpWf Γ Ω) (hsub : U ⊆ Ω.upConstraints) :
    Env.UpWf Γ (Ω.withUp U) :=
  h.congr hsub (fun _ hx => hx) (fun _ hp => hp) (fun x v hb _ hβ => ⟨x, v, hb, hβ⟩)

/-- Pushing an anonymous binding preserves `Env.UpWf` when its anchors are already in `Ω.anchors`. -/
theorem Env.UpWf.consAnon_of_anchors {Γ : LftCtx} {Ω : Env} {v : Value} (h : Env.UpWf Γ Ω)
    (ha : ∀ p ∈ v.folds.flatMap foldAnchors, p ∈ Ω.anchors) :
    Env.UpWf Γ (Env.consAnon v Ω) := by
  refine h.congr (Finset.Subset.refl _)
    (fun x hx => by rw [hidden_consAnon_eq]; exact List.mem_append_right _ hx)
    (fun p hp => ?_)
    (fun x w hb _ hβ => ?_)
  · simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
      List.flatMap_append, List.mem_append] at hp
    rcases hp with hv | hΩ
    · exact ha p hv
    · exact hΩ
  · rw [Env.bindings_consAnon, List.mem_cons] at hb
    rcases hb with hne | hb
    · cases hne
    · exact ⟨x, w, hb, hβ⟩

/-- Pushing an anonymous binding hiding no lifetime preserves `Env.UpWf`. -/
theorem Env.UpWf.consAnon_of_hidden_nil {Γ : LftCtx} {Ω : Env} {v : Value} (h : Env.UpWf Γ Ω)
    (hv : v.hidden = []) : Env.UpWf Γ (Env.consAnon v Ω) := by
  refine h.consAnon_of_anchors fun p hp => ?_
  obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hp
  have hη : p.2 ∈ v.hidden := by
    rw [Value.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨f, hf, (mem_foldAnchors.mp hpf).2⟩
  rw [hv] at hη
  cases hη

/-- Pushing an anonymous binding whose hidden lifetimes are disjoint from `Ω.hidden` and never
    start an anchor of `Ω` preserves `Env.UpWf`. -/
theorem Env.UpWf.consAnon_disjoint {Γ : LftCtx} {Ω : Env} {v : Value} (h : Env.UpWf Γ Ω)
    (hdisj : ∀ x ∈ v.hidden, x ∉ Ω.hidden)
    (hnoStart : ∀ p ∈ Ω.anchors, p.1 ∉ v.hidden) :
    Env.UpWf Γ (Env.consAnon v Ω) := by
  refine ⟨fun c hc => ⟨List.mem_toFinset.mpr (by
      rw [hidden_consAnon_eq]
      exact List.mem_append_right _ (List.mem_toFinset.mp (h.1 c hc).1)), (h.1 c hc).2⟩,
    fun c hc β hle x w hb => ?_, fun β hβ c hc hr => ?_⟩
  · rw [Env.bindings_consAnon, List.mem_cons] at hb
    rcases hb with hne | hb
    · cases hne
    · exact h.2.1 c hc β hle x w hb
  · obtain ⟨β', hβ', ht⟩ := Env.mem_reach.mp hr
    rw [Finset.mem_singleton.mp hβ'] at ht
    have hvAnchor : ∀ a b, (a, b) ∈ v.folds.flatMap foldAnchors → b ∈ v.hidden := by
      intro a b hab
      obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hab
      rw [Value.hidden_eq_folds]
      exact List.mem_flatMap.mpr ⟨f, hf, (mem_foldAnchors.mp hpf).2⟩
    have hstep : ∀ {a b}, Relation.TransGen (Env.AnchorStep (Env.consAnon v Ω)) a b →
        b ∈ Ω.hidden → Relation.TransGen (Env.AnchorStep Ω) a b := by
      intro a b ht
      induction ht with
      | single hs =>
          intro hb
          have ha := hs.1
          simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
            List.flatMap_append, List.mem_append] at ha
          rcases ha with hv | hΩ
          · exact absurd hb (hdisj _ (hvAnchor _ _ hv))
          · exact .single ⟨hΩ, hb⟩
      | @tail m b hab hs ih =>
          intro hb
          have ha := hs.1
          simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
            List.flatMap_append, List.mem_append] at ha
          rcases ha with hv | hΩ
          · exact absurd hb (hdisj _ (hvAnchor _ _ hv))
          · have hm_not_v : m ∉ v.hidden := hnoStart _ hΩ
            have hmh_cons : m ∈ (Env.consAnon v Ω).hidden := by
              cases hab with
              | single h1 => exact h1.2
              | tail _ h1 => exact h1.2
            rw [hidden_consAnon_eq, List.mem_append] at hmh_cons
            exact .tail (ih (hmh_cons.resolve_left hm_not_v)) ⟨hΩ, hb⟩
    exact h.2.2 β hβ c hc (Env.mem_reach.mpr ⟨β, Finset.mem_singleton_self β,
      hstep ht (List.mem_toFinset.mp (h.1 c hc).1)⟩)

/-- `pushAnon` is `consAnon`. -/
theorem Env.UpWf.pushAnon_of_anchors {Γ : LftCtx} {Ω : Env} {v : Value} (h : Env.UpWf Γ Ω)
    (ha : ∀ p ∈ v.folds.flatMap foldAnchors, p ∈ Ω.anchors) :
    Env.UpWf Γ (Ω.pushAnon v) :=
  h.consAnon_of_anchors ha

theorem Env.UpWf.pushAnon_of_hidden_nil {Γ : LftCtx} {Ω : Env} {v : Value} (h : Env.UpWf Γ Ω)
    (hv : v.hidden = []) : Env.UpWf Γ (Ω.pushAnon v) :=
  h.consAnon_of_hidden_nil hv

/-- Pushing a list of held values whose anchors are already in `Ω.anchors`. -/
theorem Env.UpWf.consAnonList_of_anchors {Γ : LftCtx} {Ω : Env} {vs : List Value} (h : Env.UpWf Γ Ω)
    (ha : ∀ v ∈ vs, ∀ p ∈ v.folds.flatMap foldAnchors, p ∈ Ω.anchors) :
    Env.UpWf Γ (Env.consAnonList vs Ω) := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
      refine (ih fun u hu => ha u (List.mem_cons_of_mem _ hu)).consAnon_of_anchors fun p hp => ?_
      have hΩ := ha v List.mem_cons_self p hp
      simp only [Env.anchors, Env.folds, Env.bindings_consAnonList, List.flatMap_append,
        List.mem_append]
      exact .inr hΩ

/-- Popping an anonymous binding preserves `Env.UpWf` when every upward source stays hidden in `Ω`. -/
theorem Env.UpWf.popAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpWf Γ (Env.consAnon v Ω))
    (hh : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden) :
    Env.UpWf Γ Ω :=
  h.of_congr (Finset.Subset.refl _) hh (fun c hc => (h.1 c hc).2)
    (fun _ _ _ hle => hle)
    (fun x w hb _ hβ => ⟨x, w, by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hb, hβ⟩)
    (fun β hβ c hc hr =>
      h.2.2 β hβ c hc (Env.reach_mono_of_anchors (Finset.Subset.refl _) (fun p hp => by
        simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
          List.flatMap_append, List.mem_append]
        exact .inr hp) hr))

/-- Popping an anonymous binding hiding no lifetime unconditionally preserves `Env.UpWf`. -/
theorem Env.UpWf.popAnon_of_hidden_nil {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpWf Γ (Env.consAnon v Ω)) (hv : v.hidden = []) :
    Env.UpWf Γ Ω :=
  h.popAnon fun c hc => by
    have h1 := List.mem_toFinset.mp (h.1 c hc).1
    rw [hidden_consAnon_eq, hv, List.nil_append] at h1
    exact h1

/-- Popping a list of held values preserves `Env.UpWf` when every upward source stays hidden in `Ω`. -/
theorem Env.UpWf.popAnonList {Γ : LftCtx} {Ω : Env} {vs : List Value}
    (h : Env.UpWf Γ (Env.consAnonList vs Ω))
    (hh : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden) :
    Env.UpWf Γ Ω :=
  h.of_congr (by simp) hh (fun c hc => (h.1 c (by simpa using hc)).2)
    (fun _ _ _ hle => hle)
    (fun x w hb _ hβ => ⟨x, w, by
      rw [Env.bindings_consAnonList]
      exact List.mem_append_right _ hb, hβ⟩)
    (fun β hβ c hc hr =>
      h.2.2 β hβ c (by simpa using hc) (Env.reach_mono_of_anchors (Finset.Subset.refl _) (fun p hp => by
        simp only [Env.anchors, Env.folds, Env.bindings_consAnonList, List.flatMap_append,
          List.mem_append]
        exact .inr hp) hr))

/-- `pushFrame` keeps bindings, hidden lifetimes, anchors and `upConstraints` unchanged. -/
theorem Env.UpWf.pushFrame {Γ : LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω) :
    Env.UpWf Γ Ω.pushFrame :=
  h.congr (Finset.Subset.refl _) (fun _ hx => hx) (fun _ hp => hp) (fun x v hb _ hβ => ⟨x, v, hb, hβ⟩)

theorem Env.UpWf.of_pushFrame {Γ : LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω.pushFrame) :
    Env.UpWf Γ Ω :=
  h.congr (Finset.Subset.refl _) (fun _ hx => hx) (fun _ hp => hp) (fun x v hb _ hβ => ⟨x, v, hb, hβ⟩)

private theorem popFrame_values_eq (Ω : Env) :
    Ω.popFrame.bindings.map Prod.snd = Ω.bindings.map Prod.snd := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change v :: (Env.mk es U).popFrame.bindings.map Prod.snd =
                v :: (Env.mk es U).bindings.map Prod.snd
              exact congrArg (List.cons v) ih

private theorem popFrame_named_sub {Ω : Env} {x : String} {v : Value}
    (h : (BC.Binder.named x, v) ∈ Ω.popFrame.bindings) :
    (BC.Binder.named x, v) ∈ Ω.bindings := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.bindings] at h
      | cons e es ih =>
          cases e with
          | frame => exact h
          | binding b₀ v₀ =>
              change (BC.Binder.named x, v) ∈ (BC.Binder.anon, v₀) :: (Env.mk es U).popFrame.bindings at h
              rcases List.mem_cons.mp h with heq | hm
              · cases heq
              · exact List.mem_cons_of_mem _ (ih hm)

/-- `popFrame` keeps values (hence hidden lifetimes and anchors) and shrinks named bindings, so it
    preserves `Env.UpWf` unconditionally. -/
theorem Env.UpWf.popFrame {Γ : LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω) :
    Env.UpWf Γ Ω.popFrame := by
  have hval := popFrame_values_eq Ω
  have hhid : Ω.popFrame.hidden = Ω.hidden := by
    have hf : ∀ E : Env, E.hidden = (E.bindings.map Prod.snd).flatMap Value.hidden := fun E => by
      simp only [Env.hidden, List.flatMap_map]
    rw [hf, hf, hval]
  have hanc : Ω.popFrame.anchors = Ω.anchors := by
    have hf : ∀ E : Env, E.anchors = ((E.bindings.map Prod.snd).flatMap Value.folds).flatMap
        foldAnchors := fun E => by
      simp only [Env.anchors, Env.folds, List.flatMap_map]
    rw [hf, hf, hval]
  exact h.congr (Finset.Subset.refl _) (fun _ hx => hhid.symm ▸ hx) (fun _ hp => hanc ▸ hp)
    (fun x v hb _ hβ => ⟨x, v, popFrame_named_sub hb, hβ⟩)

/-- Pushing a call frame `Ω_c` (with empty `upConstraints`) onto `Ω`. -/
theorem Env.UpWf.pushCallFrame {Γ : LftCtx} {Ω_c Ω : Env} (h : Env.UpWf Γ Ω)
    (hUc : Ω_c.upConstraints = ∅)
    (hanc : ∀ p ∈ Ω_c.anchors, p ∈ Ω.anchors)
    (hnamed : ∀ c ∈ Ω.upConstraints, ∀ β, LftLe Γ (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω_c.bindings → β ∉ v.toBC.lifetimes) :
    Env.UpWf Γ (Ω_c.pushCallFrame Ω) := by
  have hup_eq : (Ω_c.pushCallFrame Ω).upConstraints = Ω.upConstraints := by
    simp [Env.pushCallFrame, hUc]
  have hbinds : (Ω_c.pushCallFrame Ω).bindings = Ω_c.bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings]
  refine ⟨fun c hc => ?_, fun c hc β hle x v hb => ?_, fun β hβ c hc hr => ?_⟩
  · rw [hup_eq] at hc
    refine ⟨List.mem_toFinset.mpr ?_, (h.1 c hc).2⟩
    simp only [Env.hidden, hbinds, List.flatMap_append, List.mem_append]
    exact .inr (List.mem_toFinset.mp (h.1 c hc).1)
  · rw [hup_eq] at hc
    rw [hbinds, List.mem_append] at hb
    rcases hb with hbc | hbΩ
    · exact hnamed c hc β hle x v hbc
    · exact h.2.1 c hc β hle x v hbΩ
  · rw [hup_eq] at hc
    have hanc_sub : ∀ p ∈ (Ω_c.pushCallFrame Ω).anchors, p ∈ Ω.anchors := by
      intro p hp
      simp only [Env.anchors, Env.folds, hbinds, List.flatMap_append, List.mem_append] at hp
      rcases hp with hpc | hpΩ
      · exact hanc p hpc
      · exact hpΩ
    exact h.2.2 β hβ c hc (Env.reach_mono_of_anchors (Finset.Subset.refl _) hanc_sub hr)

/-- Updating one binding of `Ω` preserves `Env.UpWf`. -/
theorem Env.UpWf.update {Γ : LftCtx} {Ω : Env} {i : Nat} {new : Value} (h : Env.UpWf Γ Ω)
    (hh : ∀ c ∈ Ω.upConstraints, c.shorter ∈ (Ω.update i new).hidden)
    (ha : ∀ p ∈ (Ω.update i new).anchors, p ∈ Ω.anchors)
    (hnamed : ∀ x old, Ω.bindings[i]? = some (BC.Binder.named x, old) →
      ∀ c ∈ Ω.upConstraints, ∀ β, LftLe Γ (some c.longer) (some β) →
      β ∉ new.toBC.lifetimes) :
    Env.UpWf Γ (Ω.update i new) := by
  refine ⟨fun c hc => ⟨List.mem_toFinset.mpr (hh c hc), (h.1 c hc).2⟩,
    fun c hc β hle x v hb => ?_, fun β hβ c hc hr => ?_⟩
  · cases hget : Ω.bindings[i]? with
    | none =>
        rw [Env.bindings_update_of_none Ω i new hget] at hb
        exact h.2.1 c hc β hle x v hb
    | some p =>
        obtain ⟨b₀, old⟩ := p
        rw [Env.bindings_update Ω i new hget] at hb
        rcases List.mem_or_eq_of_mem_set hb with hm | heq
        · exact h.2.1 c hc β hle x v hm
        · injection heq with hb' hv'
          subst hb' hv'
          exact hnamed x old hget c hc β hle
  · exact h.2.2 β hβ c hc (Env.reach_mono_of_anchors (Finset.Subset.refl _) ha hr)

/-- An `EnvWrite` preserves `Env.UpWf` when hidden sources stay hidden, anchors don't grow, and
    the updated binding introduces no BC lifetime above an upward target. -/
theorem Env.UpWf.envWrite {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Env.UpWf Γ Ω) (hw : EnvWrite Ω π new Ω')
    (hh : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω'.hidden)
    (ha : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors)
    (hnamed : ∀ x root', (BC.Binder.named x, root') ∈ Ω'.bindings →
      ∀ c ∈ Ω.upConstraints, ∀ β, LftLe Γ (some c.longer) (some β) →
      β ∉ root'.toBC.lifetimes) :
    Env.UpWf Γ Ω' := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      refine ⟨fun c hc => ⟨List.mem_toFinset.mpr (hh c hc), (h.1 c hc).2⟩,
        fun c hc β hle x v hb => hnamed x v hb c hc β hle,
        fun β hβ c hc hr => h.2.2 β hβ c hc (Env.reach_mono_of_anchors (Finset.Subset.refl _) ha hr)⟩

/-! ### `expandFn` -/

mutual
private theorem Value.folds_expandFn (s : SymbolicId) (b : Bool) :
    ∀ v : Value, (v.expandFn s b).folds = v.folds
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .fnPtr .. | .bot none _ | .deadMutBorrow _ _ _ _ _ none
  | .deadShrBorrow _ _ _ none => by
      simp [Value.expandFn, Value.folds]
  | .var _ v | .box v | .mutBorrow _ _ _ _ _ v | .deadMutBorrow _ _ _ _ _ (some v)
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .deadShrBorrow _ _ _ (some v) | .activatedResBorrow _ _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .bot (some v) _ => by
      simp only [Value.expandFn, Value.folds]
      exact Value.folds_expandFn s b v
  | .tuple vs => by
      simp only [Value.expandFn, Value.folds]
      exact Values.folds_expandFn s b vs
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.expandFn, Value.folds, Values.folds_expandFn s b vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.folds, Values.folds_expandFn s b vs]
  | .ifThenElse s' b' v _ _ => by
      simp only [Value.expandFn]
      split
      · exact Value.folds_expandFn s b v
      · simp only [Value.folds]; exact Value.folds_expandFn s b v

private theorem Values.folds_expandFn (s : SymbolicId) (b : Bool) :
    ∀ vs : List Value, Values.folds (vs.map (Value.expandFn s b)) = Values.folds vs
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.folds, Value.folds_expandFn s b v, Values.folds_expandFn s b vs]
end

private theorem Env.folds_expandFn (s : SymbolicId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).folds = Ω.folds := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b₀ v =>
              change (v.expandFn s b).folds ++ ((Env.mk es U).expandFn s b).folds =
                v.folds ++ (Env.mk es U).folds
              rw [Value.folds_expandFn, ih]

private theorem Env.bindings_expandFn (s : SymbolicId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).bindings = Ω.bindings.map (fun p => (p.1, p.2.expandFn s b)) := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b₀ v =>
              change (b₀, v.expandFn s b) :: ((Env.mk es U).expandFn s b).bindings =
                (b₀, v.expandFn s b) :: (Env.mk es U).bindings.map (fun p => (p.1, p.2.expandFn s b))
              exact congrArg (List.cons _) ih

/-- `Env.expandFn` preserves `Env.UpWf` under guard agreement. -/
theorem Env.UpWf.expandFn {Γ : LftCtx} {Ω : Env} {s : SymbolicId} {b : Bool}
    (hguard : Ω.GuardsAgree s b) (h : Env.UpWf Γ Ω) : Env.UpWf Γ (Ω.expandFn s b) := by
  have hfolds := Env.folds_expandFn s b Ω
  have hhid : (Ω.expandFn s b).hidden = Ω.hidden := by
    rw [Env.hidden_eq_folds, Env.hidden_eq_folds, hfolds]
  have hanc : (Ω.expandFn s b).anchors = Ω.anchors := by
    simp only [Env.anchors, hfolds]
  have hup : (Ω.expandFn s b).upConstraints = Ω.upConstraints := rfl
  refine h.congr (by rw [hup]) (fun _ hx => hhid.symm ▸ hx) (fun _ hp => hanc ▸ hp) ?_
  intro x v₂ hb β hβ
  rw [Env.bindings_expandFn, List.mem_map] at hb
  obtain ⟨⟨b₁, v₁⟩, hb₁, heq⟩ := hb
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [Value.toBC_expand s b v₁ (hguard.mem hb₁)] at hβ
  exact ⟨x, v₁, hb₁, BC.Ty.lifetimes_expand s b v₁.toBC β hβ⟩

/-! ### Lifetime substitution and renaming -/

private theorem BC.LftLe.substLifetimes_inj_inv {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) {a b : Option Lifetime}
    (h : LftLe (Γ.substLifetimes σ) a b) :
    ∀ x y, a = some (σ x) → b = some (σ y) → LftLe Γ (some x) (some y) := by
  induction h with
  | refl heq =>
      intro x y hx hy
      rw [hx, hy] at heq
      have hxy : x = y := hinj (Option.some.inj heq)
      exact .reflOld (congrArg some hxy)
  | @assum u v hm =>
      intro x y hx hy
      cases hx
      cases hy
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hm
      have h1 : σ c.shorter = σ x := congrArg BC.LftConstraint.shorter hce
      have h2 : σ c.longer = σ y := congrArg BC.LftConstraint.longer hce
      have hx' := hinj h1
      have hy' := hinj h2
      subst hx' hy'
      exact .assum hc
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy
      by_cases hxl : x ∈ Γ.live
      · have hσxl : σ x ∈ (Γ.substLifetimes σ).live := Finset.mem_image_of_mem σ hxl
        obtain ⟨z', hz', hz'l⟩ := h₁.live_right (σ x) hx hσxl
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz'l
        exact .trans (ih₁ x z hx hz') (ih₂ z y hz' hy)
      · exact .deadLe (.dead rfl hxl)
  | deadLe hd =>
      intro x _ hx _
      subst hx
      refine .deadLe (.dead rfl fun hxl => ?_)
      exact BC.LftDead.not_live hd (Finset.mem_image_of_mem σ hxl)

private theorem BC.LftLe.substLifetimes_map {Γ : LftCtx} {σ : Lifetime → Lifetime}
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x y, a = some x → b = some y → x ∈ Γ.live →
    LftLe (Γ.substLifetimes σ) (some (σ x)) (some (σ y)) := by
  induction h with
  | refl heq =>
      intro x y hx hy _
      rw [hx, hy] at heq
      cases heq
      exact .reflOld rfl
  | @assum u v hm =>
      intro x y hx hy _
      cases hx
      cases hy
      exact .assum (Finset.mem_image_of_mem _ hm)
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy hxl
      obtain ⟨z, hz, hzl⟩ := h₁.live_right x hx hxl
      exact .trans (ih₁ x z hx hz hxl) (ih₂ z y hz hy hzl)
  | deadLe hd =>
      intro x _ hx _ hxl
      subst hx
      exact absurd hxl (BC.LftDead.not_live hd)

private theorem Env.bindings_substLifetimes_eq (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings = Ω.bindings.map (fun p => (p.1, p.2.substLifetimes σ)) := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v =>
              change (b, v.substLifetimes σ) :: ((Env.mk es U).substLifetimes σ).bindings =
                (b, v.substLifetimes σ) :: (Env.mk es U).bindings.map
                  (fun p => (p.1, p.2.substLifetimes σ))
              exact congrArg (List.cons _) ih

private theorem Env.bindings_rename_eq (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).bindings = Ω.bindings.map (fun p => (p.1, p.2.rename ρ)) := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v =>
              change (b, v.rename ρ) :: ((Env.mk es U).rename ρ).bindings =
                (b, v.rename ρ) :: (Env.mk es U).bindings.map (fun p => (p.1, p.2.rename ρ))
              exact congrArg (List.cons _) ih

/-- Injective lifetime substitution preserves `Env.UpWf`. -/
theorem Env.UpWf.substLifetimes_inj {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ)
    (htoBC : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      (v.substLifetimes σ).toBC.lifetimes ⊆ v.toBC.lifetimes.image σ)
    (h : Env.UpWf Γ Ω) :
    Env.UpWf (Γ.substLifetimes σ) (Ω.substLifetimes σ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine ⟨fun c hc => ?_, fun c hc β hle x v hb hβ => ?_, fun β hβ c hc hr => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨List.mem_toFinset.mpr (hhid ▸ List.mem_map_of_mem (List.mem_toFinset.mp (h.1 c₀ hc₀).1)),
      Finset.mem_image_of_mem σ (h.1 c₀ hc₀).2⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    rw [Env.bindings_substLifetimes_eq, List.mem_map] at hb
    obtain ⟨⟨b₁, v₁⟩, hb₁, heq⟩ := hb
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp (htoBC x v₁ hb₁ hβ)
    exact h.2.1 c₀ hc₀ β₀ (BC.LftLe.substLifetimes_inj_inv hinj hle c₀.longer β₀ rfl rfl)
      x v₁ hb₁ hβ₀
  · obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hreach_eq := Env.reach_map_injective hinj hhid hanc {β₀}
    rw [Finset.image_singleton] at hreach_eq
    rw [hreach_eq] at hr
    obtain ⟨η, hη, hηeq⟩ := Finset.mem_image.mp hr
    obtain rfl := hinj hηeq
    exact BC.LftLe.substLifetimes_map (h.2.2 β₀ hβ₀ c₀ hc₀ hη) β₀ c₀.longer rfl rfl hβ₀

/-- Collapsing `α` onto `β` (`Reorg-CollapseLifetimes`) preserves `Env.UpWf`. -/
theorem Env.UpWf.collapseLifetimes {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
    {α β : Lifetime} (h : Env.UpWf Γ Ω)
    (hmap : σ α = β) (heq : BC.LftEq Γ (some α) (some β))
    (hfix : ∀ a ≠ α, σ a = a) (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden)
    (htoBC : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      (v.substLifetimes σ).toBC.lifetimes ⊆ v.toBC.lifetimes.image σ) :
    Env.UpWf (Γ.substLifetimes σ) (Ω.substLifetimes σ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hfixH : ∀ x ∈ Ω.hidden, σ x = x := fun x hx => hfix x fun h' => hαH (h' ▸ hx)
  have hpreH : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden := by
    intro x hx
    by_cases h' : x = α
    · subst h'
      exact absurd (hmap ▸ hx) hβH
    · rwa [hfix x h'] at hx
  have hle_eq : ∀ x, LftLe Γ (some x) (some (σ x)) ∧ LftLe Γ (some (σ x)) (some x) := by
    intro x
    by_cases h' : x = α
    · subst h'
      rw [hmap]
      exact heq
    · rw [hfix x h']
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  have hinv_le : ∀ {a b : Option Lifetime}, LftLe (Γ.substLifetimes σ) a b →
      ∀ x y, a = some (σ x) → b = some (σ y) → LftLe Γ (some x) (some y) := by
    intro a b hle
    induction hle with
    | refl h' =>
        intro x y hx hy
        rw [hx, hy] at h'
        have hσ : σ x = σ y := Option.some.inj h'
        exact .trans (hle_eq x).1 (hσ ▸ (hle_eq y).2)
    | @assum u v hm =>
        intro x y hx hy
        cases hx
        cases hy
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hm
        have h1 : σ c.shorter = σ x := congrArg BC.LftConstraint.shorter hce
        have h2 : σ c.longer = σ y := congrArg BC.LftConstraint.longer hce
        exact .trans (hle_eq x).1
          (.trans (h1 ▸ (hle_eq c.shorter).2)
            (.trans (.assum hc)
              (.trans (hle_eq c.longer).1 (h2 ▸ (hle_eq y).2))))
    | trans h₁ _ ih₁ ih₂ =>
        intro x y hx hy
        by_cases hxl : x ∈ Γ.live
        · obtain ⟨z', hz', hz'l⟩ := h₁.live_right (σ x) hx (Finset.mem_image_of_mem σ hxl)
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz'l
          exact .trans (ih₁ x z hx hz') (ih₂ z y hz' hy)
        · exact .deadLe (.dead rfl hxl)
    | deadLe hd =>
        intro x _ hx _
        subst hx
        exact .deadLe (.dead rfl fun hxl => BC.LftDead.not_live hd (Finset.mem_image_of_mem σ hxl))
  refine ⟨fun c hc => ?_, fun c hc γ hle x v hb hγ => ?_, fun γ hγ c hc hr => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨List.mem_toFinset.mpr (hhid ▸ List.mem_map_of_mem (List.mem_toFinset.mp (h.1 c₀ hc₀).1)),
      Finset.mem_image_of_mem σ (h.1 c₀ hc₀).2⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    rw [Env.bindings_substLifetimes_eq, List.mem_map] at hb
    obtain ⟨⟨b₁, v₁⟩, hb₁, hpe⟩ := hb
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨γ₀, hγ₀, rfl⟩ := Finset.mem_image.mp (htoBC x v₁ hb₁ hγ)
    exact h.2.1 c₀ hc₀ γ₀ (hinv_le hle c₀.longer γ₀ rfl rfl) x v₁ hb₁ hγ₀
  · obtain ⟨γ₀, hγ₀, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hsh : σ c₀.shorter = c₀.shorter := hfixH _ (List.mem_toFinset.mp (h.1 c₀ hc₀).1)
    change σ c₀.shorter ∈ (Ω.substLifetimes σ).reach {σ γ₀} at hr
    rw [hsh, Env.mem_reach, Env.Reaches.map_fixHidden hfixH hpreH hanc] at hr
    obtain ⟨ζ, hζ, htrans⟩ := hr
    have hζσ : σ ζ = σ γ₀ := Finset.mem_singleton.mp hζ
    have hζl : ζ ∈ Γ.live := by
      have hle' : LftLe Γ (some γ₀) (some ζ) := .trans (hle_eq γ₀).1 (hζσ ▸ (hle_eq ζ).2)
      exact hle'.live hγ₀
    have hζc : LftLe Γ (some ζ) (some c₀.longer) :=
      h.2.2 ζ hζl c₀ hc₀ (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self ζ, htrans⟩)
    exact hζσ ▸ BC.LftLe.substLifetimes_map hζc ζ c₀.longer rfl rfl hζl

/-- `Reorg-RenameHidden` preserves `Env.UpWf`. -/
theorem Env.UpWf.rename {Γ : LftCtx} {Ω : Env} {ρ : Lifetime → Lifetime} (h : Env.UpWf Γ Ω)
    (hinj : Function.Injective ρ) (hΓ : ∀ α ∈ Γ.lifetimes, ρ α = α)
    (htoBC : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      (v.rename ρ).toBC.lifetimes ⊆ v.toBC.lifetimes) :
    Env.UpWf Γ (Ω.rename ρ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_rename ρ Ω
  have hΓ_live : ∀ α ∈ Γ.live, ρ α = α := fun α hα => hΓ α (Finset.mem_union_left _ hα)
  refine ⟨fun c hc => ?_, fun c hc β hle x v hb hβ => ?_, fun β hβ c hc hr => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨List.mem_toFinset.mpr (hhid ▸ List.mem_map_of_mem (List.mem_toFinset.mp (h.1 c₀ hc₀).1)),
      ?_⟩
    change ρ c₀.longer ∈ Γ.live
    rw [hΓ_live c₀.longer (h.1 c₀ hc₀).2]
    exact (h.1 c₀ hc₀).2
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hcl : ρ c₀.longer = c₀.longer := hΓ_live c₀.longer (h.1 c₀ hc₀).2
    change LftLe Γ (some (ρ c₀.longer)) (some β) at hle
    rw [hcl] at hle
    rw [Env.bindings_rename_eq, List.mem_map] at hb
    obtain ⟨⟨b₁, v₁⟩, hb₁, hpe⟩ := hb
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    exact h.2.1 c₀ hc₀ β hle x v₁ hb₁ (htoBC x v₁ hb₁ hβ)
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hcl : ρ c₀.longer = c₀.longer := hΓ_live c₀.longer (h.1 c₀ hc₀).2
    change LftLe Γ (some β) (some (ρ c₀.longer))
    rw [hcl]
    have hreach_eq := Env.reach_map_injective hinj hhid hanc {β}
    rw [Finset.image_singleton, hΓ_live β hβ] at hreach_eq
    change ρ c₀.shorter ∈ (Ω.rename ρ).reach {β} at hr
    rw [hreach_eq] at hr
    obtain ⟨η, hη, hηeq⟩ := Finset.mem_image.mp hr
    obtain rfl := hinj hηeq
    exact h.2.2 β hβ c₀ hc₀ hη

/-! ### `Reorg-Fold`, `Reorg-Forget-MutableBorrow`, and `Reorg-Unfold` -/

/-- A lifetime in `H` that is not the longer endpoint of any nontrivial constraint of `Γ` has only
    itself and dead lifetimes below it in `Γ`. -/
private theorem lftLe_no_incoming {Γ : LftCtx} {H : Finset Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ H)
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ y, b = some y → y ∈ H → a = some y ∨ LftDead Γ a := by
  induction h with
  | refl heq => exact fun _ hy _ => .inl (heq.trans hy)
  | @assum u v hm =>
      intro y hy hyH
      cases hy
      by_cases huv : u = v
      · exact .inl (congrArg some huv)
      · exact absurd hyH (hc _ hm huv)
  | trans h₁ _ ih₁ ih₂ =>
      intro y hy hyH
      rcases ih₂ y hy hyH with hm | hd
      · exact ih₁ y hm hyH
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact fun _ _ _ => .inr hd

open Classical in
/-- If no nontrivial constraint of `Γ` enters `H`, then killing `H` removes exactly `H` from
    `Γ.live`. -/
theorem BC.LftCtx.mem_kill_live_of_no_incoming {Γ : LftCtx} {H : Finset Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ H) {x : Lifetime} :
    x ∈ (Γ.kill H).live ↔ x ∈ Γ.live ∧ x ∉ H := by
  constructor
  · intro hx
    obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
    exact ⟨hxl, fun hxH => hxn ⟨x, hxH, .reflOld rfl⟩⟩
  · rintro ⟨hxl, hxH⟩
    refine Finset.mem_filter.mpr ⟨hxl, ?_⟩
    rintro ⟨γ, hγH, hle⟩
    rcases lftLe_no_incoming hc hle γ rfl hγH with he | hd
    · cases he
      exact hxH hγH
    · exact BC.LftDead.not_live hd hxl

/-- A derivation in `Γ` from a live `x ∈ H` to `y ∉ H` must take a first nontrivial step
    `d = (x ≤ δ) ∈ Γ.constraints` with `δ ≠ x` and `Γ ⊢ δ ≤ y`. -/
private theorem lftLe_first_nontrivial {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x y, a = some x → b = some y → x ∈ Γ.live → x ≠ y →
    ∃ δ, (⟨x, δ⟩ : BC.LftConstraint) ∈ Γ.constraints ∧ δ ≠ x ∧ LftLe Γ (some δ) (some y) := by
  induction h with
  | refl heq =>
      intro x y hx hy _ hne
      rw [hx, hy] at heq
      cases heq
      exact absurd rfl hne
  | @assum u v hm =>
      intro x y hx hy _ hne
      cases hx
      cases hy
      exact ⟨v, hm, Ne.symm hne, .reflOld rfl⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      intro x y hx hy hxl hne
      obtain ⟨m, hm, _⟩ := h₁.live_right x hx hxl
      by_cases hxm : x = m
      · subst hxm
        exact ih₂ x y hm hy hxl hne
      · obtain ⟨δ, hδ, hδne, hδm⟩ := ih₁ x m hx hm hxl hxm
        exact ⟨δ, hδ, hδne, .trans hδm (hm ▸ hy ▸ h₂)⟩
  | deadLe hd =>
      intro x _ hx _ hxl _
      subst hx
      exact absurd hxl (BC.LftDead.not_live hd)

/-- `Reorg-Fold` preserves `Env.UpWf`, given the upward-target isolation hypothesis on the named
    bindings of `Ω'`. -/
theorem Env.UpWf.fold {Γ : LftCtx} {Ω Ω_w : Env} {γs : List Lifetime}
    (h : Env.UpWf Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hγl : γs.toFinset ⊆ Γ.live)
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset)
    (hupH : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs.toFinset)
    (hh_old : ∀ x ∈ Ω.hidden, x ∈ Ω_w.hidden)
    (hh_new : ∀ x ∈ γs, x ∈ Ω_w.hidden)
    (ha_eq : ∀ p, p ∈ Ω_w.anchors ↔ p ∈ Ω.anchors)
    (hnamed : ∀ c ∈ Ω.upConstraints ∪
        Γ.constraints.filter (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter),
      ∀ β, LftLe (Γ.kill γs.toFinset) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω_w.bindings → β ∉ v.toBC.lifetimes) :
    Env.UpWf (Γ.kill γs.toFinset)
      (Ω_w.withUp (Ω.upConstraints ∪
        Γ.constraints.filter (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter))) := by
  refine ⟨fun c hc' => ?_, fun c hc' β hle x v hb => hnamed c hc' β hle x v hb,
    fun β hβ c hc' hr => ?_⟩
  · simp only [Env.upConstraints_withUp, Finset.mem_union] at hc'
    rcases hc' with hΩ | hU
    · refine ⟨List.mem_toFinset.mpr (hh_old _ (List.mem_toFinset.mp (h.1 c hΩ).1)), ?_⟩
      exact (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr ⟨(h.1 c hΩ).2, hupH c hΩ⟩
    · obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hU
      refine ⟨List.mem_toFinset.mpr (hh_new _ (List.mem_toFinset.mp hcs)), ?_⟩
      exact (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr
        ⟨(Γ.liveValid c hcm).2, hc c hcm (Ne.symm hne)⟩
  · simp only [Env.upConstraints_withUp, Finset.mem_union] at hc'
    have hrΩ : c.shorter ∈ Ω.reach {β} :=
      Env.reach_mono_of_anchors (Finset.Subset.refl _) (fun p hp => (ha_eq p).mp hp) hr
    rcases hc' with hΩ | hU
    · have hβΓ : β ∈ Γ.live := (BC.LftCtx.mem_kill_live_of_no_incoming hc).mp hβ |>.1
      exact (h.2.2 β hβΓ c hΩ hrΩ).killSet_mono γs.toFinset
    · obtain ⟨_, hcs, _⟩ := Finset.mem_filter.mp hU
      have hsh_old : c.shorter ∈ Ω.hidden :=
        List.mem_toFinset.mp (Env.reach_subset_hidden Ω {β} hrΩ)
      exact absurd (hγl hcs) (hX c.shorter hsh_old)

/-- `LftCtx.extendConstraints` keeps `live` unchanged when every constraint's endpoints are live,
    and includes all original and added constraints. -/
theorem BC.LftCtx.extendConstraints_live {Γ : LftCtx} {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live) :
    (Γ.extendConstraints C).live = Γ.live := by
  unfold BC.LftCtx.extendConstraints
  rw [BC.LftCtx.extend_eq_killSet]
  have hpre : (Γ.extendPre [] (C.toList.map fun c => ⟨some c.shorter, some c.longer⟩)).live =
      Γ.live := by
    ext x
    simp [BC.LftCtx.mem_extendPre_live]
  have hk : Γ.extendKilled [] (C.toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp hc'
    have hcl : c.longer ∈
        (Γ.extendPre [] (C.toList.map fun c => ⟨some c.shorter, some c.longer⟩)).live := by
      rw [hpre]
      exact (hC c (Finset.mem_toList.mp hcC)).2
    exact BC.LftDead.not_live hd hcl
  rw [hk]
  ext x
  simp [BC.LftCtx.kill, hpre]

theorem BC.LftCtx.mem_extendConstraints {Γ : LftCtx} {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live) {c : BC.LftConstraint} :
    c ∈ (Γ.extendConstraints C).constraints ↔ c ∈ Γ.constraints ∨ c ∈ C := by
  unfold BC.LftCtx.extendConstraints
  rw [BC.LftCtx.extend_eq_killSet]
  have hpre_live :
      (Γ.extendPre [] (C.toList.map fun c => ⟨some c.shorter, some c.longer⟩)).live = Γ.live := by
    ext x
    simp [BC.LftCtx.mem_extendPre_live]
  have hk : Γ.extendKilled [] (C.toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp hc'
    have hdl : d.longer ∈
        (Γ.extendPre [] (C.toList.map fun c => ⟨some c.shorter, some c.longer⟩)).live := by
      rw [hpre_live]
      exact (hC d (Finset.mem_toList.mp hdC)).2
    exact BC.LftDead.not_live hd hdl
  rw [hk]
  simp only [BC.LftCtx.kill, Finset.mem_filter, Finset.notMem_empty, false_and, exists_false,
    not_false_eq_true, and_true]
  constructor
  · intro hc
    rcases BC.LftCtx.mem_extendPre_constraints hc with hΓ | ⟨⟨c', hc', hs, hl⟩, _⟩
    · exact .inl hΓ
    · obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp hc'
      have h1 := Option.some.inj hs
      have h2 := Option.some.inj hl
      cases c
      simp only at h1 h2
      subst h1 h2
      exact .inr (Finset.mem_toList.mp hdC)
  · rintro (hΓ | hC')
    · exact Finset.mem_union_left _ hΓ
    · exact BC.LftCtx.mem_extendPre_constraints_of
        (List.mem_map_of_mem (Finset.mem_toList.mpr hC')) rfl rfl
        (by rw [hpre_live]; exact (hC c hC').1) (by rw [hpre_live]; exact (hC c hC').2)

/-- `Reorg-Forget-MutableBorrow` preserves `Env.UpWf`, given the upward-target isolation hypothesis
    on the named bindings of `Ω'`. -/
theorem Env.UpWf.forgetMutBorrow {Γ : LftCtx} {Ω Ω_w : Env} {β : Lifetime} {H : Finset Lifetime}
    (h : Env.UpWf Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hHl : H ⊆ Γ.live) (hβl : β ∈ Γ.live) (hβH : β ∉ H)
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ H)
    (hupH : ∀ c ∈ Ω.upConstraints, c.longer ∉ H)
    (hh_old : ∀ x ∈ Ω.hidden, x ∈ Ω_w.hidden)
    (hh_new : ∀ x ∈ H, x ∈ Ω_w.hidden)
    (ha_new : ∀ p ∈ Ω_w.anchors, p ∈ Ω.anchors ∨ (p.1 = β ∧ p.2 ∈ H))
    (hnamed : ∀ c ∈ Ω.upConstraints ∪
        Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter),
      ∀ γ, LftLe ((Γ.kill H).extendConstraints
          ((Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter)).image
            fun c => ⟨β, c.longer⟩)) (some c.longer) (some γ) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω_w.bindings → γ ∉ v.toBC.lifetimes) :
    Env.UpWf ((Γ.kill H).extendConstraints
        ((Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter)).image
          fun c => ⟨β, c.longer⟩))
      (Ω_w.withUp (Ω.upConstraints ∪
        Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter))) := by
  let U := Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter)
  let C := U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint))
  have hβk : β ∈ (Γ.kill H).live := (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr ⟨hβl, hβH⟩
  have hCl : ∀ c ∈ C, c.shorter ∈ (Γ.kill H).live ∧ c.longer ∈ (Γ.kill H).live := by
    intro c hcC
    obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hcC
    obtain ⟨hdm, _, hne⟩ := Finset.mem_filter.mp hdU
    exact ⟨hβk, (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr
      ⟨(Γ.liveValid d hdm).2, hc d hdm (Ne.symm hne)⟩⟩
  have hlive' : ((Γ.kill H).extendConstraints C).live = (Γ.kill H).live :=
    BC.LftCtx.extendConstraints_live hCl
  have hsubC : (Γ.kill H).constraints ⊆ ((Γ.kill H).extendConstraints C).constraints := by
    intro d hd
    exact (BC.LftCtx.mem_extendConstraints hCl).mpr (.inl hd)
  refine ⟨fun c hc' => ?_, fun c hc' γ hle x v hb => hnamed c hc' γ hle x v hb,
    fun γ hγ c hc' hr => ?_⟩
  · simp only [Env.upConstraints_withUp, Finset.mem_union] at hc'
    rw [hlive']
    rcases hc' with hΩ | hU
    · exact ⟨List.mem_toFinset.mpr (hh_old _ (List.mem_toFinset.mp (h.1 c hΩ).1)),
        (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr ⟨(h.1 c hΩ).2, hupH c hΩ⟩⟩
    · obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hU
      exact ⟨List.mem_toFinset.mpr (hh_new _ hcs),
        (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr
          ⟨(Γ.liveValid c hcm).2, hc c hcm (Ne.symm hne)⟩⟩
  · simp only [Env.upConstraints_withUp, Finset.mem_union] at hc'
    rw [hlive'] at hγ
    have hγΓ : γ ∈ Γ.live := ((BC.LftCtx.mem_kill_live_of_no_incoming hc).mp hγ).1
    obtain ⟨γ', hγ', htrans⟩ := Env.mem_reach.mp hr
    rw [Finset.mem_singleton.mp hγ'] at htrans
    have hsplit : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω_w) a b →
        Relation.TransGen (Env.AnchorStep Ω) a b ∨
        (∃ x ∈ H, (a = β ∨ Relation.TransGen (Env.AnchorStep Ω) a β) ∧
          (b = x ∨ Relation.TransGen (Env.AnchorStep Ω) x b)) := by
      intro a b ht
      induction ht with
      | @single b' hs =>
          rcases ha_new _ hs.1 with hΩ | ⟨haβ, hxH⟩
          · exact .inl (.single (Env.anchorStep_iff.mpr hΩ))
          · exact .inr ⟨b', hxH, .inl haβ, .inl rfl⟩
      | @tail m b' _ hs ih =>
          rcases ha_new _ hs.1 with hΩ | ⟨hmβ, hxH⟩
          · rcases ih with hΩm | ⟨x, hxH, haβ, hxm⟩
            · exact .inl (.tail hΩm (Env.anchorStep_iff.mpr hΩ))
            · refine .inr ⟨x, hxH, haβ, .inr ?_⟩
              rcases hxm with rfl | hxm
              · exact .single (Env.anchorStep_iff.mpr hΩ)
              · exact .tail hxm (Env.anchorStep_iff.mpr hΩ)
          · rcases ih with hΩm | ⟨_, _, haβ, _⟩
            · exact .inr ⟨b', hxH, .inr (hmβ ▸ hΩm), .inl rfl⟩
            · exact .inr ⟨b', hxH, haβ, .inl rfl⟩
    have hno_Ω_to_β : ∀ a, ¬ Relation.TransGen (Env.AnchorStep Ω) a β := by
      intro a ht
      have hβh : β ∈ Ω.hidden := by
        cases ht with
        | single hs => exact hs.2
        | tail _ hs => exact hs.2
      exact hX β hβh hβl
    rcases hsplit htrans with hΩ | ⟨x, hxH, hγβ, hxc⟩
    · rcases hc' with hΩc | hUc
      · have hleΓ := h.2.2 γ hγΓ c hΩc (Env.mem_reach.mpr ⟨γ, Finset.mem_singleton_self γ, hΩ⟩)
        exact BC.LftLe.of_constraints_live hsubC (hleΓ.killSet_mono H) γ rfl hγ
      · obtain ⟨_, hcs, _⟩ := Finset.mem_filter.mp hUc
        have hsh_old : c.shorter ∈ Ω.hidden :=
          List.mem_toFinset.mp (Env.reach_subset_hidden Ω {γ}
            (Env.mem_reach.mpr ⟨γ, Finset.mem_singleton_self γ, hΩ⟩))
        exact absurd (hHl hcs) (hX c.shorter hsh_old)
    · have hγeq : γ = β := hγβ.elim id fun ht => absurd ht (hno_Ω_to_β γ)
      rw [hγeq]
      rcases hc' with hΩc | hUc
      · rcases hxc with hcx | hxc
        · exact absurd (hHl (hcx ▸ hxH)) (hX c.shorter (List.mem_toFinset.mp (h.1 c hΩc).1))
        · have hle_x : LftLe Γ (some x) (some c.longer) :=
            h.2.2 x (hHl hxH) c hΩc (Env.mem_reach.mpr ⟨x, Finset.mem_singleton_self x, hxc⟩)
          have hne_xc : x ≠ c.longer := fun he => hupH c hΩc (he ▸ hxH)
          obtain ⟨δ, hδm, hδne, hδc⟩ := lftLe_first_nontrivial hle_x x c.longer rfl rfl (hHl hxH) hne_xc
          have hdU : (⟨x, δ⟩ : BC.LftConstraint) ∈ U := Finset.mem_filter.mpr ⟨hδm, hxH, hδne⟩
          have hβδ : LftLe ((Γ.kill H).extendConstraints C) (some β) (some δ) :=
            .assum ((BC.LftCtx.mem_extendConstraints hCl).mpr (.inr (Finset.mem_image_of_mem _ hdU)))
          have hδk : δ ∈ (Γ.kill H).live :=
            (BC.LftCtx.mem_kill_live_of_no_incoming hc).mpr
              ⟨(Γ.liveValid _ hδm).2, hc _ hδm (Ne.symm hδne)⟩
          exact .trans hβδ (BC.LftLe.of_constraints_live hsubC (hδc.killSet_mono H) δ rfl hδk)
      · rcases hxc with hcx | hxc
        · exact .assum ((BC.LftCtx.mem_extendConstraints hCl).mpr
            (.inr (Finset.mem_image_of_mem _ hUc)))
        · obtain ⟨_, hcs, _⟩ := Finset.mem_filter.mp hUc
          have hsh_old : c.shorter ∈ Ω.hidden := by
            cases hxc with
            | single hs => exact hs.2
            | tail _ hs => exact hs.2
          exact absurd (hHl hcs) (hX c.shorter hsh_old)

/-- `extendUp Γ γs U` when every `c ∈ U` has `c.shorter ∈ γs` and `c.longer ∈ Γ.live` kills no
    lifetime and adds exactly `γs` to `live` and `U` to `constraints`. -/
theorem extendUp_live {Γ : LftCtx} {γs : List Lifetime} {U : Finset BC.LftConstraint}
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live) :
    (extendUp Γ γs U).live = Γ.live ∪ γs.toFinset := by
  unfold extendUp
  rw [BC.LftCtx.extend_eq_killSet]
  have hpre_live : (Γ.extendPre γs (U.toList.map fun c => ⟨some c.shorter, some c.longer⟩)).live =
      Γ.live ∪ γs.toFinset := rfl
  have hk : Γ.extendKilled γs (U.toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
    exact BC.LftDead.not_live hd
      (Finset.mem_union_left _ (hU d (Finset.mem_toList.mp hdU)).2)
  rw [hk]
  ext x
  simp [BC.LftCtx.kill, hpre_live]

theorem mem_extendUp_constraints {Γ : LftCtx} {γs : List Lifetime} {U : Finset BC.LftConstraint}
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live) {c : BC.LftConstraint} :
    c ∈ (extendUp Γ γs U).constraints ↔ c ∈ Γ.constraints ∨ c ∈ U := by
  unfold extendUp
  rw [BC.LftCtx.extend_eq_killSet]
  have hk : Γ.extendKilled γs (U.toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
    exact BC.LftDead.not_live hd
      (Finset.mem_union_left _ (hU d (Finset.mem_toList.mp hdU)).2)
  rw [hk]
  simp only [BC.LftCtx.kill, Finset.mem_filter, Finset.notMem_empty, false_and, exists_false,
    not_false_eq_true, and_true]
  constructor
  · intro hc
    rcases BC.LftCtx.mem_extendPre_constraints hc with hΓ | ⟨⟨c', hc', hs, hl⟩, _⟩
    · exact .inl hΓ
    · obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
      have h1 := Option.some.inj hs
      have h2 := Option.some.inj hl
      cases c
      simp only at h1 h2
      subst h1 h2
      exact .inr (Finset.mem_toList.mp hdU)
  · rintro (hΓ | hU')
    · exact Finset.mem_union_left _ hΓ
    · exact BC.LftCtx.mem_extendPre_constraints_of
        (List.mem_map_of_mem (Finset.mem_toList.mpr hU')) rfl rfl
        (Finset.mem_union_right _ (hU c hU').1) (Finset.mem_union_left _ (hU c hU').2)

/-- Any `BC.LftLe` derivation in `extendUp Γ γs U` starting from a lifetime of `Γ.live` stays in
    `Γ` when `γs` is disjoint from `Γ.live` and every `c ∈ U` has `c.shorter ∈ γs`. -/
theorem BC.LftLe.extendUp_of_live {Γ : LftCtx} {γs : List Lifetime} {U : Finset BC.LftConstraint}
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live)
    (hfresh : ∀ γ ∈ γs, γ ∉ Γ.live)
    {a b : Option Lifetime} (h : LftLe (extendUp Γ γs U) a b) :
    ∀ x, a = some x → x ∈ Γ.live → LftLe Γ a b := by
  induction h with
  | refl heq => exact fun _ _ _ => .reflOld heq
  | @assum u v hm =>
      intro x hx hxl
      cases hx
      rcases (mem_extendUp_constraints hU).mp hm with hΓ | hU'
      · exact .assum hΓ
      · exact absurd hxl (hfresh u (List.mem_toFinset.mp (hU _ hU').1))
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hxl
      have h₁Γ := ih₁ x hx hxl
      obtain ⟨y, hy, hyl⟩ := h₁Γ.live_right x hx hxl
      exact .trans h₁Γ (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hxl
      subst hx
      have hxl' : BC.LftLive (extendUp Γ γs U) x := by
        show x ∈ (extendUp Γ γs U).live
        rw [extendUp_live hU]
        exact Finset.mem_union_left _ hxl
      exact absurd hxl' (BC.LftDead.not_live hd)

/-- `Reorg-Unfold` preserves `Env.UpWf` when any remaining upward source reached from a revealed
    lifetime `γ ∈ γs` is derivably above `γ` in `extendUp Γ γs U` and the named bindings of `Ω_w`
    introduce no BC lifetime above remaining upward targets. -/
theorem Env.UpWf.unfold {Γ : LftCtx} {Ω_ρ Ω_w : Env} {γs : List Lifetime}
    (hρ : Env.UpWf Γ Ω_ρ)
    (hfresh : ∀ γ ∈ γs, γ ∉ Γ.live)
    (hh_rem : ∀ c ∈ Ω_ρ.upConstraints, c.shorter ∉ γs.toFinset → c.shorter ∈ Ω_w.hidden)
    (ha_sub : ∀ p ∈ Ω_w.anchors, p ∈ Ω_ρ.anchors)
    (hnamed : ∀ c ∈ Ω_ρ.upConstraints \
        (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset),
      ∀ β, LftLe Γ (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω_w.bindings → β ∉ v.toBC.lifetimes)
    (hreach_γ : ∀ γ ∈ γs, ∀ c ∈ Ω_ρ.upConstraints \
        (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset),
      c.shorter ∈ Ω_w.reach {γ} →
      LftLe (extendUp Γ γs (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))
        (some γ) (some c.longer)) :
    Env.UpWf (extendUp Γ γs (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))
      (Ω_w.withUp (Ω_ρ.upConstraints \
        (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))) := by
  let U := Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
  have hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hcρ, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hρ.1 c hcρ).2⟩
  have hlive' := extendUp_live hU
  have hsubC : Γ.constraints ⊆ (extendUp Γ γs U).constraints :=
    fun d hd => (mem_extendUp_constraints hU).mpr (.inl hd)
  refine ⟨fun c hc => ?_, fun c hc β hle x v hb => ?_, fun β hβ c hc hr => ?_⟩
  · simp only [Env.upConstraints_withUp, Finset.mem_sdiff, Finset.mem_filter] at hc
    refine ⟨List.mem_toFinset.mpr (hh_rem c hc.1 fun hcs => hc.2 ⟨hc.1, hcs⟩), ?_⟩
    rw [hlive']
    exact Finset.mem_union_left _ (hρ.1 c hc.1).2
  · simp only [Env.upConstraints_withUp] at hc
    have hcl : c.longer ∈ Γ.live := (hρ.1 c (Finset.mem_sdiff.mp hc).1).2
    have hleΓ := BC.LftLe.extendUp_of_live hU hfresh hle c.longer rfl hcl
    exact hnamed c hc β hleΓ x v hb
  · rw [hlive', Finset.mem_union, List.mem_toFinset] at hβ
    simp only [Env.upConstraints_withUp] at hc
    rcases hβ with hβΓ | hβγ
    · have hrρ : c.shorter ∈ Ω_ρ.reach {β} :=
        Env.reach_mono_of_anchors (Finset.Subset.refl _) ha_sub hr
      exact BC.LftLe.of_constraints_live hsubC (hρ.2.2 β hβΓ c (Finset.mem_sdiff.mp hc).1 hrρ)
        β rfl hβΓ
    · exact hreach_γ β hβγ c hc hr

end BorrowCheck.LLBCA

end
