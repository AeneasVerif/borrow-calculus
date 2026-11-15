module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndLandShape

@[expose] public section

/-! # P3D across the End phase (proof layer)

Round 45 (`reports/bc3-w1-r45.md`): split from `TrackedUncrossableDOpen.lean`, so that the
End-phase transports sit upstream of the End's caller (`MetadataChoice.lean`): the binding-
relation and whole-value-map transports, the shared-loan insertions and removals (the
dead-hidden cleanup), the metadata End and the phase lemma `Env.P3D.endPhase`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Proof-only (round m7, K-KIT soft twins): **the soft half of a landing pull-back**: a soft
    landing subject of `v'` (`Value.SoftLoanAt`) is landed, or is the image through `f` of a
    landing subject of `v` whose landing carries over (the soft twin of `Value.P3DBackTuD`'s
    landing conjunct). -/
def Value.P3DSoftBackTuD (D : BC.DeclCtx) (f : Lifetime → Lifetime) (v v' : Value) : Prop :=
  ∀ (E E' : Env), Env.ChainMapTuD f E E' → ∀ (P : PathElems) (α₀ : Lifetime),
    v'.SoftLoanAt P α₀ → v'.LandedAt D E' P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
      v.LandSubjectAt P₀ α₀' ∧ α₀ = f α₀' ∧ (v.LandedAt D E P₀ α₀' → v'.LandedAt D E' P α₀)

/-- Soft pull-backs at the identity compose, the first step pulling back hard subjects too. -/
theorem Value.P3DSoftBackTuD.trans_tuD {a b c : Value} (h₁ : Value.P3DBackTuD D id a b)
    (h₁s : Value.P3DSoftBackTuD D id a b) (h₂s : Value.P3DSoftBackTuD D id b c) :
    Value.P3DSoftBackTuD D id a c := by
  intro E E' hC P α₀ hs
  rcases h₂s E E' hC P α₀ hs with hL | ⟨P₁, α₁, hl₁, hα₁, hlift₁⟩
  · exact .inl hL
  · have h₁' : b.LandedAt D E P₁ α₁ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        a.LandSubjectAt P₀ α₀' ∧ α₁ = id α₀' ∧ (a.LandedAt D E P₀ α₀' → b.LandedAt D E P₁ α₁) := by
      rcases hl₁ with hh | hs₁
      · rcases h₁.2 E E (fun _ _ h => h) P₁ α₁ hh with hL | ⟨P₀, α₀', hl₀, hα, hlift⟩
        · exact .inl hL
        · exact .inr ⟨P₀, α₀', .inl hl₀, hα, hlift⟩
      · exact h₁s E E (fun _ _ h => h) P₁ α₁ hs₁
    rcases h₁' with hL₁ | ⟨P₀, α₀', hl₀, hα₀, hlift₀⟩
    · exact .inl (hlift₁ hL₁)
    · exact .inr ⟨P₀, α₀', hl₀, hα₁.trans hα₀, fun hL => hlift₁ (hlift₀ hL)⟩

/-- **P3D across a pointwise binding relation** keeping the frame shape and the binders, whose
    related values pull back (`hR`), for families whose trackedness pulls back through `f` (`htr`,
    `hΦ`) and whose anchor chains `f` carries at every depth (`hC`). -/
theorem Env.P3D.of_bindingsRel_tuD {L L' Φ Φ' : Nat → Finset Lifetime} {Ω Ω' : Env}
    {R : Value → Value → Prop} {f : Lifetime → Lifetime} (h : Env.P3D D L Φ Ω)
    (hfr : Ω.frames = Ω'.frames)
    (hrel : List.Forall₂ (fun p p' : Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hR : ∀ v v', R v v' → Value.P3DBackTuD D f v v')
    (htr : ∀ k a, f a ∈ L' k → f a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k)
    (hΦ : ∀ k a, f a ∉ Φ' k → a ∉ Φ k)
    (hC : ∀ k, Env.ChainMapTuD f (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω'))
    (hRs : ∀ v v', R v v' → Value.P3DSoftBackTuD D f v v' :=
      fun _ _ _ _ _ _ _ _ hs => .inl (Env.P3DTransportOpen.residue_TODO (.softTransport hs))) :
    Env.P3D D L' Φ' Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d hfr
  refine ⟨h.1.of_pointwise hoff ?_, h.2.of_pointwise hoff ?_⟩
  · intro k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hcr
    obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
    simp only at hb₀
    subst hb₀
    obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hr₀, rfl, hα, hcr₀⟩ :=
      (hR _ _ hRv).1 S ℓ α₀ α τ_p_0 τ_p w hr hcr
    refine ⟨v, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hsrc, hr₀, ?_, hcr₀⟩
    rcases htr with ⟨hl, hn⟩ | ⟨a, rfl, hl, hn⟩
    · exact .inl (htr k α₀' hl hn)
    · rcases hα with hα | hα
      · cases α' with
        | none => cases hα
        | some a' =>
            simp only [Option.map_some, Option.some.injEq] at hα
            subst hα
            exact .inr ⟨a', rfl, htr k a' hl hn⟩
      · cases hα
  · intro k j x v' _ hb P α₀ hl hn
    obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
    simp only at hb₀
    subst hb₀
    rcases hl with hl | hs
    · rcases (hR _ _ hRv).2 _ _ (hC 0) P α₀ hl with hL | ⟨P₀, α₀', hl₀, rfl, hlift⟩
      · exact .inl hL
      · exact .inr ⟨v, P₀, α₀', hsrc, .inl hl₀, hΦ k α₀' hn, hlift⟩
    · rcases hRs _ _ hRv _ _ (hC 0) P α₀ hs with hL | ⟨P₀, α₀', hl₀, rfl, hlift⟩
      · exact .inl hL
      · exact .inr ⟨v, P₀, α₀', hsrc, hl₀, hΦ k α₀' hn, hlift⟩

/-! ### Whole-environment maps -/

/-- Proof-only: the environment with `f` applied to the value of every binding. -/
def Env.mapValuesTuD (f : Value → Value) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b (f v)
    | .frame => .frame⟩

/-- A value map keeps the frame shape. -/
theorem Env.mapValuesTuD_frames (f : Value → Value) (Ω : Env) :
    (Ω.mapValuesTuD f).frames = Ω.frames :=
  Env.frames_map _ (fun b v => ⟨b, f v, rfl⟩) rfl Ω

/-- A value map relates the bindings pointwise. -/
theorem Env.mapValuesTuD_forall₂ (f : Value → Value) (Ω : Env) :
    List.Forall₂ (fun p p' : Binder × Value => p.1 = p'.1 ∧ p'.2 = f p.2)
      Ω.bindings (Ω.mapValuesTuD f).bindings := by
  obtain ⟨es⟩ := Ω
  induction es with
  | nil => exact .nil
  | cons e es ih =>
      cases e with
      | binding b v =>
          exact .cons ⟨rfl, rfl⟩ ih
      | frame => exact ih

/-- **P3D across a value map of every binding** whose values pull back (`hb`), carrying the anchor
    chains (`hC`). -/
theorem Env.P3D.mapValues_tuD {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    {f : Value → Value} {g : Lifetime → Lifetime} (h : Env.P3D D L Φ Ω)
    (hb : ∀ v, Value.P3DBackTuD D g v (f v))
    (htr : ∀ k a, g a ∈ L' k → g a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k)
    (hΦ : ∀ k a, g a ∉ Φ' k → a ∉ Φ k)
    (hC : ∀ k, Env.ChainMapTuD g (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.mapValuesTuD f)))
    (hbs : ∀ v, Value.P3DSoftBackTuD D g v (f v) :=
      fun _ _ _ _ _ _ hs => .inl (Env.P3DTransportOpen.residue_TODO (.softTransport hs))) :
    Env.P3D D L' Φ' (Ω.mapValuesTuD f) :=
  h.of_bindingsRel_tuD (R := fun v v' => v' = f v) (Env.mapValuesTuD_frames f Ω).symm
    ((Env.mapValuesTuD_forall₂ f Ω).imp fun _ _ h => h) (fun v _ he => he ▸ hb v) htr hΦ hC
    (fun v _ he => he ▸ hbs v)

/-! ### Pull-backs -/

/-- Pull-backs at the identity compose. -/
theorem Value.P3DBackTuD.trans_tuD {a b c : Value} (h₁ : Value.P3DBackTuD D id a b)
    (h₂ : Value.P3DBackTuD D id b c) : Value.P3DBackTuD D id a c := by
  refine ⟨fun S ℓ α₀ α τ_p_0 τ_p w hr hcr => ?_, fun E E' hC P α₀ hl => ?_⟩
  · obtain ⟨S₁, ℓ₁, α₀₁, α₁, τ₁, τ₂, w₁, hr₁, hα₀₁, hα₁, hcr₁⟩ := h₂.1 S ℓ α₀ α τ_p_0 τ_p w hr hcr
    obtain ⟨S₀, ℓ₀, α₀₀, α₀', σ₁, σ₂, w₀, hr₀, hα₀₀, hα₀', hcr₀⟩ :=
      h₁.1 S₁ ℓ₁ α₀₁ α₁ τ₁ τ₂ w₁ hr₁ hcr₁
    refine ⟨S₀, ℓ₀, α₀₀, α₀', σ₁, σ₂, w₀, hr₀, hα₀₁.trans hα₀₀, ?_, hcr₀⟩
    rw [Option.map_id] at hα₁ hα₀' ⊢
    rcases hα₁ with rfl | rfl
    · exact hα₀'
    · exact .inr rfl
  · rcases h₂.2 E E' hC P α₀ hl with hL | ⟨P₁, α₁, hl₁, hα₁, hlift₁⟩
    · exact .inl hL
    · rcases h₁.2 E E (fun _ _ h => h) P₁ α₁ hl₁ with hL₁ | ⟨P₀, α₀', hl₀, hα₀, hlift₀⟩
      · exact .inl (hlift₁ hL₁)
      · exact .inr ⟨P₀, α₀', hl₀, hα₁.trans hα₀, fun hL => hlift₁ (hlift₀ hL)⟩

/-- Every value pulls back to itself. -/
theorem Value.P3DBackTuD.refl_tuD (v : Value) : Value.P3DBackTuD D id v v :=
  ⟨fun S ℓ α₀ α τ_p_0 τ_p w hm hcr => ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, hm, rfl, .inl (by simp), hcr⟩,
    fun _ _ hC P α₀ hl => .inr ⟨P, α₀, hl, rfl, fun hL => hL.of_chain_kst (hC α₀)⟩⟩

/-- **`big`, a shared loan node inserted in `small`, pulls back to `small`** (E2, the edge below
    an activated reserved loan: `m` a loan node folded spines pass, or without a child). -/
theorem Value.P3DBackTuD.of_slIns_tuD {x x' m : Value} {W : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x')
    (hE2 : ∀ Z, W = Z ++ [.loan] → (∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) →
      m.FoldedSpineAlong [.loan] ∨ ∀ e, m.childAt e = none) :
    Value.P3DBackTuD D id x x' := by
  refine ⟨fun S' ℓ' α₀ α' τ_p_0 τ_p w' hm hcr => ?_, fun _ _ hC P' α₀ hl => ?_⟩
  · obtain ⟨S, w, hm₀, hcr₀, -⟩ := Value.CrossableD.slBack_tuD hr hw hm hcr hE2
    exact ⟨S, ℓ', α₀, α', τ_p_0, τ_p, w, hm₀, rfl, .inl (by simp), hcr₀⟩
  · obtain ⟨P, hP, hl₀⟩ := Value.HardLoanAt.slBack_tuD hr hw hl
    exact .inr ⟨P, α₀, hl₀, rfl, fun hL => (hL.slFwd_tuD hr hw hP).of_chain_kst (hC α₀)⟩

/-- **`small`, a shared loan node removed from `big`, pulls back to `big`** (E1: `m` without a
    conditional child; E3: `m` not a live reservation; E2: the removed node not the child of an
    activated reserved loan). -/
theorem Value.P3DBackTuD.of_slRemove_tuD {x x' m : Value} {W : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x')
    (hE1 : m.childAt .ifThenElse = none ∧ ¬ m.IsLiveRes)
    (hE2 : ∀ Z, W = Z ++ [.loan] → ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
    Value.P3DBackTuD D id x' x := by
  refine ⟨fun S ℓ' α₀ α' τ_p_0 τ_p w hm hcr => ?_, fun _ _ hC P α₀ hl => ?_⟩
  · obtain ⟨S', w', hm', hcr'⟩ := Value.CrossableD.slFwd_tuD hr hw hm hcr hE1 hE2
    exact ⟨S', ℓ', α₀, α', τ_p_0, τ_p, w', hm', rfl, .inl (by simp), hcr'⟩
  · obtain ⟨P', hP, hl'⟩ := Value.HardLoanAt.slFwd_tuD hr hw hl
    obtain ⟨n', hn', -⟩ := hl'.split_tuD
    exact .inr ⟨P', α₀, hl', rfl, fun hL => (hL.slBack_tuD hr hw hP hE1
      (fun e Y he => Read.slStep_tuD hw (he ▸ hn')) hE2).of_chain_kst (hC α₀)⟩

/-- **A landing subject of `big` (a shared loan node inserted in `small`) is one of `small`** at
    the corresponding path (the soft twin of `Value.HardLoanAt.slBack_tuD`, round m8). -/
theorem Value.LandSubjectAt.slBack_tuD {x x' m : Value} {W P' : PathElems} {α₀ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x'.LandSubjectAt P' α₀) :
    ∃ P, PathElems.ShiftTuD W P P' ∧ x.LandSubjectAt P α₀ := by
  rcases h with h | h
  · obtain ⟨P, hP, h₀⟩ := Value.HardLoanAt.slBack_tuD hr hw h
    exact ⟨P, hP, .inl h₀⟩
  · obtain ⟨n', hn', hs⟩ := Value.softLoanAt_iff.mp h
    have hne : P' ≠ W := by
      rintro rfl
      obtain rfl := Read.det hn' hw.readback
      simp [Value.SoftNode] at hs
    obtain ⟨P, hP⟩ := Read.slExists_tuD hw hn'
    obtain ⟨n, hn, hk⟩ := Read.slBack_tuD hr hw hn' hP hne
    refine ⟨P, hP, .inr (Value.softLoanAt_iff.mpr ⟨n, hn, ?_⟩)⟩
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact hs
    · exact hs.fwd_tuD hwZ hZ

/-- **A landing subject of `small` is one of `big`** (a shared loan node inserted) at the
    corresponding path (the soft twin of `Value.HardLoanAt.slFwd_tuD`, round m8). -/
theorem Value.LandSubjectAt.slFwd_tuD {x x' m : Value} {W P : PathElems} {α₀ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.LandSubjectAt P α₀) :
    ∃ P', PathElems.ShiftTuD W P P' ∧ x'.LandSubjectAt P' α₀ := by
  rcases h with h | h
  · obtain ⟨P', hP, h'⟩ := Value.HardLoanAt.slFwd_tuD hr hw h
    exact ⟨P', hP, .inl h'⟩
  · obtain ⟨P', hP, hc⟩ := PathElems.ShiftTuD.exists_tuD W P
    obtain ⟨n, hn, hs⟩ := Value.softLoanAt_iff.mp h
    obtain ⟨n', hn', hk⟩ := Read.slFwd_tuD hr hw hn hP fun he he' => by
      obtain ⟨Y, hY, rfl⟩ := hc (he ▸ List.prefix_refl W)
      simp at he'
    refine ⟨P', hP, .inr (Value.softLoanAt_iff.mpr ⟨n', hn', ?_⟩)⟩
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact hs
    · exact hs.fwd_tuD hwZ hZ

/-- **`big`, a shared loan node inserted in `small`, pulls back softly to `small`.** -/
theorem Value.P3DSoftBackTuD.of_slIns_tuD {x x' m : Value} {W : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') : Value.P3DSoftBackTuD D id x x' := by
  intro _ _ hC P' α₀ hs
  obtain ⟨P, hP, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hr hw (.inr hs)
  exact .inr ⟨P, α₀, hl₀, rfl, fun hL => (hL.slFwd_tuD hr hw hP).of_chain_kst (hC α₀)⟩

/-- **`small`, a shared loan node removed from `big`, pulls back softly to `big`** (E1, E2 as
    `Value.P3DBackTuD.of_slRemove_tuD`). -/
theorem Value.P3DSoftBackTuD.of_slRemove_tuD {x x' m : Value} {W : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x')
    (hE1 : m.childAt .ifThenElse = none ∧ ¬ m.IsLiveRes)
    (hE2 : ∀ Z, W = Z ++ [.loan] → ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
    Value.P3DSoftBackTuD D id x' x := by
  intro _ _ hC P α₀ hs
  obtain ⟨P', hP, hl'⟩ := Value.LandSubjectAt.slFwd_tuD hr hw (.inr hs)
  obtain ⟨n', hn', -⟩ := hl'.split_tuD
  exact .inr ⟨P', α₀, hl', rfl, fun hL => (hL.slBack_tuD hr hw hP hE1
    (fun e Y he => Read.slStep_tuD hw (he ▸ hn')) hE2).of_chain_kst (hC α₀)⟩

/-- **A removal of one shared loan node pulls back softly**, at its edges (`slRemoveEdge`'s
    configurations) through the soft-arm residue. -/
theorem Value.P3DSoftBackTuD.of_slRemoveTuD {big small : Value} (h : Value.SlRemoveTuD big small) :
    Value.P3DSoftBackTuD D id big small := by
  obtain ⟨W, m, vis, ℓ, α, hr, hw⟩ := h
  by_cases hE : (m.childAt .ifThenElse = none ∧ ¬ m.IsLiveRes) ∧ ∀ Z, W = Z ++ [.loan] →
      ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), Read small Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)
  · exact Value.P3DSoftBackTuD.of_slRemove_tuD hr hw hE.1 hE.2
  · exact fun _ _ _ _ _ hs => .inl (Env.P3DTransportOpen.residue_TODO (.softTransport hs))

/-- **A removal of one shared loan node pulls back**, at its edges through the open
    obligations. -/
theorem Value.P3DBackTuD.of_slRemoveTuD {big small : Value} (h : Value.SlRemoveTuD big small) :
    Value.P3DBackTuD D id big small := by
  obtain ⟨W, m, vis, ℓ, α, hr, hw⟩ := h
  by_cases hE : (m.childAt .ifThenElse = none ∧ ¬ m.IsLiveRes) ∧ ∀ Z, W = Z ++ [.loan] →
      ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), Read small Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)
  · exact Value.P3DBackTuD.of_slRemove_tuD hr hw hE.1 hE.2
  · refine Env.P3DTransportOpen.residue_TODO (.slRemoveEdge hr hw ?_)
    by_cases h₁ : m.childAt .ifThenElse = none
    · by_cases h₃ : m.IsLiveRes
      · exact .inr (.inl h₃)
      · push Not at hE
        obtain ⟨Z, hZ, hA⟩ := hE ⟨h₁, h₃⟩
        exact .inr (.inr ⟨Z, hZ, hA⟩)
    · exact .inl h₁

/-- **Removals of shared loan nodes pull back.** -/
theorem Value.P3DBackTuD.of_slRemove_rtg_tuD {a b : Value}
    (h : Relation.ReflTransGen Value.SlRemoveTuD a b) : Value.P3DBackTuD D id a b := by
  induction h with
  | refl => exact Value.P3DBackTuD.refl_tuD a
  | tail _ hs ih => exact ih.trans_tuD (Value.P3DBackTuD.of_slRemoveTuD hs)

/-- **The dead-hidden cleanup pulls back.** -/
theorem Value.P3DBackTuD.of_dropDeadHidden_tuD (v : Value) :
    Value.P3DBackTuD D id v v.dropDeadHidden :=
  Value.P3DBackTuD.of_slRemove_rtg_tuD (Value.dropDeadHidden_chain_tuD v)

/-- **Removals of shared loan nodes pull back softly.** -/
theorem Value.P3DSoftBackTuD.of_slRemove_rtg_tuD {a b : Value}
    (h : Relation.ReflTransGen Value.SlRemoveTuD a b) : Value.P3DSoftBackTuD D id a b := by
  induction h with
  | refl =>
      intro _ _ hC P α₀ hs
      exact .inr ⟨P, α₀, .inr hs, rfl, fun hL => hL.of_chain_kst (hC α₀)⟩
  | tail hab hs ih =>
      exact Value.P3DSoftBackTuD.trans_tuD (Value.P3DBackTuD.of_slRemove_rtg_tuD hab) ih
        (Value.P3DSoftBackTuD.of_slRemoveTuD hs)

/-- **The dead-hidden cleanup pulls back softly.** -/
theorem Value.P3DSoftBackTuD.of_dropDeadHidden_tuD (v : Value) :
    Value.P3DSoftBackTuD D id v v.dropDeadHidden :=
  Value.P3DSoftBackTuD.of_slRemove_rtg_tuD (Value.dropDeadHidden_chain_tuD v)

/-- The outer frames of the cleanup are the cleanup of the outer frames. -/
theorem Env.outFrames_dropDeadHidden_tuD (Ω : Env) :
    Ω.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simp [Env.dropDeadHidden, Env.outFrames]
          | binding b v => simpa [Env.dropDeadHidden, Env.outFrames] using ih

/-- **The cleanup keeps the anchor chains at every depth.** -/
theorem Env.chainSub_dropDeadHidden_tuD (Ω : Env) (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω.dropDeadHidden) := by
  have he : Env.outFrames^[k] Ω.dropDeadHidden = (Env.outFrames^[k] Ω).dropDeadHidden := by
    induction k generalizing Ω with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Env.outFrames_dropDeadHidden_tuD, ih]
  rw [he]
  refine Env.ChainSubTuD.of_perm (fun a => by rw [Env.hidden_dropDeadHidden]) fun q => ?_
  simp only [Env.anchors, Env.folds_dropDeadHidden]

/-! ### The transports -/

/-- **P3D across the metadata End** (`Env.EndLifetimes`; twin of
    `Env.TrackedUncrossable.endLifetimes`): the landing half by w3's END-KIT
    (`Value.EndLifetimes.p3DBack_landing`), the crossing half through the open obligation
    `Env.P3DTransportOpen.endLifetimes`. -/
theorem Env.P3D.endLifetimes {L Φ : Nat → Finset Lifetime} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.P3D D L Φ Ω) (hE : Env.EndLifetimes D Γ Ω Ω')
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω')) :
    Env.P3D D L Φ Ω' :=
  h.of_bindingsRel_tuD (R := Value.EndLifetimes D (Env.hctx Γ Ω)) (f := id) hE.1 hE.2
    (fun _ _ hR => ⟨Env.P3DTransportOpen.residue_TODO (.endLifetimes hR), hR.p3DBack_landing⟩)
    (fun _ _ ha hn => ⟨ha, hn⟩) (fun _ _ hn => hn) hC

/-- **P3D across the dead-hidden cleanup** (twin of `Env.TrackedUncrossable.dropDeadHidden`). -/
theorem Env.P3D.dropDeadHidden {L Φ : Nat → Finset Lifetime} {Ω : Env} (h : Env.P3D D L Φ Ω) :
    Env.P3D D L Φ Ω.dropDeadHidden :=
  h.mapValues_tuD (f := Value.dropDeadHidden) (g := id) Value.P3DBackTuD.of_dropDeadHidden_tuD
    (fun _ _ ha hn => ⟨ha, hn⟩) (fun _ _ hn => hn) (Env.chainSub_dropDeadHidden_tuD Ω)
    Value.P3DSoftBackTuD.of_dropDeadHidden_tuD

/-! ### The End phase -/

/-- **P3D across the ending of the hard shared borrows** (`ShrEnvEnd`: kills of shared borrows). -/
theorem Env.P3D.shrEnvEnd {L Φ : Nat → Finset Lifetime} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.P3D D L Φ Ω) (hs : ShrEnvEnd Γ Ω Ω') : Env.P3D D L Φ Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hst ih =>
      cases hst with
      | kill hr _ hw =>
          exact ih.envWrite_kill_tuD hw
            (fun e hs => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
            (Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl)

/-- **P3D at the start of the post-phase wrap walk** (design R27.36 §2.6, the restatement of
    `Env.TrackedUncrossable.endPhase`): P3D at the End's entry (`hP3`, threaded by E1; replaces
    part (i) of `Env.TrackedUncrossable.endPhase_TODO`), carried across the ending of the hard
    shared borrows, the runtime cleanup (its give-backs are the premise `hgb`: w3's
    `Env.P3D.giveBack`, replacing part (ii)), the metadata End and the dead-hidden cleanup. The
    steps after the hard shared borrows keep the anchor chains (`hCc`, `hCm`: the premises
    of the hiding-chain disjunct of `Value.LandedAt`). -/
theorem Env.P3D.endPhase {Δ : TyVarCtx} {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hP3 : Env.P3D D L Φ Ω)
    (hgb : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.P3D D L Φ a → Env.P3D D L Φ b)
    (hCc : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      ∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b))
    (hCm : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω_f) (Env.outFrames^[k] Ω')) :
    Env.P3D D L Φ Ω'.dropDeadHidden := by
  have hs : Env.P3D D L Φ (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    hP3.shrEnvEnd (Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
      (fun _ hα => BC.LftDead.dead rfl hα) Ω)
  exact (((hchecked.p3D hgb hCc hs).endLifetimes hmetadata hCm).dropDeadHidden)

end BorrowCheck.LLBCA

end
