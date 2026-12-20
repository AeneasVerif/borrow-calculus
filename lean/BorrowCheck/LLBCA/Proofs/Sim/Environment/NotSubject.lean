module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport

/-!
# F-7: revealable positions are pinnable, so L7.2 leaves no hidden-class subject there

Proof-only (`reports/bc3-hcs-design-v17.md` §3 preamble, F-7; §4 lemma 4). A revealable path
enters none of `Value.PinBlocks`' blockers; the folds it enters that hide `α₀` or a lifetime of
`chain(α₀)` are exactly the exemption of `frozen_kill_steps`, and constructed ADT values hide
nothing (local well-formedness). So a revealable (or IFNH) non-exempt position is pinnable, and
under L7.2 (`Env.HiddenPinned2`) a mutable borrow there with a hidden initial lifetime has it
protected: it is not a subject of the hidden class.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Every constructed ADT value read in `v` hides nothing (local well-formedness of ADT values). -/
def Value.ConsHidesNothing (v : Value) : Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v P (.adt T n true αs τs vs ηs ζ φ) → ηs = []

/-- A well-formed value's constructed ADT values hide nothing. -/
theorem Value.WellFormed.consHidesNothing {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α ad) : v.ConsHidesNothing := by
  intro P T n αs τs vs ηs ζ φ hr
  obtain ⟨_, hw⟩ := hwf.read hr hD
  obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := hw
  exact (hcons rfl).1

/-- The constructed ADT values of a well-formed environment hide nothing. -/
theorem Env.WellFormedAndLive.consHidesNothing {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {ad : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) :
    ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing := fun b v hm =>
  (hwf.bindingsWf (b, v) hm).consHidesNothing hwf.declsWf

/-- **F-7, revealable form.** A revealable position that is not inside a folded value hiding
    `α₀` or a lifetime of `chain(α₀)` is pinnable for `α₀`. -/
theorem Env.RevealablePath.pinnable_of_not_exempt {Ω : Env} {π : Path} {α₀ : Lifetime}
    (hcons : ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing)
    (hrv : Ω.RevealablePath π) (hex : ¬ Ω.InsideFoldedHidingChain π α₀) :
    Ω.PinnablePath α₀ π := by
  obtain ⟨x, v, hget, hrev⟩ := hrv
  refine ⟨x, v, hget, fun P₁ e P₂ w hπ hrd hblk => ?_⟩
  rw [hπ] at hrev
  obtain ⟨c, hc, -⟩ := Value.revealableAlong_cons.mp ((hrd.revealableAlong_append _).mp hrev).2
  cases w with
  | adt T n cons αs τs vs ηs ζ φ =>
      obtain ⟨η, hη, hH⟩ := hblk
      simp only [Value.ownHidden, Value.foldInfo] at hη
      cases cons with
      | true =>
          rw [hcons _ v (List.mem_of_getElem? hget) P₁ T n αs τs vs ηs ζ φ hrd] at hη
          simp at hη
      | false =>
          refine hex ⟨⟨π.pos, P₁⟩, e, P₂, T, n, αs, τs, vs, ηs, ζ, φ, rfl, hπ,
            .base (by simp [Env.lookup, hget]) hrd, ?_⟩
          rcases hH with rfl | hc
          · exact .inl hη
          · exact .inr ⟨η, hη, hc⟩
  | resLoan res =>
      cases res with
      | true =>
          obtain ⟨η, hη, -⟩ := hblk
          simp [Value.ownHidden, Value.foldInfo] at hη
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hc
  | bot | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan | deadMutBorrow
  | deadShrBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hc
  | _ =>
      obtain ⟨η, hη, -⟩ := hblk
      simp [Value.ownHidden, Value.foldInfo] at hη

/-- An IFNH position is revealable. -/
theorem Env.InsideFoldedNotHiding.revealablePath {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedNotHiding π α₀) : Ω.RevealablePath π := by
  obtain ⟨x, v, hget, Q, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvQ, hrQ, -, hk, hvS⟩ :=
    Env.insideFoldedNotHiding_iff_along.mp h
  refine ⟨x, v, hget, ?_⟩
  rw [hP, (hrQ.revealableAlong_append _)]
  exact ⟨hvQ.revealable, Value.revealableAlong_cons.mpr ⟨υ, by
    simpa [Value.revealableChildAt, Value.upToFoldedChildAt] using hk, hvS.revealable⟩⟩

/-- **F-7, IFNH form.** -/
theorem Env.InsideFoldedNotHiding.pinnable_of_not_exempt {Ω : Env} {π : Path} {α₀ : Lifetime}
    (hcons : ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing)
    (h : Ω.InsideFoldedNotHiding π α₀) (hex : ¬ Ω.InsideFoldedHidingChain π α₀) :
    Ω.PinnablePath α₀ π :=
  h.revealablePath.pinnable_of_not_exempt hcons hex

/-- **L7.2 leaves no hidden-class subject at a pinnable position.** -/
theorem Env.HiddenPinned2.not_subject {Γ : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2 Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hp : Ω.PinnablePath α₀ π) :
    α₀ ∉ Ω.hidden.toFinset \ Env.prot Γ Ω := fun hm => by
  obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hm
  exact hnp (h π ℓ α₀ α τ_p_0 τ_p w hr hp (List.mem_toFinset.mp hh))

/-- **(R) is vacuous under L7.2** (`bc3-migrate-P3.md` Round 55; the `hR` of
    `Env.FrozenKillStepsV2.of_v1`, `Env.RetargetRevealLive`): a hidden, unprotected initial
    lifetime at a revealable, non-exempt position is pinnable (F-7), so L7.2 protects it. -/
theorem Env.HiddenPinned2.revealLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HiddenPinned2 Γ Ω) (hcons : ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      Ω.RevealablePath π_b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p :=
  fun _ _ _ _ _ _ _ hr _ hsub hex hrv =>
    absurd hsub (h.not_subject hr (hrv.pinnable_of_not_exempt hcons hex))

/-- **Above a hidden lifetime, `Γ^Ω` orders only hidden lifetimes or lifetimes above an upward
    hidden constraint target in `Γ`** (`hidden_wf`, `up_wf`; Lemma H). -/
theorem Env.hctx_hidden_upClosed {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {a b : Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) (some a) (some b))
    (ha : a ∈ Ω.hidden) :
    b ∈ Ω.hidden ∨ ∃ c ∈ Ω.upConstraints, BC.LftLe Γ (some c.longer) (some b) := by
  rcases Env.hctx_lftLe_hidden hhw.not_live hup h a rfl ha with ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
  · cases hy
    exact .inl hym
  · cases hy
    exact .inr ⟨c, hcu, hcy⟩

/-- A hidden lifetime is hidden by a single binding (`hidden_wf`: no duplicate). -/
theorem Env.hidden_pos_unique {Ω : Env} (hnd : Ω.hidden.Nodup) {i j : Nat}
    {p q : BC.Binder × Value} (hi : Ω.bindings[i]? = some p) (hj : Ω.bindings[j]? = some q)
    {a : Lifetime} (ha : a ∈ p.2.hidden) (hb : a ∈ q.2.hidden) : i = j := by
  unfold Env.hidden at hnd
  rw [List.nodup_flatMap] at hnd
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hd := List.pairwise_iff_getElem.mp hnd.2 i j hil hjl h
    rw [hie, hje] at hd
    obtain ⟨_, _⟩ := p
    obtain ⟨_, _⟩ := q
    exact List.disjoint_left.mp hd ha hb
  · have hd := List.pairwise_iff_getElem.mp hnd.2 j i hjl hil h
    rw [hie, hje] at hd
    obtain ⟨_, _⟩ := p
    obtain ⟨_, _⟩ := q
    exact List.disjoint_left.mp hd hb ha

/-- A lifetime of an unanchored fold heads no anchor chain. -/
theorem Env.chain_eq_empty_of_fold_none {Ω : Env} (hnd : Ω.hidden.Nodup)
    {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds) {γ : Lifetime} (hγ : γ ∈ γs) :
    Env.chain Ω γ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro ζ hζ
  simp only [Env.chain, Finset.mem_filter] at hζ
  obtain ⟨-, ht⟩ := hζ
  obtain ⟨y, -, hy⟩ := Relation.TransGen.tail'_iff.mp ht
  exact Env.not_anchor_target_of_fold_none hnd hf hγ y hy.1

end BorrowCheck.LLBCA

end
