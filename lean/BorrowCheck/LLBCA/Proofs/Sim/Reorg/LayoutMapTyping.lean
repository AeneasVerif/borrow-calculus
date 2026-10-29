module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapExt

@[expose] public section

/-! # Typing judgements along a layout map

The BC and LLBCα judgements stored by the simulation invariant, along `L_φ` in a fixed
lifetime context. Extended subtyping is not transported along `L_φ` in general (an ill-formed
constructor application under a `⊥` breaks it, `reports/exadt-par-w2.md`, Session 24); every
stored judgement is instead re-derived by adding layout steps (`ExtSubtype.of_layout`) in a
context binding nothing: by ExtSubtype-Trans for the sealed facts, at the ends of the chains
and pins, and by HasType-Tail for the positional typing, which keeps its type. -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

variable {D : BC.DeclCtx}

/-- **A layout step**: `τ` and `L_φ(τ)` are related both ways by extended subtyping in a
    context binding nothing, for a well-formed `τ` whose lifetimes are not forbidden. -/
theorem BCValue.extSubtype_layoutMap (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) (Α : BC.LftSet) (m : BC.ExtSubtypeMode)
    (φ : Lifetime → Lifetime) {τ : BC.Value} (hw : τ.WellFormed D Δ) (hnf : Γ.NoForbidden τ) :
    BC.ExtSubtype D Δ Γ Α m τ (BCL φ τ) ∧ BC.ExtSubtype D Δ Γ Α m (BCL φ τ) τ := by
  have hw' := BCValue.wellFormed_layoutMap hD φ hw
  have hc := BC.Value.WellFormed.closed τ hw
  exact BC.ExtSubtype.of_layout hD (BCValue.layoutEquivalent_layoutMap hD τ φ hw.toL hc) hc
    (BC.Value.WellFormed.closed _ hw') hw.toL hw'.toL Α m hX hnf
    (by unfold BC.ExtLftCtx.NoForbidden; rw [BCValue.lifetimes_layoutMap]; exact hnf)

/-! ### Chains, pins and subtyping sequences along `L_φ` -/

/-- A context extended by bindable lifetimes which are not consumed binds no consumed
    lifetime. -/
theorem BC.ExtLftCtx.disj_withExists_union {Γ : BC.ExtLftCtx}
    (hX : Γ.exists ∩ Γ.consumed = ∅) {X : Finset Lifetime} (hXc : X ∩ Γ.consumed = ∅) :
    (Γ.withExists (Γ.exists ∪ X)).exists ∩ (Γ.withExists (Γ.exists ∪ X)).consumed = ∅ := by
  simp only [BC.ExtLftCtx.withExists, Finset.union_inter_distrib_right, hX, hXc,
    Finset.empty_union]

/-- The types along an extended subtyping chain from a closed structurally well-formed type
    are closed and structurally well formed. -/
theorem Chain.wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {τs : Fin (n + 1) → BC.Value} {P : Fin n → BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode}
    (hsteps : ∀ i, BC.ExtSubtype D Δ.toBC (P i) Α m (τs i.castSucc) (τs i.succ))
    (hw : (τs 0).WellFormedL D Δ.toBC) (hc : (τs 0).Closed) :
    ∀ i, (τs i).WellFormedL D Δ.toBC ∧ (τs i).Closed := by
  have key : ∀ k (hk : k < n + 1), (τs ⟨k, hk⟩).WellFormedL D Δ.toBC ∧ (τs ⟨k, hk⟩).Closed := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hw, hc⟩
    | succ k ih =>
        intro hk
        obtain ⟨hwk, hck⟩ := ih (by omega)
        have hstep := hsteps ⟨k, by omega⟩
        exact ⟨(hstep.wellFormedL_iff hD hck).mp hwk, (hstep.closed_iff hD).mp hck⟩
  exact fun i => key i.1 i.2

/-- **A chain along `L_φ`**, from a closed structurally well-formed type, in a context whose
    bindable lifetimes are not consumed, the chain binding no consumed lifetime. -/
theorem Chain.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (φ : Lifetime → Lifetime) (h : Chain D Δ Γ Y Α m τ τ')
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) (hX : Γ.exists ∩ Γ.consumed = ∅)
    (hY : ∀ γ, Y.count γ ≠ 0 → γ ∉ Γ.consumed) :
    Chain D Δ Γ Y Α m (BCL φ τ) (BCL φ τ') := by
  obtain ⟨n, τs, Xs, h0, hlast, hcount, hsteps⟩ := h
  subst h0 hlast
  have hwc := Chain.wellFormedL_closed hD hsteps hw hc
  refine ⟨n, fun i => BCL φ (τs i), Xs, rfl, rfl, hcount, fun i => ?_⟩
  have hXc : Xs i ∩ Γ.consumed = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
    obtain ⟨hγX, hγC⟩ := Finset.mem_inter.mp hγ
    have hpos : 0 < (Finset.univ.filter (fun j => γ ∈ Xs j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγX⟩⟩
    exact hY γ (by have := hcount γ; omega) hγC
  exact BC.ExtSubtype.layoutMapRec hD φ (hsteps i) (hwc _).1 (hwc _).2
    (BC.ExtLftCtx.disj_withExists_union hX hXc)

/-- The end of a chain from a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Chain.end_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : Chain D Δ Γ Y Α m τ τ') (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) :
    τ'.WellFormedL D Δ.toBC ∧ τ'.Closed := by
  obtain ⟨n, τs, Xs, h0, hlast, -, hsteps⟩ := h
  subst h0 hlast
  exact Chain.wellFormedL_closed hD hsteps hw hc _

/-- The end of a pin from a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Pin.end_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (h : Pin D Δ Γ Α m τ τ')
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) : τ'.WellFormedL D Δ.toBC ∧ τ'.Closed := by
  induction h with
  | refl => exact ⟨hw, hc⟩
  | tail _ hst ih =>
      obtain ⟨X, hst⟩ := hst
      exact ⟨(hst.wellFormedL_iff hD ih.2).mp ih.1, (hst.closed_iff hD).mp ih.2⟩

/-- **A pin along `L_φ`**, from a closed structurally well-formed type, in a context consuming
    nothing. -/
theorem Pin.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (φ : Lifetime → Lifetime)
    (h : Pin D Δ Γ Α m τ τ') (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (hC : Γ.consumed = ∅) :
    Pin D Δ Γ Α m (BCL φ τ) (BCL φ τ') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
      obtain ⟨X, hstep⟩ := hbc
      have hwb := Pin.end_wellFormedL_closed hD hab hw hc
      exact Relation.ReflTransGen.tail ih ⟨X, BC.ExtSubtype.layoutMapRec hD φ hstep hwb.1 hwb.2
        (by simp only [BC.ExtLftCtx.withExists, hC, Finset.inter_empty])⟩

/-- **A subtyping sequence along `L_φ`**, from a closed structurally well-formed type. -/
theorem subtypeSequence.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} (φ : Lifetime → Lifetime) :
    ∀ {τ : BC.Value} {τs : List BC.Value}, subtypeSequence D Δ Γ Α τ τs →
      τ.WellFormedL D Δ.toBC → τ.Closed →
      subtypeSequence D Δ Γ Α (BCL φ τ) (τs.map (BCL φ))
  | _, [], _, _, _ => trivial
  | _, _ :: _, ⟨hstep, hrest⟩, hw, hc =>
      ⟨BC.ExtSubtype.layoutMapRec hD φ hstep hw hc (BC.ExtLftCtx.disj_seal Γ),
        subtypeSequence.layoutMap hD φ hrest ((hstep.wellFormedL_iff hD hc).mp hw)
          ((hstep.closed_iff hD).mp hc)⟩

/-- The well-formedness conjuncts of the simulation invariant along `L_φ`. -/
theorem Env.WellFormed.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.WellFormed D Δ Γ Ω) :
    Env.WellFormed D Δ Γ (Ω.layoutMap φ) := by
  -- TODO(exadt-w3): every BC and LLBCα judgement stored by `Env.WellFormed` along `L_φ`, `Γ`
  -- fixed (`Value.WellFormed`, `HasType`, `SharedSubtypeVT.UpToSat`, `relatedMutb`, the
  -- sealed `ExtSubtype` facts of the reserved and cyclic pairs, `Compat`). The pairing,
  -- unicity and symbolic conjuncts transfer through `EnvRead.layoutMap(_inv)` and the
  -- inversion lemmas `Value.layoutMap_eq_*`. Sealed `ext(Γ)` facts: `τ` and `L_φ(τ)` are
  -- layout-equivalent for closed well-formed `τ` (as `Value.layoutEquivalent_mapOptLifetimes`,
  -- with `BCValue.layoutMap_openLft` / `BCValue.layoutMap_congr` for function pointers), so
  -- ExtSubtype-Trans with `ExtSubtype.of_layout` re-derives them; the LLBCα judgements need a
  -- congruence induction (the chains of HasType-Tail bind lifetimes, so not every BC premise
  -- is sealed). Avoid the proof cases of the rules under change (shared variance premise of
  -- ExtSubtype-Shared-Adt-Struct-View / Eval-Match-Adt, SharedSubtype-Lower,
  -- InstExists-Reveal).
  sorry

theorem Env.WellFormedAndLive.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ (Ω.layoutMap φ) :=
  { toWellFormed := h.toWellFormed.layoutMap φ hφ
    allLive := Env.AllValidLifetimes.layoutMap φ h.toWellFormed h.allLive }

theorem Env.AnonDroppable.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ (Ω.layoutMap φ) := by
  -- TODO(exadt-w3): LLBCα forgettability (`Forgettable₀`, `ForgettableU`) along `L_φ`, `Γ`
  -- fixed: a congruence induction on `ForgettableU` (its BC premises are extended
  -- forgettability / subtyping, possibly in contexts binding lifetimes; Compat premises
  -- are shape-invariant).
  sorry

/-- **The simulation invariant ignores the lifetimes of the layout annotations**: renaming them
    (`L_φ`) in a fixed lifetime context keeps it. Layout annotations are not validated, are
    compared with each other only by equality (both renamed by `L_φ`), and with non-layout
    types only up to compatibility (`Compat`, which only depends on the shapes), except in
    ExtSubtype-Shared-Adt-Struct-View (`adt(T, α⃗, τ⃗) ≤ cons(T, 0, τ⃗, τ⃗_f)`). `φ` has finite
    support, so that fresh lifetimes of a derivation (ExtSubtype-FnPtr) can be re-picked outside
    it. -/
theorem Env.SimInvariant.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] (Ω.layoutMap φ) :=
  hinv.layoutMap_of_core φ
    ⟨Env.WellFormedAndLive.layoutMap φ hφ hinv.core.wellFormedAndLive,
      Env.AnonDroppable.layoutMap φ hφ hinv.core.anonDroppable,
      Env.OuterFramesFrozen.layoutMap φ
        (fun p hp => (hinv.core.wellFormedAndLive.bindingsWf p
          (Env.mem_bindings_of_mem_outFrames hp)).unfoldedArgsFree
            hinv.core.wellFormedAndLive.declsWf)
        hinv.core.outerFrozen⟩

end BorrowCheck.LLBCA

end
