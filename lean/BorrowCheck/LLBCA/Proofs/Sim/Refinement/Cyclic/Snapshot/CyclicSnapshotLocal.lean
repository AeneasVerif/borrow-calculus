module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Materialize an empty-future activated loan from the prepared payload's
    actual image, using a compatible annotation change. -/
theorem Value.materialize_activatedResLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {α : Option Lifetime} {p c f : BC.Value} {v w : Value}
    (hD : D.WellFormed)
    (hv : (Value.activatedResLoan α p c none f v).WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hr : EqModComp D v w)
    (hs : BC.Subtype D Δ.toBC Γ Α w.toBC v.toBC) :
    EqModComp D (.activatedResLoan α p c none f v)
      (.activatedResLoan α p c none w.toBC w) ∧
    (Value.activatedResLoan α p c none w.toBC w).WellFormed D Δ Γ Α allow ∧
    BC.Subtype D Δ.toBC Γ Α
      (Value.activatedResLoan α p c none w.toBC w).toBC
      (Value.activatedResLoan α p c none f v).toBC := by
  have hf : BC.Subtype D Δ.toBC Γ Α w.toBC f :=
    .transRule (.transRule hs hv.2.2.2) (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
  have hcomp := hf.toCompat hD hw.toBC
  refine ⟨.activatedResLoan rfl rfl (.refl rfl) (.refl rfl) hcomp.symm hr, ?_, ?_⟩
  · have hhead := hv.2.1
    simp only [BC.Value.WellFormed] at hhead
    have hhead' : (BC.Value.resLoan α p c none w.toBC).WellFormed D Δ.toBC := by
      simp only [BC.Value.WellFormed]
      exact ⟨hhead.1, hhead.2.1.trans hcomp.symm, hhead.2.2.1, hhead.2.2.2.1, hw.toBC⟩
    exact ⟨hv.1, hhead', hw, .mutLoanSame rfl rfl (.refl rfl)⟩
  · simp only [Value.toBC]
    exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hf

theorem CyclicRepr.hasType_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v w : Value} {τ : BC.Value}
    (hΓ : BC.Ctx.Le Γ Γ') (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (ht : HasType D Δ Γ' Α v τ) :
    HasType D Δ Γ' Α w τ := by
  exact BC.Subtype.trans ((h.toBC_subtype hb hv hw).mono hΓ) ht

theorem CyclicRepr.forgettable_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w := by
  exact Forgettable.of_toBC hD hw rfl
    (BC.Forgettable.of_subtype hD hw.toBC (h.toBC_subtype hb hv hw) (hf.toBC hv))

/-- `CyclicRepr.forgettable_lower` at `inside = true`, where the forgettability
    index is inert: the values may be well formed at any index `Α_w`. -/
theorem CyclicRepr.forgettable_lower_inside
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_w : BC.LftSet} {allow : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α_w allow)
    (hw : w.WellFormed D Δ Γ Α_w allow)
    (hf : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α true w :=
  Forgettable.of_toBC_inside hD hw rfl
    (BC.Forgettable.of_subtype (Α := Α_w) hD hw.toBC (h.toBC_subtype hb hv hw)
      (hf.toBC hv).change_alpha_inside).change_alpha_inside

mutual
theorem Value.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : LoanId → BC.Value) (hidden : Bool)
    (v : Value) (hf : v.Frozen Γ) :
    (v.cyclicSnapshot bases hidden).Frozen Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b c τ =>
      exact ⟨c.cyclicSnapshot_frozen bases hidden hf.1, hf.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
        c.cyclicSnapshot_frozen bases hidden hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f =>
      cases hidden with
      | false => exact hf
      | true =>
          refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
            hf.2.2.2.2.1, hf.2.2.2.2.2.1, ?_⟩
          intro τ hτ
          obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
          exact hf.2.2.2.2.1
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      cases hidden with
      | false => exact hf
      | true =>
          refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
          intro τ hτ
          obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
          exact hf.2.2.2.1
  | activatedResLoan α p c β f l =>
      have hchild := l.cyclicSnapshot_frozen bases hidden hf.2.2.1
      refine ⟨hf.1, hf.2.1, hchild, hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
      split
      · exact hchild.toBCDeep
      · exact hf.2.2.2.2.2
  | activatedResBorrow α p β f l =>
      have hchild := l.cyclicSnapshot_frozen bases hidden hf.2.2.1
      refine ⟨hf.1, hf.2.1, hchild, ?_, hf.2.2.2.2⟩
      split
      · cases he : (l.cyclicSnapshot bases hidden).toBC.borrowCurrent with
        | none => simpa only [he, Option.getD_none] using hf.2.2.2.1
        | some c =>
            simpa only [he, Option.getD_some] using BC.Value.borrowCurrent_frozen hchild.toBCDeep he
      · exact hf.2.2.2.1
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases true hf.2.2.1, hf.2.2.2⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs => exact hf
  | var name c | box c => exact c.cyclicSnapshot_frozen bases hidden hf
  | tuple cs => exact Values.cyclicSnapshot_frozen bases hidden cs hf
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p τ_c c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, c.cyclicSnapshot_frozen bases true hf.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2.1,
        hf.2.2.2⟩
  | fakeMutLoan α c | shrLoan vis ℓ α c =>
      exact ⟨hf.1, c.cyclicSnapshot_frozen bases hidden hf.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hf
      | true => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hf.elim
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hf
      | some c =>
          exact ⟨hf.1, hf.2.1, hf.2.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2.2⟩
  | deadShrBorrow α τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hf
      | some c => exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c => exact c.cyclicSnapshot_frozen bases hidden hf
  | adt T n cons αs τs cs =>
      refine ⟨Values.cyclicSnapshot_frozen bases hidden cs hf.1, ?_⟩
      intro hfalse
      obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
      simp only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hf.2 hcons
termination_by sizeOf v

theorem Values.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : LoanId → BC.Value) (hidden : Bool)
    (vs : List Value) (hf : Values.Frozen Γ vs) :
    Values.Frozen Γ (Values.cyclicSnapshot bases hidden vs) := by
  cases vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs =>
      rw [Values.cyclicSnapshot]
      exact ⟨v.cyclicSnapshot_frozen bases hidden hf.1,
        Values.cyclicSnapshot_frozen bases hidden vs hf.2⟩
termination_by sizeOf vs
end

/-- Frozen named regions keep their structural forget constraints even when
    the constraint's index differs from the region's local typing index. -/
theorem Value.cyclicSnapshot_frozen_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_f : BC.LftSet} {allow inside : Bool} {v : Value}
    {bases : LoanId → BC.Value} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases) (hfr : v.Frozen Γ)
    (hf : Forgettable D Δ Γ Α_f inside v) :
    Forgettable D Δ Γ Α_f inside (v.cyclicSnapshot bases hidden) := by
  cases hf with
  | @ifThenElse Α_f inside source child s b τ he hc ht =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .ifThenElse rfl
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1 hw.1
          (hb.subread (.ifThenElse rfl rfl (.base rfl rfl))) hfr.1 hc) ht
  | resLoan he hs hf hfuture =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      rename_i c res vis ℓ α₀ β₀ α β p f ts
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hrel := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc
      have hdec := hrel.toBC_subtype
        (c.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.2.2.1 hw.2.2.2.1
      have hsnap :
          BC.Subtype D Δ.toBC (Γ.kill α) ∅ (c.cyclicSnapshot bases hidden).toBC p := by
        /- TODO(sb-change): rule change A puts the reserved loan's current value at
           `filterLe Γ (some α₀) Α`, so `CyclicRepr.toBC_subtype` gives the snapshot
           decrease `hdec` only at that index, while Forgettable-ReservedLoan needs the
           snapshot image below `p` at `∅` (in `Γ.kill α`); killing α does not kill α₀.
           COUNTER-EXAMPLE: Γ with frozen (hence live) α, α₀, α₁, b, δ, γ; `α ≤ α₀`,
           `δ ≤ α₀`, `δ ≤ γ`, `δ ≤ b`, `α₁ ≤ b`, and none of α₁, b, δ is `≤ α` (so all stay
           live in `Γ.kill α`); Α = {γ}. Content c = `RB true ℓ' α₁ α₁ (SL δ u32) [u32] b
           (some b) u32` (R1: its sequence step `SL δ u32 ≤ u32` is subsumed by
           δ ∈ filterLe Γ b (filterLe Γ α₀ {γ}), so c is well formed at the reserved-loan
           index), and `p = RB α₁ u32 b u32 = c.toBC`. The snapshot (`hidden = true`)
           replaces the sequence by `[SL δ u32]`, so its image is `RB α₁ (SL δ u32) b u32`,
           and `RB α₁ (SL δ u32) b u32 ≤ p` (α₁ live, so only Subtype-ReservedBorrow
           applies) needs `SL δ u32 ≤ u32` at `filterLe _ b ∅ = ∅`, where the live δ is
           neither subsumed nor dead. Needs the snapshot refactor (tracked index). -/
        sorry
      exact .resLoan rfl hsnap
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.2.1 hw.2.2.2.1
            hbc hfr.2.2.2.2.1 hf) hfuture
  | @resBorrow Α_f inside res_b v ℓ a₀ α b₀ β p f ts he hf =>
      subst v
      cases hidden with
      | false =>
          exact .resBorrow (res := res_b) (ℓ := ℓ) (α₀ := a₀) (α := α) (β₀ := b₀)
            (by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]) hf
      | true =>
          rw [Value.cyclicSnapshot] at hw ⊢
          refine .resBorrow rfl ?_
          have hsub : BC.Subtype D Δ.toBC Γ Α_f
              (.mutBorrow β f p) (.mutBorrow β f (latestFuture p ts)) :=
            .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              /- TODO(sb-change): the hidden RB's snapshot `MB β f p` must be forgettable
                 wherever `MB β f (latestFuture p ts)` is; Subtype-MutableBorrow needs
                 `p ≤ latestFuture p ts` at `filterLe Γ β Α_f`, but `Value.WellFormed`
                 (R1) only gives the sequence at `filterLe Γ (some b₀) Α` (b₀ the borrow
                 lifetime bound, `β ≤ b₀`, Α the typing index): the *larger* filter, and
                 Α_f is unrelated to Α. R1 does not help: Forgettable goes through
                 `MB β`, which filters by the current β.
                 COUNTER-EXAMPLE: frozen `a₀, α, b₀, β, γ, δ` with `a₀ ≤ α`, `a₀ ≤ b₀`,
                 `β ≤ b₀`, `δ ≤ b₀`, `δ ≤ γ`, `δ ≰ β`; Α = {γ}, Α_f = ∅,
                 v = `RB true ℓ a₀ α (SL δ u32) [u32] b₀ (some β) u32` (hidden): the step
                 `SL δ u32 ≤ u32` holds at `filterLe Γ b₀ {γ} ∋ δ`, `MB β u32 u32` is
                 forgettable, but the snapshot `MB β u32 (SL δ u32)` needs `SL δ u32 ≤ u32`
                 in `Γ.kill β` at `∅`, false since δ is not killed.
                 CONSUMER-LEVEL (round 7): the consumers (`cyclicSnapshot_wellFormed` via
                 `ConstructorReflection` / `CyclicObservation`) snapshot cyclic content with
                 `hidden = true` at `∅`; the recursion reaches nonempty `Α` through a visible shared
                 loan inside that content (`insert α Α`), so restricting to `Α = ∅` does not help;
                 carrying the index in `CyclicRepr` does not help either (the failing step is the
                 BC replay of the exposed field typing at the BC filter). Plausibly reachable.
                 ROUND 9: this obstruction is about BC *type* sequences (the CRB/RB
                 view sequence `p ≤ latestFuture p ts` and its replicated suffix, checked at
                 the smaller β-filter), not about a shared-loan value: there is no loan for the
                 snapshot to hide, so neither hiding nor the EqModComp / Subtype-Cyclic* rule
                 changes would close it; it belongs with the reservation-vs-borrow-lifetime /
                 filter-index gap. -/
              sorry
          have hwbc : (BC.Value.mutBorrow β f p).WellFormed D Δ.toBC := by
            simp only [BC.Value.WellFormed]
            have hc := hw.2.2.2.2.2.1
            simp only [↓reduceIte, latestFuture_repeat_eq] at hc
            exact ⟨hc.symm, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩
          simpa only [↓reduceIte, latestFuture_repeat_eq] using
            BC.Forgettable.of_subtype hD hwbc hsub hf
  | cyclicResLoan he hf =>
      subst v
      exact .cyclicResLoan (by rw [Value.cyclicSnapshot]) hf
  | @cyclicResBorrow Α_f inside v ℓ Α_c β₀ β f p ts he hf =>
      subst v
      cases hidden with
      | false =>
          exact .cyclicResBorrow (ℓ := ℓ) (Α_c := Α_c) (β₀ := β₀)
            (by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]) hf
      | true =>
          rw [Value.cyclicSnapshot] at hw ⊢
          refine .cyclicResBorrow rfl ?_
          have hsub : BC.Subtype D Δ.toBC Γ Α_f
              (.mutBorrow β f p) (.mutBorrow β f (latestFuture p ts)) :=
            .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              /- TODO(sb-change): as for the hidden RB above: Subtype-MutableBorrow needs
                 `p ≤ latestFuture p ts` at `filterLe Γ β Α_f`, while `Value.WellFormed`
                 (rule change 6) only gives the CRB sequence at `filterLe Γ (some β₀) Α`;
                 `β ≤ β₀` makes `filterLe Γ β _` the *smaller* filter and Α_f is unrelated
                 to Α.
                 COUNTER-EXAMPLE: frozen `β₀, β, γ, δ` with `β ≤ β₀`, `δ ≤ β₀`, `δ ≤ γ`,
                 `δ ≰ β`; Α = {γ}, Α_f = ∅, v = `CRB ℓ β₀ (some β) u32 (SL δ u32) [u32]`
                 (hidden): the step holds at `{δ}`, `MB β u32 u32` is forgettable, but the
                 snapshot `MB β u32 (SL δ u32)` needs `SL δ u32 ≤ u32` in `Γ.kill β` at
                 `∅`, false since δ is not killed.
                 CONSUMER-LEVEL (round 7): the consumers (`cyclicSnapshot_wellFormed` via
                 `ConstructorReflection` / `CyclicObservation`) snapshot cyclic content with
                 `hidden = true` at `∅`; the recursion reaches nonempty `Α` through a visible shared
                 loan inside that content (`insert α Α`), so restricting to `Α = ∅` does not help;
                 carrying the index in `CyclicRepr` does not help either (the failing step is the
                 BC replay of the exposed field typing at the BC filter). Plausibly reachable.
                 ROUND 9: this obstruction is about BC *type* sequences (the CRB/RB
                 view sequence `p ≤ latestFuture p ts` and its replicated suffix, checked at
                 the smaller β-filter), not about a shared-loan value: there is no loan for the
                 snapshot to hide, so neither hiding nor the EqModComp / Subtype-Cyclic* rule
                 changes would close it; it belongs with the reservation-vs-borrow-lifetime /
                 filter-index gap. -/
              sorry
          have hwbc : (BC.Value.mutBorrow β f p).WellFormed D Δ.toBC := by
            simpa only [Value.toBC, ↓reduceIte, latestFuture_repeat_eq] using hw.toBC
          simpa only [↓reduceIte, latestFuture_repeat_eq] using
            BC.Forgettable.of_subtype hD hwbc hsub hf
  | @activatedResLoan Α_f inside v l α β p c f he htype hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hfl := Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))) hfr.2.2.1 hf
      refine .activatedResLoan rfl ?_ hfl
      cases hidden with
      | false => exact htype
      | true =>
          cases β with
          | some β => exact htype
          | none =>
              cases htype with
              | resLoan he hc hf =>
                  cases he
                  exact .resLoan rfl hc (.mutLoan rfl (hfl.toBC hw.2.2.1) (.inr .empty))
              | var he | lit he | box he | tuple he | mutBorrow he | shrBorrow he
              | mutLoan he | shrLoan he | resBorrow he | adt he | cons he | struct he
              | bot he | symbolic he | ifThenElse he => cases he
  | activatedResBorrow he htype hf =>
      subst v
      have hrep := Value.cyclicSnapshot_repr_of_wellFormed _ hidden hD hv hw hb
      rw [Value.cyclicSnapshot] at hw ⊢
      rw [Value.cyclicSnapshot] at hrep
      refine .activatedResBorrow rfl ?_
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.1 hw.2.1
          (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))) hfr.2.2.1 hf)
      have hwbc := hw.toBC
      simp only [Value.toBC] at hwbc
      exact BC.Forgettable.of_subtype hD hwbc
        (.resBorrow rfl rfl (.refl rfl) (.refl rfl) (BC.Subtype.of_empty_alpha hrep.2.1)
          (.refl rfl)) htype
  | var heq hx =>
      subst v
      exact .var (by rw [Value.cyclicSnapshot]) hx
  | lit heq =>
      subst v
      exact .lit (by rw [Value.cyclicSnapshot])
  | @tuple Α_f inside v vs heq hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      refine .tuple rfl ?_
      intro i hi
      have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      rw [Values.cyclicSnapshot_get _ _ _ i hi₀]
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD (Values.WellFormed.get hv i hi₀)
        (by simpa only [Values.cyclicSnapshot_get bases hidden vs i hi₀] using
          Values.WellFormed.get hw i hi)
        (hb.subread
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl)))
        (Values.Frozen.get hfr i hi₀) (hf i hi₀)
  | @mutBorrow Α_f inside v c ℓ β₀ β τ_p heq hs hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hrel := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hw.2.2.1 hbc
      have hdec := hrel.toBC_subtype
        (c.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.2.1 hw.2.2.1
      exact .mutBorrow rfl
        /- TODO(sb-change): `CyclicRepr.toBC_subtype` yields the snapshot decrease at the
           content's index `filterLe Γ (some β₀) Α`, while `Forgettable-MutableBorrow` asks
           `snapshot ≤ τ_p` at `∅` in `Γ.kill β` (β ≤ β₀, so the filter is not killed); the
           snapshot's ADT exposure replays field typing stored at the filter. (The analogous
           reserved-loan case re-opened with rule change A; see above.)
           COUNTER-EXAMPLE: the borrow `MB ℓ β₀ β T c` with frozen `β, β₀, γ, γ'`,
           `β ≤ β₀`, `γ ≤ β₀`, `γ ≤ γ'`, `γ ≰ β`, Α = {γ'}, hidden = true, and c the abstract
           (`cons = false`) value of `struct T { x : u32 }` whose field is
           `SL true ℓ₂ γ 0u32` (field step `SL γ u32 ≤ u32` subsumed by γ ∈ filter), τ_p = T,
           `c.toBC = T ≤ T`: the exposed snapshot `T { x : SL γ u32 } ≤ T` at `∅` in
           `Γ.kill β` needs `SL γ u32 ≤ u32` at `∅` with γ not dead, which is underivable.
           CONSUMER-LEVEL (round 7): the consumers (`cyclicSnapshot_wellFormed` via
           `ConstructorReflection` / `CyclicObservation`) snapshot cyclic content with
           `hidden = true` at `∅`; the recursion reaches nonempty `Α` through a visible shared
           loan inside that content (`insert α Α`), so restricting to `Α = ∅` does not help;
           carrying the index in `CyclicRepr` does not help either (the failing step is the
           BC replay of the exposed field typing at the BC filter). Plausibly reachable.
           ROUND 8: the owner-approved fix is for LLBCα to *hide* such a shared loan
           (Subtype-SharedLoan to `vis' = false`, justified by the larger filter; hidden loans
           are now `Frozen`-exempt), so that the snapshot's BC view matches BC's.
           ROUND 10: rule change 1 (EqModComp-SharedLoan may change `vis`) removes the ROUND 9
           obstruction, and hiding fixes the counter-example (a hidden `SL γ` lowers to its content,
           and `snapshot ≤ original` still holds by Subtype-SharedLoan-Right). What is still missing
           is proof-level: `Value.cyclicSnapshot` has no `Γ` and no index, so it cannot decide which
           visible loans are justified (`∃ γ' ∈ Α, γ ≤ γ'`, γ' live) for the hidden-loan clause. It
           needs an `alphaAt`-style tracked index threaded through the snapshot (~860 uses in 20
           files), a `vis' ≠ vis` case in `CyclicRepr` and all its lemmas, and a lemma that typing
           at Α against a loan-free field type justifies every visible loan it eliminates. -/
        sorry
        (Value.cyclicSnapshot_frozen_forgettable hidden hD
          hv.2.2.1 hw.2.2.1 hbc hfr.2.2.2 hf)
  | deadMutBorrow heq hf =>
      subst v
      exact .deadMutBorrow (by rw [Value.cyclicSnapshot]) hf
  | mutLoan heq hf =>
      subst v
      exact .mutLoan (by rw [Value.cyclicSnapshot]) hf
  | cyclicMutLoan heq hf =>
      subst v
      exact hfr.elim
  | cyclicMutBorrow heq hs hf =>
      subst v
      exact .cyclicMutBorrow (by rw [Value.cyclicSnapshot]) hs hf
  | virtualMutLoan heq hloan hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .virtualMutLoan rfl hloan (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1 hw.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hfr.2.2.1 hf)
  | fakeMutLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .fakeMutLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hfr.2 hf)
  | shrLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .shrLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))) hfr.2 hf)
  | shrBorrow heq =>
      subst v
      exact .shrBorrow (by rw [Value.cyclicSnapshot])
  | deadShrBorrow heq =>
      subst v
      exact .deadShrBorrow (by rw [Value.cyclicSnapshot])
  | box heq hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .box rfl (Value.cyclicSnapshot_frozen_forgettable hidden hD hv hw
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl))) hfr hf)
  | @adt Α_f inside v T T_d n cons αs τs vs heq hT hα hτ hc hlen hfold hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      obtain ⟨Td, hd, hshape, hrest⟩ := hw.1
      refine .adt rfl hT hshape hτ hc
        (by simpa only [Values.cyclicSnapshot_length] using hlen) ?_ ?_
      · intro hfalse
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        simpa only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hfold hcons
      · intro i hi
        have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get _ _ _ i hi₀]
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact Value.cyclicSnapshot_frozen_forgettable hidden hD (Values.WellFormed.get hv.2.1 i hi₀)
          (by simpa only [Values.cyclicSnapshot_get bases hidden vs i hi₀] using
            Values.WellFormed.get hw.2.1 i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl)))
          (Values.Frozen.get hfr.1 i hi₀) (hf i hi₀)
  | bot heq =>
      subst v
      exact .bot (by rw [Value.cyclicSnapshot])
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.snapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value} {hidden : Bool}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length),
      (vs[i].cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow) :
    Values.WellFormed D Δ Γ Α (Values.cyclicSnapshot bases hidden vs) allow := by
  induction vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem snapshot_shape_of_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases) :
    (v.cyclicSnapshot bases hidden).toBC.shape = v.toBC.shape := by
  have mutShape {a : Option Lifetime} {p c c' : BC.Value}
      (h₀ : (BC.Value.mutBorrow a p c).WellFormed D Δ.toBC)
      (h₁ : (BC.Value.mutBorrow a p c').WellFormed D Δ.toBC) :
      (BC.Value.mutBorrow a p c').shape = (BC.Value.mutBorrow a p c).shape := by
    have he := (BC.Value.WellFormed.mutBorrow_iff.mp h₁).1.toShape.symm.trans
      (BC.Value.WellFormed.mutBorrow_iff.mp h₀).1.toShape
    simp only [BC.Value.shape, he]
  have resShape {a b : Option Lifetime} {p p' f : BC.Value}
      (h₀ : (BC.Value.resBorrow a p b f).WellFormed D Δ.toBC)
      (h₁ : (BC.Value.resBorrow a p' b f).WellFormed D Δ.toBC) :
      (BC.Value.resBorrow a p' b f).shape = (BC.Value.resBorrow a p b f).shape := by
    have he := (BC.Value.WellFormed.resBorrow_iff.mp h₁).1.toShape.trans
      (BC.Value.WellFormed.resBorrow_iff.mp h₀).1.toShape.symm
    simp only [BC.Value.shape, he]
  rw [Value.cyclicSnapshot.eq_def] at hw
  cases v with
  | lit | var | mutLoan | cyclicMutBorrow | activatedResLoan =>
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
  | deadMutBorrow a p c opt | deadShrBorrow a p opt | bot opt p =>
      cases opt with
      | none => simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.toBC]
      | some v => simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.toBC]
  | activatedResBorrow =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using
        resShape (by simpa only [Value.toBC] using hv.toBC)
          (by simpa only [Value.toBC] using hw.toBC)
  | resBorrow res_b =>
      cases res_b with
      | false =>
          simpa only [Value.cyclicSnapshot, Value.toBC] using
            mutShape (by simpa only [Value.toBC] using hv.toBC)
              (by simpa only [Value.toBC] using hw.toBC)
      | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC] using
            resShape (by simpa only [Value.toBC] using hv.toBC)
              (by simpa only [Value.toBC] using hw.toBC)
  | cyclicResBorrow =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using
        mutShape (by simpa only [Value.toBC] using hv.toBC)
          (by simpa only [Value.toBC] using hw.toBC)
  | cyclicResLoan vis =>
      cases vis with
      | false | true => simp only [Value.cyclicSnapshot, Value.toBC]
  | virtualMutLoan => simp only [Value.cyclicSnapshot, Value.toBC]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => simp only [Value.cyclicSnapshot, Bool.false_eq_true, if_false, Value.toBC]
      | true =>
          simp only [Value.cyclicSnapshot, if_true, Value.toBC, BC.Value.shape, hv.2.1.toShape]
  | ifThenElse s b child τ =>
      have hw' : (child.cyclicSnapshot bases hidden).toBC.shape = τ.shape := by
        exact hw.2.2.toShape
      cases b with
      | false => simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_eq_true, if_false, BC.Value.shape]
      | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC, if_true, BC.Value.shape] using
            hw'.trans hv.2.2.toShape.symm
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨hwBase, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      have hbase' : BC.Subtype D Δ.toBC Γ Α (bases ℓ) τ_f := hbase.of_empty_alpha
      have he := (hbase'.trans (hv.2.1.mem_subtype (latestFuture_mem τ_f τs))).toCompat hD hwBase
      cases vis with
      | false | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC, latestFuture_repeat_eq, BC.Value.shape] using he.toShape
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false | true => simp only [Value.cyclicSnapshot, Value.toBC]
      | true =>
          have he := snapshot_shape_of_wellFormed c hidden hD hv.2.2.2.1 hw.2.2.2.1
            (hb.subread (.resLoan rfl rfl (.base rfl rfl)))
          simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he
  | box c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv hw
        (hb.subread (.derefBox rfl rfl (.base rfl rfl)))
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, he]
  | mutBorrow ℓ a₀ α p c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (.derefMutBorrow rfl rfl (.base rfl rfl)))
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, he]
  | fakeMutLoan α c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv hw
        (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl)))
      simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he
  | shrLoan vis ℓ α c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv.2 hw.2
        (hb.subread (.shrLoan rfl rfl (.base rfl rfl)))
      cases vis with
      | false | true => simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he
  | tuple vs =>
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simp [Values.cyclicSnapshot_length]
      · intro i hi hi'
        have hiv : i < vs.length := by simpa using hi'
        have hwv := Values.WellFormed.get hw i (by simpa [Values.cyclicSnapshot_length] using hiv)
        rw [Values.cyclicSnapshot_get bases hidden vs i hiv] at hwv
        have he := snapshot_shape_of_wellFormed vs[i] hidden hD
          (Values.WellFormed.get hv i hiv) hwv
          (hb.subread (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)))
        simp only [List.getElem_map]
        rw [Values.cyclicSnapshot_get bases hidden vs i hiv]
        exact he
  | adt T n cons αs τs vs =>
      cases cons with
      | false =>
          cases hidden with
          | true =>
              cases αs with
              | none | some => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
          | false =>
              cases αs with
              | none | some => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
      | true => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

/-- Every local typing check of the snapshot is constructed from source W
    and the source table. The proof covers retained, named, and killed-context
    contracts, rather than assuming local W as a cyclic-step guard. -/
theorem Value.cyclicSnapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ bases) :
    (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b child τ =>
      have hbc := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := child.cyclicSnapshot_wellFormed hidden hD hv.1 hbc
      have he := snapshot_shape_of_wellFormed child hidden hD hv.1 hc hbc
      exact ⟨hc, hv.2.1, BC.Compat.ofShape hc.toBC hv.2.1 (he.trans hv.2.2.toShape)⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.2.1 hbc
      have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.1 hc hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      refine ⟨hv.1, hv.2.1, hv.2.2.1, hc,
        hr.compatType hD hv.2.2.2.1 hc hv.2.2.2.2.1,
        hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ?_, hv.2.2.2.2.2.2.2.2⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hv.2.2.2.2.2.2.2.1 he
      refine ⟨hd, ?_,
        (hr.forgettable_lower hD ho hv.2.2.2.1 hc
          (hf.change_alpha (fun _ _ => Or.inl rfl))).change_alpha (fun _ _ => Or.inl rfl)⟩
      /- TODO(sb-change): rule change A puts the reserved loan's current value at
         `filterLe Γ (some α₀) Α`, but the reserved-loan hidden clause types the
         snapshot at `∅`; `CyclicRepr.hasType_lower` needs the recursion at the typing
         index. COUNTER-EXAMPLE: Γ with dead α (the clause is for `res = false`) and live
         α₀, α₁, b, δ, γ; `α ≤ α₀`, `δ ≤ α₀`, `δ ≤ γ`, `δ ≤ b`, `α₁ ≤ b`; Α = {γ}. The
         reserved loan is `RL false ℓ α₀ (some α) p c vis b₀ β f []` with content
         c = `RB true ℓ' α₁ α₁ (SL δ u32) [u32] b (some b) u32` (R1: its sequence step
         `SL δ u32 ≤ u32` is subsumed by δ ∈ filterLe Γ b (filterLe Γ α₀ {γ}), so c is well
         formed at the reserved-loan index) and `p = RB α₁ u32 b u32 = c.toBC` (the clause's
         `c ≤ p` at `∅` holds by reflexivity). The snapshot (`hidden = true`) replaces the
         sequence by `[SL δ u32]`, so its image is `RB α₁ (SL δ u32) b u32`, and
         `RB α₁ (SL δ u32) b u32 ≤ p` (α₁ live, so only Subtype-ReservedBorrow applies)
         needs `SL δ u32 ≤ u32` at `filterLe _ b ∅ = ∅`, where the live δ is neither
         subsumed nor dead. Needs the snapshot refactor (tracked index). -/
      sorry
  | resBorrow res_b ℓ a₀ α p ts b₀ β f =>
      cases hidden with
      | false => exact hv
      | true =>
          have hp := (hv.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toCompat hD hv.2.2.2.2.2.2.1
          refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, subtypeSequence.repeat _ p ts.length,
            ?_, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, ?_⟩
          · simpa only [↓reduceIte, latestFuture_repeat_eq] using hp.trans hv.2.2.2.2.2.1
          · intro τ hτ
            obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
            exact hv.2.2.2.2.2.2.1
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      cases hidden with
      | false => exact hv
      | true =>
          have hp := (hv.2.2.1.mem_subtype (latestFuture_mem p ts)).toCompat hD hv.2.2.2.2.1
          refine ⟨hv.1, ?_, subtypeSequence.repeat _ p ts.length,
            hv.2.2.2.1, hv.2.2.2.2.1, ?_⟩
          · simpa only [↓reduceIte, latestFuture_repeat_eq] using hv.2.1.trans hp.symm
          · intro τ hτ
            obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
            exact hv.2.2.2.2.1
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      have hbc := hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed true hD hv.2.2.2.1 hbc
      have hr := c.cyclicSnapshot_repr_of_wellFormed true hD hv.2.2.2.1 hc hbc
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hc,
        hr.forgettable_lower_inside hD (c.cyclicSnapshot_ordinaryBases true hbc)
          hv.2.2.2.1 hc hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      have hl := l.cyclicSnapshot_wellFormed hidden hD hv.2.2.1 hbc
      have hr := l.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hl hbc
      have hregular : (Value.activatedResLoan α p c β f
          (l.cyclicSnapshot bases hidden)).WellFormed D Δ Γ Α allow :=
        ⟨hv.1, hv.2.1, hl,
        hr.hasType_lower (.refl _) (l.cyclicSnapshot_ordinaryBases hidden hbc)
          hv.2.2.1 hl hv.2.2.2⟩
      cases hidden with
      | false => exact hregular
      | true =>
          cases β with
          | some β => exact hregular
          | none =>
              exact (Value.materialize_activatedResLoan hD hv hl
                (hr.toRaw hD (hv.2.2.1.weak hD) hl)
                (hr.toBC_subtype (l.cyclicSnapshot_ordinaryBases true hbc) hv.2.2.1 hl)).2.1
  | activatedResBorrow α p β f b =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hb' := b.cyclicSnapshot_wellFormed hidden hD hv.2.1 hbc
      have hr := b.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.1 hb' hbc
      have hdec := hr.toBC_subtype (b.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.1 hb'
      cases hidden with
      | false => exact ⟨hv.1, hb', hdec.trans hv.2.2⟩
      | true =>
          cases β with
          | none => exact ⟨hv.1, hb', hdec.trans hv.2.2⟩
          | some β =>
              cases hproj : (b.cyclicSnapshot bases true).toBC.borrowCurrent with
              | none =>
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj, Option.getD_none]
                  exact ⟨hv.1, hb', hdec.trans hv.2.2⟩
              | some p' =>
                  obtain ⟨htype, hbelow⟩ :=
                    (hdec.trans hv.2.2).borrowCurrent hD hb'.toBC
                      (hb.ready (.base rfl rfl)) hproj
                  have hhead := hv.toBC
                  simp only [Value.toBC, BC.Value.WellFormed] at hhead
                  have hpw := (hbelow.wellFormed_iff hD).mpr hhead.2.1
                  have hpc := (hbelow.toCompat hD hpw).trans hhead.1
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj, Option.getD_some]
                  have hhead' : (BC.Value.resBorrow α p' (some β) f).WellFormed D Δ.toBC := by
                    simp only [BC.Value.WellFormed]
                    exact ⟨hpc, hpw, hhead.2.2⟩
                  exact ⟨hhead', hb', htype⟩
  | lit l | mutLoan vis ℓ α₀ α τ_f τs => exact hv
  | var name c =>
      obtain ⟨τ, hτ, hc, ht, hf, hwτ, hforget⟩ := hv
      have hbc := hb.subread (Read.var rfl rfl (.base rfl rfl))
      have hc' := c.cyclicSnapshot_wellFormed hidden hD hc hbc
      have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hc hc' hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      refine ⟨τ, hτ, hc', hr.hasType_lower (.refl _) ho hc hc' ht,
        c.cyclicSnapshot_frozen bases hidden hf, hwτ, ?_⟩
      intro hi
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hc hc' hbc hf (hforget hi)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hv
      | true => exact ⟨hv.1, .refl rfl, hv.2.2.1, hv.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hwBase := (hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)).1
      refine ⟨hv.1, subtypeSequence.repeat Α (bases ℓ) τs.length, hwBase, ?_⟩
      intro σ hs
      obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hs
      exact hwBase
  | box c =>
      exact c.cyclicSnapshot_wellFormed hidden hD hv
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.1 hbc
      have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hc hbc
      exact ⟨hv.1, hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p τ_c c =>
      have hbc := hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed true hD hv.2.2.2.1 hbc
      have _hr := c.cyclicSnapshot_repr_of_wellFormed true hD hv.2.2.2.1 hc hbc
      /- TODO(proof): the CMB content is now well formed at the stored `Α_c`, so
         `CyclicRepr.toBC_subtype` yields the snapshot decrease only at `Α_c`, while the
         content typing `HasType ∅ c τ_c` is at `∅`; BC subtyping only moves to larger
         indices. Needs `CyclicRepr.toBC_subtype` at an index independent of the
         well-formedness index (its cyclic-mutable-loan case reads the loan's view
         sequence at the WF index, which is the missing piece). -/
      have ht : HasType D Δ Γ ∅ (c.cyclicSnapshot bases true) τ_c := sorry
      exact ⟨hv.1, hv.2.1, ht, hc, hv.2.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      have hbc := hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed hidden hD hv.1 hbc
      have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.1 hc hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      have ht := hr.hasType_lower (BC.Ctx.Le.kill_self Γ (some α₀)) ho hv.1 hc hv.2.2.1
      have hf : Forgettable D Δ Γ Α true c :=
        hv.2.2.2.2.1.change_alpha (fun _ _ => Or.inl rfl)
      have hf' := hr.forgettable_lower hD ho hv.1 hc hf
      exact ⟨hc, hv.2.1, ht, hv.2.2.2.1,
        hf'.change_alpha (fun _ _ => Or.inl rfl), hv.2.2.2.2.2⟩
  | fakeMutLoan α c =>
      exact c.cyclicSnapshot_wellFormed hidden hD hv
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
  | shrLoan vis ℓ α c =>
      exact ⟨hv.1, c.cyclicSnapshot_wellFormed hidden hD hv.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl))
          have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.2.2.1 hbc
          have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.2.1 hc hbc
          have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
          exact ⟨hv.1, hv.2.1,
            hr.hasType_lower (.refl _) ho hv.2.2.2.2.1 hc hv.2.2.1,
            hr.forgettable_lower hD ho hv.2.2.2.2.1 hc hv.2.2.2.1, hc, hv.2.2.2.2.2⟩
  | deadShrBorrow α τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl))
          have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.2.1 hbc
          have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.1 hc hbc
          exact ⟨hv.1, hr.compatType hD hv.2.2.2.1 hc hv.2.1,
            hr.forgettable_lower hD (c.cyclicSnapshot_ordinaryBases hidden hbc)
              hv.2.2.2.1 hc hv.2.2.1, hc, hv.2.2.2.2⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.bot rfl rfl (.base rfl rfl))
          have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.1 hbc
          have hr := c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hc hbc
          exact ⟨hr.forgettable_lower hD (c.cyclicSnapshot_ordinaryBases hidden hbc)
              hv.2.2.1 hc hv.1, hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
  | tuple cs =>
      apply Values.snapshot_wellFormed
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_wellFormed hidden hD (Values.WellFormed.get hv i hi)
        (hb.subread
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs cs =>
      dsimp only
      obtain ⟨hdecl, hcs, hhead⟩ := hv
      have hnew : ∀ i (hi : i < cs.length),
          (cs[i].cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_wellFormed hidden hD (Values.WellFormed.get hcs i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      obtain ⟨T_d, hT, hshape, hα, hτ, hc, hfields⟩ := hdecl
      have hshape' : (cons || hidden) = true ↔
          (if !cons && hidden then none else αs) = none := by
        cases cons with
        | true => simpa using hshape
        | false =>
            cases hidden with
            | false => simpa using hshape
            | true => simp
      have harity : ∀ xs, (if !cons && hidden then none else αs) = some xs →
          xs.length = T_d.lifetimes.length := by
        intro xs hx
        split at hx
        · cases hx
        · exact hα xs hx
      have holdHeader :
          (BC.Value.adt T (αs.getD (List.replicate T_d.lifetimes.length none)) τs).WellFormed D Δ.toBC :=
        BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, by
          cases αs with
          | none => simp
          | some xs => exact (hα xs rfl).symm, hτ.symm⟩, hhead⟩
      have hnewHeader :
          (BC.Value.adt T ((if !cons && hidden then none else αs).getD
            (List.replicate T_d.lifetimes.length none)) τs).WellFormed D Δ.toBC := by
        split
        · exact BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτ.symm⟩, hhead⟩
        · exact holdHeader
      refine ⟨⟨T_d, hT, hshape', harity, hτ, hc, ?_⟩,
        Values.snapshot_wellFormed cs hnew, hhead⟩
      dsimp only
      rintro τf rfl
      obtain ⟨hlen, hcomp, htyped⟩ := hfields _ rfl
      have hlenf :
          (T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs).length =
          (T_d.fieldTypes n ((if !cons && hidden then none else αs).getD
            (List.replicate T_d.lifetimes.length none)) τs).length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map]
      refine ⟨(Values.cyclicSnapshot_length bases hidden cs).trans (hlen.trans hlenf), ?_, ?_⟩
      · intro i hi hi'
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases hidden cs i hi₀]
        have hbc := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        have hwi := Values.WellFormed.get hcs i hi₀
        have hcomp' := (cs[i].cyclicSnapshot_repr_of_wellFormed hidden hD hwi (hnew i hi₀) hbc).compatType
          hD hwi (hnew i hi₀) (hcomp i hi₀ (by omega))
        exact BC.Compat.trans hcomp'
          (BC.TypeDecl.fieldTypes_compat hD hT holdHeader hnewHeader rfl i (by omega) hi')
      · intro hfalse i hi hi'
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hidden
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hi' ⊢
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases false cs i hi₀]
        have hbc := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        have hwi := Values.WellFormed.get hcs i hi₀
        exact (cs[i].cyclicSnapshot_repr_of_wellFormed false hD hwi (hnew i hi₀) hbc).hasType_lower (.refl _)
          (cs[i].cyclicSnapshot_ordinaryBases false hbc) hwi (hnew i hi₀)
          (htyped hcons i hi₀ hi')
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Construct target WF before recovering the source-only representation witness. -/
theorem Value.cyclicSnapshot_repr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool}
    {bases : LoanId → BC.Value} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases) :
    CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden) :=
  v.cyclicSnapshot_repr_of_wellFormed hidden hD hv
    (v.cyclicSnapshot_wellFormed hidden hD hv hb) hb

private theorem snapshot_exposure_regression
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (bases : LoanId → BC.Value) (hD : D.WellFormed)
    (hv : (Value.adt T n false (some αs) τs []).WellFormed D Δ Γ Α allow) :
    (Value.adt T n false (some αs) τs []).cyclicSnapshot bases true =
        .adt T n true none τs [] ∧
    Value.WellFormed D Δ Γ Α (.adt T n true none τs []) allow ∧
    CyclicRepr D Δ Γ (.adt T n false (some αs) τs []) (.adt T n true none τs []) := by
  have hb : (Value.adt T n false (some αs) τs []).SnapshotBounds D Δ Γ bases := by
    constructor
    · intro P vis ℓ A α τf ts hr
      cases P with
      | nil => have he := hr.det (.base rfl rfl); cases he
      | cons e P =>
          obtain ⟨v, he, hr⟩ := Read.cons_iff.mp hr
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
    · intro P α β p f c hr
      cases P with
      | nil => have he := hr.det (.base rfl rfl); cases he
      | cons e P =>
          obtain ⟨v, he, hr⟩ := Read.cons_iff.mp hr
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  have he : (Value.adt T n false (some αs) τs []).cyclicSnapshot bases true =
      .adt T n true none τs [] := by
    simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
      Bool.not_false, Bool.true_and, ↓reduceIte]
  exact ⟨he, he ▸ Value.cyclicSnapshot_wellFormed _ true hD hv hb,
    he ▸ Value.cyclicSnapshot_repr _ true hD hv hb⟩

private theorem snapshot_unchanged_metadata_regression
    (bases : LoanId → BC.Value) (T : String) (n : Nat)
    (αs : Option (List (Option Lifetime))) (τs : List BC.Value) :
    (Value.adt T n false αs τs []).cyclicSnapshot bases false =
        .adt T n false αs τs [] ∧
    (Value.adt T n true αs τs []).cyclicSnapshot bases true =
        .adt T n true αs τs [] := by
  simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte, and_self]

end BorrowCheck.LLBCA

end
