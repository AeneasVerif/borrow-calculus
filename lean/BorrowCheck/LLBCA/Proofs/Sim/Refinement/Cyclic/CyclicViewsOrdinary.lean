module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsTyping
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The preparatory subset in which each new cyclic base ordinarily refines
    the old base at the empty index, and every new suffix entry is that base.
    The operational representation relation itself requires only shared bounds. -/
def CyclicRepr.OrdinaryBases (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v w : Value) : Prop :=
  ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ σ, Read w P (.cyclicMutLoan vis ℓ Α_c α σ (List.replicate τs.length σ)) ∧
      BC.Subtype D Δ.toBC Γ ∅ σ τ_f

theorem CyclicRepr.OrdinaryBases.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w c d : Value} {P : PathElems}
    (h : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hc : Read v P c) (hd : Read w P d) :
    CyclicRepr.OrdinaryBases D Δ Γ c d := by
  intro Q vis ℓ Α_c α τ_f τs hr
  obtain ⟨σ, hs, hb⟩ := h _ _ _ _ _ _ _ (hc.append hr)
  obtain ⟨mid, hm, ht⟩ := hs.split
  have heq := hd.det hm
  subst mid
  exact ⟨σ, ht, hb⟩

private theorem latest_repeat (τ : BC.Value) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Ordinary decrease for the uniform-base preparatory subset. In particular,
    lowering a shared borrow's current annotation uses Subtype-SharedBorrow,
    whose inner premise is shared subtyping, not ordinary subtyping. -/
theorem CyclicRepr.toBC_subtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v w : Value}
    (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) :
    BC.Subtype D Δ.toBC Γ Α w.toBC v.toBC := by
  cases v with
  | ifThenElse s b c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
        (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype hb' hv.1 hw.1
      simp only [Value.toBC]
      cases b with
      | false => exact .ifThenElse rfl rfl (.refl rfl) hc
      | true => exact .ifThenElse rfl rfl hc (.refl rfl)
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.toBC])
          | true => exact .refl (by simp only [Value.toBC])
      | true =>
          /- TODO(sb-change): the reserved loan's current value is well formed at
             `filterLe Γ (some a₀) Α` (LLBCα reserved-loan clause), so the recursive call
             yields the content decrease at that index; BC Subtype-ReservedLoan on the
             image `RL α p c.toBC β f` needs it at the smaller `filterLe Γ α Α` (α ≤ a₀).
             COUNTER-EXAMPLE: Γ with live α, a₀, α₁, b, δ, γ, `α ≤ a₀`, `δ ≤ a₀`, `δ ≤ γ`,
             `δ ≤ b`, `α₁ ≤ b`, `δ ≰ α`; Α = {γ}. Content
             c = `RB true ℓ' α₁ α₁ (SL δ u32) [u32] b (some b) u32` (sequence step
             `SL δ u32 ≤ u32` subsumed by δ ∈ filterLe Γ b (filterLe Γ a₀ {γ})), d = the same with the replicated suffix
             `[SL δ u32]` (CyclicRepr: `SL δ u32 ≤shared u32` by SharedLoan-Left);
             v = `RL true ℓ a₀ α τ_p c vis β₀ β τ_f []`, w = v with d. No cyclic mutable
             loans, so OrdinaryBases holds; v, w are well formed. The goal
             `RL α τ_p (RB α₁ (SL δ u32) b u32) β τ_f ≤ RL α τ_p (RB α₁ u32 b u32) β τ_f`
             at {γ} needs (α live; only Subtype-ReservedLoan relates the contents)
             `SL δ u32 ≤ u32` at `filterLe Γ b (filterLe Γ α {γ})`, which is empty of
             anything above δ (δ ≰ α); δ is live, so neither SharedLoan-Subsumed nor
             SharedLoan-Dead-Left applies. Needs the snapshot refactor (tracked index). -/
          sorry
  | resBorrow res_b =>
      obtain ⟨ts', rfl, hts, hviews⟩ := h.invert
      rcases hts with rfl | rfl
      · exact .refl rfl
      · /- TODO(sb-change): R1 puts the reserved borrow's sequence at
           `filterLe Γ (some b₀) Α` (borrow lifetime bound b₀), while the BC image
           (`MB β f (latestFuture p ts)` for `res = false`, `RB α (latestFuture p ts) β f`
           for `res = true`) checks the replicated-base decrease `p ≤ latestFuture p ts`
           at the smaller `filterLe Γ β Α` (β ≤ b₀); for `res = false` the dead α no
           longer bounds the index.
           COUNTER-EXAMPLE: Γ with live β, b₀, γ, δ, α₀ ≤ α, α₀ ≤ b₀, `β ≤ b₀`,
           `δ ≤ b₀`, `δ ≤ γ`, `δ ≰ β`; Α = {γ}; v = `RB res ℓ α₀ α (SL δ u32) [u32] b₀
           (some β) u32` (α dead when `res = false`; sequence step `SL δ u32 ≤ u32`
           subsumed by δ ∈ filterLe Γ b₀ {γ}), w = v with the replicated suffix
           `[SL δ u32]` (`SL δ u32 ≤shared u32` by SharedLoan-Left). Both are well
           formed and OrdinaryBases holds (no cyclic mutable loan), but the image
           decrease needs `SL δ u32 ≤ u32` at `filterLe Γ β {γ}`, whose members are all
           ≤ β, so the live δ is neither subsumed nor dead. Same filter-index gap as the
           cyclic reserved borrow below. -/
        sorry
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      obtain ⟨p', ts', rfl, hp, hts, hviews⟩ := h.invert
      rcases hts with rfl | rfl
      · cases ts' with
        | nil =>
            simp only [Value.toBC, latestFuture]
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hp.mono_alpha (Finset.empty_subset _))
        | cons τ ts => exact .refl (by simp only [Value.toBC, latestFuture])
      · simp only [Value.toBC]
        /- TODO(sb-change): the cyclic reserved borrow's future-view sequence is now
           well formed at `filterLe Γ (some b₀) Α` (rule change 6), but its BC image is a
           mutable borrow of lifetime `β ≤ b₀`, whose content step `Subtype-MutableBorrow`
           checks at the smaller `filterLe Γ β Α`; nothing bounds b₀ by β.
           COUNTER-EXAMPLE: Γ with live β, b₀, γ, δ, `β ≤ b₀`, `δ ≤ b₀`, `δ ≤ γ`, `δ ≰ β`;
           Α = {γ}; v = `CRB ℓ b₀ β u32 (SL δ u32) [u32]` (sequence step `SL δ u32 ≤ u32`
           subsumed by δ ∈ filterLe Γ b₀ {γ}), w = `CRB ℓ b₀ β u32 (SL δ u32) [SL δ u32]`
           (the replicated-base representation). Both are well formed, but
           `MB β u32 (SL δ u32) ≤ MB β u32 u32` at Α needs `SL δ u32 ≤ u32` at
           `filterLe Γ β {γ}`, whose members are all ≤ β, so δ is neither dead nor
           subsumed.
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
           filter-index gap.
           ROUND 11: R1 aligns the LLBCα sequence with the borrow bound b₀ but the BC image
           still filters by the current β ≤ b₀, so the counter-example above stands. -/
        sorry
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | ⟨rfl, rfl⟩
      · exact .refl (by simp only [Value.toBC])
      · have hb' := hb.subread (.activatedResLoan rfl rfl (.base rfl rfl))
          (.activatedResLoan rfl rfl (.base rfl rfl))
        have hchild := hr.toBC_subtype hb' hv.2.2.1 hw.2.2.1
        have hfuture : BC.Subtype D Δ.toBC Γ Α d.toBC f :=
          .transRule (.transRule hchild hv.2.2.2)
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
        simp only [Value.toBC]
        exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hfuture
  | activatedResBorrow =>
      obtain ⟨d, p', rfl, hp, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) hp.of_empty_alpha (.refl rfl)
  | cyclicResLoan vis =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases vis with
      | false | true => exact .refl (by simp only [Value.toBC])
  | lit l | mutLoan vis ℓ α₀ α τ_f τs =>
      rw [h.invert]
      exact .refl rfl
  | var name c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ, rfl, hs⟩ := h.invert
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.refl rfl) hs
  | cyclicMutBorrow ℓ Α_c α τ_p τ_c c | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | deadMutBorrow α τ_p τ_c c | deadShrBorrow α τ c | bot c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefBox rfl rfl (.base rfl rfl))
        (Read.derefBox rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_subtype hb' hv hw)
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      /- TODO(sb-change): the mutable-borrow contents are well-formed at
         `filterLe Γ (some α₀) Α` (LLBCα filters by the original lifetime `α₀`), so the
         recursive call yields BC subtyping there; `Subtype-MutableBorrow` wants it at the
         smaller `filterLe Γ α Α` (BC filters by the current lifetime `α ≤ α₀`).
         COUNTER-EXAMPLE: v = `MB ℓ α₀ α T c` with frozen `α, α₀, γ, γ'`, `α ≤ α₀`,
         `γ ≤ α₀`, `γ ≤ γ'`, `γ ≰ α`, Α = {γ'}; c the abstract (`cons = false`) value of
         `struct T { x : u32 }` whose field is `SL true ℓ₂ γ 0u32` (well formed at
         `filterLe Γ (some α₀) Α ∋ γ` by Subtype-SharedLoan-Subsumed), and w = v with c's
         ADT exposed (the hidden snapshot), so `CyclicRepr` holds: the required
         `T { x : SL γ u32 } ≤ T` at `filterLe Γ α Α` needs the underivable
         `SL γ u32 ≤ u32` at that filter.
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
         files), a `vis' ≠ vis` case in `CyclicRepr` and all its lemmas, and a lemma that typing at
         Α against a loan-free field type justifies every visible loan it eliminates. -/
      sorry
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))
        (Read.fakeMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (hr.toBC_subtype hb' hv hw)
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))
        (Read.shrLoan rfl rfl (.base rfl rfl))
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hr.toBC_subtype hb' hv.2 hw.2
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.refl rfl) (hr.toBC_subtype hb' hv.2 hw.2)
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨σ, hs, hsub⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      have heq := Read.det hs (.base rfl rfl)
      subst w
      have hlatest := hv.2.1.mem_subtype (latestFuture_mem τ_f τs)
      have hsub' : BC.Subtype D Δ.toBC Γ Α σ τ_f :=
        hsub.mono_alpha (Finset.empty_subset Α)
      have hs' := BC.Subtype.trans hsub' hlatest
      cases vis with
      | false => simpa only [Value.toBC, latest_repeat] using hs'
      | true =>
          simpa only [Value.toBC, latest_repeat] using
            (BC.Subtype.mutLoan rfl rfl (.refl rfl) hs')
  | tuple cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < ds.length := by simpa using hi
      have hi₀ : i < cs.length := by omega
      have hb' := hb.subread
        (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        (Read.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hr.forall₂.get hi₀ hi').toBC_subtype hb'
          (Values.WellFormed.get hv i hi₀) (Values.WellFormed.get hw i hi')
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hcs, hhead⟩ := hv
      have hlen := hr.forall₂.length_eq
      have hsubfields : ∀ i (hi : i < ds.length) (hi₀ : i < cs.length),
          BC.Subtype D Δ.toBC Γ Α ds[i].toBC cs[i].toBC := by
        intro i hi hi₀
        have hb' := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact (hr.forall₂.get hi₀ hi).toBC_subtype hb'
          (Values.WellFormed.get hcs i hi₀) (Values.WellFormed.get hw.2.1 i hi)
      cases cons with
      | true =>
          have hflag' : cons' = true := by
            rcases hflag with ⟨he, _⟩ | ⟨he, _⟩
            · exact he
            · cases he
          subst cons'
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp [hlen]) ?_
          intro i hi
          simpa only [List.getElem_map] using hsubfields i (by simpa using hi) (by simpa [hlen] using hi)
      | false =>
          cases cons' with
          | false =>
              have he : αs' = αs := by
                rcases hflag with ⟨_, he⟩ | ⟨_, he, _⟩
                · exact he
                · cases he
              subst αs'
              cases αs with
              | none => exact .refl (by simp only [Value.toBC])
              | some αs => exact .refl (by simp only [Value.toBC])
          | true =>
              have hnone : αs' = none := by
                rcases hflag with ⟨he, _⟩ | ⟨_, _, he⟩
                · cases he
                · exact he
              subst αs'
              cases αs with
              | none => have he := hshape.mpr rfl; cases he
              | some αs =>
                  simp only [Option.getD_some] at hfields
                  obtain ⟨hl, hcompat, htyped⟩ := hfields (T_d.fieldTypes c αs τs) rfl
                  simp only [Value.toBC]
                  refine .consAdt rfl rfl hT (hαs αs rfl) rfl
                    (fun _ _ => .refl rfl) hc rfl (by simp [← hlen, hl]) ?_
                  intro i hi
                  have hi' : i < ds.length := by simpa using hi
                  have hi₀ : i < cs.length := by omega
                  simpa only [List.getElem_map] using
                    BC.Subtype.trans (hsubfields i hi' hi₀) (htyped trivial i hi₀ (by omega))
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end
