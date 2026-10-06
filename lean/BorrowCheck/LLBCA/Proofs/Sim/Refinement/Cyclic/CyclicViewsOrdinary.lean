module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsTyping
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The image facts of a cyclic representation: every cyclic mutable loan and every
    (cyclic) reserved borrow of the old value has, at the same path of the new value,
    a node of the same kind whose latest future view lies below the old one at the
    empty index. Being index-free, these facts survive every filter of the BC image.
    The operational representation relation itself requires only shared bounds. -/
structure CyclicRepr.OrdinaryBases (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v w : Value) : Prop where
  cml : ∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ σ σs, Read w P (.cyclicMutLoan vis ℓ Α_c α σ σs) ∧
      BC.Subtype D Δ.toBC Γ ∅ (latestFuture σ σs) (latestFuture τ_f τs)
  rb : ∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f : BC.Value},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f) →
    ∃ ts', Read w P (.resBorrow res ℓ α₀ α p ts' β₀ β f) ∧
      BC.Subtype D Δ.toBC Γ ∅ (latestFuture p ts') (latestFuture p ts)
  crb : ∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f p : BC.Value} {ts : List BC.Value},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f p ts) →
    ∃ p' ts', Read w P (.cyclicResBorrow ℓ Α_c β₀ β f p' ts') ∧
      BC.Subtype D Δ.toBC Γ ∅ (latestFuture p' ts') (latestFuture p ts)

theorem CyclicRepr.OrdinaryBases.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w c d : Value} {P : PathElems}
    (h : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hc : Read v P c) (hd : Read w P d) :
    CyclicRepr.OrdinaryBases D Δ Γ c d where
  cml hr := by
    obtain ⟨σ, σs, hs, hb⟩ := h.cml (hc.append hr)
    obtain ⟨mid, hm, ht⟩ := hs.split
    have heq := hd.det hm
    subst mid
    exact ⟨σ, σs, ht, hb⟩
  rb hr := by
    obtain ⟨ts', hs, hb⟩ := h.rb (hc.append hr)
    obtain ⟨mid, hm, ht⟩ := hs.split
    have heq := hd.det hm
    subst mid
    exact ⟨ts', ht, hb⟩
  crb hr := by
    obtain ⟨p', ts', hs, hb⟩ := h.crb (hc.append hr)
    obtain ⟨mid, hm, ht⟩ := hs.split
    have heq := hd.det hm
    subst mid
    exact ⟨p', ts', ht, hb⟩

theorem CyclicRepr.OrdinaryBases.root_cml
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f σ : BC.Value} {τs σs : List BC.Value}
    (h : CyclicRepr.OrdinaryBases D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α σ σs)) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture σ σs) (latestFuture τ_f τs) := by
  obtain ⟨σ', σs', hr, hs⟩ := h.cml (.base rfl rfl)
  have heq := Read.det hr (.base rfl rfl)
  cases heq
  exact hs

theorem CyclicRepr.OrdinaryBases.root_rb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts ts' : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f : BC.Value}
    (h : CyclicRepr.OrdinaryBases D Δ Γ (.resBorrow res ℓ α₀ α p ts β₀ β f)
      (.resBorrow res ℓ α₀ α p ts' β₀ β f)) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture p ts') (latestFuture p ts) := by
  obtain ⟨ts'', hr, hs⟩ := h.rb (.base rfl rfl)
  have heq := Read.det hr (.base rfl rfl)
  cases heq
  exact hs

theorem CyclicRepr.OrdinaryBases.root_crb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {f p p' : BC.Value} {ts ts' : List BC.Value}
    (h : CyclicRepr.OrdinaryBases D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β f p ts)
      (.cyclicResBorrow ℓ Α_c β₀ β f p' ts')) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture p' ts') (latestFuture p ts) := by
  obtain ⟨p'', ts'', hr, hs⟩ := h.crb (.base rfl rfl)
  have heq := Read.det hr (.base rfl rfl)
  cases heq
  exact hs

/-- Index-free ordinary decrease: the new image lies below the old one at the empty
    index, hence at every index. The image facts of `CyclicRepr.OrdinaryBases` make
    every future-view and reserved-borrow step index-free; what is left are the two
    steps that replay a typing stored at the value's own index. -/
theorem CyclicRepr.toBC_subtype_empty
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v w : Value}
    (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) :
    BC.Subtype D Δ.toBC Γ ∅ w.toBC v.toBC := by
  cases v with
  | ifThenElse s b c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
        (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype_empty hb' hv.1 hw.1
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
          have hb' := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
            (Read.resLoan rfl rfl (.base rfl rfl))
          have hc := hr.toBC_subtype_empty hb' hv.2.2.2.1 hw.2.2.2.1
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hc.of_empty_alpha
            (.refl rfl)
  | resBorrow res ℓ a₀ α p ts b₀ β f =>
      obtain ⟨ts', rfl, -⟩ := h.invert
      have hl := hb.root_rb
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hl.of_empty_alpha
      | true =>
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) hl.of_empty_alpha (.refl rfl)
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      obtain ⟨p', ts', rfl, -, -⟩ := h.invert
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hb.root_crb.of_empty_alpha
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | ⟨rfl, rfl⟩
      · exact .refl (by simp only [Value.toBC])
      · /- TODO(proof): the hidden snapshot synchronizes an empty-future activated loan's
           future annotation with the new payload image, `f' = d.toBC`; the image step
           `RL α p c none d.toBC ≤ RL α p c none f` checks `d.toBC ≤ f` at the empty index.
           The recursive call gives `d.toBC ≤ v.toBC` at `∅`, but `Value.WellFormed` only
           types the payload `v.toBC ≤ ML none f` at the activated loan's own index `Α`
           (`CyclicRepr.toBC_subtype` below closes this case at `Α`). Closing it at `∅`
           needs a payload typing at `∅`, i.e. that no visible shared loan of the payload
           is justified by `Α` alone. Since `cyclicSetJustified` was removed (coverage
           conjuncts are index-based), hiding such a loan in the proof-only snapshot is
           legal (`Value.WellFormed.hideSubsumed`, `Write.hideSubsumed_wellFormed`).
           Hiding is not sufficient, though: the loan justified by `Α` alone may sit in a
           BC annotation of the payload (e.g. the future of a live mutable loan, typed by
           Subtype-MutableLoan then Subtype-SharedLoan-Subsumed), which no LLBCα-level
           hiding can reach; see the exposure case below for a concrete state. Closing
           this needs the snapshot to also erase such annotations (e.g. an erased view
           appended to the suffix of each mutable / reserved / cyclic reserved loan,
           keyed by loan id, plus the id-less virtual-loan and activated-loan futures),
           together with an erasure lemma `snap.toBC ≤ y` at `∅` from `src.toBC ≤ y` at a
           covered index. -/
        sorry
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
      exact .box rfl rfl (hr.toBC_subtype_empty hb' hv hw)
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
        (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype_empty hb' hv.2.2.1 hw.2.2.1
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hc.of_empty_alpha
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))
        (Read.fakeMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (hr.toBC_subtype_empty hb' hv hw)
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))
        (Read.shrLoan rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype_empty hb' hv.2 hw.2
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hc
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.refl rfl) hc.of_empty_alpha
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨σ, σs, rfl, -, -⟩ := h.invert
      have hl := hb.root_cml
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hl
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.refl rfl) hl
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
        (hr.forall₂.get hi₀ hi').toBC_subtype_empty hb'
          (Values.WellFormed.get hv i hi₀) (Values.WellFormed.get hw i hi')
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hcs, hhead⟩ := hv
      have hlen := hr.forall₂.length_eq
      have hsubfields : ∀ i (hi : i < ds.length) (hi₀ : i < cs.length),
          BC.Subtype D Δ.toBC Γ ∅ ds[i].toBC cs[i].toBC := by
        intro i hi hi₀
        have hb' := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact (hr.forall₂.get hi₀ hi).toBC_subtype_empty hb'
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
          simpa only [List.getElem_map] using
            hsubfields i (by simpa using hi) (by simpa [hlen] using hi)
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
              /- TODO(proof): exposing an abstract ADT replays its field typing,
                 which `Value.WellFormed` stores at the ADT's own index `Α`
                 (`CyclicRepr.toBC_subtype` below closes this case at `Α`), while this
                 index-free decrease needs it at `∅`. A visible shared loan of a field
                 may be justified only by `Α` (Subtype-SharedLoan-Subsumed); the repair is
                 to hide it in the proof-only snapshot (feas-snap-hiding.md, problem C).
                 This used to be blocked by `cyclicSetJustified` (hiding the only visible
                 justifier of a cycle-set member); with the coverage conjuncts, which
                 only read the index, it is legal, and the hiding lemmas now exist
                 (`Value.WellFormed.hideSubsumed`, `Write.hideSubsumed_wellFormed`, in
                 `Typing/HideSubsumed.lean`).
                 Hiding value-level loans is not sufficient: the loan justified by `Α`
                 may be a BC annotation, which the snapshot keeps. State (all lifetimes
                 live, no constraints): a CMB whose content, typed at `∅`, is
                   tuple [SL true ℓ' h (box (CML false ℓ {h} none τ [])),
                          adt T 0 false (some []) [ML γ u32]
                            [ML true ℓ₂ γ γ (SL h u32) []]]
                 with `Α_c = {h}` (justified by `ℓ'`), `T<X>` an enum with two
                 constructors and field `X`, and `MB ℓ₂ γ γ (SL h u32) _` elsewhere.
                 The field typing at the content index is
                 `ML γ (SL h u32) ≤ ML γ u32` (Subtype-MutableLoan, then
                 Subtype-SharedLoan-Subsumed with `h ∈ Α_c`). The tuple's BC index is
                 `∅`, so the exposed image needs `SL h u32 ≤ u32` at `∅`, which is
                 underivable while `h` is live; and `SL h u32` is the future annotation
                 of `ℓ₂`, which hiding cannot touch. So the snapshot would break the CMB
                 clause of the snapshotted environment. A fix must also erase such
                 annotations in the snapshot (e.g. an erased view appended to the suffix
                 of mutable / reserved / cyclic reserved loans, keyed by loan id, which
                 keeps `relatedMutb` on the base future; the id-less virtual-loan and
                 activated-loan futures need an index-aware choice), with an erasure
                 lemma `snap.toBC ≤ y` at `∅` from `src.toBC ≤ y` at a covered index. -/
              sorry
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Ordinary decrease at the values' own index. The future-view and reserved-borrow
    steps, and the contents whose index BC filters by a smaller lifetime (reserved
    loans, mutable borrows), go through the index-free decrease
    `CyclicRepr.toBC_subtype_empty`; ADT exposure and activated-loan synchronization
    replay the typings stored at this index. In particular, lowering a shared
    borrow's current annotation uses Subtype-SharedBorrow, whose inner premise is
    shared subtyping, not ordinary subtyping. -/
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
  | resLoan | resBorrow | cyclicResBorrow | activatedResBorrow | cyclicResLoan
  | lit | mutLoan | var | shrBorrow | cyclicMutBorrow | virtualMutLoan
  | deadMutBorrow | deadShrBorrow | bot | mutBorrow | cyclicMutLoan =>
      exact (h.toBC_subtype_empty hb hv hw).of_empty_alpha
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
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefBox rfl rfl (.base rfl rfl))
        (Read.derefBox rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_subtype hb' hv hw)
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


/-- Latest future views decrease sharedly when the base and every suffix entry do. -/
theorem latestFuture_sharedSubtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ' τ : BC.Value} {τs' τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ τ' τ) (hs : List.Forall₂ (BC.SharedSubtype D Δ Γ) τs' τs) :
    BC.SharedSubtype D Δ Γ (latestFuture τ' τs') (latestFuture τ τs) := by
  induction hs generalizing τ' τ with
  | nil => exact h
  | cons hx _ ih => exact ih hx

/-- Shared decrease for the cyclic representation. Shared subtyping carries no
    lifetime-set index, so none of the filter-index gaps of the ordinary decrease
    `CyclicRepr.toBC_subtype` arise, and no uniform-base assumption is needed: CML and
    reserved-borrow suffixes only need their pointwise shared bounds. This is the form
    the reflection and observation consumers use. -/
theorem CyclicRepr.toBC_sharedSubtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v w : Value}
    (hD : D.WellFormed)
    (h : CyclicRepr D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ w.toBC v.toBC := by
  cases v with
  | ifThenElse s b c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hc := hr.toBC_sharedSubtype hD hv.1 hw.1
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
          have hc := hr.toBC_sharedSubtype hD hv.2.2.2.1 hw.2.2.2.1
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hc (.refl rfl)
  | resBorrow res ℓ a₀ α p ts b₀ β f =>
      obtain ⟨ts', rfl, hviews⟩ := h.invert
      have hl := latestFuture_sharedSubtype (τ := p) (.refl rfl) hviews
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hl
      | true =>
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) hl (.refl rfl)
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      obtain ⟨p', ts', rfl, hp, hviews⟩ := h.invert
      have hp' := hp.toShared hD hw.2.2.2.2.2.1
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (latestFuture_sharedSubtype hp' hviews)
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | ⟨rfl, rfl⟩
      · exact .refl (by simp only [Value.toBC])
      · have hchild := hr.toBC_sharedSubtype hD hv.2.2.1 hw.2.2.1
        have hfuture : BC.SharedSubtype D Δ.toBC Γ d.toBC f :=
          .transRule (.transRule hchild (hv.2.2.2.toShared hD hv.2.2.1.toBC))
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
        simp only [Value.toBC]
        exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hfuture
  | activatedResBorrow α p β f v =>
      obtain ⟨d, p', rfl, hp, hr⟩ := h.invert
      have hsub : BC.Subtype D Δ.toBC Γ Α (.resBorrow α p' β f) (.resBorrow α p β f) :=
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) hp.of_empty_alpha (.refl rfl)
      simp only [Value.toBC]
      exact hsub.toShared hD hw.1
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
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_sharedSubtype hD hv hw)
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hc := hr.toBC_sharedSubtype hD hv.2.2.1 hw.2.2.1
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hc
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (hr.toBC_sharedSubtype hD hv hw)
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hr.toBC_sharedSubtype hD hv.2 hw.2
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (hr.toBC_sharedSubtype hD hv.2 hw.2)
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨τ'_f, τ's, rfl, hf, hviews⟩ := h.invert
      have hl := latestFuture_sharedSubtype hf hviews
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hl
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.refl rfl) hl
  | tuple cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < ds.length := by simpa using hi
      have hi₀ : i < cs.length := by omega
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hr.forall₂.get hi₀ hi').toBC_sharedSubtype hD
          (Values.WellFormed.get hv i hi₀) (Values.WellFormed.get hw i hi')
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hcs, hhead⟩ := hv
      have hlen := hr.forall₂.length_eq
      have hsubfields : ∀ i (hi : i < ds.length) (hi₀ : i < cs.length),
          BC.SharedSubtype D Δ.toBC Γ ds[i].toBC cs[i].toBC := by
        intro i hi hi₀
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact (hr.forall₂.get hi₀ hi).toBC_sharedSubtype hD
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
          simpa only [List.getElem_map] using
            hsubfields i (by simpa using hi) (by simpa [hlen] using hi)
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
                  have hcw := (Values.WellFormed.get hcs i hi₀).toBC
                  simpa only [List.getElem_map] using
                    BC.SharedSubtype.transRule (hsubfields i hi' hi₀)
                      ((htyped trivial i hi₀ (by omega)).toShared hD hcw)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end
