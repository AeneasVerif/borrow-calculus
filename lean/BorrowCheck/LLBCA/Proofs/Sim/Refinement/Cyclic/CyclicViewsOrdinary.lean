module

public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsTyping
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The image facts of a cyclic representation: every cyclic mutable loan and every
    (cyclic) reserved borrow of the old value has, at the same path of the new value,
    a node of the same kind whose latest future view lies below the old one at the
    empty index, and every abstract ADT of the old value has, at the same path, a node
    whose image lies below the abstract one at the empty index. Being index-free, these
    facts survive every filter of the BC image. The operational representation
    relation itself requires only shared bounds. -/
structure CyclicRepr.OrdinaryBases (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v w : Value) : Prop where
  cml : ∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
    Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ σ σs, Read w P (.cyclicMutLoan vis ℓ Α_c α σ σs) ∧
      BC.Subtype D Δ.toBC Γ ∅ (latestFuture σ σs) (latestFuture τ_f τs)
  rb : ∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Ty}
    {ts : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Ty},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    ∃ ts', Read w P (.resBorrow res ℓ α₀ α p ts' β₀ β f₀ f) ∧
      BC.Subtype D Δ.toBC Γ ∅ (latestFuture p ts') (latestFuture p ts)
  crb : ∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    ∃ p' ts', Read w P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p' ts') ∧
      BC.Subtype D Δ.toBC Γ ∅ (latestFuture p' ts') (latestFuture p ts)
  adt : ∀ {P : PathElems} {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Ty} {cs : List Value} {d : Value},
    Read v P (.adt T n false αs τs cs) → Read w P d →
    BC.Subtype D Δ.toBC Γ ∅ d.toBC (Value.adt T n false αs τs cs).toBC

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
  adt hr hd' := h.adt (hc.append hr) (hd.append hd')

theorem CyclicRepr.OrdinaryBases.root_cml
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f σ : BC.Ty} {τs σs : List BC.Ty}
    (h : CyclicRepr.OrdinaryBases D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α σ σs)) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture σ σs) (latestFuture τ_f τs) := by
  obtain ⟨σ', σs', hr, hs⟩ := h.cml (.base rfl rfl)
  have heq := Read.det hr (.base rfl rfl)
  cases heq
  exact hs

theorem CyclicRepr.OrdinaryBases.root_rb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Ty}
    {ts ts' : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Ty}
    (h : CyclicRepr.OrdinaryBases D Δ Γ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow res ℓ α₀ α p ts' β₀ β f₀ f)) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture p ts') (latestFuture p ts) := by
  obtain ⟨ts'', hr, hs⟩ := h.rb (.base rfl rfl)
  have heq := Read.det hr (.base rfl rfl)
  cases heq
  exact hs

theorem CyclicRepr.OrdinaryBases.root_crb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {f₀ f p p' : BC.Ty} {ts ts' : List BC.Ty}
    (h : CyclicRepr.OrdinaryBases D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p' ts')) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture p' ts') (latestFuture p ts) := by
  obtain ⟨p'', ts'', hr, hs⟩ := h.crb (.base rfl rfl)
  have heq := Read.det hr (.base rfl rfl)
  cases heq
  exact hs

/-- Index-free ordinary decrease: the new image lies below the old one at the empty
    index, hence at every index. The image facts of `CyclicRepr.OrdinaryBases` make
    every future-view, reserved-borrow and abstract-ADT step index-free. -/
theorem CyclicRepr.toBC_subtype_empty
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w) (hv : v.WeakWellFormed D Δ)
    (hD : D.WellFormed := by assumption) :
    BC.Subtype D Δ.toBC Γ ∅ w.toBC v.toBC := by
  cases v with
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, τ', rfl, hτ, hr⟩ := h.invert
      have hb' := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
        (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype_empty hb' hv.1
      obtain ⟨F, hF⟩ := hτ
      have hτ' : BC.Subtype D Δ.toBC Γ ∅ τ' τ := hF.le hD hv.2.1 Γ ∅
      simp only [Value.toBC]
      cases b with
      | false => exact .ifThenElse rfl rfl hτ' hc
      | true => exact .ifThenElse rfl rfl hc hτ'
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, ts', rfl, ⟨xs, -, hx⟩, hr⟩ := h.invert
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact hx
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.refl) hx
      | true =>
          have hb' := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
            (Read.resLoan rfl rfl (.base rfl rfl))
          have hc := hr.toBC_subtype_empty hb' hv.1
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl) (.refl) (.refl) hc.of_empty_alpha hx
  | resBorrow res ℓ a₀ α p ts b₀ β f =>
      obtain ⟨ts', rfl, -⟩ := h.invert
      have hl := hb.root_rb
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.refl) (.refl) hl.of_empty_alpha
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some _) (α' := some _) rfl rfl (.refl) (.refl)
            hl.of_empty_alpha (.refl)
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      obtain ⟨p', ts', rfl, -, -⟩ := h.invert
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl) (.refl) hb.root_crb.of_empty_alpha
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | hf
      · exact .reflOld (by simp only [Value.toBC])
      · simp only [Value.toBC]
        exact .resLoan rfl rfl (.refl) (.refl) (.refl)
          (.refl) hf
  | activatedResBorrow =>
      obtain ⟨d, p', rfl, hp, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (.refl) (.refl) hp.of_empty_alpha (.refl)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      obtain ⟨d, ts', rfl, ⟨xs, -, hx⟩, hr⟩ := h.invert
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hx
      | true =>
          simp only [Value.toBC]
          exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl) hx
  | lit l =>
      rw [h.invert]
      exact .refl
  | fnPtr f τs τ_fn =>
      rw [h.invert]
      exact .refl
  | mutLoan vis ℓ α₀ α τ_f τs =>
      obtain ⟨τs', rfl, xs, -, hx⟩ := h.invert
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hx
      | true =>
          simp only [Value.toBC]
          exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl) hx
  | var name c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ, rfl, hs⟩ := h.invert
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.refl) hs
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, τs', rfl, ⟨xs, -, hx⟩, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl) hx
  | deadMutBorrow α τ_p τ_c c | deadShrBorrow α τ c | bot c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefBox rfl rfl (.base rfl rfl))
        (Read.derefBox rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_subtype_empty hb' hv)
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
        (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype_empty hb' hv.2.1
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl) (.refl) hc.of_empty_alpha
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))
        (Read.fakeMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl) (hr.toBC_subtype_empty hb' hv)
  | shrLoan vis ℓ α c =>
      obtain ⟨vis', d, rfl, hvis, hr⟩ := h.invert
      have hb' := hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))
        (Read.shrLoan rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype_empty hb' hv
      cases vis with
      | false =>
          have hvis' : vis' = false := by
            rcases hvis with h | h
            · exact h
            · exact h
          subst hvis'
          simp only [Value.toBC]
          exact hc
      | true =>
          cases vis' with
          | false =>
              simp only [Value.toBC]
              exact .shrLoanRightOld rfl rfl hc.of_empty_alpha
          | true =>
              simp only [Value.toBC]
              exact .shrLoan rfl rfl (.refl) hc.of_empty_alpha
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨σ, σs, rfl, -, -⟩ := h.invert
      have hl := hb.root_cml
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hl
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.refl) hl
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
          (Values.WeakWellFormed.get hv (List.getElem?_eq_getElem hi₀))
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      cases cons with
      | true =>
          have hflag' : cons' = true := by
            rcases hflag with ⟨he, _⟩ | ⟨he, _⟩
            · exact he
            · cases he
          subst cons'
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl)
            (by simp [hlen]) ?_
          intro i hi
          have hi' : i < ds.length := by simpa using hi
          have hi₀ : i < cs.length := by simpa [hlen] using hi
          have hb' := hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
          simpa only [List.getElem_map, List.get_eq_getElem] using
            (hr.forall₂.get hi₀ hi').toBC_subtype_empty hb'
              (Values.WeakWellFormed.get hv.2.1 (List.getElem?_eq_getElem hi₀))
      | false => exact hb.adt (.base rfl rfl) (.base rfl rfl)
  | variants T c τs cs V =>
      rcases h.invert with ⟨ds, V', rfl, ⟨F, hF⟩, hr⟩ | ⟨ds, rfl, hr⟩
      case inr =>
        have hlen := hr.forall₂.length_eq
        obtain ⟨T_d, hd, hn, hbc, -⟩ := hv.2.1
        simp only [Value.toBC]
        have h₁ : BC.Subtype D Δ.toBC Γ ∅ (.cons T c τs (ds.map Value.toBC))
            (.cons T c τs (cs.map Value.toBC)) := by
          refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp [hlen]) ?_
          intro i hi
          have hi' : i < ds.length := by simpa using hi
          have hi₀ : i < cs.length := by simpa [hlen] using hi
          have hb' := hb.subread
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
          simpa only [List.getElem_map, List.get_eq_getElem] using
            (hr.forall₂.get hi₀ hi').toBC_subtype_empty hb'
              (Values.WeakWellFormed.get hv.2.2 (List.getElem?_eq_getElem hi₀))
        exact BC.Subtype.trans h₁ (BC.SubtypeM.cons_to_variants_set hbc hd hn)
      have hlen := hr.forall₂.length_eq
      have hwS := hv.toBCWF
      obtain ⟨T_d, -, -, hbc, -⟩ := hv.2.1
      simp only [Value.toBC] at hwS ⊢
      have h₂ : BC.Subtype D Δ.toBC Γ ∅
          (.variants T τs (V.set c (some (ds.map Value.toBC))))
          (.variants T τs (V.set c (some (cs.map Value.toBC)))) := by
        refine BC.SubtypeM.variants_set_fields_of_set hbc (by simp [hlen]) (fun i hi _ => ?_)
        have hi' : i < ds.length := by simpa using hi
        have hi₀ : i < cs.length := by simpa [hlen] using hi
        have hb' := hb.subread
          (Read.fieldVariants rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Read.fieldVariants rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        simpa only [List.getElem_map, List.get_eq_getElem] using
          (hr.forall₂.get hi₀ hi').toBC_subtype_empty hb'
            (Values.WeakWellFormed.get hv.2.2 (List.getElem?_eq_getElem hi₀))
      exact BC.Subtype.trans
        ((hF.variants_set c (some (ds.map Value.toBC))).le hD (h₂.wf_bwd hD hwS) Γ ∅) h₂
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Ordinary decrease at any index: the index-free decrease
    `CyclicRepr.toBC_subtype_empty`, weakened. -/
theorem CyclicRepr.toBC_subtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v w : Value}
    (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w) (hv : v.WeakWellFormed D Δ)
    (hD : D.WellFormed := by assumption) :
    BC.Subtype D Δ.toBC Γ Α w.toBC v.toBC :=
  (h.toBC_subtype_empty hb hv).of_empty_alpha


/-- Latest future views decrease sharedly when the base and every suffix entry do. -/
theorem latestFuture_sharedSubtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ' τ : BC.Ty} {τs' τs : List BC.Ty}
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
    {Α Α' : BC.LftSet} {allow allow' : Bool} {v w : Value}
    (hD : D.WellFormed)
    (h : CyclicRepr D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α' allow') :
    BC.SharedSubtype D Δ.toBC Γ w.toBC v.toBC := by
  cases v with
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, τ', rfl, hτ, hr⟩ := h.invert
      have hc := hr.toBC_sharedSubtype hD hv.1 hw.1
      obtain ⟨F, hF⟩ := hτ
      have hτ' : BC.SharedSubtype D Δ.toBC Γ τ' τ := hF.shared hD (hv.weak hD).2.1 Γ
      simp only [Value.toBC]
      cases b with
      | false => exact .ifThenElse rfl rfl hτ' hc
      | true => exact .ifThenElse rfl rfl hc hτ'
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, ts', rfl, ⟨xs, -, hx⟩, hr⟩ := h.invert
      have hlw : (latestFuture f ts').WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.latestFuture hw.2.2.2.2.2.2.2.2.2.2.1.toL
          (fun _x _hx => (hw.2.2.2.2.2.2.2.2.2.2.2 _x _hx).toL)
      have hxs := hx.toSharedRec
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact hxs
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.refl) hxs
      | true =>
          have hc := hr.toBC_sharedSubtype hD hv.2.2.2.1 hw.2.2.2.1
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl) (.refl) (.refl)
              hc.of_empty_alpha hxs
  | resBorrow res ℓ a₀ α p ts b₀ β f₀ f =>
      obtain ⟨ts', rfl, σs, hviews, xs, -, hx⟩ := h.invert
      have hlw : (latestFuture p ts').WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.latestFuture hw.2.2.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2.2.2.2 _x _hx).toL)
      have hl := BC.SubtypeM.trans (hx.toSharedRec)
        (latestFuture_sharedSubtype (τ := p) (.refl) hviews)
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.refl) (.refl) hl.of_empty_alpha
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some _) (α' := some _) rfl rfl (.refl) (.refl)
              hl.of_empty_alpha (.refl)
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      obtain ⟨p', ts', rfl, hp, σs, hviews, xs, -, hx⟩ := h.invert
      have hp' := hp.toSharedRec
      have hlw : (latestFuture p' ts').WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.latestFuture hw.2.2.2.2.2.2.1.toL (fun _x _hx => (hw.2.2.2.2.2.2.2 _x _hx).toL)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl) (.refl)
        (BC.SubtypeM.trans (hx.toSharedRec).of_empty_alpha (latestFuture_sharedSubtype hp'
            hviews).of_empty_alpha)
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | hf
      · exact .reflOld (by simp only [Value.toBC])
      · have hsub : BC.Subtype D Δ.toBC Γ Α (.resLoan α p c β f')
            (.resLoan α p c β f) :=
          .resLoan rfl rfl (.refl) (.refl) (.refl)
            (.refl) hf.of_empty_alpha
        simp only [Value.toBC]
        exact hsub.toSharedRec
  | activatedResBorrow α p β f v =>
      obtain ⟨d, p', rfl, hp, hr⟩ := h.invert
      have hsub : BC.Subtype D Δ.toBC Γ Α (.resBorrow α p' β f) (.resBorrow α p β f) :=
        .resBorrow rfl rfl (.refl) (.refl) hp.of_empty_alpha (.refl)
      simp only [Value.toBC]
      exact hsub.toSharedRec
  | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      obtain ⟨d, ts', rfl, ⟨xs, -, hx⟩, hr⟩ := h.invert
      have hxs := hx.toSharedRec
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hxs
      | true =>
          simp only [Value.toBC]
          exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl) hxs
  | lit l =>
      rw [h.invert]
      exact .refl
  | fnPtr f τs τ_fn =>
      rw [h.invert]
      exact .refl
  | mutLoan vis ℓ α₀ α τ_f τs =>
      obtain ⟨τs', rfl, xs, -, hx⟩ := h.invert
      have hxs := hx.toSharedRec
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hxs
      | true =>
          simp only [Value.toBC]
          exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl) hxs
  | var name c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ, rfl, hs⟩ := h.invert
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.refl) hs
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, τs', rfl, ⟨xs, -, hx⟩, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl) (hx.toSharedRec)
  | deadMutBorrow α τ_p τ_c c | deadShrBorrow α τ c | bot c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_sharedSubtype hD hv hw)
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hc := hr.toBC_sharedSubtype hD hv.2.2.2.1 hw.2.2.2.1
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl) (.refl) hc.of_empty_alpha
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl) (hr.toBC_sharedSubtype hD hv hw)
  | shrLoan vis ℓ α c =>
      obtain ⟨vis', d, rfl, hvis, hr⟩ := h.invert
      have hc := hr.toBC_sharedSubtype hD hv.2 hw.2
      cases vis with
      | false =>
          have hvis' : vis' = false := by
            rcases hvis with h | h
            · exact h
            · exact h
          subst hvis'
          simp only [Value.toBC]
          exact hc
      | true =>
          cases vis' with
          | false =>
              simp only [Value.toBC]
              exact .shrLoanRightOld rfl rfl hc.of_empty_alpha
          | true =>
              simp only [Value.toBC]
              exact BC.SubtypeM.shrLoan_shared hc
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨τ'_f, τ's, rfl, hf, σs, hviews, xs, -, hx⟩ := h.invert
      have hl := BC.SubtypeM.trans
        (hx.toSharedRec)
        (latestFuture_sharedSubtype hf hviews)
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hl
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.refl) hl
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
  | variants T c τs cs V =>
      rcases h.invert with ⟨ds, V', rfl, ⟨F, hF⟩, hr⟩ | ⟨ds, rfl, hr⟩
      case inr =>
        obtain ⟨-, ⟨T_d, hd, hn, hbc, -⟩, hcs⟩ := hv
        have hlen := hr.forall₂.length_eq
        simp only [Value.toBC]
        have h₁ : BC.SharedSubtype D Δ.toBC Γ (.cons T c τs (ds.map Value.toBC))
            (.cons T c τs (cs.map Value.toBC)) := by
          refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp [hlen]) ?_
          intro i hi
          have hi' : i < ds.length := by simpa using hi
          have hi₀ : i < cs.length := by simpa [hlen] using hi
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
          simpa only [List.getElem_map, List.get_eq_getElem] using
            (hr.forall₂.get hi₀ hi').toBC_sharedSubtype hD
              (Values.WellFormed.get hcs i hi₀) (Values.WellFormed.get hw.2.1 i hi')
        exact BC.SubtypeM.trans h₁ (BC.SubtypeM.cons_to_variants_set hbc hd hn)
      have hwS := (hv.weak hD).toBCWF
      obtain ⟨-, ⟨T_d, -, -, hbc, -⟩, hcs⟩ := hv
      have hlen := hr.forall₂.length_eq
      simp only [Value.toBC] at hwS ⊢
      have h₂ : BC.SharedSubtype D Δ.toBC Γ
          (.variants T τs (V.set c (some (ds.map Value.toBC))))
          (.variants T τs (V.set c (some (cs.map Value.toBC)))) := by
        refine BC.SubtypeM.variants_set_fields_of_set hbc (by simp [hlen]) (fun i hi _ => ?_)
        have hi' : i < ds.length := by simpa using hi
        have hi₀ : i < cs.length := by simpa [hlen] using hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        simpa only [List.getElem_map, List.get_eq_getElem] using
          (hr.forall₂.get hi₀ hi').toBC_sharedSubtype hD
            (Values.WellFormed.get hcs i hi₀) (Values.WellFormed.get hw.2.2 i hi')
      exact BC.SubtypeM.trans
        ((hF.variants_set c (some (ds.map Value.toBC))).shared hD (h₂.wf_bwd hD hwS) Γ) h₂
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
          refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp [hlen]) ?_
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
              | none => exact .reflOld (by simp only [Value.toBC])
              | some αs => exact .reflOld (by simp only [Value.toBC])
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
                  simp only [Value.toBC, coeLft_eq_map]
                  refine .consAdtOld rfl rfl hT
                    (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs αs rfl) rfl
                    (fun _ _ => .refl) hc rfl (by simp [← hlen, hl]) ?_ hτs
                  intro i hi
                  have hi' : i < ds.length := by simpa using hi
                  have hi₀ : i < cs.length := by omega
                  have hcw := (Values.WellFormed.get hcs i hi₀).toBC
                  simpa only [List.getElem_map] using
                    BC.SubtypeM.trans (hsubfields i hi' hi₀)
                      ((htyped trivial i hi₀ (by omega)).toSharedRec)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end
