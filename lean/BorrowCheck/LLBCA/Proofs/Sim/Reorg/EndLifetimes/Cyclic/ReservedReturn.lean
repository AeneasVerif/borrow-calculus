module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.RestoreCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem lifetimes_toBC_set_subset {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (h : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (acc : Finset Lifetime) :
    ((vs.set i new).map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) acc ⊆
      (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  intro x hx
  rcases BC.Values.mem_foldl_lifetimes_iff.mp hx with hx | ⟨τ, hτ, hxτ⟩
  · exact BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inl hx)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hτ
    refine BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ?_)
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · exact ⟨a.toBC, List.mem_map_of_mem ha, hxτ⟩
    · exact ⟨old.toBC, List.mem_map_of_mem (List.mem_of_getElem? hget), h hxτ⟩

/-- Replacing a physical subvalue by one whose BC image mentions fewer lifetimes can
    only shrink the lifetimes of the complete BC image. -/
theorem Write.toBC_lifetimes_subset {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hsub
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC, subset_refl]
  | derefBox hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC, BC.Value.lifetimes] using ih (hread.after_child rfl) hsub
  | ghost hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using ih (hread.after_child rfl) hsub
  | derefMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      simp only [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union subset_rfl hb
  | @ifThenElse source new target inner inner' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      cases b with
      | false =>
          simp only [Value.toBC, BC.Value.lifetimes, Bool.false_eq_true, if_false]
          exact Finset.union_subset_union subset_rfl hb
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes, if_true]
          exact Finset.union_subset_union hb subset_rfl
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union subset_rfl hb
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC, subset_refl]
          | true => simp only [Value.toBC, subset_refl]
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union
            (Finset.union_subset_union (Finset.union_subset_union subset_rfl hb) subset_rfl)
            subset_rfl
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC, subset_refl]
      | true => simp only [Value.toBC, subset_refl]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub
      simp only [Value.toBC, BC.Value.lifetimes]
      exact lifetimes_toBC_set_subset hget hb ∅
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC, subset_refl]
          | some αs => simp only [Value.toBC, subset_refl]
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact lifetimes_toBC_set_subset hget hb ∅

private theorem twoLinkChain {R : Value → Value → Prop} {source middle target : Value}
    (h₀ : R source middle) (h₁ : R middle target) :
    ∀ i, i < 2 → R ([source, middle, target][i]?.getD default)
      ([source, middle, target][i + 1]?.getD default) := by
  intro i hi
  cases i with
  | zero => exact h₀
  | succ i =>
      have he : i = 0 := by omega
      subst i
      exact h₁

theorem SequenceLinks.compose {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Λ : Finset LoanId} {source middle target : Value}
    (h₀ : SequenceLinks D Δ Γ Λ source middle) (h₁ : SequenceLinks D Δ Γ Λ middle target) :
    SequenceLinks D Δ Γ Λ source target :=
  { mutLoanTargets := Value.MutLoanTargets.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutLoanTargets h₁.mutLoanTargets)
    mutLoanOrigins := Value.MutLoanOrigins.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutLoanOrigins h₁.mutLoanOrigins)
    mutBorrowTargets := Value.MutBorrowTargets.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutBorrowTargets h₁.mutBorrowTargets)
    mutBorrowOrigins := Value.MutBorrowOrigins.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutBorrowOrigins h₁.mutBorrowOrigins)
    sharedLoanTargets := Value.SharedLoanTargets.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.sharedLoanTargets h₁.sharedLoanTargets)
    sharedLoanOriginsOrFresh := Value.SharedLoanOriginsOrFresh.chain
      (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.sharedLoanOriginsOrFresh h₁.sharedLoanOriginsOrFresh)
    sharedBorrowOrigins := Value.SharedBorrowOrigins.chain
      (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.sharedBorrowOrigins h₁.sharedBorrowOrigins)
    cyclicLinks := Value.CyclicLinksR.chain (fun _ => .refl) (fun _ _ _ h h' => h.trans h')
      (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.cyclicLinks h₁.cyclicLinks)
    reservedRecords := ReservedRecords.rel_trans h₀.reservedRecords h₁.reservedRecords }

/-- Cutting the hard CRB inside its actual owner current is locally safe.
    In particular, a Frozen occurrence would freeze its dead real lifetime,
    so this cut does not use the generic opaque-resolution admission. -/
theorem Value.cut_cyclicResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {current : Value} {P : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : Read current P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀))
    {Γv : LftCtx} (hval : current.AllValidLifetimes Γv)
    (hsrcHidden : current.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden) :
    ∃ cut, Write current P (.deadMutBorrow none f₀ f p (latestFuture p ts) []) cut ∧
      Value.EndWritePreserves D Δ Γ ∅ Alpha true current cut true := by
  have hb := hw.read_at hr
  have hβ : BC.LftDead (Γ.killSet Alpha) β := .leDead hd hb.1
  have hn : (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).WellFormed
      D Δ (Γ.killSet Alpha) ∅ true :=
    ⟨hb.2.2.1, .empty, hb.2.2.2.2.2.1,
      BC.Value.WellFormed.latestFuture hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2,
      hb.2.2.2.1,
      Pin.of_ext (BC.ExtSubtype.shared_change_alpha
        BC.ExtSubtypeMode.isShared_sharedStrict (BC.ExtSubtype.regular_to_shared
          BC.ExtSubtypeMode.isShared_sharedStrict hb.2.2.2.2.1.baseToLatest) ∅),
      hb.2.2.2.2.2.2.1⟩
  have he : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).Endable D Δ (Γ.killSet Alpha) := by
    intro he
    simp only [Value.Endable] at he ⊢
    rw [BC.LftVar.monadLift_eq_ofOpt] at he
    have he' := BC.Value.Endable_mutBorrow.mp he
    exact .mutBorrow (α := none) rfl (fun _ => he'.1 hβ) he'.2
  have hf : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).FrozenValue (Γ.killSet Alpha) →
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).FrozenValue (Γ.killSet Alpha) := by
    intro hf
    exact (hd.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)).elim
  have hs : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hβ) (.refl rfl) (.refl rfl)
  have ho : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC := by
    simp only [Value.toBC]
    exact BCOriginStep.mutBorrow_ge (.deadLe hβ) (BCOriginStep.refl rfl)
  obtain ⟨cut, hwrite⟩ := read_write_exists hr (.deadMutBorrow none f₀ f p (latestFuture p ts) [])
  have hbv := hval.read hr
  have hnewBC : ∀ x ∈ (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).toBC.lifetimes,
      x ∈ (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC.lifetimes ∨
        x ∉ (Γ.killSet Alpha).hidden :=
    Value.newBC_of_subset (by
      intro x hx
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · simp at hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx)
  have hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.deadMutBorrow none f₀ f p (latestFuture p ts) []) :=
    Value.EndWriteLeaf.of_step hD (hb.weak hD)
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own])
      trivial (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) ho hnewBC
      (fun _ _ _ => .deadMutBorrow rfl (fun _ h => by cases h))
  exact ⟨cut, hwrite, Value.endWrite_preserves hD hw (fun h => by cases h)
    hr hwrite hn (fun _ => Forgettable.deadMutBorrow_of_ext)
    he hf hs ho hval ⟨trivial, hbv.2.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hbv.2.2.2.2.2.1 hbv.2.2.2.2.2.2⟩
    (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
    (Value.fresh_of_hiddenAdt_eq_empty (by simp only [Value.hiddenAdt]))
    hnewBC hsrcHidden hleaf
    (Read.growAlong_of_congr hr (by simp only [Value.hiddenAdt]) (by simp [Value.retained]))⟩

/-- Prepare the actual two return sequences: the borrow's promise sequence
    uses the empty observer, then the owner's future sequence uses its ambient
    observer. The construction's availability set includes intermediate fresh
    loans while both resulting judgements retain the original loan set. -/
theorem Env.ReorgInvariant.prepare_cyclicResBorrow_return {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hreturn : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular (latestFuture p ts_b) f_b) :
    ∃ cut v_p v_f,
      Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []) cut ∧
      Value.EndWritePreserves D Δ Γ ∅ Alpha true current cut true ∧
      subtypedValSequence D Δ (.ext (Γ.killSet Alpha)) ∅ Ω.loanSet cut (p :: ts_b) v_p ∧
      subtypedValSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet v_p (f_l :: ts_l) v_f ∧
      v_p.toBC = latestFuture p ts_b ∧ v_f.toBC = latestFuture f_l ts_l ∧
      v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true ∧
      v_f.AllValidLifetimes Γ ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet cut v_p ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_p v_f ∧
      v_f.hardCountIn (Γ.killSet Alpha) ≤ cut.hardCountIn (Γ.killSet Alpha) ∧
      cut.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha) ∧
      v_f.retained = current.retained := by
  have hD := hinv.wellFormed.declsWf
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hrBorrow := hloan.append (.cyclicResLoan rfl rfl hborrow)
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hrBorrow hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hrBorrow
  have hcurrentWf : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    /- The retained content is well formed at the stored set `Α_c`. Every member
       of `Α_c` is dead: by the coverage conjunct of the cyclic reserved borrow it
       is dead or below a live member of `filterLe (some β₀) _`, and that filter
       has no live member once `β₀` is dead. -/
    refine hwLoan.2.2.2.1.change_alpha_core (fun γ hγ => .inl ?_)
    cases γ with
    | none => exact .empty
    | some g =>
        rcases hwBorrow.2.1 g hγ with hd | ⟨x, hx, -, hnd⟩
        · exact hd.2
        · exact absurd (BC.LftSet.dead_of_mem_filterLe hdead hx) hnd
  have hcurHid : current.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
    Value.hiddenSub_child (hinv.read_hiddenOf_live hhid hloan) (e := .loan) rfl
  obtain ⟨cut, hwrite, hcut⟩ := Value.cut_cyclicResBorrow hD hcurrentWf hborrow hdead
    hlLoan.2.2.2.1 hcurHid
  have hlCut : cut.AllValidLifetimes Γ :=
    hlLoan.2.2.2.1.write hwrite ⟨trivial, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1,
      hlBorrow.2.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hlBorrow.2.2.2.2.2.1 hlBorrow.2.2.2.2.2.2⟩
  have hseqP : subtypeSequence D Δ (.ext (Γ.killSet Alpha)) ∅ cut.toBC (p :: ts_b) :=
    ⟨(by
      -- TODO(exadt-w3): the head step of the restored sequence is the typing of the
      -- retained value (`has_type`, extended: it may bind hidden lifetimes of the value),
      -- while `subtypeSequence` starts in `ext(Γ)`; the backward sequence transport must
      -- start from a head in `⟨Γ, hidden(v), ∅⟩` (as the base premise of
      -- Subtype-VirtualMutableLoan).
      sorry),
      hwBorrow.2.2.2.2.1.retarget_alpha
        (fun _ hγ => Or.inl (BC.LftSet.dead_of_mem_filterLe hdead hγ))⟩
  have hlP : ∀ t ∈ p :: ts_b, t.AllValidLifetimes Γ := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlBorrow.2.2.2.2.2.1
    · exact hlBorrow.2.2.2.2.2.2 t ht
  have hfreeCur := hinv.hiddenInv.transportFree.2.2.2.2.1 hloan hrBorrow
  have hdistCut : cut.HiddenDistinct := by
    have hM := Write.hiddenAdtM_add hwrite hborrow
    simp only [Value.hiddenAdtM, add_zero] at hM
    show cut.hiddenAdtM.Nodup
    rw [hM]
    exact (hinv.hiddenInv.hiddenDistinct.read hloan).read
      (.cyclicResLoan rfl rfl (.base rfl rfl))
  have hhidCut : cut.hiddenAdt = current.hiddenAdt :=
    Write.hiddenAdt_congr hwrite hborrow (by simp only [Value.hiddenAdt])
  have hcutHid : ∀ a ∈ cut.hiddenOf, a ∈ (Γ.killSet Alpha).hidden := by
    rw [Write.hiddenOf_congr hwrite hborrow (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained, Multiset.coe_nil])]
    exact fun a ha => hcurHid (Multiset.mem_toFinset.mpr ha)
  have hltCut : cut.toBC.lifetimes ⊆ current.toBC.lifetimes :=
    Write.toBC_lifetimes_subset hwrite hborrow (by
      simp only [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
          subset_rfl) subset_rfl)
  obtain ⟨v_p, hsp, htp, hwp, hlp, hcp, hhp, hrp⟩ := transportSubtypeSequenceBackwardHidden hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet ∪ cut.loanSet)
    Finset.subset_union_left Finset.subset_union_right hcut.wellFormed rfl hlCut hlP hseqP
      (by
        intro σ hσ
        rw [hhidCut]
        rcases List.mem_cons.mp hσ with rfl | hσ
        · exact Disjoint.mono_left hltCut (hfreeCur _ List.mem_cons_self)
        · exact hfreeCur σ (List.mem_cons_of_mem _ hσ)) hdistCut hcutHid
  have htp' : v_p.toBC = latestFuture p ts_b := by simpa [latestFuture] using htp
  have htypeF : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha))
      (Ω.alphaAt (Γ.killSet Alpha) π_l) .regular v_p.toBC f_l := by
    rw [htp']
    exact (BC.ExtSubtype.trans_ext hreturn hfuture).retarget_alpha_ext
      (fun _ hβ => absurd hβ (Finset.notMem_empty _))
  have hseqF : subtypeSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l) v_p.toBC (f_l :: ts_l) :=
    ⟨by rw [BC.ExtLftCtx.seal_ext]; exact htypeF, hwLoan.2.2.1⟩
  have hlF : ∀ t ∈ f_l :: ts_l, t.AllValidLifetimes Γ := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlLoan.2.2.2.2.1
    · exact hlLoan.2.2.2.2.2 t ht
  have hfreeFut := hinv.hiddenInv.transportFree.2.2.2.2.2.1 hloan
  have hhidP : v_p.hiddenAdt ⊆ current.hiddenAdt := hhidCut ▸ hhp
  obtain ⟨v_f, hsf, htf, hwf, hlf, hcf, hrf⟩ := transportSubtypeSequenceBackward hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet ∪ v_p.loanSet)
    Finset.subset_union_left Finset.subset_union_right hwp.of_empty_alpha rfl hlp hlF hseqF
      (by
        intro σ hσ
        refine Disjoint.mono_right hhidP ?_
        rcases List.mem_cons.mp hσ with rfl | hσ
        · rw [htp']
          exact hfreeCur _ (List.mem_cons_of_mem _ (latestFuture_mem p ts_b))
        · exact hfreeFut σ hσ)
      (by
        show v_p.hiddenAdtM.Nodup
        rw [hsp.hiddenAdtM_eq]
        exact hdistCut)
      (fun a ha => hcutHid a (Multiset.mem_of_le (Value.hiddenOf_le hhp hrp.le) ha))
  have htf' : v_f.toBC = latestFuture f_l ts_l := by simpa [latestFuture] using htf
  have hmass : v_f.hardCountIn (Γ.killSet Alpha) ≤ cut.hardCountIn (Γ.killSet Alpha) :=
    le_trans (Value.hardCountIn_le_of_forall hcf) (Value.hardCountIn_le_of_forall hcp)
  have hcutMass : cut.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha) := by
    apply Value.hardCount_write_lt hborrow hwrite
    have hn : ¬ BC.LftLive (BC.LftCtx.killSet Γ.toLftCtx Alpha) β₀ := fun h => hdead.not_live h
    simp [Value.hardCountIn, Value.endingLifetimes, hn]
  exact ⟨cut, v_p, v_f, hwrite, hcut, hsp, hsf, htp', htf', hwf, hlf,
    subtypedValSequence.links hD hcut.wellFormed hsp,
    subtypedValSequence.links hD hwp.of_empty_alpha hsf, hmass, hcutMass,
    hrf.trans (hrp.trans (hwrite.retained_congr hborrow
      (by simp only [Value.retained, Multiset.coe_nil])))⟩

private theorem BC.Value.EndLifetimes.normalized_mutLoan_left
    {D : BC.DeclCtx} {Γ : BC.LftCtx} {β : Lifetime} {f target : BC.Value}
    (h : BC.Value.EndLifetimes D Γ (.mutLoan (some β) f) target) :
    BC.Value.EndLifetimes D Γ
      (.mutLoan (BC.LftVar.ofOpt (if BC.LftDead Γ (some β) then none else some β)) f)
        target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | mutLoanDead hv ht hd hi =>
      injection hv with hα hf
      rw [BC.LftVar.some_free_eq_monadLift] at hα
      subst hα hf
      rw [if_pos hd]
      exact .mutLoanDead (α := none) rfl ht .empty hi
  | mutLoanLive hv ht hl hi =>
      injection hv with hα hf
      rw [BC.LftVar.some_free_eq_monadLift] at hα
      subst hα hf
      rw [if_neg hl.not_dead]
      exact .mutLoanLive (α := some β) rfl ht hl hi
  | var hv | lit hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv | shrBorrowDead hv
  | shrBorrowLive hv | shrLoanDead hv | shrLoanLive hv | resBorrow hv | resLoan hv
  | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv

/-- Construct the nested reserved return from the prepared sequences. This
    gives the actual raw ending, pinned BC result, and strict runtime decrease;
    preservation of the complete target invariant is a separate obligation. -/
theorem Env.ReorgInvariant.cyclicResBorrow_return_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hwrite : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []) cut)
    (hseqP : subtypedValSequence D Δ (.ext (Γ.killSet Alpha)) ∅ Ω.loanSet cut (p :: ts_b) v_p)
    (hseqF : subtypedValSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l)
      Ω.loanSet v_p (f_l :: ts_l) v_f)
    (hto : v_f.toBC = latestFuture f_l ts_l)
    (hmass : v_f.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha)) :
    ∃ Ω' β'_l,
      β'_l = (if BC.LftDead (Γ.killSet Alpha) (some β_l) then none else some β_l) ∧
      EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω' ∧
      DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  classical
  let β'_l := if BC.LftDead (Γ.killSet Alpha) (some β_l) then none else some β_l
  obtain ⟨Ω', houterWrite⟩ := hloan.write_exists (new := if vis then .fakeMutLoan β'_l v_f else v_f)
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src (Ω.alphaAt (Γ.killSet Alpha) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' :=
    .cyclicResBorrowMutReturn hloan hborrow hdead hwrite
      (hseqP.mono_alpha (Finset.empty_subset _)) hsrc houter hseqF rfl rfl houterWrite
  have hbalance := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hloan houterWrite
  have hnewCount : (if vis then Value.fakeMutLoan β'_l v_f else v_f).hardCountIn (Γ.killSet Alpha) =
      v_f.hardCountIn (Γ.killSet Alpha) := by
    cases vis with
    | false => rfl
    | true => exact Value.hardCountIn_fakeMutLoan
  rw [hnewCount, Value.hardCountIn_eq _ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)] at hbalance
  dsimp only at hbalance
  have hstrict : Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by omega
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  refine ⟨Ω', β'_l, rfl, houterWrite, hstep, hstrict, ?_⟩
  apply BC.Env.EndLifetimes.write_left_llbca hend hloan houterWrite
  intro target hold
  cases vis with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] using hold
  | true =>
      simpa only [↓reduceIte, Value.toBC, hto, β'_l, BC.LftVar.monadLift_eq_ofOpt] using
        BC.Value.EndLifetimes.normalized_mutLoan_left (by simpa only [Value.toBC] using hold)

private theorem Write.cyclicResBorrowCut_shrBorrow_origin
    {current cut : Value} {P Q : PathElems} {f₀ f p₀ p : BC.Value}
    {k : LoanId} {a₀ : Lifetime} {initial t : BC.Value} {α : Option Lifetime}
    (hw : Write current P (.deadMutBorrow none f₀ f p₀ p ηr₄) cut)
    (hr : Read cut Q (.shrBorrow k a₀ initial α t)) :
    ∃ Q', Read current Q' (.shrBorrow k a₀ initial α t) := by
  rcases hw.read_cases hr with ⟨hdisj, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, old, hs, hw⟩
  · exact ⟨Q, hs⟩
  · cases hs with
  | ifThenElse hv => cases hv
    | base hP hv => cases hv
    | var hv | derefBox hv | derefMutBorrow hv
    | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
    | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
    | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
  · exact (hw.shrBorrow_not_ancestor hn).elim

theorem Env.cyclicResBorrow_return_sharedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path} {P : PathElems} {vis : Bool}
    {ℓ : LoanId} {β₀ β_l : Lifetime} {β'_l : Option Lifetime}
    {f_l f_b_0 f_b p₀ p : BC.Value} {ts_l : List BC.Value} {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p₀ p ηr₅) cut)
    (hlinksP : SequenceLinks D Δ Γ Ω.loanSet cut v_p)
    (hlinksF : SequenceLinks D Δ Γ Ω.loanSet v_p v_f)
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω') :
    ∀ {π k a₀ initial α t},
      EnvRead Ω' π (.shrBorrow k a₀ initial α t) →
      ∃ π₀ β t₀, EnvRead Ω π₀ (.shrBorrow k a₀ initial β t₀) := by
  intro π k a₀ initial α t hr
  rcases hwrite.read_cases hr with ⟨hdisj, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, α, t, hs⟩
  · obtain ⟨Q', hr⟩ : ∃ Q', Read v_f Q' (.shrBorrow k a₀ initial α t) := by
      cases vis with
      | false => exact ⟨Q, hs⟩
      | true =>
          rcases hs.single_child (Value.single_child_of_equations (e := .loan) (inner := v_f)
              (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
            ⟨hQ, he⟩ | ⟨Q', hQ, hi⟩
          · cases he
          · exact ⟨Q', hi⟩
    obtain ⟨Q_p, β_p, t_p, hr_p, ht_p, hle_p, hsub_p⟩ :=
      hlinksF.sharedBorrowOrigins.read hr
    obtain ⟨Q_c, β_c, t_c, hr_c, ht_c, hle_c, hsub_c⟩ :=
      hlinksP.sharedBorrowOrigins.read hr_p
    obtain ⟨Q₀, hr₀⟩ := hcut.cyclicResBorrowCut_shrBorrow_origin hr_c
    exact ⟨π_l ++ (.loan :: Q₀), β_c, t_c, hloan.append (.cyclicResLoan rfl rfl hr₀)⟩
  · exact (hw.shrBorrow_not_ancestor hn).elim

theorem Env.cyclicResBorrow_return_noHardShrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path} {P : PathElems} {vis : Bool}
    {ℓ : LoanId} {β₀ β_l : Lifetime} {β'_l : Option Lifetime}
    {f_l f_b_0 f_b p₀ p : BC.Value} {ts_l : List BC.Value} {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p₀ p ηr₆) cut)
    (hlinksP : SequenceLinks D Δ Γ Ω.loanSet cut v_p)
    (hlinksF : SequenceLinks D Δ Γ Ω.loanSet v_p v_f)
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω')
    (hnosb : Ω.NoHardShrBorrow Γ) : Ω'.NoHardShrBorrow Γ := by
  intro π k a₀ initial α t hr
  obtain ⟨π₀, β, t₀, hs⟩ :=
    Env.cyclicResBorrow_return_sharedBorrow_origin hloan hcut hlinksP hlinksF hwrite hr
  exact hnosb hs

private theorem Forgettable.cyclicResLoan_future {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {vis : Bool}
    {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value} {current : Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.cyclicResLoan vis ℓ Α_c β₀ β f ts current)) :
    chainForget D Δ Γ μ Α Y inside (.mutLoan (some β) (latestFuture f ts)) := by
  cases h with
  | ifThenElse hv => cases hv
  | cyclicResLoan hv hf =>
      cases hv
      exact hf
  | var hv | tuple hv | lit hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
  | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
  | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResBorrow hv
  | cyclicResBorrow hv | resLoan hv | activatedResLoan hv | box hv | bot hv | adt hv | fnPtr hv
  | ghost hv => cases hv

theorem Env.ReorgInvariant.preserve_cyclicResBorrow_return_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hAlphaHidden : Alpha ∩ Γ.hidden = ∅)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β'_l : Option Lifetime} {f_l : BC.Value} {ts_l : List BC.Value} {current v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hβ : β'_l = (if BC.LftDead (Γ.killSet Alpha) (some β_l) then none else some β_l))
    (hto : v_f.toBC = latestFuture f_l ts_l)
    (hwf : v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hlF : v_f.AllValidLifetimes Γ)
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω')
    (hhid : Value.HiddenGrows current v_f)
    (hvfM : v_f.hiddenAdtM = current.hiddenAdtM) (hretF : v_f.retained = current.retained) :
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω' := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hfrozen : (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).FrozenValue (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).FrozenValue (Γ.killSet Alpha) := by
    intro hf
    exact (hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)).elim
  have hnewWf :
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).WellFormed
        D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true := by
    cases vis with
    | false => exact hwf
    | true => exact hwf
  have hvfHidden : ∀ a ∈ v_f.hiddenOf, a ∈ (Γ.killSet Alpha).hidden :=
    Value.hiddenOf_mem_of_hiddenAdtM_eq hvfM
      (fun a ha => by
        rw [hretF] at ha
        rw [Value.hiddenOf]
        exact Multiset.mem_add.mpr (Or.inr ha))
      (Read.hiddenOf_mem (fun _ ha => hinv.read_hiddenOf_live hAlphaHidden hloan
        (Multiset.mem_toFinset.mpr ha)) (.cyclicResLoan rfl rfl (.base rfl rfl)))
  have hforget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π_l) Α'
        (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) →
      LftMultiset.ShiftLe Y Y' (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).hiddenOf
        (if vis then Value.fakeMutLoan β'_l v_f else v_f).hiddenOf →
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).hiddenOf ≤ Y →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside
        (if vis then Value.fakeMutLoan β'_l v_f else v_f) := by
    intro μ Α' Y Y' inside hside hsh hcov hf
    have _hcf := hf.cyclicResLoan_future
    /- TODO(exadt-w3): invert `chain_forget` of `mutLoan β_l latest(f_l, τ⃗)` (`_hcf`) at a
       mutable-loan head: the BC forgettability of the future type `latest(f_l, τ⃗)` itself (not of
       the chain's target) and the guard of ExtForgettable-MutableLoan.
       Deferred until w4's `HasTypeY.forgetA` / `ChainTransportW` (TransportHasTypeForget.lean) is
       complete: the restored value's forgettability is to come from a `chain_forget` of its image
       through them. -/
    obtain ⟨hinner, hallow⟩ :
        BC.ExtForgettable D Δ.toBC (BC.ExtLftCtx.ext (Γ.killSet Alpha)) μ Α' inside
            (latestFuture f_l ts_l) ∧
          (inside = true ∨ BC.LftDead (BC.ExtLftCtx.ext (Γ.killSet Alpha)).ctx (some β_l)) :=
      sorry
    have hvalue : Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside v_f := by
      have hY : v_f.hiddenOf ≤ Y' := by
        have hcov' := hsh.cover hcov
        cases vis with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hcov'
        | true =>
            simpa only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained] using hcov'
      have hdist : v_f.HiddenDistinct := by
        show v_f.hiddenAdtM.Nodup
        rw [hvfM]
        exact (hinv.hiddenInv.hiddenDistinct.read hloan).read
          (.cyclicResLoan rfl rfl (.base rfl rfl))
      rcases hside with hins | hfrozen | hretarget
      · exact transportForgettableBackward_budget_w hD hwf hins hY hdist hvfHidden hto
          hinner
      · exact (hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
      · exact transportForgettableBackward_budget hD (hwf.change_alpha_core (.of_kept hretarget))
          hY hdist hvfHidden hto hinner
    have hallow' : inside = true ∨ BC.LftDead (Γ.killSet Alpha) β'_l := by
      rcases hallow with hi | hd
      · exact .inl hi
      · have hd' : BC.LftDead (Γ.killSet Alpha) (some β_l) := hd
        rw [hβ, if_pos hd']
        exact .inr .empty
    cases vis with
    | false => exact hvalue
    | true => exact .fakeMutLoan rfl hallow' hvalue
  have hendable : (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).Endable D Δ (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).Endable D Δ (Γ.killSet Alpha) := by
    intro he
    simp only [Value.Endable] at he
    have hf : v_f.Endable D Δ (Γ.killSet Alpha) := Value.Endable.of_toBC hto
      (fun a ha => (Finset.mem_filter.mp ha).1) (fun hγ => (Γ.killSet Alpha).hiddenLive hγ) hwf hinv.group he
    cases vis with
    | false => exact hf
    | true => simpa only [↓reduceIte, Value.Endable] using hf
  have hback : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    have hle : BC.LftLe (Γ.killSet Alpha) β'_l (some β_l) := by
      rw [hβ]
      split
      · exact .deadLe .empty
      · exact .refl rfl
    cases vis with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
        exact .refl rfl
    | true =>
        simp only [↓reduceIte, Value.toBC, hto]
        exact .mutLoan rfl rfl hle (.refl rfl)
  have horigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    have hle : BC.LftLe (Γ.killSet Alpha) β'_l (some β_l) := by
      rw [hβ]
      split
      · exact .deadLe .empty
      · exact .refl rfl
    cases vis with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
        exact BCOriginStep.refl rfl
    | true =>
        simp only [↓reduceIte, Value.toBC, hto]
        exact BCOriginStep.mutLoan_le hle
  have hlLoan := hinv.allValid.read hloan
  have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes Γ := by
    cases vis with
    | false => exact hlF
    | true =>
        refine ⟨?_, hlF⟩
        rw [hβ]
        split
        · trivial
        · exact hlLoan.2.1
  have hgrN : Value.HiddenGrows (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (if vis then Value.fakeMutLoan β'_l v_f else v_f) := by
    cases vis with
    | false =>
        exact .wrap (by simp only [Value.hiddenAdt]) (by simp only [Bool.false_eq_true,
          ↓reduceIte]) (by simp only [Value.retained]) (by simp only [Bool.false_eq_true,
          ↓reduceIte]) hhid
    | true =>
        exact .wrap (by simp only [Value.hiddenAdt]) (by simp only [↓reduceIte,
          Value.hiddenAdt]) (by simp only [Value.retained]) (by simp only [↓reduceIte,
          Value.retained]) hhid
  have hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha)
      (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (if vis then Value.fakeMutLoan β'_l v_f else v_f) := by
    /- TODO(exadt-w3): the leaf obligations of the reserved return's loan write, in a context
       `Γ'` with `LeafCtx` (binding nothing, weakening `kill(Γ, Α)`, consuming hidden
       lifetimes): a positional typing of `CRL(ℓ, Α_c, β₀, β_l, τ_f, τ⃗, v)` (HasType-Exact
       owning `hidden(v)`, -Tail, -Bot) gives one of the returned value (`FML(β'_l, v_f)` if
       visible, `v_f` otherwise; `v_f` has the hidden lists of `v`) at the funding raised by the
       growth, along the BC-origin step `horigin`; and Forgettable-CyclicReservedLoan gives the
       returned value's forgettability (as `hforget` does in `ext(kill(Γ, Α))`).
       Deferred until w4's `HasTypeY.forgetA` / `ChainTransportW` (TransportHasTypeForget.lean) is
       complete: the restored value's forgettability is to come from a `chain_forget` of its image
       through them. -/
    sorry
  have hlocal := hwrite.endWrite_preserves_transport_side hD
    hinv.wellFormed.bindingsWf hinv.endable hinv.anonDroppable hloan
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hnewWf)
    (fun hs hsh hc _ hf => hforget hs hsh hc hf) hendable (fun h => absurd h.1 hdead.not_live) (fun h _ => absurd h.1 hdead.not_live)
    hfrozen hback horigin hinv.allValid hlNew hgrN
    (fun x hx hΩ => by
      have hx' : x ∈ v_f.hiddenAdt := by
        cases vis with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hx
        | true => simpa only [↓reduceIte, Value.hiddenAdt] using hx
      simp only [Value.hiddenAdt]
      rw [← Value.mem_hiddenAdtM, ← hvfM, Value.mem_hiddenAdtM]
      exact hx')
    (Value.newBC_of_subset (by
      intro x hx
      cases vis with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] at hx ⊢
          exact hx
      | true =>
          simp only [↓reduceIte, Value.toBC, hto, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · refine Or.inl ?_
            rw [hβ] at hx
            split at hx
            · simp at hx
            · exact hx
          · exact Or.inr hx))
    (hinv.hiddenOf_live hAlphaHidden) hleaf
    (EnvRead.growAlong_of_distinct hloan hwrite hinv.hiddenInv.hiddenDistinct
      (by
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM, hvfM, le_refl]
        | true => simp only [↓reduceIte, Value.hiddenAdtM, hvfM, le_refl])
      hgrN.le)
  exact ⟨hlocal.bindingsWf, hlocal.endable, hlocal.anonDroppable⟩

end BorrowCheck.LLBCA

end
