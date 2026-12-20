module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.EnlargeRead
public import BorrowCheck.BC.Proofs.Basic


@[expose] public section

namespace BorrowCheck.LLBCA

private theorem subtypedValSequence.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v w : Value} {views : List BC.Ty} {R : LoanId → LoanId → Prop}
    (h : subtypedValSequence D Δ Γ Α Λ v views w) :
    w.zeroLoans = v.zeroLoans ∧ (v.BorrowBound R → w.BorrowBound R) := by
  induction views generalizing Λ v with
  | nil => cases h; exact ⟨rfl, id⟩
  | cons τ views ih =>
      obtain ⟨u, hsub, htype, htail⟩ := h
      obtain ⟨hz, hb⟩ := ih htail.2
      exact ⟨hz.trans hsub.zeroLoans, fun h => hb (hsub.borrowBound h)⟩

/-- Giving back a subtyped payload contracts zero edges through its borrow id.
    The loan/borrow metadata do not affect this graph argument. -/
theorem Env.BorrowDepAcyclic.giveBack {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path} {ℓ : LoanId}
    {borrow loan current restored : Value} {views : List BC.Ty}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {vis : Bool} {α : Option Lifetime}
    (hacyc : Ω.BorrowDepAcyclic)
    (hborrow : EnvRead Ω π_b borrow)
    (hbid : borrow.toMutOrCyclicBorrow = some (ℓ, current))
    (hloan : EnvRead Ω π_l loan)
    (hlid : loan.toMutOrCyclicLoan = some ℓ)
    (hdisj : Path.Disjoint π_b π_l)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ Γ Α Λ current views restored)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α restored else restored) Ω₂) :
    Ω₂.BorrowDepAcyclic := by
  let R : LoanId → LoanId → Prop := fun a b => BorrowDep Ω a b 0
  have hb : Ω.BorrowBound R := Ω.borrowBound_self
  have hcurrent : current.ZeroBound R ℓ ∧ current.BorrowBound R := by
    have h := hb.read hborrow
    cases borrow with
    | ifThenElse => cases hbid
    | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow => cases hbid
    | mutBorrow id β₀ β τ v
    | cyclicMutBorrow id Α_c β τ_p_0 τ τ_c_0 σ v
    | pinnedMutBorrow id β β_c τ_p_0 τ σ v => cases hbid; exact h
    | lit q l | var name v | tuple vs | box v | deadMutBorrow β τ σ v
    | mutLoan visible id β₀ β τ ts | cyclicMutLoan visible id Α_c β τ ts
    | virtualMutLoan β₀ β v τ ts | fakeMutLoan β v | shrLoan visible id β v
    | shrBorrow id β₀ σ β τ | deadShrBorrow β τ v
    | adt T n cons bs ts vs | bot v τ | fnPtr f τs τ_fn
    | variants T n ts vs V => cases hbid
  have hloanMem : ℓ ∈ loan.zeroLoans :=
    (Read.base (v := loan) rfl rfl).mem_zeroLoans rfl hlid
  obtain ⟨hz, hbound⟩ := subtypedValSequence.borrowBound (R := R) hsequence
  have henv₁ : Ω₁.BorrowBound R :=
    hb.write hwrite_b hborrow (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
  have hout : Ω₂.BorrowBound R := by
    apply henv₁.write hwrite_l ((hwrite_b.read_disjoint hdisj).mpr hloan)
    · intro a htarget b hmem
      have hmem' : b ∈ current.zeroLoans := by
        cases vis with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte, hz] using hmem
        | true => simpa only [↓reduceIte, Value.zeroLoans, hz] using hmem
      exact BorrowDep.trans rfl (htarget ℓ hloanMem) (hcurrent.1 b hmem')
    · cases vis with
      | false => exact hbound hcurrent.2
      | true => exact hbound hcurrent.2
  intro id n hcycle
  exact hout.acyclic_of_origin hacyc hcycle

/-- A mutable `Reorg-EnlargeCyclicSet` step keeps the graph bound: it only
    changes the stored sets. -/
theorem Env.BorrowBound.enlargeMut {Ω Ω₁ Ω' : Env} {R : LoanId → LoanId → Prop}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
    {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hb : Ω.BorrowBound R)
    (hbr : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hw₁ : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω') :
    Ω'.BorrowBound R := by
  have henv₁ : Env.BorrowBound R Ω₁ := by
    apply hb.write hw₁ hbr
    · intro a hz
      simpa only [Value.ZeroBound, Value.zeroLoans] using hz
    · simpa only [Value.BorrowBound] using hb.read hbr
  intro i v hlook
  exact henv₁.write hw₂ (hw₁.enlargeMut_loan_read hbr hl) (fun _ h => h) trivial hlook

/-- The reserved counterpart of `Env.BorrowBound.enlargeMut`. -/
theorem Env.BorrowBound.enlargeRes {Ω Ω₁ Ω' : Env} {R : LoanId → LoanId → Prop}
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
    {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τ_s τ'_s : List BC.Ty} {v_c : Value}
    (hb : Ω.BorrowBound R)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hbr : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hw₁ : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω') :
    Ω'.BorrowBound R := by
  have henv₁ : Env.BorrowBound R Ω₁ := by
    apply hb.write hw₁ hl
    · intro a hz
      simpa only [Value.ZeroBound, Value.zeroLoans] using hz
    · simpa only [Value.BorrowBound] using hb.read hl
  intro i v hlook
  exact henv₁.write hw₂ (hw₁.enlargeRes_borrow_read hl hbr)
    (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial hlook

/-- Enlarging cyclic sets keeps the graph bound: it only changes the stored sets. -/
theorem Env.BorrowBound.enlargeCyclicSets {Γ : BC.LftCtx} {Ω Ω' : Env}
    {R : LoanId → LoanId → Prop} (h : EnlargeCyclicSets Γ Ω Ω') (hb : Ω.BorrowBound R) :
    Ω'.BorrowBound R := by
  refine EnlargeCyclicSets.preserve (P := fun Ω => Ω.BorrowBound R) ?_ h hb
  intro Ω Ω' hd hb
  cases hd with
  | mutable hbr hl _ _ hw₁ hw₂ => exact hb.enlargeMut hbr hl hw₁ hw₂
  | reserved hl hbr _ _ hw₁ hw₂ => exact hb.enlargeRes hl hbr hw₁ hw₂

/-- Lifetime cleanup contracts zero-distance edges through the returned borrow.
    A transitive relation therefore bounds every intermediate runtime state. -/
theorem DirectReorgEnd.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {R : LoanId → LoanId → Prop}
    (h : DirectReorgEnd D Δ Γ Ω Ω') (hb : Ω.BorrowBound R)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) : Ω'.BorrowBound R := by
  cases h with
  | resBorrowKeep hr hd hl hw | cyclicResBorrowKeep hr hd hl hw =>
      exact hb.write hw hr (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
  | resLoanKeep hr hd hl hw | activatedResLoan hr ha hb₀ hw | activatedResBorrow hr ha hb₀ hw =>
      apply hb.write hw hr
      · intro a hz
        simpa only [Value.ZeroBound, Value.zeroLoans] using hz
      · simpa only [Value.BorrowBound] using hb.read hr
  | resBorrowActivate hl hr hd hdisj _ _ hseq he_base he_b hβ hvis he_l he_future he_vis hw_l hw_b =>
      subst he_base; subst he_b; subst hβ; subst hvis; subst he_l; subst he_future; subst he_vis
      rename_i Ω₁ _ _ _ _
      obtain ⟨hz, hbound⟩ := subtypedValSequence.borrowBound (R := R) hseq
      have hloanBound := hb.read hl
      have henv₁ : Env.BorrowBound R Ω₁ := by
        apply hb.write hw_l hl
        · intro a hs b hm
          simp only [apply_ite Value.zeroLoans, Value.zeroLoans, ite_self, List.mem_singleton] at hm
          subst b
          exact hs _ List.mem_cons_self
        · simp only [apply_ite (Value.BorrowBound R), Value.BorrowBound, ite_self]
      apply henv₁.write hw_b ((hw_l.read_disjoint hdisj).mpr hr)
      · intro a hs
        split
        · simp [Value.ZeroBound, Value.zeroLoans]
        · simp [Value.ZeroBound, Value.zeroLoans]
      · split
        · exact ⟨(fun id hid => hloanBound.1 id (hz ▸ hid)), hbound hloanBound.2⟩
        · exact ⟨(fun id hid => hloanBound.1 id (hz ▸ hid)), hbound hloanBound.2⟩
  | resBorrowCyclic hl hr hd he_base he_b hw_c hβ hvis he_l he_future he_vis hw =>
      subst he_base; subst he_b; subst hβ; subst hvis; subst he_l; subst he_future; subst he_vis
      have hloanBound := hb.read hl
      obtain ⟨hz, hbound⟩ := hw_c.borrowBound hr
        (fun _ _ => by
          split
          · simp [Value.ZeroBound, Value.zeroLoans]
          · simp [Value.ZeroBound, Value.zeroLoans])
        (by
          split
          · trivial
          · trivial)
      apply hb.write hw hl
      · intro a hs b hm
        simp only [apply_ite Value.zeroLoans, Value.zeroLoans, ite_self, List.mem_cons] at hm
        rcases hm with he | hmem
        · subst b; exact hs _ List.mem_cons_self
        · exact hz a (fun id hid => hs id (List.mem_cons_of_mem _ hid)) b hmem
      · simp only [apply_ite (Value.BorrowBound R), Value.BorrowBound, ite_self]
        exact ⟨hz _ hloanBound.1, hbound hloanBound.2⟩
  | cyclicResBorrow hl hr hdisj _ _ hseq hw_l hw_b =>
      obtain ⟨hz, hbound⟩ := subtypedValSequence.borrowBound (R := R) hseq
      have hloanBound := hb.read hl
      have henv₁ : Env.BorrowBound R _ :=
        hb.write hw_l hl (fun a hs b hm => by
          simp only [Value.zeroLoans, List.mem_singleton] at hm
          subst b
          exact hs _ List.mem_cons_self) trivial
      apply henv₁.write hw_b ((hw_l.read_disjoint hdisj).mpr hr)
      · intro a hs
        simp [Value.ZeroBound, Value.zeroLoans]
      · exact ⟨(fun id hid => hloanBound.1 id (hz ▸ hid)), hbound hloanBound.2⟩
  | cyclicResBorrowMutReturn hl hr hd hw_c hs_c hsrc houter hs_f hβ he_vis hw =>
      obtain ⟨hz_c, hb_c⟩ := hw_c.borrowBound hr
        (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
      obtain ⟨hz_p, hb_p⟩ := subtypedValSequence.borrowBound (R := R) hs_c
      obtain ⟨hz_f, hb_f⟩ := subtypedValSequence.borrowBound (R := R) hs_f
      have hloanBound := hb.read hl
      subst he_vis
      apply hb.write hw hl
      · intro a hs b hm
        split at hm
        · simp only [Value.zeroLoans, hz_f, hz_p] at hm
          exact hz_c a (fun id hid => hs id (List.mem_cons_of_mem _ hid)) b hm
        · rw [hz_f, hz_p] at hm
          exact hz_c a (fun id hid => hs id (List.mem_cons_of_mem _ hid)) b hm
      · split
        · exact hb_f (hb_p (hb_c hloanBound.2))
        · exact hb_f (hb_p (hb_c hloanBound.2))
  | enlargeCyclicSets he => exact hb.enlargeCyclicSets he
  | deadMutBorrow hr hw =>
      rename_i v?
      cases v? with
      | none =>
          exact hb.write hw hr
            (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
      | some c =>
          have hc : c.BorrowBound R := by simpa only [Value.BorrowBound] using hb.read hr
          intro i u hl
          exact hb.write hw hr (fun _ h => h) hc hl
  | deadShrBorrow hr hw =>
      rename_i v?
      cases v? with
      | none =>
          exact hb.write hw hr
            (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
      | some c =>
          have hc : c.BorrowBound R := by simpa only [Value.BorrowBound] using hb.read hr
          intro i u hl
          exact hb.write hw hr (fun _ h => h) hc hl
  | shrBorrowKeep hr hdead hlive hw
  | cyclicMutLoan hr hdead hw =>
      exact hb.write hw hr (fun _ h => h) trivial
  | shrLoan hr hdead hw
  | mutBorrowKeep hr hdead hlive hw
  | cyclicMutBorrowKeep hr hw
  | pinnedMutBorrowReset hr hdead hw
  | fakeMutLoan hr hdead hw =>
      apply hb.write hw hr
      · intro a hz
        simpa only [Value.ZeroBound, Value.zeroLoans] using hz
      · simpa only [Value.BorrowBound] using hb.read hr
  | shrBorrowKill hr hdead hw =>
      exact hb.write hw hr (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
  | pinnedMutBorrowCyclic hborrow hloan hdead hchoice hwInner hw =>
      obtain ⟨mid, hprefix, hrest⟩ := EnvRead.split
        (π₀ := _) (π₁ := PathElem.deref :: _) hloan
      have heq := EnvRead.det hprefix hborrow
      subst mid
      simp only [Read.cons_iff, Value.childAt, Option.some.injEq] at hrest
      obtain ⟨_, rfl, hreadInner⟩ := hrest
      have hborrowBound := hb.read hborrow
      obtain ⟨hz, hbound⟩ := hwInner.borrowBound (R := R) hreadInner
        (fun _ h => h) trivial
      apply hb.write hw hborrow
      · exact fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]
      · exact ⟨hz _ hborrowBound.1, hbound hborrowBound.2⟩
  | mutBorrowKill hborrow hloan hdisj hdead hchoice hw₁ hsrc houter hseq hw₂
  | cyclicMutBorrow hborrow hloan hdisj hw₁ hsrc houter hseq hw₂
  | pinnedMutBorrowKill hborrow hloan hdisj hdead hchoice hw₁ hsrc houter hseq hw₂ =>
      obtain ⟨hz, hbound⟩ := subtypedValSequence.borrowBound (R := R) hseq
      have hborrowBound := hb.read hborrow
      have henv₁ : Env.BorrowBound R _ :=
        hb.write hw₁ hborrow (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
      apply henv₁.write hw₂ ((hw₁.read_disjoint hdisj).mpr hloan)
      · intro a htarget b hmem
        simp only [Value.ZeroBound, Value.zeroLoans, List.mem_singleton,
          forall_eq] at htarget
        split at hmem
        · simp only [Value.zeroLoans, hz] at hmem
          exact htrans htarget (hborrowBound.1 b hmem)
        · rw [hz] at hmem
          exact htrans htarget (hborrowBound.1 b hmem)
      · split
        · exact hbound hborrowBound.2
        · exact hbound hborrowBound.2
  | mutBorrowCyclic hborrow hloan hdead hchoice hwInner hw =>
      obtain ⟨mid, hprefix, hrest⟩ := EnvRead.split
        (π₀ := _) (π₁ := PathElem.deref :: _) hloan
      have heq := EnvRead.det hprefix hborrow
      subst mid
      simp only [Read.cons_iff, Value.childAt, Option.some.injEq] at hrest
      obtain ⟨_, rfl, hreadInner⟩ := hrest
      have hborrowBound := hb.read hborrow
      obtain ⟨hz, hbound⟩ := hwInner.borrowBound (R := R) hreadInner
        (fun _ h => h) trivial
      apply hb.write hw hborrow
      · exact fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]
      · exact ⟨hz _ hborrowBound.1, hbound hborrowBound.2⟩
  | virtualMutLoan hr hdead hchoice hsrc houter hseq hw =>
      obtain ⟨hz, hbound⟩ := subtypedValSequence.borrowBound (R := R) hseq
      apply hb.write hw hr
      · intro a htarget b hmem
        exact htarget b (hz ▸ hmem)
      · apply hbound
        simpa only [Value.BorrowBound] using hb.read hr

theorem ReorgEnd.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {R : LoanId → LoanId → Prop}
    (h : ReorgEnd D Δ Γ Ω Ω') (hb : Ω.BorrowBound R)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) : Ω'.BorrowBound R := by
  induction h with
  | refl => exact @hb
  | tail hstep hlast ih => exact hlast.borrowBound @ih @htrans

private theorem Values.borrowGraph_transport {R : LoanId → LoanId → Prop}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length),
      ws[i].zeroLoans = vs[i].zeroLoans ∧
        (vs[i].BorrowBound R → ws[i].BorrowBound R)) :
    Values.zeroLoans ws = Values.zeroLoans vs ∧
      (Values.BorrowBound R vs → Values.BorrowBound R ws) := by
  induction vs generalizing ws with
  | nil =>
      have heq : ws = [] := by simpa using hlen.symm
      subst ws
      exact ⟨rfl, id⟩
  | cons v vs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          have hhead := h 0 (by simp)
          obtain ⟨htail, hbound⟩ := ih (by simpa using hlen)
            (fun i hi => h (i + 1) (by simp [hi]))
          exact ⟨congrArg₂ List.append hhead.1 htail,
            fun hb => ⟨hhead.2 hb.1, hbound hb.2⟩⟩

/-- Lifetime metadata ending leaves the zero-distance graph unchanged. -/
theorem Value.EndLifetimes.borrowBound {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} {R : LoanId → LoanId → Prop} (h : Value.EndLifetimes D Γ v w) :
    w.zeroLoans = v.zeroLoans ∧ (v.BorrowBound R → w.BorrowBound R) := by
  induction h with
  | ifThenElse hv hw hi hi₀ ht ih => subst hv; subst hw; exact ih
  | resBorrow hv hw hp hlen hviews hf
  | cyclicResBorrow hv hw hp hlen hviews hf => subst hv; subst hw; exact ⟨rfl, id⟩
  | activatedResLoan hv hw hp hc hf hi ih | activatedResBorrow hv hw hp hf hi ih =>
      subst hv; subst hw
      exact ih
  | resLoan hv hw hp hi hf hlen hviews ih | cyclicResLoan hv hw hf hlen hviews hi ih =>
      subst hv; subst hw
      exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  | lit hv hw
  | mutLoan hv hw hf hlen hviews
  | deadMutBorrowNone hv hw hp₀ hp hc₀ hc
  | cyclicMutLoan hv hw hf hlen hviews
  | shrBorrow hv hw hi ht
  | deadShrBorrowNone hv hw hi ht
  | botNone hv hw hcompat =>
      subst hv
      subst hw
      exact ⟨rfl, id⟩
  | fnPtr hv hw =>
      subst hv
      subst hw
      exact ⟨rfl, id⟩
  | var hv hw hinner ih
  | virtualMutLoan hv hw hinner hf hlen hviews ih
  | fakeMutLoan hv hw hinner ih
  | shrLoan hv hw hinner ih
  | botSome hv hw hinner hcompat ih
  | deadMutBorrowSome hv hw hp₀ hp hc₀ hc hinner ih
  | deadShrBorrowSome hv hw hi ht hinner ih =>
      subst hv
      subst hw
      exact ih
  | box hv hw hinner ih =>
      subst hv
      subst hw
      exact ⟨rfl, ih.2⟩
  | mutBorrow hv hw hp hc hinner ih
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc hinner ih =>
      subst hv
      subst hw
      refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
      intro ℓ hmem
      rw [ih.1] at hmem
      exact hb.1 ℓ hmem
  | pinnedMutBorrow hv hw hp₀ hp hc hinner ih =>
      subst hv
      subst hw
      refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
      intro ℓ hmem
      rw [ih.1] at hmem
      exact hb.1 ℓ hmem
  | tuple hv hw hlen hfields ih
  | adt hv hw _ _ hlenτ htypes _ hlen hfields _ ih
  | variants hv hw hlen hfields hend ih =>
      subst hv
      subst hw
      exact Values.borrowGraph_transport hlen ih
  | cons hv hw hlenτ hcompat hlen hfields ih =>
      subst hv
      subst hw
      exact Values.borrowGraph_transport hlen ih

private theorem Env.borrowBound_bindings_iff {R : LoanId → LoanId → Prop} {Ω : Env} :
    Ω.BorrowBound R ↔ ∀ p ∈ Ω.bindings, p.2.BorrowBound R := by
  constructor
  · intro h p hp
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    exact h (i := i) (by simp [Env.lookup, hi])
  · intro h i v hlookup
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlookup
    exact h (b, v) hb

private theorem List.Forall₂.borrowBound {R : LoanId → LoanId → Prop}
    {rel : (Binder × Value) → (Binder × Value) → Prop}
    {source target : List (Binder × Value)} (h : List.Forall₂ rel source target)
    (hrel : ∀ {p q}, rel p q → p.2.BorrowBound R → q.2.BorrowBound R)
    (hb : ∀ p ∈ source, p.2.BorrowBound R) :
    ∀ q ∈ target, q.2.BorrowBound R := by
  induction h with
  | nil => simp
  | cons hp htail ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hrel hp (hb _ (by simp))
      · exact ih (fun p hp => hb p (by simp [hp])) q hq

theorem EnvSubtype.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {R : LoanId → LoanId → Prop}
    (h : EnvSubtype D Δ Γ Ω Ω') (hb : Ω.BorrowBound R) : Ω'.BorrowBound R := by
  apply Env.borrowBound_bindings_iff.mpr
  exact List.Forall₂.borrowBound h.forall₂_hctx (fun hrel hvalue => hrel.2.borrowBound hvalue)
    (Env.borrowBound_bindings_iff.mp hb)

theorem Env.EndLifetimes.borrowBound {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {R : LoanId → LoanId → Prop}
    (h : Env.EndLifetimes D Γ Ω Ω') (hb : Ω.BorrowBound R) : Ω'.BorrowBound R := by
  apply Env.borrowBound_bindings_iff.mpr
  exact List.Forall₂.borrowBound h.2.1 (fun hrel => hrel.2.borrowBound.2)
    (Env.borrowBound_bindings_iff.mp hb)

private theorem Values.borrowGraph_map {R : LoanId → LoanId → Prop}
    {vs : List Value} {f : Value → Value}
    (h : ∀ v ∈ vs, (f v).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (f v).BorrowBound R)) :
    Values.zeroLoans (vs.map f) = Values.zeroLoans vs ∧
      (Values.BorrowBound R vs → Values.BorrowBound R (vs.map f)) :=
  Values.borrowGraph_transport (by simp)
    (fun i hi => by simpa only [List.getElem_map] using h vs[i] (List.getElem_mem hi))

/-- Renaming lifetime annotations does not change loan identifiers or the
    zero-distance graph, even when the renaming is not injective. -/
theorem Value.substLifetimes_borrowBound (σ : Lifetime → Lifetime) (v : Value)
    {R : LoanId → LoanId → Prop} :
    (v.substLifetimes σ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.substLifetimes σ).BorrowBound R) := by
  apply Value.rec
    (motive_1 := fun v => (v.substLifetimes σ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.substLifetimes σ).BorrowBound R))
    (motive_2 := fun vs => ∀ v ∈ vs, (v.substLifetimes σ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.substLifetimes σ).BorrowBound R))
    (motive_3 := fun v? => ∀ v, v? = some v →
      (v.substLifetimes σ).zeroLoans = v.zeroLoans ∧
        (v.BorrowBound R → (v.substLifetimes σ).BorrowBound R))
    (t := v)
  case ifThenElse =>
    intros
    simp only [Value.substLifetimes]
    assumption
  case resBorrow | cyclicResBorrow =>
    intros
    simp only [Value.substLifetimes]
    exact ⟨rfl, id⟩
  case activatedResLoan | activatedResBorrow =>
    intros
    simp only [Value.substLifetimes]
    assumption
  case resLoan =>
    intro res ℓ a₀ α p c vis b₀ β f ts ih
    simp only [Value.substLifetimes, Value.zeroLoans, Value.BorrowBound]
    exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  case cyclicResLoan =>
    intro vis ℓ Α_c b₀ β f ts c ih
    simp only [Value.substLifetimes, Value.zeroLoans, Value.BorrowBound]
    exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  case lit => intros; simp only [Value.substLifetimes]; exact ⟨trivial, id⟩
  case fnPtr => intros; simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
  case mutLoan => intros; simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
  case cyclicMutLoan => intros; simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
  case shrBorrow => intros; simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
  case var => intros; simp only [Value.substLifetimes]; assumption
  case virtualMutLoan => intros; simp only [Value.substLifetimes]; assumption
  case fakeMutLoan => intros; simp only [Value.substLifetimes]; assumption
  case shrLoan => intros; simp only [Value.substLifetimes]; assumption
  case box =>
    intro v ih
    simp only [Value.substLifetimes]
    exact ⟨rfl, ih.2⟩
  case pinnedMutBorrow =>
    intro ℓ α₀ β_c τ_p_0 τ_p τ_c v ih
    simp only [Value.substLifetimes]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case mutBorrow =>
    intro ℓ α₀ α τ_p_0 τ_p v ih
    simp only [Value.substLifetimes]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case cyclicMutBorrow =>
    intro ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v ih
    simp only [Value.substLifetimes]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case deadMutBorrow =>
    intro α τ_p_0 τ_p τ_c_0 τ_c v ih
    cases v with
    | none => simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
    | some v => simp only [Value.substLifetimes]; exact ih v rfl
  case deadShrBorrow =>
    intro α τ₀ τ v ih
    cases v with
    | none => simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
    | some v => simp only [Value.substLifetimes]; exact ih v rfl
  case bot =>
    intro v τ ih
    cases v with
    | none => simp only [Value.substLifetimes]; exact ⟨rfl, id⟩
    | some v => simp only [Value.substLifetimes]; exact ih v rfl
  case tuple =>
    intro vs ih
    simp only [Value.substLifetimes]
    exact Values.borrowGraph_map ih
  case adt =>
    intro T n cons αs τs vs ηs ζ φ ih
    simp only [Value.substLifetimes]
    exact Values.borrowGraph_map ih
  case variants =>
    intro T n τs vs V ih
    simp only [Value.substLifetimes]
    exact Values.borrowGraph_map ih
  case nil => simp
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => simp
  case some =>
    intro v ih w heq
    cases heq
    exact ih

private theorem Env.bindings_substLifetimes_zeroGraph
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.substLifetimes σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.substLifetimes, Env.bindings] using ih
          | binding b v => simpa [Env.substLifetimes, Env.bindings] using ih

theorem Env.BorrowBound.substLifetimes {R : LoanId → LoanId → Prop} {Ω : Env}
    (hb : Ω.BorrowBound R) (σ : Lifetime → Lifetime) :
    (Ω.substLifetimes σ).BorrowBound R := by
  apply Env.borrowBound_bindings_iff.mpr
  intro p hp
  rw [Env.bindings_substLifetimes_zeroGraph] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (q.2.substLifetimes_borrowBound σ).2 (Env.borrowBound_bindings_iff.mp hb q hq)

private theorem PlaceEval.borrowGraph_read {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v w : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k w π') (hr : EnvRead Ω π v) :
    EnvRead Ω π' w := by
  induction h with
  | ifThenElse hv hi ih =>
      subst hv
      exact ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
  | base hp hv => subst hv; exact hr
  | derefBox hv hp hi ih =>
      subst hv
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl)))
  | derefMutBorrow hv hp hk hi ih | derefMutBorrowDerefCapa hv hp hk hl hi ih =>
      subst hv
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | derefPinnedMutBorrow hv hp hk hi ih =>
      subst hv
      exact ih (hr.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
  | derefShrBorrow hv hl hk hi ih =>
      exact ih (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
  | enterVirtualMutLoan hv hk hi ih =>
      subst hv
      exact ih (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | enterFakeMutLoan hv hi ih =>
      subst hv
      exact ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | enterSharedLoan hv hk hi ih =>
      subst hv
      exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
  | cyclicMutLoan hv hb hi ih =>
      exact ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | cyclicResBorrow hv hp hk hl hi ih =>
      exact ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | enterVirtualBottom hv hi ih =>
      subst hv
      exact ih (hr.append (.bot rfl rfl (.base rfl rfl)))
  | enterDeadMutBorrow hv hi ih =>
      subst hv
      exact ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
  | enterDeadShrBorrow hv hi ih =>
      subst hv
      exact ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hi ih =>
      subst hv
      exact ih (hr.append (.resLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hi ih =>
      subst hv
      exact ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      exact ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | fieldTuple hv hg hp hi ih =>
      subst hv
      exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl)))
  | fieldAdt hv hg hp hi ih =>
      subst hv
      exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl)))
  | fieldVariants hv hg hp hi ih =>
      subst hv
      exact ih (hr.append (.fieldVariants rfl hg rfl (.base rfl rfl)))

private theorem Place.borrowGraph_read {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {k : Capa} {v : Value} {π : Path}
    (h : Place Γ Ω p k v π) : EnvRead Ω π v := by
  cases h with
  | base hf hl hi => exact hi.borrowGraph_read (.base hl (.base rfl rfl))

/-- Renaming lifetime annotations outside layouts does not change loan identifiers or the
    zero-distance graph. -/
theorem Value.rename_borrowBound (ρ : Lifetime → Lifetime) (v : Value)
    {R : LoanId → LoanId → Prop} :
    (v.rename ρ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.rename ρ).BorrowBound R) := by
  apply Value.rec
    (motive_1 := fun v => (v.rename ρ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.rename ρ).BorrowBound R))
    (motive_2 := fun vs => ∀ v ∈ vs, (v.rename ρ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.rename ρ).BorrowBound R))
    (motive_3 := fun v? => ∀ v, v? = some v →
      (v.rename ρ).zeroLoans = v.zeroLoans ∧
        (v.BorrowBound R → (v.rename ρ).BorrowBound R))
    (t := v)
  case ifThenElse =>
    intros
    simp only [Value.rename]
    assumption
  case resBorrow | cyclicResBorrow =>
    intros
    simp only [Value.rename]
    exact ⟨rfl, id⟩
  case activatedResLoan | activatedResBorrow =>
    intros
    simp only [Value.rename]
    assumption
  case resLoan =>
    intro res ℓ a₀ α p c vis b₀ β f ts ih
    simp only [Value.rename, Value.zeroLoans, Value.BorrowBound]
    exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  case cyclicResLoan =>
    intro vis ℓ Α_c b₀ β f ts c ih
    simp only [Value.rename, Value.zeroLoans, Value.BorrowBound]
    exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  case lit => intros; simp only [Value.rename]; exact ⟨trivial, id⟩
  case fnPtr => intros; simp only [Value.rename]; exact ⟨rfl, id⟩
  case mutLoan => intros; simp only [Value.rename]; exact ⟨rfl, id⟩
  case cyclicMutLoan => intros; simp only [Value.rename]; exact ⟨rfl, id⟩
  case shrBorrow => intros; simp only [Value.rename]; exact ⟨rfl, id⟩
  case var => intros; simp only [Value.rename]; assumption
  case virtualMutLoan => intros; simp only [Value.rename]; assumption
  case fakeMutLoan => intros; simp only [Value.rename]; assumption
  case shrLoan => intros; simp only [Value.rename]; assumption
  case box =>
    intro v ih
    simp only [Value.rename]
    exact ⟨rfl, ih.2⟩
  case pinnedMutBorrow =>
    intro ℓ α₀ β_c τ_p_0 τ_p τ_c v ih
    simp only [Value.rename]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case mutBorrow =>
    intro ℓ α₀ α τ_p_0 τ_p v ih
    simp only [Value.rename]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case cyclicMutBorrow =>
    intro ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v ih
    simp only [Value.rename]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case deadMutBorrow =>
    intro α τ_p_0 τ_p τ_c_0 τ_c v ih
    cases v with
    | none => simp only [Value.rename]; exact ⟨rfl, id⟩
    | some v => simp only [Value.rename]; exact ih v rfl
  case deadShrBorrow =>
    intro α τ₀ τ v ih
    cases v with
    | none => simp only [Value.rename]; exact ⟨rfl, id⟩
    | some v => simp only [Value.rename]; exact ih v rfl
  case bot =>
    intro v τ ih
    cases v with
    | none => simp only [Value.rename]; exact ⟨trivial, id⟩
    | some v => simp only [Value.rename]; exact ih v rfl
  case tuple =>
    intro vs ih
    simp only [Value.rename]
    exact Values.borrowGraph_map ih
  case adt =>
    intro T n cons αs τs vs ηs ζ φ ih
    have h := Values.borrowGraph_map (f := Value.rename ρ) (R := R) ih
    cases cons with
    | true =>
        cases αs with
        | none => simpa only [Value.rename, Value.zeroLoans, Value.BorrowBound] using h
        | some αs => simpa only [Value.rename, Value.zeroLoans, Value.BorrowBound] using h
    | false => simpa only [Value.rename, Value.zeroLoans, Value.BorrowBound] using h
  case variants =>
    intro T n τs vs V ih
    have h := Values.borrowGraph_map (f := Value.rename ρ) (R := R) ih
    simpa only [Value.rename, Value.zeroLoans, Value.BorrowBound] using h
  case nil => simp
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => simp
  case some =>
    intro v ih w heq
    cases heq
    exact ih

theorem Value.childAt_rename (ρ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.rename ρ).childAt e = (v.childAt e).map (Value.rename ρ) := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.rename, Value.childAt]
  | var | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box
  | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | ifThenElse =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.rename, Value.childAt]
  | bot ov τ =>
      cases ov with
      | none => simp [Value.rename, Value.childAt]
      | some v =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.rename, Value.childAt]
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.rename, Value.childAt]
      | some v =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.rename, Value.childAt]
  | tuple vs =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse => simp [Value.rename, Value.childAt]
      | field i => simp [Value.rename, Value.childAt, List.getElem?_map]
  | variants T n τs vs V =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse => simp [Value.rename, Value.childAt]
      | field i => simp [Value.rename, Value.childAt, List.getElem?_map]
  | adt T n cons αs ts vs =>
      cases cons with
      | true =>
          cases αs with
          | none =>
              cases e with
              | var | deref | bot | cycle | loan | ifThenElse =>
                  simp [Value.rename, Value.childAt]
              | field i => simp [Value.rename, Value.childAt, List.getElem?_map]
          | some αs =>
              cases e with
              | var | deref | bot | cycle | loan | ifThenElse =>
                  simp [Value.rename, Value.childAt]
              | field i => simp [Value.rename, Value.childAt, List.getElem?_map]
      | false =>
          cases e with
          | var | deref | bot | cycle | loan | ifThenElse => simp [Value.rename, Value.childAt]
          | field i => simp [Value.rename, Value.childAt, List.getElem?_map]

theorem Read.rename (ρ : Lifetime → Lifetime) {v u : Value} {P : PathElems}
    (hr : Read v P u) : Read (v.rename ρ) P (u.rename ρ) := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      exact Read.cons_iff.mpr ⟨c.rename ρ, by rw [Value.childAt_rename, hc]; rfl, ih hrest⟩

theorem Env.bindings_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).bindings = Ω.bindings.map (fun p => (p.1, p.2.rename ρ)) := by
  obtain ⟨es⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.rename, Env.bindings] using ih
      | binding b v =>
          simpa [Env.rename, Env.bindings] using congrArg (List.cons (b, v.rename ρ)) ih

theorem EnvRead.rename (ρ : Lifetime → Lifetime) {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) : EnvRead (Ω.rename ρ) π (v.rename ρ) := by
  cases h with
  | base hlook hread =>
      refine .base ?_ (Read.rename ρ hread)
      unfold Env.lookup at hlook ⊢
      rw [Env.bindings_rename, List.getElem?_map]
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hlook
      simp [hp]

theorem Env.BorrowBound.rename {R : LoanId → LoanId → Prop} {Ω : Env}
    (hb : Ω.BorrowBound R) (ρ : Lifetime → Lifetime) :
    (Ω.rename ρ).BorrowBound R := by
  apply Env.borrowBound_bindings_iff.mpr
  intro p hp
  rw [Env.bindings_rename] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (q.2.rename_borrowBound ρ).2 (Env.borrowBound_bindings_iff.mp hb q hq)

theorem DirectReorg.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {R : LoanId → LoanId → Prop}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') (hb : Ω.BorrowBound R)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) : Ω'.BorrowBound R := by
  cases h with
  | pinDeadMutBorrow hr _ hw =>
      apply hb.write hw hr
      · intro a hz
        simpa only [Value.ZeroBound, Value.zeroLoans] using hz
      · simpa only [Value.BorrowBound] using hb.read hr
  | fold hp hf _ _ _ _ hw _ hΩ _ =>
      subst hΩ
      have hr := hp.borrowGraph_read
      cases hf with
      | value hv hv' =>
          subst hv; subst hv'
          intro i v hl
          exact hb.write hw hr
            (fun a h => by simpa only [Value.ZeroBound, Value.zeroLoans] using h)
            (by simpa only [Value.BorrowBound] using hb.read hr) hl
  | @unfold _ π T _ αs θ₀ τs υs ηs γs ζ φ ρ _ _ hp _ _ _ _ hρ _ _ hw hΩ =>
      subst hΩ
      have hr := EnvRead.rename ρ hp.borrowGraph_read
      have hold := (Value.rename_borrowBound ρ
        (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ) (R := R)).2 (hb.read hp.borrowGraph_read)
      intro i v hl
      exact Env.BorrowBound.write (hb.rename ρ) hw hr
        (fun a h => by simpa only [Value.ZeroBound, Value.zeroLoans, Value.rename] using h)
        (by simpa only [Value.BorrowBound, Value.rename] using hold) hl
  | @forgetMutBorrow _ π ℓ β₀ β τ_p_0 τ_p v₀ n Pis γss vs us us' H _ _ hp hlenPi hlenγ _ hlenv
      hlenu hlenu' hv₀ hsteps _ _ _ _ _ _ _ hw _ hΩ _ =>
      subst hΩ
      have hr := hp.borrowGraph_read
      have hold := hb.read hr
      -- Each fold keeps the zero-distance loans and the bound of the borrowed value.
      have hchain : ∀ k (hk : k ≤ n), vs[k].ZeroBound R ℓ ∧ vs[k].BorrowBound R := by
        intro k
        induction k with
        | zero =>
            intro _
            rw [hv₀]
            exact hold
        | succ k ih =>
            intro hk
            obtain ⟨hz, hbb⟩ := ih (by omega)
            obtain ⟨-, hread, hfold, hwrite⟩ := hsteps k (by omega)
            have hfb : us'[k].BorrowBound R := by
              cases hfold with
              | value hv hv' =>
                  rw [hv']
                  have hu := hbb.read hread
                  rw [hv] at hu
                  exact hu
            obtain ⟨hz', hbb'⟩ := hwrite.borrowBound hread
              (fun a h => by
                cases hfold with
                | value hv hv' =>
                    rw [hv']
                    rw [hv] at h
                    exact h) hfb
            exact ⟨hz' ℓ hz, hbb' hbb⟩
      intro i v hl
      exact hb.write hw hr
        (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) (hchain n le_rfl) hl
  | renameHidden _ _ _ _ hΩ =>
      subst Ω'
      exact hb.rename _
  | endDeadShrBorrow hr hw _ =>
      exact hb.write hw hr (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
  | freshSymbolic hfresh hp hhidden hw he =>
      exact hb.write hw hp.borrowGraph_read
        (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial
  | addIfThenElseTrue hflag hp hc hl hwf hw he
  | addIfThenElseFalse hflag hp hc hl hwf hw he =>
      have hchild := hb.read hp.borrowGraph_read
      apply hb.write hw hp.borrowGraph_read
      · exact fun _ h => h
      · simpa only [Value.BorrowBound] using hchild
  | subtype hΓ hsub hvalid => exact hsub.borrowBound @hb
  | equiv hle hge hΩ
  | freshLifetime hfresh hΓ hΩ
  | addConstraint hα hβ hΓ hΩ => subst Ω'; exact @hb
  | collapseLifetimes hmap heq hnonfrozen hfixed _ _ hΓ hΩ =>
      subst Ω'
      exact hb.substLifetimes _
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ω'
      exact hb.substLifetimes _
  | endLifetimes hgroup hendable hΓ hsteps hno hclosed hmetadata =>
      exact hmetadata.borrowBound (hsteps.borrowBound @hb @htrans)
  | enlargeCyclicSets he _ => exact hb.enlargeCyclicSets he

/-- The graph bound follows the actual runtime reorganization chain, including
    intermediate states that are not simulation-invariant endpoints. -/
theorem Reorg.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {R : LoanId → LoanId → Prop}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hb : Ω.BorrowBound R)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) : Ω'.BorrowBound R := by
  have key : ∀ {s t : BC.LftCtx × Env},
      Relation.ReflTransGen
        (fun s t : BC.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      s.2.BorrowBound R → t.2.BorrowBound R := by
    intro s t hr hstart
    induction hr with
    | refl => exact @hstart
    | tail hstep hlast ih => exact hlast.borrowBound @ih @htrans
  intro i v hlookup
  exact key h.toRTG @hb hlookup

/-- Metadata ending preserves the whole environment's counted graph. -/
theorem Env.EndLifetimes.borrowDepAcyclic {D : BC.DeclCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (hacyc : Ω.BorrowDepAcyclic) :
    Ω'.BorrowDepAcyclic := by
  have hbase : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Ω.borrowBound_self
  have hout : Ω'.BorrowBound (fun a b => BorrowDep Ω a b 0) := h.borrowBound @hbase
  intro ℓ n hcycle
  exact hout.acyclic_of_origin hacyc hcycle

/-- A single runtime ending step preserves counted acyclicity. -/
theorem DirectReorgEnd.borrowDepAcyclic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Γ Ω Ω') (hacyc : Ω.BorrowDepAcyclic) :
    Ω'.BorrowDepAcyclic := by
  have hbase : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Ω.borrowBound_self
  have hout : Ω'.BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    h.borrowBound @hbase (fun h₀ h₁ => .trans rfl h₀ h₁)
  intro ℓ n hdep
  exact hout.acyclic_of_origin hacyc hdep

/-- The bound follows the complete runtime ending chain, not only endpoints. -/
theorem ReorgEnd.borrowDepAcyclic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : ReorgEnd D Δ Γ Ω Ω') (hacyc : Ω.BorrowDepAcyclic) :
    Ω'.BorrowDepAcyclic := by
  have hbase : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Ω.borrowBound_self
  have hout : Ω'.BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    h.borrowBound @hbase (fun h₀ h₁ => .trans rfl h₀ h₁)
  intro ℓ n hdep
  exact hout.acyclic_of_origin hacyc hdep

end BorrowCheck.LLBCA

end
