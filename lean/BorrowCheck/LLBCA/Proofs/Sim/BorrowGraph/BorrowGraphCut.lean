module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Insert a fresh point immediately below all members of a finite upper set.
    Its lower set consists of their common strict predecessors. -/
def BorrowGraphCut (R : LoanId → LoanId → Prop) (fresh : LoanId)
    (targets : List LoanId) (a b : LoanId) : Prop :=
  if a = fresh then
    b ≠ fresh ∧ ∃ t ∈ targets, t = b ∨ R t b
  else if b = fresh then
    ∀ t ∈ targets, R a t
  else R a b

theorem BorrowGraphCut.irrefl {R : LoanId → LoanId → Prop} {fresh : LoanId}
    {targets : List LoanId} (hirr : ∀ a, ¬ R a a) :
    ∀ a, ¬ BorrowGraphCut R fresh targets a a := by
  intro a
  by_cases ha : a = fresh
  · simp [BorrowGraphCut, ha]
  · simpa only [BorrowGraphCut, if_neg ha] using hirr a

theorem BorrowGraphCut.trans {R : LoanId → LoanId → Prop} {fresh : LoanId}
    {targets : List LoanId} (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hirr : ∀ a, ¬ R a a) {a b c : LoanId}
    (hab : BorrowGraphCut R fresh targets a b)
    (hbc : BorrowGraphCut R fresh targets b c) :
    BorrowGraphCut R fresh targets a c := by
  by_cases hb : b = fresh
  · subst b
    by_cases ha : a = fresh
    · simp [BorrowGraphCut, ha] at hab
    · by_cases hc : c = fresh
      · simp [BorrowGraphCut, hc] at hbc
      · simp only [BorrowGraphCut, if_neg ha,
          if_neg hc] at hab hbc ⊢
        obtain ⟨hne, t, ht, htc⟩ := hbc
        rcases htc with rfl | htc
        · exact hab t ht
        · exact htrans (hab t ht) htc
  · by_cases ha : a = fresh
    · subst a
      simp only [BorrowGraphCut] at hab
      obtain ⟨hne, t, ht, htb⟩ := hab
      by_cases hc : c = fresh
      · subst c
        simp only [BorrowGraphCut, if_neg hb] at hbc
        exfalso
        rcases htb with rfl | htb
        · exact hirr t (hbc t ht)
        · exact hirr t (htrans htb (hbc t ht))
      · simp only [BorrowGraphCut, if_neg hb, if_neg hc] at hbc
        simp only [BorrowGraphCut]
        refine ⟨hc, t, ht, Or.inr ?_⟩
        rcases htb with rfl | htb
        · exact hbc
        · exact htrans htb hbc
    · by_cases hc : c = fresh
      · subst c
        simp only [BorrowGraphCut, if_neg ha, if_neg hb] at hab hbc ⊢
        exact fun t ht => htrans hab (hbc t ht)
      · simp only [BorrowGraphCut, if_neg ha, if_neg hb, if_neg hc] at hab hbc ⊢
        exact htrans hab hbc

private theorem Value.borrow_loanSet {v v_c : Value} {ℓ : LoanId}
    (h : v.toBorrowCurrent = some (ℓ, v_c)) :
    ℓ ∈ v.loanSet ∧ v_c.loanSet ⊆ v.loanSet := by
  cases v with
  | resLoan | cyclicResLoan =>
      cases h
      simp [Value.loanSet, Value.loans]
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow => cases h
  | mutBorrow id α₀ α τ_p current
  | cyclicMutBorrow id Α_c α τ_p_0 τ_p τ_c_0 τ_c current
  | pinnedMutBorrow id α₀ β_c τ_p_0 τ_p τ_c current =>
      cases h
      simp [Value.loanSet, Value.loans]
  | lit l
  | var name v
  | tuple vs
  | box v
  | deadMutBorrow α τ_p τ_c v
  | mutLoan vis id α₀ α τ_f τs
  | cyclicMutLoan vis id Α_c α τ_f τs
  | virtualMutLoan α₀ α v τ_f τs
  | fakeMutLoan α v
  | shrLoan vis id α v
  | shrBorrow id α₀ τ₀ α τ
  | deadShrBorrow α τ v
  | adt T n cons αs τs vs
  | bot v τ | ifThenElse | fnPtr => cases h

private theorem Value.borrowId_loanSet {v : Value} {ℓ : LoanId}
    (h : v.mutBorrowId = some ℓ) : ℓ ∈ v.loanSet := by
  cases v with
  | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow | cyclicResBorrow =>
      cases h
      simp [Value.loanSet, Value.loans]
  | lit | var | tuple | box | deadMutBorrow | mutLoan | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | adt | bot | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan | ifThenElse | fnPtr => cases h

private theorem Read.loanSet_mono {v w : Value} {P : PathElems} (h : Read v P w) :
    w.loanSet ⊆ v.loanSet := by
  intro ℓ hmem
  simp only [Value.loanSet, List.mem_toFinset] at hmem ⊢
  exact h.loans_subset ℓ hmem

private theorem BorrowDep.endpoints_mem {Ω : Env} {a b : LoanId} {n : Nat}
    (h : BorrowDep Ω a b n) : a ∈ Ω.loanSet ∧ b ∈ Ω.loanSet := by
  induction h with
  | single hd =>
      cases hd with
      | borrow houter hborrow hinner htarget hn =>
          exact ⟨houter.loanSet_subset (Value.borrow_loanSet hborrow).1,
            houter.loanSet_subset ((Value.borrow_loanSet hborrow).2
              (hinner.loanSet_mono (Value.borrowId_loanSet htarget)))⟩
      | loan houter hborrow hinner htarget hn =>
          exact ⟨houter.loanSet_subset (Value.borrow_loanSet hborrow).1,
            houter.loanSet_subset ((Value.borrow_loanSet hborrow).2
              (hinner.loanSet_mono (by
                simpa only [Value.loanSet, List.mem_toFinset] using
                  Value.toMutOrCyclicLoan_mem_loans htarget)))⟩
  | trans hn h₀ h₁ ih₀ ih₁ => exact ⟨ih₀.1, ih₁.2⟩

private theorem Value.zeroLoans_subset_loanSet {v : Value} {ℓ : LoanId}
    (h : ℓ ∈ v.zeroLoans) : ℓ ∈ v.loanSet := by
  obtain ⟨P, w, hr, hid, hz⟩ := v.zeroLoans_read h
  exact hr.loanSet_mono (by
    simpa only [Value.loanSet, List.mem_toFinset] using
      Value.toMutOrCyclicLoan_mem_loans hid)

/-- Fresh mutable borrowing subdivides existing zero-distance dependencies.
    The held endpoint's uniqueness excludes a second source at the new id. -/
theorem Env.BorrowDepAcyclic.borrow_mutable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v : Value}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (ha : Ω.BorrowDepAcyclic) (hr : EnvRead Ω π v)
    (hfresh : Ω.FreshLoan ℓ)
    (hw : EnvWrite Ω π (.mutLoan true ℓ α α τ_p []) Ω')
    (hu : Env.WellFormed D Δ Γ
      (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v) Ω')) :
    (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v) Ω').BorrowDepAcyclic := by
  let R : LoanId → LoanId → Prop := fun a b => BorrowDep Ω a b 0
  let S := BorrowGraphCut R ℓ v.zeroLoans
  have htrans : ∀ {a b c}, R a b → R b c → R a c :=
    fun h₀ h₁ => .trans rfl h₀ h₁
  have hirr : ∀ a, ¬ R a a := fun a h => by have := ha h; omega
  have hf : ℓ ∉ Ω.loanSet := by simpa only [Env.FreshLoan, Env.loanSet,
    List.mem_toFinset] using hfresh
  have htargets : ∀ t ∈ v.zeroLoans, t ≠ ℓ := by
    intro t ht heq
    subst t
    exact hf (hr.loanSet_subset (Value.zeroLoans_subset_loanSet ht))
  have hRS : ∀ {a b}, R a b → S a b := by
    intro a b h
    have hm := h.endpoints_mem
    have ha : a ≠ ℓ := fun heq => hf (heq ▸ hm.1)
    have hb : b ≠ ℓ := fun heq => hf (heq ▸ hm.2)
    simp only [S, BorrowGraphCut, if_neg ha, if_neg hb]
    exact h
  have hbase : Ω.BorrowBound R := Ω.borrowBound_self
  have hsrc : Ω.BorrowBound S := hbase.mono @hRS
  have hsourceIgnore : Ω.BorrowBound (fun a b => a = ℓ ∨ S a b) :=
    hsrc.mono (fun h => Or.inr h)
  have hignore : Ω'.BorrowBound (fun a b => a = ℓ ∨ S a b) := by
    apply hsourceIgnore.write hw hr
    · intro a hz t ht
      have ht' : t = ℓ := by simpa only [Value.zeroLoans, List.mem_singleton] using ht
      subst t
      by_cases heq : a = ℓ
      · exact Or.inl heq
      · right
        simp only [S, BorrowGraphCut, if_neg heq]
        intro b hb
        rcases hz b hb with heq' | hab
        · exact False.elim (heq heq')
        · simpa only [S, BorrowGraphCut, if_neg heq, if_neg (htargets b hb)] using hab
    · trivial
  have hroot : EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v) Ω')
      ⟨0, []⟩ (.mutBorrow ℓ α (some β) τ_p τ_p v) := .base rfl (.base rfl rfl)
  have hout : Ω'.BorrowBound S := by
    intro i w hlookup
    apply w.borrowBound_of_reads
    intro P u u_c a hread hid b hb
    have hbound := ((hignore hlookup).read hread).root hid b hb
    rcases hbound with heq | hbound
    · subst a
      have hread' : EnvRead
          (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v) Ω') ⟨i + 1, P⟩ u :=
        .base hlookup hread
      have hid' : u.mutBorrowId = some ℓ := by
        cases u with
        | resLoan | cyclicResLoan =>
            cases hid
            have hloan :=
              (consAnon_envRead_succ (v := Value.mutBorrow ℓ α (some β) τ_p τ_p v)).mpr hw.read_written
            have hp := hu.loanUnique hloan hread' rfl rfl
            rw [hp] at hread'
            have he := hloan.det hread'
            cases he
        | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow => cases hid
        | mutBorrow id α₀ α τ_p current
        | cyclicMutBorrow id Α_c α τ_p_0 τ_p τ_c_0 τ_c current
        | pinnedMutBorrow id α₀ β_c τ_p_0 τ_p τ_c current => cases hid; rfl
        | lit l
        | var name v
        | tuple vs
        | box v
        | deadMutBorrow α τ_p τ_c v
        | mutLoan vis id α₀ α τ_f τs
        | cyclicMutLoan vis id Α_c α τ_f τs
        | virtualMutLoan α₀ α v τ_f τs
        | fakeMutLoan α v
        | shrLoan vis id α v
        | shrBorrow id α₀ τ₀ α τ
        | deadShrBorrow α τ v
        | adt T n cons αs τs vs
        | bot v τ | ifThenElse | fnPtr => cases hid
      have hp := congrArg Path.pos (hu.borrowUnique hroot hread' rfl hid')
      simp at hp
    · exact hbound
  have hvalue : v.ZeroBound S ℓ := by
    intro t ht
    simp only [S, BorrowGraphCut]
    exact ⟨htargets t ht, t, ht, Or.inl rfl⟩
  have hfinal :
      (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v) Ω').BorrowBound S := by
    apply Env.borrowBound_consAnon_iff.mpr
    exact ⟨⟨hvalue, hsrc.read hr⟩, hout⟩
  apply hfinal.acyclic
  · intro a b c hab hbc
    exact BorrowGraphCut.trans @htrans hirr hab hbc
  · exact BorrowGraphCut.irrefl hirr

theorem Env.BorrowDepAcyclic.borrow_reserved {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α β : Lifetime}
    {p f : BC.Value} (ha : Ω.BorrowDepAcyclic) (hr : EnvRead Ω π v)
    (hfresh : Ω.FreshLoan ℓ)
    (hw : EnvWrite Ω π (.resLoan true ℓ α (some α) p v true β β f []) Ω')
    (hu : Env.WellFormed D Δ Γ
      (Env.consAnon (.resBorrow true ℓ α α p [] β (some β) f f) Ω')) :
    (Env.consAnon (.resBorrow true ℓ α α p [] β (some β) f f) Ω').BorrowDepAcyclic := by
  let R : LoanId → LoanId → Prop := fun a b => BorrowDep Ω a b 0
  let S := BorrowGraphCut R ℓ v.zeroLoans
  have htrans : ∀ {a b c}, R a b → R b c → R a c := fun h₀ h₁ => .trans rfl h₀ h₁
  have hirr : ∀ a, ¬ R a a := fun a h => by have := ha h; omega
  have hf : ℓ ∉ Ω.loanSet := by
    simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfresh
  have htargets : ∀ t ∈ v.zeroLoans, t ≠ ℓ := by
    intro t ht heq
    subst t
    exact hf (hr.loanSet_subset (Value.zeroLoans_subset_loanSet ht))
  have hRS : ∀ {a b}, R a b → S a b := by
    intro a b h
    have hm := h.endpoints_mem
    have ha : a ≠ ℓ := fun heq => hf (heq ▸ hm.1)
    have hb : b ≠ ℓ := fun heq => hf (heq ▸ hm.2)
    simpa only [S, BorrowGraphCut, if_neg ha, if_neg hb] using h
  have hbase : Ω.BorrowBound R := Ω.borrowBound_self
  have hsrc : Ω.BorrowBound S := hbase.mono hRS
  have hsourceIgnore : Ω.BorrowBound (fun a b => a = ℓ ∨ S a b) :=
    hsrc.mono (fun h => Or.inr h)
  have hignore : Ω'.BorrowBound (fun a b => a = ℓ ∨ S a b) := by
    apply hsourceIgnore.write hw hr
    · intro a hz t ht
      rcases List.mem_cons.mp ht with he | ht
      · subst t
        by_cases heq : a = ℓ
        · exact Or.inl heq
        · right
          simp only [S, BorrowGraphCut, if_neg heq]
          intro b hb
          rcases hz b hb with heq' | hab
          · exact False.elim (heq heq')
          · simpa only [S, BorrowGraphCut, if_neg heq, if_neg (htargets b hb)] using hab
      · exact hz t ht
    · exact ⟨fun _ _ => Or.inl rfl, hsourceIgnore.read hr⟩
  have hvalue : v.ZeroBound S ℓ := by
    intro t ht
    simp only [S, BorrowGraphCut]
    exact ⟨htargets t ht, t, ht, Or.inl rfl⟩
  have hroot : EnvRead (Env.consAnon (.resBorrow true ℓ α α p [] β (some β) f f) Ω')
      ⟨0, []⟩ (.resBorrow true ℓ α α p [] β (some β) f f) := .base rfl (.base rfl rfl)
  have hloan :=
    (consAnon_envRead_succ (v := Value.resBorrow true ℓ α α p [] β (some β) f f)).mpr hw.read_written
  have hout : Ω'.BorrowBound S := by
    intro i w hlookup
    apply w.borrowBound_of_reads
    intro P u u_c a hread hid b hb
    have hbound := ((hignore hlookup).read hread).root hid b hb
    rcases hbound with heq | hbound
    · subst a
      have hread' : EnvRead (Env.consAnon (.resBorrow true ℓ α α p [] β (some β) f f) Ω')
          ⟨i + 1, P⟩ u := .base hlookup hread
      cases u with
      | mutBorrow | cyclicMutBorrow | pinnedMutBorrow =>
          cases hid
          have hp := congrArg Path.pos (hu.borrowUnique hroot hread' rfl rfl)
          simp at hp
      | resLoan =>
          cases hid
          have hp := hu.loanUnique hloan hread' rfl rfl
          rw [hp] at hread'
          have he := hloan.det hread'
          cases he
          exact hvalue b hb
      | cyclicResLoan =>
          cases hid
          have hp := hu.loanUnique hloan hread' rfl rfl
          rw [hp] at hread'
          have he := hloan.det hread'
          cases he
      | lit | var | tuple | box | deadMutBorrow | mutLoan | cyclicMutLoan | virtualMutLoan
      | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | adt | bot | resBorrow | activatedResLoan
      | activatedResBorrow | cyclicResBorrow | ifThenElse | fnPtr => cases hid
    · exact hbound
  have hfinal : (Env.consAnon (.resBorrow true ℓ α α p [] β (some β) f f) Ω').BorrowBound S := by
    apply Env.borrowBound_consAnon_iff.mpr
    exact ⟨trivial, hout⟩
  apply hfinal.acyclic
  · intro a b c hab hbc
    exact BorrowGraphCut.trans @htrans hirr hab hbc
  · exact BorrowGraphCut.irrefl hirr

/-- Actual rvalue evaluation preserves counted acyclicity when its held endpoint
    has unique mutable borrows. Other invariant fields are not needed here. -/
theorem EvalRv.borrowDepAcyclic {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (ha : Ω.BorrowDepAcyclic) (he : EvalRv D Δ Γ Ω rv v Ω')
    (hu : Env.WellFormed D Δ Γ (Env.consAnon v Ω')) :
    (Env.consAnon v Ω').BorrowDepAcyclic := by
  have hbase : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Ω.borrowBound_self
  cases he with
  | resBorrow hrv hp hfresh hlα hlβ hle hpc hpf hpv hfv hw hv =>
      subst v
      intro id n hd
      exact ha.borrow_reserved hp.read_at_output hfresh hw hu hd
  | op hrv hop =>
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      exact hop.borrowBound @hbase
  | mutBorrow hrv hp hcompat hvalid hlive hge hfresh hw hv =>
      subst hv
      intro id n hd
      exact ha.borrow_mutable hp.read_at_output hfresh hw hu hd
  | shrBorrowFresh hrv hp hlive hge hshared hvalid hfresh hw hv =>
      subst hv
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      refine ⟨trivial, ?_⟩
      apply hbase.write hw hp.read_at_output
      · exact fun _ h => h
      · simpa only [Value.BorrowBound] using hbase.read hp.read_at_output
  | shrBorrowBorrow hrv hc hp hl hlive hge hpe hshared hvalid hfresh hw hv =>
      subst hv
      have hbase : Env.BorrowBound _ _ := hbase.enlargeCyclicSets hc
      have hread := hpe.read_at_output (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      refine ⟨trivial, ?_⟩
      apply hbase.write hw hread
      · exact fun _ h => h
      · simpa only [Value.BorrowBound] using hbase.read hread
  | shrBorrowLoan hrv hc hp hlive hge hpe hshared hvalid hfresh hw hv =>
      subst hv
      have hbase : Env.BorrowBound _ _ := hbase.enlargeCyclicSets hc
      have hread := hpe.read_at_output
        (hp.read_at_output.append (.shrLoan rfl rfl (.base rfl rfl)))
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      refine ⟨trivial, ?_⟩
      apply hbase.write hw hread
      · exact fun _ h => h
      · simpa only [Value.BorrowBound] using hbase.read hread
  | boolNot hrv hop hview hv =>
      subst hv
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, (Env.borrowBound_consAnon_iff.mp (hop.borrowBound hbase)).2⟩
  | binOpArith hrv hop₁ hview₁ hop₂ hview₂ hab hv =>
      subst hv
      obtain ⟨hvalue₁, henv₁⟩ := Env.borrowBound_consAnon_iff.mp (hop₁.borrowBound hbase)
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, (Env.borrowBound_consAnon_iff.mp (hop₂.borrowBound henv₁)).2⟩
  | binOpCmp hrv hop₁ hview₁ hop₂ hview₂ hv =>
      subst hv
      obtain ⟨hvalue₁, henv₁⟩ := Env.borrowBound_consAnon_iff.mp (hop₁.borrowBound hbase)
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, (Env.borrowBound_consAnon_iff.mp (hop₂.borrowBound henv₁)).2⟩
  | binOpBoolCmp hrv hop₁ hview₁ hop₂ hview₂ hv =>
      subst hv
      obtain ⟨hvalue₁, henv₁⟩ := Env.borrowBound_consAnon_iff.mp (hop₁.borrowBound hbase)
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, (Env.borrowBound_consAnon_iff.mp (hop₂.borrowBound henv₁)).2⟩
  | intNot hrv hop hview hv
  | intNeg hrv hop hview _ hv
  | intCast hrv hop hview hv
  | boolCast hrv hop hview hv =>
      subst hv
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, (Env.borrowBound_consAnon_iff.mp (hop.borrowBound hbase)).2⟩
  | binOpBit hrv hop₁ hview₁ hop₂ hview₂ hv
  | binOpBoolBit hrv hop₁ hview₁ hop₂ hview₂ hv
  | binOpShift hrv hop₁ hview₁ hop₂ hview₂ hv =>
      subst hv
      obtain ⟨hvalue₁, henv₁⟩ := Env.borrowBound_consAnon_iff.mp (hop₁.borrowBound hbase)
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, (Env.borrowBound_consAnon_iff.mp (hop₂.borrowBound henv₁)).2⟩
  | fnPtr hrv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hΩ =>
      subst hv
      subst hΩ
      refine @Env.BorrowBound.acyclic_of_origin _ _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, hbase⟩
  | new hrv hop hv =>
      subst hv
      obtain ⟨hvalue, henv⟩ := Env.borrowBound_consAnon_iff.mp (hop.borrowBound hbase)
      refine @Env.BorrowBound.acyclic_of_origin Ω _ ?_ @ha
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨hvalue, henv⟩

end BorrowCheck.LLBCA

end
