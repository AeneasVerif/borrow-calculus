module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

private inductive ReturnObservation where
  | literal (raw : BC.Literal.Val)
  | symbolic (s : SymbolId) (raw : BC.Literal.Val)
  | conditional (s : SymbolId) (b : Bool)

private def Value.returnObservations : Value → List ReturnObservation
  | .lit none lv => [.literal lv.lit]
  | .lit (some (s, _)) lv => [.literal lv.lit, .symbolic s lv.lit]
  | .ifThenElse s b child _ => .conditional s b :: child.returnObservations
  | .tuple vs | .adt _ _ _ _ _ vs => vs.flatMap Value.returnObservations
  | .var _ child | .box child | .mutBorrow _ _ _ _ child
  | .cyclicMutBorrow _ _ _ _ child | .virtualMutLoan _ _ child _ _
  | .fakeMutLoan _ child | .shrLoan _ _ _ child | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child | .activatedResBorrow _ _ _ _ child
  | .cyclicResLoan _ _ _ _ _ _ child => child.returnObservations
  | .deadMutBorrow _ _ _ inner | .deadShrBorrow _ _ inner | .bot inner _ =>
      match inner with
      | none => []
      | some child => child.returnObservations
  | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow .. | .cyclicResBorrow .. => []

private def ReturnObservation.At : ReturnObservation → Value → Prop
  | .literal raw, .lit _ lv => raw = lv.lit
  | .symbolic s raw, .lit (some (t, _)) lv => s = t ∧ raw = lv.lit
  | .conditional s b, .ifThenElse t c _ _ => s = t ∧ b = c
  | _, _ => False

private theorem ReturnObservation.mem_head {a : ReturnObservation} {v : Value}
    (ha : a.At v) : a ∈ v.returnObservations := by
  cases v with
  | lit q lv =>
      cases q with
      | none =>
          cases a with
          | literal | symbolic | conditional =>
              simp_all [ReturnObservation.At, Value.returnObservations]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases a with
          | literal | symbolic | conditional =>
              simp_all [ReturnObservation.At, Value.returnObservations]
  | ifThenElse =>
      cases a with
      | literal | symbolic | conditional =>
          simp_all [ReturnObservation.At, Value.returnObservations]
  | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | bot =>
      cases a with
      | literal | symbolic | conditional => cases ha

private theorem returnObservation_prepend {v child : Value} {a : ReturnObservation} {e : PathElem}
    (hc : v.childAt e = some child) (h : ∃ P w, Read child P w ∧ a.At w) :
    ∃ P w, Read v P w ∧ a.At w := by
  obtain ⟨P, w, hr, ha⟩ := h
  exact ⟨e :: P, w, Read.cons_iff.mpr ⟨child, hc, hr⟩, ha⟩

private theorem Value.returnObservations_read {v : Value} {a : ReturnObservation}
    (ha : a ∈ v.returnObservations) : ∃ P w, Read v P w ∧ a.At w := by
  induction hn : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit q lv =>
          cases q with
          | none =>
              simp only [Value.returnObservations, List.mem_singleton] at ha
              subst a
              exact ⟨[], _, .base rfl rfl, rfl⟩
          | some tag =>
              rcases tag with ⟨s, vis⟩
              simp only [Value.returnObservations, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact ⟨[], _, .base rfl rfl, rfl⟩
              · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
      | ifThenElse s b child other =>
          simp only [Value.returnObservations, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
          · exact returnObservation_prepend (e := .ifThenElse) rfl
              (ih (sizeOf child) (by simp at hn; omega) ha rfl)
      | var name child =>
          exact returnObservation_prepend (e := .var) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | box child | mutBorrow k a₀ α p child =>
          exact returnObservation_prepend (e := .deref) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | cyclicMutBorrow k α p c child =>
          exact returnObservation_prepend (e := .cycle) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | virtualMutLoan a₀ α child f ts | fakeMutLoan α child | shrLoan vis k α child
      | resLoan res k a₀ α p child vis b₀ β f ts
      | activatedResLoan α p c β f child | activatedResBorrow α p β f child
      | cyclicResLoan vis k b₀ β f ts child =>
          exact returnObservation_prepend (e := .loan) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | deadMutBorrow α p c inner | deadShrBorrow α τ inner | bot inner τ =>
          cases inner with
          | none => simp only [Value.returnObservations, List.not_mem_nil] at ha
          | some child =>
              exact returnObservation_prepend (e := .bot) rfl
                (ih (sizeOf child) (by simp at hn; omega)
                  (by simpa only [Value.returnObservations] using ha) rfl)
      | tuple vs | adt T c cons as ts vs =>
          simp only [Value.returnObservations, List.mem_flatMap] at ha
          obtain ⟨child, hm, ha⟩ := ha
          have hs := List.sizeOf_lt_of_mem hm
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
          apply returnObservation_prepend (e := .field i)
          · simpa only [Value.childAt, he] using List.getElem?_eq_getElem hi
          · exact ih (sizeOf child) (by simp at hn; omega) ha rfl
      | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow =>
          simp only [Value.returnObservations, List.not_mem_nil] at ha

private theorem Read.returnObservations {v w : Value} {P : PathElems}
    (hr : Read v P w) : w.returnObservations ⊆ v.returnObservations := by
  induction hr with
  | base hp hw => subst_vars; exact List.Subset.refl _
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih | cyclicMutBorrow hv hp hi ih
  | virtualMutLoan hv hp hi ih | fakeMutLoan hv hp hi ih | bot hv hp hi ih | shrLoan hv hp hi ih
  | resLoan hv hp hi ih | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      simpa only [Value.returnObservations] using ih
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.returnObservations]
      intro a ha
      exact List.mem_cons_of_mem _ (ih ha)
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst_vars
      simp only [Value.returnObservations]
      intro a ha
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hg, ih ha⟩

/-- The auxiliary list records exactly physical reads, never embedded annotations. -/
private theorem Value.returnObservations_iff {v : Value} {a : ReturnObservation} :
    a ∈ v.returnObservations ↔ ∃ P w, Read v P w ∧ a.At w :=
  ⟨Value.returnObservations_read, fun ⟨P, w, hr, ha⟩ =>
    (Read.returnObservations (v := v) (w := w) (P := P) hr) (ReturnObservation.mem_head ha)⟩

/-- An observation justified by the persistent symbol facts rather than by a
    physical read: `Subtype-IfThenElse-Known-Intro` may introduce a conditional
    whose guard is already known. -/
private def ReturnObservation.Known (S : SymbolFacts) : ReturnObservation → Prop
  | .conditional s b => S.guard s = some b
  | .literal _ | .symbolic _ _ => False

/-- Every observation of `w` is an observation of `v` or is known in `S`. -/
private def ObservationsWithin (S : SymbolFacts) (w v : Value) : Prop :=
  ∀ a ∈ w.returnObservations, a ∈ v.returnObservations ∨ a.Known S

private theorem ObservationsWithin.of_subset {S : SymbolFacts} {w v : Value}
    (h : w.returnObservations ⊆ v.returnObservations) : ObservationsWithin S w v :=
  fun _ ha => .inl (h ha)

private theorem ObservationsWithin.trans {S : SymbolFacts} {u v w : Value}
    (h₁ : ObservationsWithin S u v) (h₂ : ObservationsWithin S w u) :
    ObservationsWithin S w v :=
  fun a ha => (h₂ a ha).elim (fun hu => h₁ a hu) .inr

private theorem Subtype.returnObservations {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ S v w) : ObservationsWithin S w v := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ S v w _ => ObservationsWithin S w v)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros; subst_vars
    exact .of_subset (List.Subset.refl _)
  case transRule =>
    intro Α Λ S₀ v mid w hs ht ihs iht
    exact ihs.trans iht
  case literalValue | cyclicMutBorrow | shrBorrow | mutLoan | cyclicMutLoan | resBorrow
    | cyclicResBorrow | cyclicResLoan | botBotEmpty | mutBorrowDeadRight | shrBorrowDeadRight
    | activatedResBorrowRight | activatedResLoanRight =>
    intros; subst_vars
    apply ObservationsWithin.of_subset
    simpa only [Value.returnObservations] using List.Subset.refl _
  case deadMutBorrow =>
    intro Α Λ S₀ v w α β p p' c c' inner hv hw hg hp hc
    subst_vars
    apply ObservationsWithin.of_subset
    cases inner with
    | none | some => simp only [Value.returnObservations, List.Subset.refl]
  case deadShrBorrow =>
    intro Α Λ S₀ v w α β t t' inner hv hw hg ht
    subst_vars
    apply ObservationsWithin.of_subset
    cases inner with
    | none | some => simp only [Value.returnObservations, List.Subset.refl]
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box | bot | botBotValue
    | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight | activatedResBorrow
    | activatedResLoan | resLoan | fakeMutLoanDeadLeft | shrLoanDeadLeft
    | activatedResBorrowLeft | activatedResLoanLeft =>
    intros; subst_vars
    simp only [ObservationsWithin, Value.returnObservations] at *
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ S₀ v w inner a₀ α f fs vl hv hd hlen hstart hend hsteps htypes ih
    subst hv
    have chain (k : Nat) (hk : k < vl.length) :
        ObservationsWithin S₀ vl[k] vl[0] := by
      induction k with
      | zero => exact .of_subset (List.Subset.refl _)
      | succ k ihk =>
          exact (ihk (by omega)).trans (ih k (by omega))
    have hc := chain (f :: fs).length (by omega)
    simp only [ObservationsWithin, Value.returnObservations, hstart, hend] at hc ⊢
    exact hc
  case tuple =>
    intro Α Λ S₀ v w vs ws hv hw hlen hi ih
    subst_vars
    simp only [ObservationsWithin, Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact (ih i (by omega) a ha).imp
      (fun h => List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), h⟩) id
  case adt =>
    intros; subst_vars
    rename_i ih
    simp only [ObservationsWithin, Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact (ih i (by omega) a ha).imp
      (fun h => List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), h⟩) id
  case symbolicElim =>
    intros; subst_vars
    apply ObservationsWithin.of_subset
    simp only [Value.returnObservations, List.Subset.refl]
  case symbolicSubtype =>
    intros; subst_vars
    rename_i ih
    simp only [ObservationsWithin, Value.returnObservations] at ih
    have he := ih _ (List.mem_singleton_self _)
    simp only [List.mem_singleton, ReturnObservation.literal.injEq,
      ReturnObservation.Known, or_false] at he
    apply ObservationsWithin.of_subset
    simp only [Value.returnObservations, he, List.Subset.refl]
  case ifThenElse =>
    intros; subst_vars
    rename_i ih
    simp only [ObservationsWithin, Value.returnObservations]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl List.mem_cons_self
    · exact (ih a ha).imp (List.mem_cons_of_mem _) id
  case ifThenElseElim | ifThenElseKnownElim =>
    intros; subst_vars
    rename_i ih
    simp only [ObservationsWithin, Value.returnObservations]
    intro a ha
    exact (ih a ha).imp (List.mem_cons_of_mem _) id
  case ifThenElseKnownIntro =>
    intro Α Λ S₀ v v' target s b τ' ht hg hsub hc hwτ hav ih
    subst ht
    simp only [ObservationsWithin, Value.returnObservations]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr hg
    · exact ih a ha
  case var | lit | deadMutBorrow | mutLoan | cyclicMutLoan | cyclicMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
    | box | bot | tuple | mutBorrow | adt | ifThenElse =>
    intros
    trivial

private theorem SubtypeSteps.returnObservations {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : SubtypeSteps D Δ Γ S v w) :
    ObservationsWithin S w v := by
  induction h with
  | refl => exact .of_subset (List.Subset.refl _)
  | step hs => exact hs.returnObservations
  | trans hs ht ihs iht => exact ihs.trans iht

private theorem Write.returnObservation_head {v w new : Value} {P : PathElems}
    (h : Write v P new w) (hn : P ≠ []) {a : ReturnObservation}
    (ha : a.At w) : a.At v := by
  cases h with
  | base hp hw => exact (hn hp).elim
  | ifThenElse hv hp hw hi =>
      subst_vars
      cases a with
      | literal | symbolic => simp only [ReturnObservation.At] at ha
      | conditional => simpa only [ReturnObservation.At] using ha
  | var hv hp hw hi | derefBox hv hp hw hi | derefMutBorrow hv hp hw hi
  | deadMutBorrow hv hp hw hi | deadShrBorrow hv hp hw hi | cyclicMutBorrow hv hp hw hi
  | virtualMutLoan hv hp hw hi | fakeMutLoan hv hp hw hi | shrLoan hv hp hw hi
  | resLoan hv hp hw hi | activatedResLoan hv hp hw hi | activatedResBorrow hv hp hw hi
  | cyclicResLoan hv hp hw hi | bot hv hp hw hi
  | fieldTuple hv hg hp hw hi | fieldAdt hv hg hp hw hi =>
      subst_vars
      cases a with
      | literal | symbolic | conditional => cases ha

private theorem EnvWrite.returnObservation_origin {S : SymbolFacts} {Ω₀ Ω Ω' : Env}
    {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hold : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω ρ v → a.At v →
      (∃ σ w, EnvRead Ω₀ σ w ∧ a.At w) ∨ a.Known S)
    (hnew : ∀ a ∈ new.returnObservations, (∃ σ w, EnvRead Ω₀ σ w ∧ a.At w) ∨ a.Known S) :
    ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v →
      (∃ σ w, EnvRead Ω₀ σ w ∧ a.At w) ∨ a.Known S := by
  intro ρ v a hr ha
  rcases hw.read_cases hr with ⟨hp, hs⟩ | ⟨Q, he, hi⟩ | ⟨Q, he, hn, old, hs, hi⟩
  · exact hold hs ha
  · exact hnew a (hi.returnObservations (ReturnObservation.mem_head ha))
  · exact hold hs (hi.returnObservation_head hn ha)

private theorem ReturnObservation.symbolic_at {s : SymbolId} {raw : BC.Literal.Val} {v : Value}
    (h : (ReturnObservation.symbolic s raw).At v) :
    ∃ vis lv, v = .lit (some (s, vis)) lv ∧ raw = lv.lit := by
  cases v with
  | lit q lv =>
      cases q with
      | none => cases h
      | some tag =>
          rcases tag with ⟨t, vis⟩
          obtain ⟨rfl, he⟩ := h
          exact ⟨vis, lv, rfl, he⟩
  | ifThenElse | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | adt | bot => cases h

private theorem ReturnObservation.conditional_at {s : SymbolId} {b : Bool} {v : Value}
    (h : (ReturnObservation.conditional s b).At v) :
    ∃ child other, v = .ifThenElse s b child other := by
  cases v with
  | ifThenElse t c child other =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨child, other, rfl⟩
  | lit | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | adt | bot => cases h

private theorem EnvRead.returnObservations {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) {a : ReturnObservation} (ha : a ∈ v.returnObservations) :
    ∃ ρ w, EnvRead Ω ρ w ∧ a.At w := by
  obtain ⟨Q, w, hw, hat⟩ := Value.returnObservations_read ha
  exact ⟨π ++ Q, w, hr.append hw, hat⟩

private theorem Write.returnObservations {S : SymbolFacts} {v new out : Value} {P : PathElems}
    (hw : Write v P new out) (hn : ObservationsWithin S new v) :
    ObservationsWithin S out v := by
  intro a ha
  obtain ⟨Q, w, hr, hat⟩ := Value.returnObservations_read ha
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨R, he, hi⟩ | ⟨R, he, hne, old, hs, hi⟩
  · exact .inl (hs.returnObservations (ReturnObservation.mem_head hat))
  · exact hn a (hi.returnObservations (ReturnObservation.mem_head hat))
  · exact .inl (hs.returnObservations
      (ReturnObservation.mem_head (hi.returnObservation_head hne hat)))

/-- Every observation after the step is physically present before it, or is
    known in the persistent symbol facts. -/
private def Env.ReturnOrigins (S : SymbolFacts) (Ω Ω' : Env) : Prop :=
  ∀ {π v} {a : ReturnObservation}, EnvRead Ω' π v → a.At v →
    (∃ ρ w, EnvRead Ω ρ w ∧ a.At w) ∨ a.Known S

private theorem Env.ReturnOrigins.refl (S : SymbolFacts) (Ω : Env) : Ω.ReturnOrigins S Ω :=
  fun {π v a} hr ha => .inl ⟨π, v, hr, (show a.At v from ha)⟩

private theorem EnvRead.returnObservationsWithin {S : SymbolFacts} {Ω : Env} {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hn : ObservationsWithin S new old) :
    ∀ a ∈ new.returnObservations, (∃ ρ w, EnvRead Ω ρ w ∧ a.At w) ∨ a.Known S :=
  fun a ha => (hn a ha).imp_left (fun h => hr.returnObservations h)

private theorem EnvWrite.returnOrigins_of_subset {S : SymbolFacts} {Ω Ω' : Env} {π : Path}
    {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hn : ObservationsWithin S new old) : Ω.ReturnOrigins S Ω' :=
  hw.returnObservation_origin (Env.ReturnOrigins.refl S Ω) (hr.returnObservationsWithin hn)

private theorem DirectReorgEnd.returnOrigins {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ S Ω Ω') :
    Ω.ReturnOrigins S Ω' := by
  cases h with
  | @deadMutBorrow π α p c inner hr hw =>
      apply hw.returnOrigins_of_subset hr
      apply ObservationsWithin.of_subset
      cases inner with
      | none | some => simp only [Value.returnObservations, List.Subset.refl]
  | @deadShrBorrow π α τ inner hr hw =>
      apply hw.returnOrigins_of_subset hr
      apply ObservationsWithin.of_subset
      cases inner with
      | none | some => simp only [Value.returnObservations, List.Subset.refl]
  | shrBorrowKeep hr hd hl hw | shrLoan hr hd hw
  | mutBorrowKeep hr hd hl hw | fakeMutLoan hr hd hw
  | cyclicMutBorrowKeep hr hw | cyclicMutLoan hr hd hw
  | resBorrowKeep hr hd hl hw | cyclicResBorrowKeep hr hd hl hw
  | resLoanKeep hr hd hl hw | activatedResBorrow hr hα hβ hw
  | activatedResLoan hr hα hβ hw =>
      apply hw.returnOrigins_of_subset hr
      apply ObservationsWithin.of_subset
      simp only [Value.returnObservations, List.Subset.refl]
  | shrBorrowKill hr hd hw =>
      apply hw.returnOrigins_of_subset hr
      apply ObservationsWithin.of_subset
      simp only [Value.returnObservations, List.Subset.refl]
  | virtualMutLoan hr hd hc hsrc houter hseq hw =>
      apply hw.returnOrigins_of_subset hr
      have hs := hseq.subtypeSteps.returnObservations
      simp only [ObservationsWithin, Value.returnObservations] at hs ⊢
      exact hs
  | mutBorrowCyclic hb hl hd hc hwInner hw =>
      apply hw.returnOrigins_of_subset hb
      simp only [ObservationsWithin, Value.returnObservations]
      apply hwInner.returnObservations
      apply ObservationsWithin.of_subset
      simp only [Value.returnObservations]
      exact List.nil_subset _
  | mutBorrowKill hb hl hdisj hd hc hw₁ hsrc houter hseq hw₂
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc houter hseq hw₂ =>
      refine hw₂.returnObservation_origin (hw₁.returnOrigins_of_subset hb ?_) ?_
      · apply ObservationsWithin.of_subset
        simp only [Value.returnObservations]
        exact List.nil_subset _
      · intro a ha
        simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at ha
        apply hb.returnObservationsWithin _ a ha
        have hs := hseq.subtypeSteps.returnObservations
        simp only [ObservationsWithin, Value.returnObservations] at hs ⊢
        exact hs
  | resBorrowActivate hl hb hd hdisj hseq he_base he_b hβ hvis he_l he_future he_vis hw_l hw_b =>
      subst he_base; subst he_b; subst hβ; subst hvis; subst he_l; subst he_future; subst he_vis
      refine hw_b.returnObservation_origin (hw_l.returnOrigins_of_subset hl ?_) ?_
      · apply ObservationsWithin.of_subset
        simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self]
        exact List.nil_subset _
      · intro a ha
        simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at ha
        apply hl.returnObservationsWithin _ a ha
        have hs := hseq.subtypeSteps.returnObservations
        simp only [ObservationsWithin, Value.returnObservations] at hs ⊢
        exact hs
  | resBorrowCyclic hl hb hd he_base he_b hw_c hβ hvis he_l he_future he_vis hw =>
      subst he_base; subst he_b; subst hβ; subst hvis; subst he_l; subst he_future; subst he_vis
      apply hw.returnOrigins_of_subset hl
      apply ObservationsWithin.of_subset
      simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self]
      intro a ha
      obtain ⟨Q, w, hr, hat⟩ := Value.returnObservations_read ha
      rcases hw_c.read_cases hr with ⟨hd', hs⟩ | ⟨R, he, hi⟩ | ⟨R, he, hne, old, hs, hi⟩
      · exact hs.returnObservations (ReturnObservation.mem_head hat)
      · have hm := hi.returnObservations (ReturnObservation.mem_head hat)
        simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at hm
        exact (List.not_mem_nil hm).elim
      · exact hs.returnObservations
          (ReturnObservation.mem_head (hi.returnObservation_head hne hat))
  | cyclicResBorrow hl hb hdisj hseq hw_l hw_b =>
      refine hw_b.returnObservation_origin (hw_l.returnOrigins_of_subset hl ?_) ?_
      · apply ObservationsWithin.of_subset
        simp only [Value.returnObservations]
        exact List.nil_subset _
      · intro a ha
        simp only [Value.returnObservations] at ha
        apply hl.returnObservationsWithin _ a ha
        have hs := hseq.subtypeSteps.returnObservations
        simp only [ObservationsWithin, Value.returnObservations] at hs ⊢
        exact hs
  | cyclicResBorrowMutReturn hl hb hd hw_c hs_c hsrc houter hs_f hβ he_vis hw =>
      subst he_vis
      apply hw.returnOrigins_of_subset hl
      simp only [ObservationsWithin, apply_ite Value.returnObservations,
        Value.returnObservations, ite_self]
      have hc : ObservationsWithin S _ _ := hw_c.returnObservations (S := S)
        (ObservationsWithin.of_subset (by
          simp only [Value.returnObservations]
          exact List.nil_subset _))
      exact (hc.trans hs_c.subtypeSteps.returnObservations).trans
        hs_f.subtypeSteps.returnObservations

private theorem Env.ReturnOrigins.symbolicOrigin {S : SymbolFacts} {Ω Ω' : Env}
    (h : Ω.ReturnOrigins S Ω') {π : Path} {s : SymbolId} {vis : Bool} {lv : Literal}
    (hr : EnvRead Ω' π (.lit (some (s, vis)) lv)) :
    ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit := by
  obtain ⟨ρ, w, hs, hat⟩ | hk := h hr (a := .symbolic s lv.lit) ⟨rfl, rfl⟩
  · obtain ⟨vis₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at hat
    exact ⟨ρ, vis₀, lv₀, hs, he⟩
  · exact hk.elim

private theorem Env.ReturnOrigins.conditionalOrigin {S : SymbolFacts} {Ω Ω' : Env}
    (h : Ω.ReturnOrigins S Ω') {π : Path} {s : SymbolId} {b : Bool} {v : Value}
    {τ : BC.Value} (hr : EnvRead Ω' π (.ifThenElse s b v τ)) :
    (∃ ρ v₀ τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀)) ∨ S.guard s = some b := by
  obtain ⟨ρ, w, hs, hat⟩ | hk := h hr (a := .conditional s b) ⟨rfl, rfl⟩
  · obtain ⟨v₀, τ₀, rfl⟩ := ReturnObservation.conditional_at hat
    exact .inl ⟨ρ, v₀, τ₀, hs⟩
  · exact .inr hk

/-- Ending operations never introduce a physical symbolic identifier or change its raw literal. -/
theorem DirectReorgEnd.symbolicOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ S Ω Ω')
    {π : Path} {s : SymbolId} {vis : Bool} {lv : Literal}
    (hr : EnvRead Ω' π (.lit (some (s, vis)) lv)) :
    ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit :=
  Env.ReturnOrigins.symbolicOrigin h.returnOrigins hr

/-- Every surviving conditional after an ending operation either retains a
    physical origin with the same guard and selected bit, or was introduced by
    `Subtype-IfThenElse-Known-Intro` from a guard already known in `S`. -/
theorem DirectReorgEnd.conditionalOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ S Ω Ω')
    {π : Path} {s : SymbolId} {b : Bool} {v : Value} {τ : BC.Value}
    (hr : EnvRead Ω' π (.ifThenElse s b v τ)) :
    (∃ ρ v₀ τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀)) ∨ S.guard s = some b :=
  Env.ReturnOrigins.conditionalOrigin h.returnOrigins hr

private theorem EnvWrite.returnedOrigins {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_b π_l π_c : Path}
    {τ_p τ_c : BC.Value} {current restored : Value} {vis : Bool} {α : Option Lifetime}
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α restored else restored) Ω₂)
    (hr : EnvRead Ω π_c current) (hs : SubtypeSteps D Δ Γ S current restored) :
    Ω.ReturnOrigins S Ω₂ := by
  have first : Ω.ReturnOrigins S Ω₁ := by
    apply hw₁.returnObservation_origin (Env.ReturnOrigins.refl S Ω)
    intro a ha
    simp only [Value.returnObservations] at ha
    exact (List.not_mem_nil ha).elim
  apply hw₂.returnObservation_origin first
  intro a ha
  simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at ha
  exact hr.returnObservationsWithin hs.returnObservations a ha

/-- Physical provenance for a two-write give-back, independent of linkage invariants. -/
theorem EnvWrite.returnedSymbolicOrigins {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_b π_l π_c : Path}
    {τ_p τ_c : BC.Value} {current restored : Value} {vis : Bool} {α : Option Lifetime}
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α restored else restored) Ω₂)
    (hr : EnvRead Ω π_c current) (hs : SubtypeSteps D Δ Γ S current restored) :
    (∀ {π s vis lv}, EnvRead Ω₂ π (.lit (some (s, vis)) lv) →
      ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit) ∧
    (∀ {π s b v τ}, EnvRead Ω₂ π (.ifThenElse s b v τ) →
      (∃ ρ v₀ τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀)) ∨ S.guard s = some b) := by
  have h : Ω.ReturnOrigins S Ω₂ := hw₁.returnedOrigins hw₂ hr hs
  exact ⟨Env.ReturnOrigins.symbolicOrigin h, Env.ReturnOrigins.conditionalOrigin h⟩

end BorrowCheck.LLBCA

end
