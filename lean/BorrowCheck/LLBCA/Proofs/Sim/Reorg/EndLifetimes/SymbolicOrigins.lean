module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

private inductive ReturnObservation where
  | literal (raw : BC.Literal.Val)
  | symbolic (s : SymbolicId) (raw : BC.Literal.Val)
  | conditional (s : SymbolicId) (b : Bool)

private def Value.returnObservations : Value → List ReturnObservation
  | .lit none lv => [.literal lv.lit]
  | .lit (some (s, _)) lv => [.literal lv.lit, .symbolic s lv.lit]
  | .ifThenElse s b child _ _ => .conditional s b :: child.returnObservations
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => vs.flatMap Value.returnObservations
  | .var _ child | .box child | .mutBorrow _ _ _ _ _ child | .pinnedMutBorrow _ _ _ _ _ _ child
  | .cyclicMutBorrow _ _ _ _ _ _ _ child | .virtualMutLoan _ _ child _ _
  | .fakeMutLoan _ child | .shrLoan _ _ _ child | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child | .activatedResBorrow _ _ _ _ child
  | .cyclicResLoan _ _ _ _ _ _ _ child => child.returnObservations
  | .bot inner _ | .deadMutBorrow _ _ _ _ _ inner | .deadShrBorrow _ _ _ inner =>
      match inner with
      | none => []
      | some child => child.returnObservations
  | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow ..
  | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. => []

private def ReturnObservation.At : ReturnObservation → Value → Prop
  | .literal raw, .lit _ lv => raw = lv.lit
  | .symbolic s raw, .lit (some (t, _)) lv => s = t ∧ raw = lv.lit
  | .conditional s b, .ifThenElse t c _ _ _ => s = t ∧ b = c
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
  | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | variants | bot
      | fnPtr =>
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
      | ifThenElse s b child τ_i_0 other =>
          simp only [Value.returnObservations, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
          · exact returnObservation_prepend (e := .ifThenElse) rfl
              (ih (sizeOf child) (by simp at hn; omega) ha rfl)
      | var name child =>
          exact returnObservation_prepend (e := .var) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | box child | mutBorrow k a₀ α p₀ p child =>
          exact returnObservation_prepend (e := .deref) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | cyclicMutBorrow k Α_c α τ_p_0 p τ_c_0 c child =>
          exact returnObservation_prepend (e := .cycle) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | pinnedMutBorrow k α₀ β_c τ_p_0 p c child =>
          exact returnObservation_prepend (e := .deref) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | virtualMutLoan a₀ α child f ts | fakeMutLoan α child | shrLoan vis k α child
      | resLoan res k a₀ α p child vis b₀ β f ts
      | activatedResLoan α p c β f child | activatedResBorrow α p β f child
      | cyclicResLoan vis k Α_c b₀ β f ts child =>
          exact returnObservation_prepend (e := .loan) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | bot inner τ | deadMutBorrow _ _ _ _ _ inner | deadShrBorrow _ _ _ inner =>
          cases inner with
          | none => simp only [Value.returnObservations, List.not_mem_nil] at ha
          | some child =>
              exact returnObservation_prepend (e := .bot) rfl
                (ih (sizeOf child) (by simp at hn; omega)
                  (by simpa only [Value.returnObservations] using ha) rfl)
      | tuple vs | adt T c cons as ts vs | variants T c ts vs V =>
          simp only [Value.returnObservations, List.mem_flatMap] at ha
          obtain ⟨child, hm, ha⟩ := ha
          have hs := List.sizeOf_lt_of_mem hm
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
          apply returnObservation_prepend (e := .field i)
          · simpa only [Value.childAt, he] using List.getElem?_eq_getElem hi
          · exact ih (sizeOf child) (by simp at hn; omega) ha rfl
      | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
          simp only [Value.returnObservations, List.not_mem_nil] at ha

private theorem Read.returnObservations {v w : Value} {P : PathElems}
    (hr : Read v P w) : w.returnObservations ⊆ v.returnObservations := by
  induction hr with
  | base hp hw => subst_vars; exact List.Subset.refl _
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih | pinnedMutBorrow hv hp hi ih
  | cyclicMutBorrow hv hp hi ih
  | virtualMutLoan hv hp hi ih | fakeMutLoan hv hp hi ih | bot hv hp hi ih | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih | shrLoan hv hp hi ih
  | resLoan hv hp hi ih | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      simpa only [Value.returnObservations] using ih
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.returnObservations]
      intro a ha
      exact List.mem_cons_of_mem _ (ih ha)
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih | fieldVariants hv hg hp hi ih =>
      subst_vars
      simp only [Value.returnObservations]
      intro a ha
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hg, ih ha⟩

/-- The auxiliary list records exactly physical reads, never embedded annotations. -/
private theorem Value.returnObservations_iff {v : Value} {a : ReturnObservation} :
    a ∈ v.returnObservations ↔ ∃ P w, Read v P w ∧ a.At w :=
  ⟨Value.returnObservations_read, fun ⟨P, w, hr, ha⟩ =>
    (Read.returnObservations (v := v) (w := w) (P := P) hr) (ReturnObservation.mem_head ha)⟩

private theorem Subtype.returnObservations {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ v w) : w.returnObservations ⊆ v.returnObservations := by
  apply Subtype.rec (t := h)
    (motive := fun _ _ v w _ => w.returnObservations ⊆ v.returnObservations)
  case refl =>
    intros; subst_vars
    exact List.Subset.refl _
  case transRule =>
    intro Α Λ v mid w hs ht ihs iht a ha
    exact ihs (iht ha)
  case pinnedMutBorrow =>
    intros; subst_vars
    simpa only [Value.returnObservations] using List.Subset.refl _
  case deadMutBorrow | deadShrBorrow =>
    intros; subst_vars
    cases ‹Option Value› with
    | none => simp only [Value.returnObservations, List.Subset.refl]
    | some _ => simp only [Value.returnObservations, List.Subset.refl]
  case literalValue | cyclicMutBorrow | shrBorrow | mutLoan | cyclicMutLoan | resBorrow
    | cyclicResBorrow | cyclicResLoan | botBotEmpty
    | activatedResBorrowRight | activatedResLoanRight | fnPtr =>
    intros; subst_vars
    simpa only [Value.returnObservations] using List.Subset.refl _
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box | bot | botBotValue
    | deadMutBorrowValue | deadShrBorrowValue
    | mutBorrowDeadRight | shrBorrowDeadRight
    | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight | activatedResBorrow
    | activatedResLoan | resLoan | fakeMutLoanDeadLeft | shrLoanDeadLeft
    | activatedResBorrowLeft | activatedResLoanLeft =>
    intros; subst_vars
    simp only [Value.returnObservations]
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ v w inner a₀ α f fs vl hv hd hlen hstart hend hsteps htypes ih
    subst hv
    have chain (k : Nat) (hk : k < vl.length) :
        vl[k].returnObservations ⊆ vl[0].returnObservations := by
      induction k with
      | zero => exact List.Subset.refl _
      | succ k ihk =>
          intro a ha
          exact ihk (by omega) (ih k (by omega) ha)
    simpa only [Value.returnObservations, hstart, hend] using
      chain (f :: fs).length (by omega)
  case tuple =>
    intro Α Λ v w vs ws hv hw hlen hi ih
    subst_vars
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case adt =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hs ih
    subst hv hv'
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hnone hlen hs ih
    subst hv hv'
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hlen hs ih
    subst hv hv'
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hs hT hα hn hex
      hσ htyped ih
    subst hv hv'
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case symbolicElim =>
    intros; subst_vars

    simp only [Value.returnObservations, List.Subset.refl]
  case symbolicSubtype =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations] at ih ⊢
    have he := ih (List.mem_singleton_self _)
    simp only [List.mem_singleton, ReturnObservation.literal.injEq] at he
    simp only [he, List.Subset.refl]
  case ifThenElse =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations]
    exact List.cons_subset_cons _ ih

private theorem SubtypeSteps.returnObservations {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : SubtypeSteps D Δ Γ v w) :
    w.returnObservations ⊆ v.returnObservations := by
  induction h with
  | refl => exact List.Subset.refl _
  | step hs => exact hs.returnObservations
  | trans hs ht ihs iht => exact fun _ ha => ihs (iht ha)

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
  | var hv hp hw hi | derefBox hv hp hw hi | derefMutBorrow hv hp hw hi | pinnedMutBorrow hv hp hw hi
  | cyclicMutBorrow hv hp hw hi
  | virtualMutLoan hv hp hw hi | fakeMutLoan hv hp hw hi | shrLoan hv hp hw hi
  | resLoan hv hp hw hi | activatedResLoan hv hp hw hi | activatedResBorrow hv hp hw hi
  | cyclicResLoan hv hp hw hi | bot hv hp hw hi | deadMutBorrow hv hp hw hi | deadShrBorrow hv hp hw hi
  | fieldTuple hv hg hp hw hi | fieldAdt hv hg hp hw hi | fieldVariants hv hg hp hw hi =>
      subst_vars
      cases a with
      | literal | symbolic | conditional => cases ha

private theorem EnvWrite.returnObservation_origin {Ω₀ Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hold : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω ρ v → a.At v →
      ∃ σ w, EnvRead Ω₀ σ w ∧ a.At w)
    (hnew : ∀ a ∈ new.returnObservations, ∃ σ w, EnvRead Ω₀ σ w ∧ a.At w) :
    ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v → ∃ σ w, EnvRead Ω₀ σ w ∧ a.At w := by
  intro ρ v a hr ha
  rcases hw.read_cases hr with ⟨hp, hs⟩ | ⟨Q, he, hi⟩ | ⟨Q, he, hn, old, hs, hi⟩
  · exact hold hs ha
  · exact hnew a (hi.returnObservations (ReturnObservation.mem_head ha))
  · exact hold hs (hi.returnObservation_head hn ha)

private theorem ReturnObservation.symbolic_at {s : SymbolicId} {raw : BC.Literal.Val} {v : Value}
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
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | adt | variants | bot | fnPtr => cases h

private theorem ReturnObservation.conditional_at {s : SymbolicId} {b : Bool} {v : Value}
    (h : (ReturnObservation.conditional s b).At v) :
    ∃ child other₀ other, v = .ifThenElse s b child other₀ other := by
  cases v with
  | ifThenElse t c child other₀ other =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨child, other₀, other, rfl⟩
  | lit | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | adt | variants | bot | fnPtr => cases h

private theorem EnvRead.returnObservations {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) {a : ReturnObservation} (ha : a ∈ v.returnObservations) :
    ∃ ρ w, EnvRead Ω ρ w ∧ a.At w := by
  obtain ⟨Q, w, hw, hat⟩ := Value.returnObservations_read ha
  exact ⟨π ++ Q, w, hr.append hw, hat⟩

private theorem Write.returnObservations {v new out : Value} {P : PathElems}
    (hw : Write v P new out) (hn : new.returnObservations ⊆ v.returnObservations) :
    out.returnObservations ⊆ v.returnObservations := by
  intro a ha
  obtain ⟨Q, w, hr, hat⟩ := Value.returnObservations_read ha
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨R, he, hi⟩ | ⟨R, he, hne, old, hs, hi⟩
  · exact hs.returnObservations (ReturnObservation.mem_head hat)
  · exact hn (hi.returnObservations (ReturnObservation.mem_head hat))
  · exact hs.returnObservations (ReturnObservation.mem_head (hi.returnObservation_head hne hat))

private def Env.ReturnOrigins (Ω Ω' : Env) : Prop :=
  ∀ {π v} {a : ReturnObservation}, EnvRead Ω' π v → a.At v →
    ∃ ρ w, EnvRead Ω ρ w ∧ a.At w

private theorem Env.ReturnOrigins.refl (Ω : Env) : Ω.ReturnOrigins Ω :=
  fun {π v a} hr ha => ⟨π, v, hr, (show a.At v from ha)⟩

private theorem Env.ReturnOrigins.trans {Ω₁ Ω₂ Ω₃ : Env}
    (h₁ : Ω₁.ReturnOrigins Ω₂) (h₂ : Ω₂.ReturnOrigins Ω₃) : Ω₁.ReturnOrigins Ω₃ := by
  intro π v a hr ha
  obtain ⟨ρ, w, hr', ha'⟩ := h₂ hr ha
  exact h₁ hr' ha'

private theorem EnvWrite.returnOrigins_of_subset {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hn : new.returnObservations ⊆ old.returnObservations) : Ω.ReturnOrigins Ω' :=
  hw.returnObservation_origin (Env.ReturnOrigins.refl Ω)
    (fun _ ha => hr.returnObservations (hn ha))

private theorem DirectReorgEnd.returnOrigins {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω') :
    Ω.ReturnOrigins Ω' := by
  cases h with
  | deadMutBorrow hr hw | deadShrBorrow hr hw =>
      apply hw.returnOrigins_of_subset hr
      rename_i v?
      cases v? with
      | none => simp only [Value.returnObservations, List.Subset.refl]
      | some w => simp only [Value.returnObservations, List.Subset.refl]
  | shrBorrowKeep hr hd hl hw | shrLoan hr hd hw
  | mutBorrowKeep hr hd hl hw | fakeMutLoan hr hd hw
  | cyclicMutBorrowKeep hr hw | cyclicMutLoan hr hd hw | pinnedMutBorrowReset hr hd hw
  | resBorrowKeep hr hd hl hw | cyclicResBorrowKeep hr hd hl hw
  | resLoanKeep hr hd hl hw | activatedResBorrow hr hα hβ hw
  | activatedResLoan hr hα hβ hw =>
      apply hw.returnOrigins_of_subset hr
      simp only [Value.returnObservations, List.Subset.refl]
  | shrBorrowKill hr hd hw =>
      apply hw.returnOrigins_of_subset hr
      simp only [Value.returnObservations, List.Subset.refl]
  | virtualMutLoan hr hd hc hsrc houter hseq hw =>
      apply hw.returnOrigins_of_subset hr
      simpa only [Value.returnObservations] using hseq.subtypeSteps.returnObservations
  | mutBorrowCyclic hb hl hd hc hwInner hw =>
      apply hw.returnOrigins_of_subset hb
      simp only [Value.returnObservations]
      apply hwInner.returnObservations
      simp only [Value.returnObservations]
      exact List.nil_subset _
  | pinnedMutBorrowCyclic hb hl hd hc hwInner hw =>
      apply hw.returnOrigins_of_subset hb
      simp only [Value.returnObservations]
      apply hwInner.returnObservations
      simp only [Value.returnObservations]
      exact List.nil_subset _
  | mutBorrowKill hb hl hdisj hd hc hw₁ hsrc houter hseq hw₂ | pinnedMutBorrowKill hb hl hdisj hd hc hw₁ hsrc houter hseq hw₂
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc houter hseq hw₂ =>
      refine hw₂.returnObservation_origin (hw₁.returnOrigins_of_subset hb ?_) ?_
      · simp only [Value.returnObservations]
        exact List.nil_subset _
      · intro a ha
        simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at ha
        apply hb.returnObservations
        simpa only [Value.returnObservations] using hseq.subtypeSteps.returnObservations ha
  | resBorrowActivate hl hb hd hdisj _ _ hseq he_base he_b hβ hvis he_l he_future he_vis hw_l hw_b =>
      subst he_base; subst he_b; subst hβ; subst hvis; subst he_l; subst he_future; subst he_vis
      refine hw_b.returnObservation_origin (hw_l.returnOrigins_of_subset hl ?_) ?_
      · simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self]
        exact List.nil_subset _
      · intro a ha
        simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at ha
        apply hl.returnObservations
        simpa only [Value.returnObservations] using hseq.subtypeSteps.returnObservations ha
  | resBorrowCyclic hl hb hd he_base he_b hw_c hβ hvis he_l he_future he_vis hw =>
      subst he_base; subst he_b; subst hβ; subst hvis; subst he_l; subst he_future; subst he_vis
      apply hw.returnOrigins_of_subset hl
      simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self]
      apply hw_c.returnObservations
      simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self]
      exact List.nil_subset _
  | cyclicResBorrow hl hb hdisj _ _ hseq hw_l hw_b =>
      refine hw_b.returnObservation_origin (hw_l.returnOrigins_of_subset hl ?_) ?_
      · simp only [Value.returnObservations]
        exact List.nil_subset _
      · intro a ha
        simp only [Value.returnObservations] at ha
        apply hl.returnObservations
        simpa only [Value.returnObservations] using hseq.subtypeSteps.returnObservations ha
  | cyclicResBorrowMutReturn hl hb hd hw_c hs_c hsrc houter hs_f hβ he_vis hw =>
      subst he_vis
      apply hw.returnOrigins_of_subset hl
      simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self]
      intro a ha
      apply hw_c.returnObservations
      · simp only [Value.returnObservations]
        exact List.nil_subset _
      · exact hs_c.subtypeSteps.returnObservations (hs_f.subtypeSteps.returnObservations ha)
  | enlargeCyclicSets he =>
      refine EnlargeCyclicSets.lift (R := Env.ReturnOrigins) Env.ReturnOrigins.refl
        (fun h₁ h₂ => Env.ReturnOrigins.trans h₁ h₂) ?_ he
      intro Ω Ω' hd
      cases hd with
      | mutable hb hl _ _ hw₁ hw₂ =>
          refine hw₂.returnObservation_origin (hw₁.returnOrigins_of_subset hb ?_) ?_
          · simp only [Value.returnObservations, List.Subset.refl]
          · intro a ha
            apply hl.returnObservations
            simpa only [Value.returnObservations] using ha
      | reserved hl hb _ _ hw₁ hw₂ =>
          refine hw₂.returnObservation_origin (hw₁.returnOrigins_of_subset hl ?_) ?_
          · simp only [Value.returnObservations, List.Subset.refl]
          · intro a ha
            apply hb.returnObservations
            simpa only [Value.returnObservations] using ha

private theorem Env.ReturnOrigins.symbolicOrigin {Ω Ω' : Env}
    (h : Ω.ReturnOrigins Ω') {π : Path} {s : SymbolicId} {vis : Bool} {lv : Literal}
    (hr : EnvRead Ω' π (.lit (some (s, vis)) lv)) :
    ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit := by
  obtain ⟨ρ, w, hs, hat⟩ := h hr (a := .symbolic s lv.lit) ⟨rfl, rfl⟩
  obtain ⟨vis₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at hat
  exact ⟨ρ, vis₀, lv₀, hs, he⟩

private theorem Env.ReturnOrigins.conditionalOrigin {Ω Ω' : Env}
    (h : Ω.ReturnOrigins Ω') {π : Path} {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    (hr : EnvRead Ω' π (.ifThenElse s b v τ_i_0 τ)) :
    ∃ ρ v₀ τ₀_i_0 τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀_i_0 τ₀) := by
  obtain ⟨ρ, w, hs, hat⟩ := h hr (a := .conditional s b) ⟨rfl, rfl⟩
  obtain ⟨v₀, τ₀_i_0, τ₀, rfl⟩ := ReturnObservation.conditional_at hat
  exact ⟨ρ, v₀, τ₀_i_0, τ₀, hs⟩

/-- Ending operations never introduce a physical symbolic identifier or change its raw literal. -/
theorem DirectReorgEnd.symbolicOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    {π : Path} {s : SymbolicId} {vis : Bool} {lv : Literal}
    (hr : EnvRead Ω' π (.lit (some (s, vis)) lv)) :
    ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit :=
  Env.ReturnOrigins.symbolicOrigin h.returnOrigins hr

/-- Ending operations retain every surviving conditional's guard and selected bit. -/
theorem DirectReorgEnd.conditionalOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    {π : Path} {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    (hr : EnvRead Ω' π (.ifThenElse s b v τ_i_0 τ)) :
    ∃ ρ v₀ τ₀_i_0 τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀_i_0 τ₀) :=
  Env.ReturnOrigins.conditionalOrigin h.returnOrigins hr

private theorem EnvWrite.returnedOrigins {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_b π_l π_c : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {current restored : Value} {vis : Bool} {α : Option Lifetime}
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α restored else restored) Ω₂)
    (hr : EnvRead Ω π_c current) (hs : SubtypeSteps D Δ Γ current restored) :
    Ω.ReturnOrigins Ω₂ := by
  have first : Ω.ReturnOrigins Ω₁ := by
    apply hw₁.returnObservation_origin (Env.ReturnOrigins.refl Ω)
    intro a ha
    simp only [Value.returnObservations] at ha
    exact (List.not_mem_nil ha).elim
  apply hw₂.returnObservation_origin first
  intro a ha
  simp only [apply_ite Value.returnObservations, Value.returnObservations, ite_self] at ha
  exact hr.returnObservations (hs.returnObservations ha)

/-- Physical provenance for a two-write give-back, independent of linkage invariants. -/
theorem EnvWrite.returnedSymbolicOrigins {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_b π_l π_c : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {current restored : Value} {vis : Bool} {α : Option Lifetime}
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α restored else restored) Ω₂)
    (hr : EnvRead Ω π_c current) (hs : SubtypeSteps D Δ Γ current restored) :
    (∀ {π s vis lv}, EnvRead Ω₂ π (.lit (some (s, vis)) lv) →
      ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit) ∧
    (∀ {π s b v τ_i_0 τ}, EnvRead Ω₂ π (.ifThenElse s b v τ_i_0 τ) →
      ∃ ρ v₀ τ₀_i_0 τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀_i_0 τ₀)) := by
  have h : Ω.ReturnOrigins Ω₂ := hw₁.returnedOrigins hw₂ hr hs
  exact ⟨Env.ReturnOrigins.symbolicOrigin h, Env.ReturnOrigins.conditionalOrigin h⟩

end BorrowCheck.LLBCA

end
