module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Well-formedness of a constructor application

The ADT analogue of `Sim/Operand/TupleWf.lean`: `Op-Cons` evaluates its operands
one at a time, pushing each result onto an anonymous stack, and only then folds
the stack into a single constructor application. These lemmas move reads,
writes and place evaluations between the two presentations.

`TupleStackCorr` (defined in `TupleWf.lean`) relates the two path shapes; it
talks only about paths, so it is reused verbatim.
-/

private theorem envRead_cons_to_stack {T : String} {n : Nat} {c : Bool} {αs : Option AdtHeader}
    {τargs : List BC.Ty} {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (Value.adt T n c αs τargs vs ηs ζ φ) Ω) σt r) :
    (σt = ⟨0, []⟩ ∧ r = Value.adt T n c αs τargs vs ηs ζ φ) ∨
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  obtain ⟨pos, projs⟩ := σt
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hp he =>
          subst hp
          subst he
          exact Or.inl ⟨rfl, rfl⟩
      | ifThenElse hv => cases hv
      | var hv hP hinner => cases hv
      | @fieldAdt _ _ vi _ _ _ _ _ vs' _ _ _ i _ Pi hv hlookup hpr hrd =>
          injection hv
          subst_vars
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          let j := vs'.length - 1 - i
          have hj : j < vs'.reverse.length := by
            simp [j]
            omega
          have hrev : vs'.reverse[j] = vi := by
            rw [List.getElem_reverse]
            change vs'[vs'.length - 1 - (vs'.length - 1 - i)] = vi
            have hidx :
                vs'.length - 1 - (vs'.length - 1 - i) = i := by
              omega
            simpa only [hidx] using hget
          refine Or.inr ⟨⟨j, _⟩,
            Or.inl ⟨i, _, hi, rfl, rfl⟩, ?_⟩
          exact (consAnonList_envRead_get hj).2 (hrev ▸ hrd)
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | pinnedMutBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | deadMutBorrow hv _ _ => simp at hv
      | deadShrBorrow hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | fieldVariants hv _ _ _ => simp at hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | succ k =>
      rw [consAnon_envRead_succ] at h
      refine Or.inr ⟨⟨k + vs.length, projs⟩,
        Or.inr ⟨k, projs, rfl, rfl⟩, ?_⟩
      simpa [Nat.add_comm] using
        (consAnonList_envRead_shift
          (held := vs.reverse) (Ω := Ω) (k := k)
          (P := projs) (r := r)).2 h

theorem envRead_stack_to_cons {T : String} {n : Nat} {c : Bool} {αs : Option AdtHeader}
    {τargs : List BC.Ty} {vs : List Value} {r : Value}
    {Ω : Env} {σs : Path}
    (h : EnvRead (Env.consAnonList vs.reverse Ω) σs r) :
    ∃ σt, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnon (Value.adt T n c αs τargs vs ηs ζ φ) Ω) σt r := by
  obtain ⟨pos, projs⟩ := σs
  by_cases hpos : pos < vs.length
  · have hreadRev :
        Read (vs.reverse.get ⟨pos, by simpa using hpos⟩) projs r :=
      (consAnonList_envRead_get (by simpa using hpos)).1 h
    let i := vs.length - 1 - pos
    have hi : i < vs.length := by
      simp [i]
      omega
    have hrev :
        vs.reverse.get ⟨pos, by simpa using hpos⟩ = vs[i] := by
      rw [List.get_eq_getElem]
      rw [List.getElem_reverse]
    refine ⟨⟨0, .field i :: projs⟩,
      Or.inl ⟨i, projs, hi, rfl, ?_⟩, ?_⟩
    · congr
      simp [i]
      omega
    · rw [consAnon_envRead_zero]
      exact Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl
        (hrev ▸ hreadRev)
  · let k := pos - vs.length
    have hposEq : pos = vs.length + k := by
      simp [k]
      omega
    have hreadΩ : EnvRead Ω ⟨k, projs⟩ r := by
      apply (consAnonList_envRead_shift
        (held := vs.reverse) (Ω := Ω) (k := k)
        (P := projs) (r := r)).1
      simpa only [List.length_reverse, ← hposEq] using h
    refine ⟨⟨k + 1, projs⟩,
      Or.inr ⟨k, projs, rfl, ?_⟩, ?_⟩
    · congr
      omega
    · rw [consAnon_envRead_succ]
      exact hreadΩ

private theorem PlaceEval.stack_to_cons {Γ : LftCtx} {T : String} {n : Nat} {c : Bool}
    {αs : Option AdtHeader}
    {τargs : List BC.Ty} {vs : List Value}
    {w w' : Value} {Ω : Env} {σt σs σs' : Path}
    {P : Projs} {k : Capa}
    (hcorr : TupleStackCorr vs.length σt σs)
    (h : PlaceEval Γ (Env.consAnonList vs.reverse Ω)
      σs w P k w' σs') :
    ∃ σt', TupleStackCorr vs.length σt' σs' ∧
      PlaceEval Γ (Env.consAnon (Value.adt T n c αs τargs vs ηs ζ φ) Ω)
        σt w P k w' σt' := by
  induction h generalizing σt with
  | base hP hv =>
      exact ⟨σt, hcorr, .base hP hv⟩
  | ifThenElse hv hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .ifThenElse)
      exact ⟨σt', hcorr', .ifThenElse hv hpe⟩
  | derefBox hv hP _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefMutBorrow hv hP hk hpe⟩
  | derefPinnedMutBorrow hv hP hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefPinnedMutBorrow hv hP hk hpe⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hread hk _ ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_cons hread
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σt', hcorr',
        .derefShrBorrow hv hread_l hk hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterVirtualMutLoan hv hk hpe⟩
  | enterFakeMutLoan hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterFakeMutLoan hv hpe⟩
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterReservedLoan hv hk hpe⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterActivatedResLoan hv hpe⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterActivatedResBorrow hv hpe⟩
  | cyclicResBorrow hv hP hk hr hi ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_cons hr
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σt', hcorr', .cyclicResBorrow hv hP hk hread_l hpe⟩
  | cyclicMutLoan hv hread _ ih =>
      obtain ⟨π_b, hcorr_b, hread_b⟩ := envRead_stack_to_cons hread
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_b.append .cycle)
      exact ⟨σt', hcorr', .cyclicMutLoan hv hread_b hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterVirtualBottom hv hpe⟩
  | enterDeadMutBorrow hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterDeadMutBorrow hv hpe⟩
  | enterDeadShrBorrow hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterDeadShrBorrow hv hpe⟩
  | fieldTuple hv hlookup hP _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append (.field _))
      exact ⟨σt', hcorr', .fieldTuple hv hlookup hP hpe⟩
  | fieldAdt hv hlookup hP _ ih =>
      rename_i π π' v vi v' T₀ n₀ c₀ αs₀ τs₀ vs₀ i P₀ Q k₀
      obtain ⟨σt', hcorr', hpe⟩ :=
        ih (hcorr.append (.field vs₀))
      exact ⟨σt', hcorr', .fieldAdt hv hlookup hP hpe⟩
  | fieldVariants hv hlookup hP _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append (.field _))
      exact ⟨σt', hcorr', .fieldVariants hv hlookup hP hpe⟩

theorem envRead_cons_to_stack' {T : String} {n : Nat} {c : Bool} {αs : Option AdtHeader}
    {τargs : List BC.Ty} {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (Value.adt T n c αs τargs vs ηs ζ φ) Ω) σt r)
    (hr : r ≠ Value.adt T n c αs τargs vs ηs ζ φ) :
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  rcases envRead_cons_to_stack h with hwhole | hstack
  · exact absurd hwhole.2 hr
  · exact hstack

/-- The values of an operand stack are well formed at `∅`. -/
theorem Values.WellFormed.of_stack {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList vs.reverse Ω)) :
    Values.WellFormed D Δ (Env.hctx Γ (Env.consAnonList vs.reverse Ω)) ∅ vs :=
  Values.WellFormed.of_get (fun i hi => by
    apply hwf.bindingsWf
      ((.anon : Binder), vs[i])
    rw [consAnonList_bindings]
    apply List.mem_append_left
    simp only [List.mem_map]
    refine ⟨vs[i], ?_, rfl⟩
    rw [List.mem_reverse]
    exact List.getElem_mem hi)

/-- The values of an operand stack have valid lifetimes. -/
theorem Values.AllValidLifetimes.of_stack {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList vs.reverse Ω)) :
    Values.AllValidLifetimes (Γ.extend (Env.consAnonList vs.reverse Ω).hidden []) vs :=
  Values.AllValidLifetimes.of_get (fun i hi => by
    apply Value.AllValidLifetimes.hctx_iff.mp
    apply hwf.allLive
      ((.anon : Binder), vs[i])
    rw [consAnonList_bindings]
    apply List.mem_append_left
    simp only [List.mem_map]
    refine ⟨vs[i], ?_, rfl⟩
    rw [List.mem_reverse]
    exact List.getElem_mem hi)

/-- Folding the operand stack into an ADT value without hidden lifetimes (folded or a
    constructor application) preserves well-formedness, once the folded value itself is well
    formed and has valid lifetimes. -/
theorem wf_adtValue_of_stack {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {c : Bool} {αs : Option AdtHeader}
    {τargs : List BC.Ty} {vs : List Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ
      (Env.consAnonList vs.reverse Ω))
    (hvalueWf : (Value.adt T n c αs τargs vs [] ζ φ).WellFormed D Δ
      (Env.hctx Γ (Env.consAnonList vs.reverse Ω)) ∅)
    (hvalueLive : (Value.adt T n c αs τargs vs [] ζ φ).AllValidLifetimes
      (Γ.extend (Env.consAnonList vs.reverse Ω).hidden [])) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.adt T n c αs τargs vs [] ζ φ) Ω) := by
  have hΩ : Γ.extend (Env.consAnon (.adt T n c αs τargs vs [] ζ φ) Ω).hidden [] =
      Γ.extend (Env.consAnonList vs.reverse Ω).hidden [] := by
    exact BC.LftCtx.extend_nil_congr Γ (fun a => by
      simp [Env.hidden_consAnon, Env.hidden_consAnonList, Value.hidden,
        Values.hidden_eq_flatMap, or_comm])
  have hW : Env.hctx Γ (Env.consAnon (.adt T n c αs τargs vs [] ζ φ) Ω) =
      Env.hctx Γ (Env.consAnonList vs.reverse Ω) :=
    id (Env.hctx_consAnon_adt_nil Γ T n c αs τargs vs ζ φ Ω)
  have hpairs : (Env.consAnon (Value.adt T n c αs τargs vs [] ζ φ) Ω).ReservedPairs D Δ
      (Env.hctx Γ (Env.consAnonList vs.reverse Ω)) := by
    apply hwf.toWellFormed.reservedPairs_hctx.relocate
    · intro π v ho hr
      obtain ⟨π', hc, hr'⟩ := envRead_cons_to_stack' hr (by
        intro he
        subst v
        simp [Value.loanId, Value.mutBorrowId] at ho)
      exact ⟨π', hr'⟩
    · intro π v ho hr
      obtain ⟨π', hc, hr'⟩ := envRead_stack_to_cons hr
      exact ⟨π', hr'⟩
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := by rw [hW]; exact hpairs.rlToRb
      rbToRlH := by rw [hW]; exact hpairs.rbToRl
      crlToCrbH := by rw [hW]; exact hpairs.crlToCrb
      crbToCrlH := by rw [hW]; exact hpairs.crbToCrl
      loanUnique := ?_
      borrowUnique := ?_
      sbToSlH := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_cons_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_cons_to_stack' hr' (by simp)
        exact hwf.symbolicAgreement hr₀ hr₁
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_cons_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_cons_to_stack' hr' (by simp)
        exact hwf.symbolicConditionalAgreement hr₀ hr₁
      conditionalAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_cons_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_cons_to_stack' hr' (by simp)
        exact hwf.conditionalAgreement hr₀ hr₁ }
  · rw [hW]
    intro q hq
    simp only [Env.bindings_consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact hvalueWf
    · apply hwf.bindingsWf q
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hq
  · rw [hW]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_cons_to_stack' hread (by simp)
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMbH hread_s
    rcases hEb with hEb | ⟨τ_c, hEb⟩
    · obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_cons hEb
      exact ⟨π_b', α_b₀, α_b, τ_p_0, τ_p, v_cur, Or.inl hEb', hrel⟩
    · obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_cons hEb
      exact ⟨π_b', α_b₀, α_b, τ_p_0, τ_p, v_cur, Or.inr ⟨τ_c, hEb'⟩, hrel⟩
  · rw [hW]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_cons_to_stack' hread (by simp)
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMlH hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_cons hEl
    exact ⟨π_l', vis, α_l₀, α_l, τ_f, τs, hEl', hrel⟩
  · rw [hW]
    intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_cons_to_stack' hread (by simp)
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmbH hread_s
    obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_cons hEb
    exact ⟨π_b', β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hEb', htype⟩
  · rw [hW]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_cons_to_stack' hread (by simp)
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ := hwf.cmbToCmlH hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_cons hEl
    exact ⟨π_l', vis, α, τ_f, τs, hEl', htype⟩
  · intro π π' ℓ u u' hr hr' hid hid'
    obtain ⟨σs, hc, hr_s⟩ :=
      envRead_cons_to_stack' hr (by rintro rfl; simp [Value.loanId] at hid)
    obtain ⟨σs', hc', hr_s'⟩ :=
      envRead_cons_to_stack' hr' (by rintro rfl; simp [Value.loanId] at hid')
    have heq := hwf.loanUnique hr_s hr_s' hid hid'
    subst heq
    exact tupleStackCorr_inj hc' hc
  · intro π π' ℓ u u' hr hr' hid hid'
    obtain ⟨σs, hc, hr_s⟩ :=
      envRead_cons_to_stack' hr
        (by rintro rfl; simp [Value.mutBorrowId] at hid)
    obtain ⟨σs', hc', hr_s'⟩ :=
      envRead_cons_to_stack' hr'
        (by rintro rfl; simp [Value.mutBorrowId] at hid')
    have heq := hwf.borrowUnique hr_s hr_s' hid hid'
    subst heq
    exact tupleStackCorr_inj hc' hc
  · rw [hW]
    intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_cons_to_stack' hread (by simp)
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSlH hread_s
    obtain ⟨π_l', -, hEl'⟩ := envRead_stack_to_cons hEl
    exact ⟨π_l', vis, β, v_l, hEl', hle, hsub⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hΩ]
    intro q hq
    simp only [Env.bindings_consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact hvalueLive
    · apply Value.AllValidLifetimes.hctx_iff.mp
      apply hwf.allLive q
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hq

private theorem envRead_variants_to_stack {T : String} {n : Nat} {V : List (Option (List BC.Ty))}
    {τargs : List BC.Ty} {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (Value.variants T n τargs vs V) Ω) σt r) :
    (σt = ⟨0, []⟩ ∧ r = Value.variants T n τargs vs V) ∨
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  obtain ⟨pos, projs⟩ := σt
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hp he =>
          subst hp
          subst he
          exact Or.inl ⟨rfl, rfl⟩
      | ifThenElse hv => cases hv
      | var hv hP hinner => cases hv
      | @fieldVariants _ _ vi _ _ _ vs' _ i _ Pi hv hlookup hpr hrd =>
          injection hv
          subst_vars
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          let j := vs'.length - 1 - i
          have hj : j < vs'.reverse.length := by
            simp [j]
            omega
          have hrev : vs'.reverse[j] = vi := by
            rw [List.getElem_reverse]
            change vs'[vs'.length - 1 - (vs'.length - 1 - i)] = vi
            have hidx :
                vs'.length - 1 - (vs'.length - 1 - i) = i := by
              omega
            simpa only [hidx] using hget
          refine Or.inr ⟨⟨j, _⟩,
            Or.inl ⟨i, _, hi, rfl, rfl⟩, ?_⟩
          exact (consAnonList_envRead_get hj).2 (hrev ▸ hrd)
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | pinnedMutBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | deadMutBorrow hv _ _ => simp at hv
      | deadShrBorrow hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | fieldAdt hv _ _ _ => simp at hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | succ k =>
      rw [consAnon_envRead_succ] at h
      refine Or.inr ⟨⟨k + vs.length, projs⟩,
        Or.inr ⟨k, projs, rfl, rfl⟩, ?_⟩
      simpa [Nat.add_comm] using
        (consAnonList_envRead_shift
          (held := vs.reverse) (Ω := Ω) (k := k)
          (P := projs) (r := r)).2 h

private theorem envRead_stack_to_variants {T : String} {n : Nat} {V : List (Option (List BC.Ty))}
    {τargs : List BC.Ty} {vs : List Value} {r : Value}
    {Ω : Env} {σs : Path}
    (h : EnvRead (Env.consAnonList vs.reverse Ω) σs r) :
    ∃ σt, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnon (Value.variants T n τargs vs V) Ω) σt r := by
  obtain ⟨pos, projs⟩ := σs
  by_cases hpos : pos < vs.length
  · have hreadRev :
        Read (vs.reverse.get ⟨pos, by simpa using hpos⟩) projs r :=
      (consAnonList_envRead_get (by simpa using hpos)).1 h
    let i := vs.length - 1 - pos
    have hi : i < vs.length := by
      simp [i]
      omega
    have hrev :
        vs.reverse.get ⟨pos, by simpa using hpos⟩ = vs[i] := by
      rw [List.get_eq_getElem]
      rw [List.getElem_reverse]
    refine ⟨⟨0, .field i :: projs⟩,
      Or.inl ⟨i, projs, hi, rfl, ?_⟩, ?_⟩
    · congr
      simp [i]
      omega
    · rw [consAnon_envRead_zero]
      exact Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl
        (hrev ▸ hreadRev)
  · let k := pos - vs.length
    have hposEq : pos = vs.length + k := by
      simp [k]
      omega
    have hreadΩ : EnvRead Ω ⟨k, projs⟩ r := by
      apply (consAnonList_envRead_shift
        (held := vs.reverse) (Ω := Ω) (k := k)
        (P := projs) (r := r)).1
      simpa only [List.length_reverse, ← hposEq] using h
    refine ⟨⟨k + 1, projs⟩,
      Or.inr ⟨k, projs, rfl, ?_⟩, ?_⟩
    · congr
      omega
    · rw [consAnon_envRead_succ]
      exact hreadΩ

theorem envRead_variants_to_stack' {T : String} {n : Nat} {V : List (Option (List BC.Ty))}
    {τargs : List BC.Ty} {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (Value.variants T n τargs vs V) Ω) σt r)
    (hr : r ≠ Value.variants T n τargs vs V) :
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  rcases envRead_variants_to_stack h with hwhole | hstack
  · exact absurd hwhole.2 hr
  · exact hstack

/-- Pushing a set of variants whose fields are the operand stack keeps the hidden context. -/
theorem Env.hctx_consAnon_variants (Γ : LftCtx) (T : String) (n : Nat) (τargs : List BC.Ty)
    (vs : List Value) (V : List (Option (List BC.Ty))) (Ω : Env) :
    Env.hctx Γ (Env.consAnon (.variants T n τargs vs V) Ω) =
      Env.hctx Γ (Env.consAnonList vs.reverse Ω) :=
  Env.hctx_congr
    (fun x => by
      rw [Env.hidden_eq_folds, Env.hidden_eq_folds]
      simp [Env.folds_consAnon, Env.folds_consAnonList, Value.folds, Values.mem_folds])
    (fun p => by
      simp [Env.anchors, Env.folds_consAnon, Env.folds_consAnonList, Value.folds,
        Values.mem_folds, foldAnchors])
    (by simp)

/-- As `wf_adtValue_of_stack`, folding the operand stack into the fields of the
    actual constructor of a set of variants. -/
theorem wf_variantsValue_of_stack {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {V : List (Option (List BC.Ty))}
    {τargs : List BC.Ty} {vs : List Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ
      (Env.consAnonList vs.reverse Ω))
    (hvalueWf : (Value.variants T n τargs vs V).WellFormed D Δ
      (Env.hctx Γ (Env.consAnonList vs.reverse Ω)) ∅)
    (hvalueLive : (Value.variants T n τargs vs V).AllValidLifetimes
      (Γ.extend (Env.consAnonList vs.reverse Ω).hidden [])) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.variants T n τargs vs V) Ω) := by
  have hΩ : Γ.extend (Env.consAnon (.variants T n τargs vs V) Ω).hidden [] =
      Γ.extend (Env.consAnonList vs.reverse Ω).hidden [] := by
    exact BC.LftCtx.extend_nil_congr Γ (fun a => by
      simp [Env.hidden_consAnon, Env.hidden_consAnonList, Value.hidden,
        Values.hidden_eq_flatMap, or_comm])
  have hW : Env.hctx Γ (Env.consAnon (.variants T n τargs vs V) Ω) =
      Env.hctx Γ (Env.consAnonList vs.reverse Ω) :=
    Env.hctx_consAnon_variants Γ T n τargs vs V Ω
  have hpairs : (Env.consAnon (Value.variants T n τargs vs V) Ω).ReservedPairs D Δ
      (Env.hctx Γ (Env.consAnonList vs.reverse Ω)) := by
    apply hwf.toWellFormed.reservedPairs_hctx.relocate
    · intro π v ho hr
      obtain ⟨π', hc, hr'⟩ := envRead_variants_to_stack' hr (by
        intro he
        subst v
        simp [Value.loanId, Value.mutBorrowId] at ho)
      exact ⟨π', hr'⟩
    · intro π v ho hr
      obtain ⟨π', hc, hr'⟩ := envRead_stack_to_variants hr
      exact ⟨π', hr'⟩
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := by rw [hW]; exact hpairs.rlToRb
      rbToRlH := by rw [hW]; exact hpairs.rbToRl
      crlToCrbH := by rw [hW]; exact hpairs.crlToCrb
      crbToCrlH := by rw [hW]; exact hpairs.crbToCrl
      loanUnique := ?_
      borrowUnique := ?_
      sbToSlH := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_variants_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_variants_to_stack' hr' (by simp)
        exact hwf.symbolicAgreement hr₀ hr₁
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_variants_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_variants_to_stack' hr' (by simp)
        exact hwf.symbolicConditionalAgreement hr₀ hr₁
      conditionalAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_variants_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_variants_to_stack' hr' (by simp)
        exact hwf.conditionalAgreement hr₀ hr₁ }
  · rw [hW]
    intro q hq
    simp only [Env.bindings_consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact hvalueWf
    · apply hwf.bindingsWf q
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hq
  · rw [hW]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_variants_to_stack' hread (by simp)
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMbH hread_s
    rcases hEb with hEb | ⟨τ_c, hEb⟩
    · obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_variants hEb
      exact ⟨π_b', α_b₀, α_b, τ_p_0, τ_p, v_cur, Or.inl hEb', hrel⟩
    · obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_variants hEb
      exact ⟨π_b', α_b₀, α_b, τ_p_0, τ_p, v_cur, Or.inr ⟨τ_c, hEb'⟩, hrel⟩
  · rw [hW]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_variants_to_stack' hread (by simp)
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMlH hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_variants hEl
    exact ⟨π_l', vis, α_l₀, α_l, τ_f, τs, hEl', hrel⟩
  · rw [hW]
    intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_variants_to_stack' hread (by simp)
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmbH hread_s
    obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_variants hEb
    exact ⟨π_b', β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hEb', htype⟩
  · rw [hW]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_variants_to_stack' hread (by simp)
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ := hwf.cmbToCmlH hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_variants hEl
    exact ⟨π_l', vis, α, τ_f, τs, hEl', htype⟩
  · intro π π' ℓ u u' hr hr' hid hid'
    obtain ⟨σs, hc, hr_s⟩ :=
      envRead_variants_to_stack' hr (by rintro rfl; simp [Value.loanId] at hid)
    obtain ⟨σs', hc', hr_s'⟩ :=
      envRead_variants_to_stack' hr' (by rintro rfl; simp [Value.loanId] at hid')
    have heq := hwf.loanUnique hr_s hr_s' hid hid'
    subst heq
    exact tupleStackCorr_inj hc' hc
  · intro π π' ℓ u u' hr hr' hid hid'
    obtain ⟨σs, hc, hr_s⟩ :=
      envRead_variants_to_stack' hr
        (by rintro rfl; simp [Value.mutBorrowId] at hid)
    obtain ⟨σs', hc', hr_s'⟩ :=
      envRead_variants_to_stack' hr'
        (by rintro rfl; simp [Value.mutBorrowId] at hid')
    have heq := hwf.borrowUnique hr_s hr_s' hid hid'
    subst heq
    exact tupleStackCorr_inj hc' hc
  · rw [hW]
    intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_variants_to_stack' hread (by simp)
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSlH hread_s
    obtain ⟨π_l', -, hEl'⟩ := envRead_stack_to_variants hEl
    exact ⟨π_l', vis, β, v_l, hEl', hle, hsub⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hΩ]
    intro q hq
    simp only [Env.bindings_consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact hvalueLive
    · apply Value.AllValidLifetimes.hctx_iff.mp
      apply hwf.allLive q
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hq

/-- The `Op-Cons` counterpart of `wf_tuple_of_stack`: folding the operand stack
    into a constructor application preserves well-formedness.

    Unlike the tuple case, the constructor carries type arguments, so the
    declaration's arities, field layout and structural annotation WF are
    supplied. Unfolded constructor liveness inspects only actual fields. -/
theorem wf_cons_of_stack {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τargs : List BC.Ty} {τf : List BC.Ty}
    {vs : List Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ
      (Env.consAnonList vs.reverse Ω))
    (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τargs.length)
    (hfieldTypes : T_d.fieldTypes n αs τargs = τf)
    (hlenf : vs.length = τf.length)
    (hcompat : ∀ k (hk : k < vs.length) (hk' : k < τf.length),
      CompatType D vs[k] τf[k])
    (hτargsWf : ∀ τ ∈ τargs, BC.Ty.WellFormed D Δ.toBC τ) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon
        (.adt T n true none τargs vs [] none false) Ω) := by
  have hvsWf := Values.WellFormed.of_stack hwf
  have hvalueWf :
      (Value.adt T n true none τargs vs [] none false).WellFormed D Δ
        (Env.hctx Γ (Env.consAnonList vs.reverse Ω)) ∅ := by
    have hτargsRec : ∀ τ ∈ τargs, BC.Ty.WellFormedL D Δ.toBC τ :=
      fun τ hτ => (hτargsWf τ hτ).toL
    have hadtWf : BC.Ty.WellFormedL D Δ.toBC (.adt T (αs.map BC.LftVar.ofOpt) τargs) :=
      BC.Ty.WellFormedL.adt_iff.mpr
        ⟨⟨T_d, hd, by simpa using hlenα, hlenτ⟩, hτargsRec⟩
    rw [← hfieldTypes] at hlenf hcompat
    refine ⟨T_d, hd, by simp, by simp, hlenτ.symm, hn, fun _ => ⟨rfl, rfl, rfl⟩, by simp,
      ?_, ?_, by simp, hvsWf, hτargsWf⟩
    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
      refine hlenf.trans ?_
      simp [BC.TypeDecl.fieldTypes]
    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
      intro k hk hk'
      have hlenk : k < (T_d.fieldTypes n αs τargs).length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      exact (hcompat k hk hlenk).trans
        (BC.TypeDecl.fieldTypes_compatRec hwf.declsWf hd hadtWf
          (BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, hlenτ⟩, hτargsRec⟩)
          rfl (fun τ hτ => BC.Ty.WellFormed.closed _ (hτargsWf τ hτ))
          (fun τ hτ => BC.Ty.WellFormed.closed _ (hτargsWf τ hτ)) k hlenk hk')
  exact wf_adtValue_of_stack hwf hvalueWf
    ⟨by simp [BC.LftValid], Values.AllValidLifetimes.of_stack hwf⟩

end BorrowCheck.LLBCA

end
