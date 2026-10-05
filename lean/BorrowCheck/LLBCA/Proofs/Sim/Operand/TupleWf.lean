module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PairingTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def TupleStackCorr (n : Nat) (σt σs : Path) : Prop :=
  (∃ i Q, i < n ∧
    σt = ⟨0, PathElem.field i :: Q⟩ ∧
    σs = ⟨n - 1 - i, Q⟩) ∨
  (∃ k Q, σt = ⟨k + 1, Q⟩ ∧ σs = ⟨k + n, Q⟩)

private theorem tupleStackCorr_isPrefix {n : Nat} {σt σs σt' σs' : Path}
    (h : TupleStackCorr n σt σs)
    (h' : TupleStackCorr n σt' σs')
    (hpre : Path.IsPrefix σt σt') :
    Path.IsPrefix σs σs' := by
  simp only [Path.IsPrefix] at hpre ⊢
  obtain ⟨hpos, hproj⟩ := hpre
  rcases h with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · rcases h' with ⟨i', Q', hi', rfl, rfl⟩ | ⟨k', Q', rfl, rfl⟩
    · simp_all
    · simp_all
  · rcases h' with ⟨i', Q', hi', rfl, rfl⟩ | ⟨k', Q', rfl, rfl⟩
    · simp_all
    · simp_all

private theorem tupleStackCorr_disj {n : Nat} {σt σs σt' σs' : Path}
    (h : TupleStackCorr n σt σs)
    (h' : TupleStackCorr n σt' σs')
    (hd : Path.Disjoint σs σs') :
    Path.Disjoint σt σt' := by
  simp only [Path.Disjoint] at hd ⊢
  exact ⟨fun hp => hd.1 (tupleStackCorr_isPrefix h h' hp),
    fun hp => hd.2 (tupleStackCorr_isPrefix h' h hp)⟩

theorem tupleStackCorr_inj {n : Nat} {σt σt' σs : Path}
    (h : TupleStackCorr n σt σs)
    (h' : TupleStackCorr n σt' σs) :
    σt = σt' := by
  rcases h with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · rcases h' with ⟨i', Q', hi', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
      omega
    · simp_all
      omega
  · rcases h' with ⟨i', Q', hi', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
      omega
    · simp_all

theorem tupleStackCorr_func {n : Nat} {σt σs σs' : Path}
    (h : TupleStackCorr n σt σs)
    (h' : TupleStackCorr n σt σs') :
    σs = σs' := by
  rcases h with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · rcases h' with ⟨i', Q', hi', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
    · simp_all
  · rcases h' with ⟨i', Q', hi', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
    · simp_all

theorem TupleStackCorr.append {n : Nat} {σt σs : Path}
    (h : TupleStackCorr n σt σs) (e : PathElem) :
    TupleStackCorr n (σt ++ [e]) (σs ++ [e]) := by
  rcases h with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · exact Or.inl ⟨i, Q ++ [e], hi, rfl, rfl⟩
  · exact Or.inr ⟨k, Q ++ [e], rfl, rfl⟩

theorem consAnonList_envRead_get
    {held : List Value} {Ω : Env} {i : Nat} {P : PathElems} {r : Value}
    (hi : i < held.length) :
    EnvRead (Env.consAnonList held Ω) ⟨i, P⟩ r ↔
      Read held[i] P r := by
  induction held generalizing i with
  | nil => simp at hi
  | cons v held ih =>
      cases i with
      | zero =>
          simpa [Env.consAnonList] using
            (consAnon_envRead_zero (v := v) (Ω := Env.consAnonList held Ω)
              (projs := P) (r := r))
      | succ i =>
          have hi' : i < held.length := by simpa using hi
          rw [Env.consAnonList, consAnon_envRead_succ]
          simpa only [List.getElem_cons_succ] using ih hi'

theorem consAnonList_envRead_shift
    {held : List Value} {Ω : Env} {k : Nat} {P : PathElems} {r : Value} :
    EnvRead (Env.consAnonList held Ω) ⟨held.length + k, P⟩ r ↔
      EnvRead Ω ⟨k, P⟩ r := by
  induction held with
  | nil => simp [Env.consAnonList]
  | cons v held ih =>
      rw [Env.consAnonList]
      have hpos : (v :: held).length + k = (held.length + k) + 1 := by
        simp
        omega
      rw [hpos, consAnon_envRead_succ]
      exact ih

private theorem envRead_tuple_to_stack {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (.tuple vs) Ω) σt r) :
    (σt = ⟨0, []⟩ ∧ r = .tuple vs) ∨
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
      | @fieldTuple _ _ vi vs' i _ Pi hv hlookup hpr hrd =>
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
      | deadMutBorrow hv _ _ => simp at hv
      | deadShrBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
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

private theorem envRead_stack_to_tuple {vs : List Value} {r : Value}
    {Ω : Env} {σs : Path}
    (h : EnvRead (Env.consAnonList vs.reverse Ω) σs r) :
    ∃ σt, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnon (.tuple vs) Ω) σt r := by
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
      exact Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl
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

private theorem PlaceEval.stack_to_tuple {Γ : LftCtx} {vs : List Value}
    {w w' : Value} {Ω : Env} {σt σs σs' : Path}
    {P : Projs} {k : Capa}
    (hcorr : TupleStackCorr vs.length σt σs)
    (h : PlaceEval Γ (Env.consAnonList vs.reverse Ω)
      σs w P k w' σs') :
    ∃ σt', TupleStackCorr vs.length σt' σs' ∧
      PlaceEval Γ (Env.consAnon (.tuple vs) Ω)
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
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hread hk _ ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_tuple hread
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σt', hcorr',
        .derefShrBorrow hv hread_l hk hpe⟩
  | enterDeadMutBorrow hv hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterDeadMutBorrow hv hk hpe⟩
  | enterDeadShrBorrow hv hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterDeadShrBorrow hv hk hpe⟩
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
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_tuple hr
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σt', hcorr', .cyclicResBorrow hv hP hk hread_l hpe⟩
  | cyclicMutLoan hv hread _ ih =>
      obtain ⟨π_b, hcorr_b, hread_b⟩ := envRead_stack_to_tuple hread
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_b.append .cycle)
      exact ⟨σt', hcorr', .cyclicMutLoan hv hread_b hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterVirtualBottom hv hpe⟩
  | fieldAdt hv hlookup hP _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append (.field _))
      exact ⟨σt', hcorr', .fieldAdt hv hlookup hP hpe⟩
  | fieldTuple hv hlookup hP _ ih =>
      rename_i π π' v vi v' vs₀ i P₀ Q k₀
      obtain ⟨σt', hcorr', hpe⟩ :=
        ih (hcorr.append (.field vs₀))
      exact ⟨σt', hcorr', .fieldTuple hv hlookup hP hpe⟩

theorem envRead_tuple_to_stack' {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (.tuple vs) Ω) σt r)
    (hr : r ≠ .tuple vs) :
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  rcases envRead_tuple_to_stack h with hwhole | hstack
  · exact absurd hwhole.2 hr
  · exact hstack

theorem consAnonList_bindings (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).bindings =
      held.map (fun v =>
        ((.anon : Binder), v)) ++
        Ω.bindings := by
  induction held with
  | nil => rfl
  | cons v held ih =>
      simp [Env.consAnonList, Env.consAnon, ih]

theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α) :
    Values.WellFormed D Δ Γ Α vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

theorem Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

private theorem cyclicSetJustified_tuple_of_stack {Γ : LftCtx} {vs : List Value}
    {Ω : Env} (h : Env.CyclicSetJustified Γ (Env.consAnonList vs.reverse Ω)) :
    Env.CyclicSetJustified Γ (Env.consAnon (.tuple vs) Ω) := by
  constructor
  · intro π vis ℓ Α_c α τ_f τs g hr hg hlive
    obtain ⟨σs, hcorr, hr_s⟩ := envRead_tuple_to_stack' hr (by simp)
    obtain ⟨π', ℓ', g', v', P, w, hl, hle, hlive', hp⟩ := h.1 hr_s hg hlive
    obtain ⟨σl, hcorr_l, hl'⟩ := envRead_stack_to_tuple hl
    obtain ⟨σt, hcorr_t, hp'⟩ := PlaceEval.stack_to_tuple (hcorr_l.append .loan) hp
    cases tupleStackCorr_inj hcorr_t hcorr
    exact ⟨σl, ℓ', g', v', P, w, hl', hle, hlive', hp'⟩
  · intro π ℓ Α_c β₀ β τ_f τ_p τs g hr hg hlive
    obtain ⟨σs, hcorr, hr_s⟩ := envRead_tuple_to_stack' hr (by simp)
    obtain ⟨π', ℓ', g', v', P, w, hl, hle, hlive', hp⟩ := h.2 hr_s hg hlive
    obtain ⟨σl, hcorr_l, hl'⟩ := envRead_stack_to_tuple hl
    obtain ⟨σt, hcorr_t, hp'⟩ := PlaceEval.stack_to_tuple (hcorr_l.append .loan) hp
    cases tupleStackCorr_inj hcorr_t hcorr
    exact ⟨σl, ℓ', g', v', P, w, hl', hle, hlive', hp'⟩

private theorem cyclicSetComplete_tuple_of_stack {Γ : LftCtx} {vs : List Value}
    {Ω : Env} (h : Env.CyclicSetComplete Γ (Env.consAnonList vs.reverse Ω)) :
    Env.CyclicSetComplete Γ (Env.consAnon (.tuple vs) Ω) :=
  h.mapEnvRel (fun σs σt => TupleStackCorr vs.length σt σs)
    (fun h₀ h₁ => tupleStackCorr_func h₀ h₁) (fun e h => h.append e)
    (fun hr => envRead_tuple_to_stack' hr (by simp)) (fun hr => envRead_tuple_to_stack' hr (by simp))
    (fun hr => envRead_tuple_to_stack' hr (by simp)) (fun hr => envRead_tuple_to_stack' hr (by simp))
    (fun hr => envRead_tuple_to_stack' hr (by simp))

theorem wf_tuple_of_stack {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ
      (Env.consAnonList vs.reverse Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.tuple vs) Ω) := by
  have hpairs : (Env.consAnon (.tuple vs) Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π v ho hr
      obtain ⟨π', hc, hr'⟩ := envRead_tuple_to_stack' hr (by
        intro he
        subst v
        simp [Value.loanId, Value.mutBorrowId] at ho)
      exact ⟨π', hr'⟩
    · intro π v ho hr
      obtain ⟨π', hc, hr'⟩ := envRead_stack_to_tuple hr
      exact ⟨π', hr'⟩
  have hwt : Values.WellFormed D Δ Γ ∅ vs :=
    Values.WellFormed.of_get (fun i hi => by
      apply hwf.bindingsWf
        ((.anon : Binder), vs[i])
      rw [consAnonList_bindings]
      apply List.mem_append_left
      simp only [List.mem_map]
      refine ⟨vs[i], ?_, rfl⟩
      rw [List.mem_reverse]
      exact List.getElem_mem hi)
  have hal : Values.AllValidLifetimes Γ vs :=
    Values.AllValidLifetimes.of_get (fun i hi => by
      apply hwf.allLive
        ((.anon : Binder), vs[i])
      rw [consAnonList_bindings]
      apply List.mem_append_left
      simp only [List.mem_map]
      refine ⟨vs[i], ?_, rfl⟩
      rw [List.mem_reverse]
      exact List.getElem_mem hi)
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_
      cyclicSetJustified := cyclicSetJustified_tuple_of_stack
        hwf.toWellFormed.cyclicSetJustified'
      cyclicSetComplete := cyclicSetComplete_tuple_of_stack
        hwf.toWellFormed.cyclicSetComplete'
      symbolicAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_tuple_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_tuple_to_stack' hr' (by simp)
        exact hwf.symbolicAgreement hr₀ hr₁
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_tuple_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_tuple_to_stack' hr' (by simp)
        exact hwf.symbolicConditionalAgreement hr₀ hr₁
      conditionalAgreement := fun hr hr' => by
        obtain ⟨π₀, hc₀, hr₀⟩ := envRead_tuple_to_stack' hr (by simp)
        obtain ⟨π₁, hc₁, hr₁⟩ := envRead_tuple_to_stack' hr' (by simp)
        exact hwf.conditionalAgreement hr₀ hr₁ }
  · intro q hq
    simp only [Env.bindings_consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact hwt
    · apply hwf.bindingsWf q
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hq
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_tuple_to_stack' hread (by simp)
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMb hread_s
    obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_tuple hEb
    exact ⟨π_b', α_b₀, α_b, τ_p, v_cur, hEb', hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_tuple_to_stack' hread (by simp)
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMl hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_tuple hEl
    exact ⟨π_l', vis, α_l₀, α_l, τ_f, τs, hEl', hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_tuple_to_stack' hread (by simp)
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmb hread_s
    obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_tuple hEb
    exact ⟨π_b', β, τ_p, τ_c, v_c, hEb', htype⟩
  · intro π_b ℓ Α_c β τ_p τ_c v_c hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_tuple_to_stack' hread (by simp)
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ := hwf.cmbToCml hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_tuple hEl
    exact ⟨π_l', vis, α, τ_f, τs, hEl', htype⟩
  · intro π π' ℓ u u' hr hr' hid hid'
    obtain ⟨σs, hc, hr_s⟩ :=
      envRead_tuple_to_stack' hr (by rintro rfl; simp [Value.loanId] at hid)
    obtain ⟨σs', hc', hr_s'⟩ :=
      envRead_tuple_to_stack' hr' (by rintro rfl; simp [Value.loanId] at hid')
    have heq := hwf.loanUnique hr_s hr_s' hid hid'
    subst heq
    exact tupleStackCorr_inj hc' hc
  · intro π π' ℓ u u' hr hr' hid hid'
    obtain ⟨σs, hc, hr_s⟩ :=
      envRead_tuple_to_stack' hr
        (by rintro rfl; simp [Value.mutBorrowId] at hid)
    obtain ⟨σs', hc', hr_s'⟩ :=
      envRead_tuple_to_stack' hr'
        (by rintro rfl; simp [Value.mutBorrowId] at hid')
    have heq := hwf.borrowUnique hr_s hr_s' hid hid'
    subst heq
    exact tupleStackCorr_inj hc' hc
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_tuple_to_stack' hread (by simp)
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSl hread_s
    obtain ⟨π_l', -, hEl'⟩ := envRead_stack_to_tuple hEl
    exact ⟨π_l', vis, β, v_l, hEl', hle, hsub⟩
  · intro q hq
    simp only [Env.bindings_consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact hal
    · apply hwf.allLive q
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hq

end BorrowCheck.LLBCA

end
