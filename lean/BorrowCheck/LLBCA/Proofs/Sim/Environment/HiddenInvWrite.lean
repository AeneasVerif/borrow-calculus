module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

/-! # Hidden-lifetime conjuncts of the reorganization invariant across writes

Reusable preservation lemmas for the first two fields of `Env.ReorgHiddenInv`:
`hidden(Ω) ⊆ Γ.hidden` (`hiddenSub`) and the pairwise distinctness of the ADT hidden lists
(`hiddenDistinct`). The read-path form of distinctness is equivalent to the absence of
duplicates in the multiset sum of the hidden lists (`Env.HiddenListsDistinct.of_nodup`), so
distinctness carries over to every environment with at most the hidden lists of a distinct
one (`Env.HiddenListsDistinct.of_hiddenAdtM_le`), in particular across a write whose
replacement has at most the hidden lists of the replaced value. -/

namespace BorrowCheck.LLBCA

/-- **`hidden(Ω) ⊆ S` across a write**: the hidden lifetimes of the result are those of the
    source environment or of the written value. -/
theorem EnvWrite.hiddenOf_toFinset_subset {Ω Ω' : Env} {π : Path} {old new : Value}
    {S : Finset Lifetime} (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hΩ : Ω.hiddenOf.toFinset ⊆ S) (hnew : new.hiddenOf.toFinset ⊆ S) :
    Ω'.hiddenOf.toFinset ⊆ S := by
  obtain ⟨hlook, hwrite, rfl⟩ := hw
  rename_i root target
  obtain ⟨hlook', hread⟩ := hr
  rw [hlook] at hlook'
  obtain rfl := Option.some.inj hlook'
  refine Env.hiddenOf_toFinset_subset_iff.mpr fun i w hl => ?_
  by_cases hi : i = π.pos
  case pos =>
    subst hi
    rw [Env.lookup_update_self hlook] at hl
    obtain rfl := Option.some.inj hl
    intro x hx
    rcases hwrite.mem_hiddenOf hread (Multiset.mem_toFinset.mp hx) with h | h
    case inl =>
      exact Env.hiddenOf_toFinset_subset_iff.mp hΩ _ _ hlook (Multiset.mem_toFinset.mpr h)
    case inr =>
      exact hnew (Multiset.mem_toFinset.mpr h)
  case neg =>
    rw [Env.lookup_update_ne (Ne.symm hi)] at hl
    exact Env.hiddenOf_toFinset_subset_iff.mp hΩ _ _ hl

/-- Two distinct path elements select children of `v` only at a tuple or an ADT value, and
    only as two fields. -/
theorem Value.childAt_ne_fields {v c c' : Value} {e e' : PathElem}
    (hc : v.childAt e = some c) (hc' : v.childAt e' = some c') (hne : e ≠ e') :
    ∃ i j, e = .field i ∧ e' = .field j ∧
      ((∃ vs, v = .tuple vs) ∨ (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs)) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          cases e' with
          | field j => exact ⟨i, j, rfl, rfl, Or.inl ⟨vs, rfl⟩⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs? τs vs ηs =>
      cases e with
      | field i =>
          cases e' with
          | field j => exact ⟨i, j, rfl, rfl, Or.inr ⟨T, n, cons, αs?, τs, vs, ηs, rfl⟩⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot =>
              cases e' with
              | bot => exact (hne rfl).elim
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc'
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | deadMutBorrow | cyclicMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var =>
      cases e with
      | var =>
          cases e' with
          | var => exact (hne rfl).elim
          | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | box | mutBorrow =>
      cases e with
      | deref =>
          cases e' with
          | deref => exact (hne rfl).elim
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          cases e' with
          | cycle => exact (hne rfl).elim
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc'
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | ghost =>
      cases e with
      | loan =>
          cases e' with
          | loan => exact (hne rfl).elim
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          cases e' with
          | ifThenElse => exact (hne rfl).elim
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc'
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc

private theorem le_sum_of_mem {m : Multiset Lifetime} :
    ∀ {l : List (Multiset Lifetime)}, m ∈ l → m ≤ l.sum
  | [], h => absurd h List.not_mem_nil
  | m' :: l, h => by
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      case inl => exact Multiset.le_add_right _ _
      case inr => exact (le_sum_of_mem h).trans (Multiset.le_add_left _ _)

/-- Two summands at distinct positions of a duplicate-free sum of multisets are disjoint. -/
private theorem disjoint_of_nodup_sum :
    ∀ {l : List (Multiset Lifetime)}, l.sum.Nodup → ∀ {i j : Nat} (hi : i < l.length)
      (hj : j < l.length), i ≠ j → Disjoint l[i] l[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | m :: l, h, i, j, hi, hj, hij => by
      rw [List.sum_cons] at h
      obtain ⟨-, hl, hd⟩ := Multiset.nodup_add.mp h
      cases i with
      | zero =>
          cases j with
          | zero => exact (hij rfl).elim
          | succ j =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact hd.mono_right (le_sum_of_mem (List.getElem_mem _))
      | succ i =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact (hd.mono_right (le_sum_of_mem (List.getElem_mem _))).symm
          | succ j =>
              simp only [List.getElem_cons_succ]
              exact disjoint_of_nodup_sum hl (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) (fun h => hij (by rw [h]))

/-- Two distinct children of a value with pairwise-distinct hidden lists have disjoint hidden
    lists. -/
theorem Value.HiddenDistinct.childAt_disjoint {v c c' : Value} {e e' : PathElem}
    (h : v.HiddenDistinct) (hc : v.childAt e = some c) (hc' : v.childAt e' = some c')
    (hne : e ≠ e') : Disjoint c.hiddenAdtM c'.hiddenAdtM := by
  obtain ⟨i, j, rfl, rfl, hv⟩ := Value.childAt_ne_fields hc hc' hne
  have hij : i ≠ j := fun hij => hne (by rw [hij])
  rcases hv with ⟨vs, rfl⟩ | ⟨T, n, cons, αs?, τs, vs, ηs, rfl⟩
  case inl =>
    simp only [Value.childAt] at hc hc'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc'
    simp only [Value.HiddenDistinct, Value.hiddenAdtM] at h
    have hd := disjoint_of_nodup_sum h (i := i) (j := j) (by simpa using hi) (by simpa using hj)
      hij
    simpa only [List.getElem_map] using hd
  case inr =>
    simp only [Value.childAt] at hc hc'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc'
    simp only [Value.HiddenDistinct, Value.hiddenAdtM] at h
    have hd := disjoint_of_nodup_sum (Multiset.nodup_add.mp h).1 (i := i) (j := j)
      (by simpa using hi) (by simpa using hj) hij
    simpa only [List.getElem_map] using hd

/-- The hidden list of an ADT value is disjoint from that of any ADT value read strictly
    below it, when the hidden lists are pairwise distinct. -/
private theorem Value.HiddenDistinct.adt_root_disjoint {T T' : String} {n n' : Nat}
    {cons cons' : Bool} {αs? αs'? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {vs vs' : List Value} {ηs ηs' : List Lifetime} {e : PathElem} {Q : PathElems}
    (h : (Value.adt T n cons αs? τs vs ηs).HiddenDistinct)
    (hr : Read (.adt T n cons αs? τs vs ηs) (e :: Q) (.adt T' n' cons' αs'? τs' vs' ηs')) :
    Disjoint ηs.toFinset ηs'.toFinset := by
  obtain ⟨ch, hce, hrc⟩ := Read.cons_iff.mp hr
  cases e with
  | field i =>
      simp only [Value.childAt] at hce
      have hmem : ch ∈ vs := List.mem_of_getElem? hce
      simp only [Value.HiddenDistinct, Value.hiddenAdtM] at h
      obtain ⟨-, -, hd⟩ := Multiset.nodup_add.mp h
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hxch : x ∈ ch.hiddenAdtM :=
        (Value.mem_hiddenAdtM ch).mpr
          (Value.mem_hiddenAdt_of_read_adt hrc (List.mem_toFinset.mp hx'))
      have hxsum : x ∈ (vs.map fun w => w.hiddenAdtM).sum :=
        Multiset.mem_of_le (le_sum_of_mem (List.mem_map_of_mem hmem)) hxch
      exact Multiset.disjoint_left.mp hd hxsum (Multiset.mem_coe.mpr (List.mem_toFinset.mp hx))
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hce

/-- **Pairwise-distinct hidden lists, read-path form**: two ADT values read at distinct paths
    of a value whose hidden lists are pairwise distinct have disjoint hidden lists. -/
theorem Value.HiddenDistinct.readsDisjoint {P P' : PathElems} {v : Value} {T T' : String}
    {n n' : Nat} {cons cons' : Bool} {αs? αs'? : Option (List (Option Lifetime))}
    {τs τs' : List BC.Value} {vs vs' : List Value} {ηs ηs' : List Lifetime}
    (h : v.HiddenDistinct) (hr : Read v P (.adt T n cons αs? τs vs ηs))
    (hr' : Read v P' (.adt T' n' cons' αs'? τs' vs' ηs')) (hne : P ≠ P') :
    Disjoint ηs.toFinset ηs'.toFinset := by
  induction P generalizing v P' with
  | nil =>
      have heq := hr.det (.base rfl rfl)
      subst heq
      cases P' with
      | nil => exact (hne rfl).elim
      | cons e Q => exact Value.HiddenDistinct.adt_root_disjoint h hr'
  | cons e Q ih =>
      cases P' with
      | nil =>
          have heq := hr'.det (.base rfl rfl)
          subst heq
          exact (Value.HiddenDistinct.adt_root_disjoint h hr).symm
      | cons e' Q' =>
          obtain ⟨ch, hce, hrc⟩ := Read.cons_iff.mp hr
          obtain ⟨ch', hce', hrc'⟩ := Read.cons_iff.mp hr'
          by_cases he : e = e'
          case pos =>
            subst he
            obtain rfl := Option.some.inj (hce.symm.trans hce')
            exact ih (h.read (Read.cons_iff.mpr ⟨ch, hce, .base rfl rfl⟩)) hrc hrc'
              (fun hQ => hne (by rw [hQ]))
          case neg =>
            have hd := h.childAt_disjoint hce hce' he
            rw [Finset.disjoint_left]
            intro x hx hx'
            exact Multiset.disjoint_left.mp hd
              ((Value.mem_hiddenAdtM ch).mpr
                (Value.mem_hiddenAdt_of_read_adt hrc (List.mem_toFinset.mp hx)))
              ((Value.mem_hiddenAdtM ch').mpr
                (Value.mem_hiddenAdt_of_read_adt hrc' (List.mem_toFinset.mp hx')))

/-- **The multiset form of pairwise distinctness implies the read-path form**
    (converse of `Env.HiddenListsDistinct.nodup`). -/
theorem Env.HiddenListsDistinct.of_nodup {Ω : Env} (h : Ω.hiddenAdtM.Nodup) :
    Ω.HiddenListsDistinct := by
  constructor
  case left =>
    intro π T n cons αs? τs vs ηs hr
    have hn := Multiset.nodup_of_le hr.hiddenAdtM_le h
    simp only [Value.hiddenAdtM] at hn
    exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp hn).2.1
  case right =>
    intro π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne
    cases hr with
    | @base root hl hrv =>
    cases hr' with
    | @base root' hl' hrv' =>
    by_cases hpos : π.pos = π'.pos
    case pos =>
      rw [hpos, hl'] at hl
      have hrr : root' = root := Option.some.inj hl
      subst hrr
      have hv : root'.HiddenDistinct :=
        Multiset.nodup_of_le
          (EnvRead.hiddenAdtM_le (π := ⟨π'.pos, []⟩) (.base hl' (.base rfl rfl))) h
      refine hv.readsDisjoint hrv hrv' fun hP => hne ?_
      cases π
      cases π'
      simp only at hpos hP
      subst hpos hP
      rfl
    case neg =>
      obtain ⟨a, hget, ha⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨a', hget', ha'⟩ := Option.map_eq_some_iff.mp hl'
      obtain ⟨hi, hai⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hj, haj⟩ := List.getElem?_eq_some_iff.mp hget'
      unfold Env.hiddenAdtM at h
      have hd := disjoint_of_nodup_sum h
        (i := π.pos) (j := π'.pos) (by simpa using hi) (by simpa using hj) hpos
      simp only [List.getElem_map, hai, haj, ha, ha'] at hd
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact Multiset.disjoint_left.mp hd
        ((Value.mem_hiddenAdtM root).mpr
          (Value.mem_hiddenAdt_of_read_adt hrv (List.mem_toFinset.mp hx)))
        ((Value.mem_hiddenAdtM root').mpr
          (Value.mem_hiddenAdt_of_read_adt hrv' (List.mem_toFinset.mp hx')))

/-- Pairwise distinctness holds for every environment with at most the hidden lists of an
    environment where it holds. -/
theorem Env.HiddenListsDistinct.of_hiddenAdtM_le {Ω Ω' : Env} (h : Ω.HiddenListsDistinct)
    (hle : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM) : Ω'.HiddenListsDistinct :=
  Env.HiddenListsDistinct.of_nodup (Multiset.nodup_of_le hle h.nodup)

/-- A write whose replacement has at most the hidden lists of the replaced value leaves at most
    the hidden lists of the environment. -/
theorem EnvWrite.hiddenAdtM_le {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hle : new.hiddenAdtM ≤ old.hiddenAdtM) :
    Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  have hadd := hw.hiddenAdtM_add hr
  rw [Multiset.le_iff_count] at hle ⊢
  intro x
  have h1 := congrArg (Multiset.count x) hadd
  have h2 := hle x
  simp only [Multiset.count_add] at h1
  omega

/-- Two writes whose replacements together have at most the hidden lists of the replaced values
    leave at most the hidden lists of the environment (a move: the second write may place what
    the first one removed). -/
theorem EnvWrite.hiddenAdtM_le₂ {Ω Ω₁ Ω₂ : Env} {π₁ π₂ : Path} {old₁ new₁ old₂ new₂ : Value}
    (hw₁ : EnvWrite Ω π₁ new₁ Ω₁) (hr₁ : EnvRead Ω π₁ old₁)
    (hw₂ : EnvWrite Ω₁ π₂ new₂ Ω₂) (hr₂ : EnvRead Ω₁ π₂ old₂)
    (hle : new₁.hiddenAdtM + new₂.hiddenAdtM ≤ old₁.hiddenAdtM + old₂.hiddenAdtM) :
    Ω₂.hiddenAdtM ≤ Ω.hiddenAdtM := by
  have hadd₁ := hw₁.hiddenAdtM_add hr₁
  have hadd₂ := hw₂.hiddenAdtM_add hr₂
  rw [Multiset.le_iff_count] at hle ⊢
  intro x
  have h1 := congrArg (Multiset.count x) hadd₁
  have h2 := congrArg (Multiset.count x) hadd₂
  have h3 := hle x
  simp only [Multiset.count_add] at h1 h2 h3
  omega

/-- **Distinctness across a write** whose replacement has at most the hidden lists of the
    replaced value. -/
theorem EnvWrite.hiddenListsDistinct {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (h : Ω.HiddenListsDistinct)
    (hle : new.hiddenAdtM ≤ old.hiddenAdtM) : Ω'.HiddenListsDistinct :=
  h.of_hiddenAdtM_le (hw.hiddenAdtM_le hr hle)

theorem Value.hiddenInvHead_eq_mutBorrow {v : Value} {ℓ : LoanId}
    (h : v.hiddenInvHead = some (0, some ℓ, ∅, none, [])) :
    ∃ α₀ α τ_p_0 τ_p c, v = .mutBorrow ℓ α₀ α τ_p_0 τ_p c := by
  cases v with
  | mutBorrow ℓ' α₀ α τ_p_0 τ_p c =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨α₀, α, τ_p_0, τ_p, c, rfl⟩
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_mutLoan {v : Value} {ℓ : LoanId} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.hiddenInvHead = some (1, some ℓ, ∅, none, τ_f :: τs)) :
    ∃ vis α₀ α, v = .mutLoan vis ℓ α₀ α τ_f τs := by
  cases v with
  | mutLoan vis ℓ' α₀ α τ_f' τs' =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨vis, α₀, α, rfl⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_virtualMutLoan {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.hiddenInvHead = some (2, none, ∅, none, τ_f :: τs)) :
    ∃ α₀ α c, v = .virtualMutLoan α₀ α c τ_f τs := by
  cases v with
  | virtualMutLoan α₀ α c τ_f' τs' =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨α₀, α, c, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_cyclicMutBorrow {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
    (h : v.hiddenInvHead = some (3, some ℓ, Α_c, none, [])) :
    ∃ β τ_p_0 τ_p τ_c_0 τ_c c, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c := by
  cases v with
  | cyclicMutBorrow ℓ' Α_c' β τ_p_0 τ_p τ_c_0 τ_c c =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨β, τ_p_0, τ_p, τ_c_0, τ_c, c, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_cyclicMutLoan {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.hiddenInvHead = some (4, some ℓ, Α_c, none, τ_f :: τs)) :
    ∃ vis α, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases v with
  | cyclicMutLoan vis ℓ' Α_c' α τ_f' τs' =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨vis, α, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_resLoan {v : Value} {ℓ : LoanId} {τ_f : BC.Value}
    {τs : List BC.Value} (h : v.hiddenInvHead = some (5, some ℓ, ∅, none, τ_f :: τs)) :
    ∃ res α₀ α τ_p c vis β₀ β, v = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  cases v with
  | resLoan res ℓ' α₀ α τ_p c vis β₀ β τ_f' τs' =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨res, α₀, α, τ_p, c, vis, β₀, β, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_resBorrow {v : Value} {ℓ : LoanId} {p : BC.Value} {ts : List BC.Value}
    (h : v.hiddenInvHead = some (6, some ℓ, ∅, none, p :: ts)) :
    ∃ res α₀ α β₀ β f₀ f, v = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f := by
  cases v with
  | resBorrow res ℓ' α₀ α p' ts' β₀ β f₀ f =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨res, α₀, α, β₀, β, f₀, f, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_cyclicResLoan {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.hiddenInvHead = some (7, some ℓ, Α_c, some β₀, τ_f :: τs)) :
    ∃ vis β c, v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c := by
  cases v with
  | cyclicResLoan vis ℓ' Α_c' β₀' β τ_f' τs' c =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨vis, β, c, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

theorem Value.hiddenInvHead_eq_cyclicResBorrow {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {p : BC.Value} {ts : List BC.Value}
    (h : v.hiddenInvHead = some (8, some ℓ, Α_c, some β₀, p :: ts)) :
    ∃ β f₀ f, v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts := by
  cases v with
  | cyclicResBorrow ℓ' Α_c' β₀' β f₀ f p' ts' =>
      simp only [Value.hiddenInvHead] at h
      cases h
      exact ⟨β, f₀, f, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

/-- A write strictly below a value keeps its head fields. -/
theorem Write.hiddenInvHead_eq {v n out : Value} {P : PathElems}
    (h : Write v P n out) (hP : P ≠ []) : v.hiddenInvHead = out.hiddenInvHead := by
  cases h with
  | base hp _ => exact (hP hp).elim
  | var hv _ ho _ | derefBox hv _ ho _ | derefMutBorrow hv _ ho _
  | cyclicMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _
  | fakeMutLoan hv _ ho _ | bot hv _ ho _ | shrLoan hv _ ho _ | activatedResBorrow hv _ ho _
  | resLoan hv _ ho _ | activatedResLoan hv _ ho _ | ghost hv _ ho _ | cyclicResLoan hv _ ho _
  | fieldTuple hv _ _ ho _ | fieldAdt hv _ _ ho _ | ifThenElse hv _ ho _ =>
      subst hv ho
      rfl

/-- A write below the child at `e` rewrites that child. -/
theorem Write.cons_child {w new w' : Value} {e : PathElem} {S : PathElems}
    (h : Write w (e :: S) new w') :
    ∃ c c', w.childAt e = some c ∧ w'.childAt e = some c' ∧ Write c S new c' := by
  obtain ⟨c, c', hrc, hwc, hwout⟩ := Write.split (π₀ := [e]) (π₁ := S) h
  obtain ⟨c₁, hc₁, hb₁⟩ := Read.cons_iff.mp hrc
  have h₁ := hb₁.det (.base rfl rfl)
  subst h₁
  obtain ⟨c₂, hc₂, hb₂⟩ := Read.cons_iff.mp hwout.readback
  have h₂ := hb₂.det (.base rfl rfl)
  subst h₂
  exact ⟨_, _, hc₁, hc₂, hwc⟩

/-- Every read of `Ω'` comes from a read of `Ω` at the same path with the same head fields
    (`Value.hiddenInvHead`); at a value with head fields, every child of the new read comes
    from the child of the old one, with the same ADT hidden lifetimes and at most its BC
    lifetimes. -/
def Env.HeadReadsBack (Ω' Ω : Env) : Prop :=
  ∀ {q : Path} {w' : Value}, EnvRead Ω' q w' →
    ∃ w, EnvRead Ω q w ∧ w.hiddenInvHead = w'.hiddenInvHead ∧
      ∀ e c', w'.childAt e = some c' → w'.hiddenInvHead ≠ none →
        ∃ c, w.childAt e = some c ∧ c'.hiddenAdt = c.hiddenAdt ∧
          c'.toBC.lifetimes ⊆ c.toBC.lifetimes

private theorem path_append_nil' (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨pos, projs⟩ := π
  show Path.mk pos (projs ++ []) = Path.mk pos projs
  rw [List.append_nil]

/-- **Reads back across a relabelling write**: the replacement has the children and the head
    fields of the replaced value, its ADT hidden lifetimes, and at most its BC lifetimes. -/
theorem EnvWrite.headReadsBack {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hc : ∀ e, old.childAt e = new.childAt e)
    (hhead : old.hiddenInvHead = new.hiddenInvHead)
    (hadt : new.hiddenAdt = old.hiddenAdt)
    (hbc : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    Env.HeadReadsBack Ω' Ω := by
  intro q w' hq
  rcases hw.read_cases hq with ⟨-, hold⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hS', hS, w, hwq, hwrite⟩
  case inl =>
    exact ⟨w', hold, rfl, fun e c' hc' _ => ⟨c', hc', rfl, subset_refl _⟩⟩
  case inr.inl =>
    cases S with
    | nil =>
        have heq := hnew.det (.base rfl rfl)
        subst heq
        refine ⟨old, ?_, hhead, fun e c' hc' _ => ⟨c', (hc e).trans hc', rfl, subset_refl _⟩⟩
        rw [path_append_nil']
        exact hr
    | cons e S =>
        obtain ⟨ch, hce, hrc⟩ := Read.cons_iff.mp hnew
        have hold : Read old (e :: S) w' := Read.cons_iff.mpr ⟨ch, (hc e).trans hce, hrc⟩
        exact ⟨w', hr.append hold, rfl, fun e c' hc' _ => ⟨c', hc', rfl, subset_refl _⟩⟩
  case inr.inr =>
    subst hS'
    obtain ⟨u, hu, hro⟩ := EnvRead.split (π₀ := q.projs) (π₁ := S) (pos := q.pos) hr
    have huw := hu.det hwq
    subst huw
    refine ⟨u, hwq, hwrite.hiddenInvHead_eq hS, ?_⟩
    intro e c' hc' hne
    cases S with
    | nil => exact (hS rfl).elim
    | cons e₀ S' =>
        obtain ⟨c, c'', hwc, hwc', hwcc⟩ := hwrite.cons_child
        by_cases he : e = e₀
        case pos =>
          subst he
          have hcc : c'' = c' := Option.some.inj (hwc'.symm.trans hc')
          subst hcc
          obtain ⟨c₁, hc₁, hro'⟩ := Read.cons_iff.mp hro
          have hcc₁ : c₁ = c := Option.some.inj (hc₁.symm.trans hwc)
          subst hcc₁
          refine ⟨c₁, hwc, hwcc.hiddenAdt_congr hro' hadt, ?_⟩
          simpa only [Finset.union_empty] using hwcc.toBC_lifetimes_subset_union (X := ∅) hro'
            (by simpa only [Finset.union_empty] using hbc)
        case neg =>
          obtain ⟨i, j, -, -, hv⟩ := Value.childAt_ne_fields hc' hwc' he
          rcases hv with ⟨vs, hvs⟩ | ⟨T, n, cons, αs?, τs, vs, ηs, hvs⟩
          case inl =>
            subst hvs
            exact (hne rfl).elim
          case inr =>
            subst hvs
            exact (hne rfl).elim

/-- **Transport hidden-freeness reads back**: it holds in `Ω'` whenever every read of `Ω'` comes
    from a read of `Ω` with the same head fields and contents of the same ADT hidden lifetimes
    and at most the BC lifetimes. -/
theorem Env.TransportHiddenFree.of_headReadsBack {Ω Ω' : Env} (h : Ω.TransportHiddenFree)
    (hb : Env.HeadReadsBack Ω' Ω) : Ω'.TransportHiddenFree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro π_b π_l ℓ α₀ α₀' α_l α τ_p_0 τ_p τ_f τs v_c vis hbr hlr σ hσ
    obtain ⟨wb, hwb, hheadb, hchb⟩ := hb hbr
    obtain ⟨wl, hwl, hheadl, -⟩ := hb hlr
    obtain ⟨α₀₁, α₁, σ₁, σ₂, c, rfl⟩ := Value.hiddenInvHead_eq_mutBorrow hheadb
    obtain ⟨vis₁, α₀₂, α₂, rfl⟩ := Value.hiddenInvHead_eq_mutLoan hheadl
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchb .deref v_c rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.1 hwb hwl
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_2 =>
    intro π α₀ α v τ_f τs hvr σ hσ
    obtain ⟨wv, hwv, hheadv, hchv⟩ := hb hvr
    obtain ⟨α₀₁, α₁, c, rfl⟩ := Value.hiddenInvHead_eq_virtualMutLoan hheadv
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchv .loan v rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.1 hwv
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_3 =>
    intro π_b π_l ℓ Α_c Α_c' β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hbr hlr σ hσ
    obtain ⟨wb, hwb, hheadb, hchb⟩ := hb hbr
    obtain ⟨wl, hwl, hheadl, -⟩ := hb hlr
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hheadb
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hheadl
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchb .cycle v_c rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.2.1 hwb hwl
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_4 =>
    intro π_l π_b res res_b vis ℓ α₀ α₀' β₀ β₀' α_b α β β_b τ_p τ_f p f_0 f τs ts current
      hlr hbr σ hσ
    obtain ⟨wl, hwl, hheadl, hchl⟩ := hb hlr
    obtain ⟨wb, hwb, hheadb, -⟩ := hb hbr
    obtain ⟨res₁, α₀₁, α₁, σ₁, c, vis₁, β₀₁, β₁, rfl⟩ :=
      Value.hiddenInvHead_eq_resLoan hheadl
    obtain ⟨res₂, α₀₂, α₂, β₀₂, β₂, f₀₂, f₂, rfl⟩ := Value.hiddenInvHead_eq_resBorrow hheadb
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchl .loan current rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.2.2.1 hwl hwb
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_5 =>
    intro π_l π_b vis ℓ Α_c Α_c' β₀ β₀' β β_b τ_f f_0 f p τs ts current hlr hbr σ hσ
    obtain ⟨wl, hwl, hheadl, hchl⟩ := hb hlr
    obtain ⟨wb, hwb, hheadb, -⟩ := hb hbr
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hheadl
    obtain ⟨β₂, f₀₂, f₂, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hheadb
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchl .loan current rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.2.2.2.1 hwl hwb
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_6 =>
    intro π vis ℓ Α_c β₀ β τ_f τs current hlr σ hσ
    obtain ⟨wl, hwl, hheadl, hchl⟩ := hb hlr
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hheadl
    obtain ⟨c₀, hc₀, hadt, -⟩ := hchl .loan current rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    rw [hadt]
    exact h.2.2.2.2.2.1 hwl σ hσ
  case refine_7 =>
    intro π res vis ℓ α₀ β₀ α β τ_p τ_f τs current hlr σ hσ
    obtain ⟨wl, hwl, hheadl, hchl⟩ := hb hlr
    obtain ⟨res₁, α₀₁, α₁, σ₁, c, vis₁, β₀₁, β₁, rfl⟩ := Value.hiddenInvHead_eq_resLoan hheadl
    obtain ⟨c₀, hc₀, hadt, -⟩ := hchl .loan current rfl (by simp [Value.hiddenInvHead])
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    rw [hadt]
    exact h.2.2.2.2.2.2 hwl σ hσ

/-- Every member of the anchor set `A` is kept in `A'` or dead. -/
def LftSetKept (Γ : LftCtx) (A A' : BC.LftSet) : Prop :=
  ∀ γ ∈ A, γ ∈ A' ∨ BC.LftDead Γ γ

theorem LftSetKept.refl (Γ : LftCtx) (A : BC.LftSet) : LftSetKept Γ A A :=
  fun _ hγ => Or.inl hγ

theorem LftSetKept.of_eq {Γ : LftCtx} {A A' : BC.LftSet} (h : A = A') : LftSetKept Γ A A' :=
  h ▸ LftSetKept.refl Γ A

theorem LftSetKept.filterLe {Γ : LftCtx} {A A' : BC.LftSet} (h : LftSetKept Γ A A')
    (μ : Option Lifetime) :
    LftSetKept Γ (BC.LftSet.filterLe Γ μ A) (BC.LftSet.filterLe Γ μ A') := by
  intro β hβ
  obtain ⟨hlv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hγ' | hd
  case inl => exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, γ, hγ', hβγ⟩)
  case inr => exact Or.inr (hd.leDead hβγ)

theorem LftSetKept.insert {Γ : LftCtx} {A A' : BC.LftSet} (h : LftSetKept Γ A A')
    (x : Option Lifetime) : LftSetKept Γ (Insert.insert x A) (Insert.insert x A') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  case inl => exact Or.inl (Finset.mem_insert_self _ _)
  case inr =>
    rcases h γ hγ with h' | hd
    case inl => exact Or.inl (Finset.mem_insert_of_mem h')
    case inr => exact Or.inr hd

/-- A kept anchor set covers whatever the original one covers. -/
theorem CyclicSetCoveredBy.of_kept {Γ : LftCtx} {Α_c A A' : BC.LftSet}
    (h : CyclicSetCoveredBy Γ Α_c A) (hk : LftSetKept Γ A A') : CyclicSetCoveredBy Γ Α_c A' := by
  intro γ hγ
  rcases h γ hγ with hd | hmem | ⟨x, hx, hle, hlive⟩
  case inl => exact Or.inl hd
  case inr.inl =>
    rcases hk γ hmem with h' | hd
    case inl => exact Or.inr (Or.inl h')
    case inr => exact Or.inl hd
  case inr.inr =>
    rcases hk (some x) hx with h' | hd
    case inl => exact Or.inr (Or.inr ⟨x, h', hle, hlive⟩)
    case inr => exact Or.inl (hd.leDead hle)

/-- The anchor index along a read path is monotone in the starting set, up to dead lifetimes. -/
theorem Read.alphaAt_kept {Γ : LftCtx} {v w : Value} {P : PathElems} (hr : Read v P w) :
    ∀ {A A' : BC.LftSet}, LftSetKept Γ A A' →
      LftSetKept Γ (Value.alphaAt Γ A v P) (Value.alphaAt Γ A' v P) := by
  induction hr with
  | base hP _ =>
      intro A A' h
      subst hP
      simpa only [Value.alphaAt] using h
  | var hv hP _ ih | derefBox hv hP _ ih | virtualMutLoan hv hP _ ih | fakeMutLoan hv hP _ ih
  | bot hv hP _ ih | activatedResBorrow hv hP _ ih | activatedResLoan hv hP _ ih
  | ghost hv hP _ ih | ifThenElse hv hP _ ih =>
      intro A A' h
      subst hv hP
      simpa only [Value.alphaAt] using ih h
  | derefMutBorrow hv hP _ ih | resLoan hv hP _ ih =>
      intro A A' h
      subst hv hP
      simpa only [Value.alphaAt] using ih (h.filterLe _)
  | cyclicMutBorrow hv hP _ ih | cyclicResLoan hv hP _ ih =>
      intro A A' _
      subst hv hP
      simpa only [Value.alphaAt] using ih (LftSetKept.refl _ _)
  | shrLoan hv hP _ ih =>
      intro A A' h
      subst hv hP
      rename_i vis _ _ _ _
      cases vis with
      | true => simpa only [Value.alphaAt, if_true] using ih (h.insert _)
      | false => simpa only [Value.alphaAt, Bool.false_eq_true, if_false] using ih h
  | fieldTuple hv hget hP _ ih | fieldAdt hv hget hP _ ih =>
      intro A A' h
      subst hv hP
      simpa only [Value.alphaAt, hget] using ih h

/-- A write leaves the anchor index along its own path and above it unchanged. -/
theorem Value.alphaAt_write_prefix {Γ : LftCtx} {Α : BC.LftSet} {w new out : Value}
    {P R : PathElems} (hwrite : Write w P new out) (hR : R <+: P) :
    Value.alphaAt Γ Α out R = Value.alphaAt Γ Α w R := by
  by_cases hPR : P <+: R
  case pos =>
    have hEq : R = P := List.IsPrefix.eq_of_length (hR) (le_antisymm hR.length_le hPR.length_le)
    subst hEq
    clear hR hPR
    induction hwrite generalizing Α with
    | base hP _ => subst hP; rfl
    | ifThenElse hv hp ho _ ih => subst hv hp ho; exact ih
    | resLoan hv hp ho _ ih => subst hv hp ho; exact ih
    | activatedResLoan hv hp ho _ ih => subst hv hp ho; exact ih
    | ghost hv hp ho _ ih => subst hv hp ho; exact ih
    | activatedResBorrow hv hp ho _ ih => subst hv hp ho; exact ih
    | cyclicResLoan hv hp ho _ ih => subst hv hp ho; exact ih
    | var hv hp ho _ ih => subst hv hp ho; exact ih
    | derefBox hv hp ho _ ih => subst hv hp ho; exact ih
    | derefMutBorrow hv hp ho _ ih => subst hv hp ho; exact ih
    | cyclicMutBorrow hv hp ho _ ih => subst hv hp ho; exact ih
    | virtualMutLoan hv hp ho _ ih => subst hv hp ho; exact ih
    | fakeMutLoan hv hp ho _ ih => subst hv hp ho; exact ih
    | bot hv hp ho _ ih => subst hv hp ho; exact ih
    | shrLoan hv hp ho _ ih => subst hv hp ho; exact ih
    | fieldTuple hv hget hp ho _ ih =>
        subst hv hp ho
        have hi := (List.getElem?_eq_some_iff.mp hget).1
        simp only [Value.alphaAt, hget, List.getElem?_set_self hi]
        exact ih
    | fieldAdt hv hget hp ho _ ih =>
        subst hv hp ho
        have hi := (List.getElem?_eq_some_iff.mp hget).1
        simp only [Value.alphaAt, hget, List.getElem?_set_self hi]
        exact ih
  case neg => exact Value.alphaAt_write hwrite hPR

/-- **Anchor indices across a relabelling write**: when the replacement has the children of the
    replaced value and its own anchor step keeps the replaced one's, every anchor index of a read
    of the result keeps the corresponding one of the source. -/
theorem EnvWrite.alphaKept {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hc : ∀ e, old.childAt e = new.childAt e)
    (hα : ∀ A e, LftSetKept Γ (Value.alphaAt Γ A old [e]) (Value.alphaAt Γ A new [e]))
    {q : Path} {w' : Value} (hq : EnvRead Ω' q w') :
    LftSetKept Γ (Ω.alphaAt Γ q) (Ω'.alphaAt Γ q) := by
  have hself : Ω'.alphaAt Γ π = Ω.alphaAt Γ π := by
    cases hw with
    | @base root target hlook hwv hΩ =>
        subst hΩ
        simp only [Env.alphaAt, Env.lookup_update_self hlook, hlook]
        exact Value.alphaAt_write_prefix hwv (List.prefix_refl _)
  rcases hw.read_cases hq with ⟨hd, -⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hS', hS, w, -, -⟩
  case inl =>
    rw [Env.alphaAt_write_disjoint hw hd]
    exact LftSetKept.refl _ _
  case inr.inl =>
    cases S with
    | nil =>
        rw [path_append_nil', hself]
        exact LftSetKept.refl _ _
    | cons e S =>
        obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hnew
        have hrn : Read new [e] c := Read.cons_iff.mpr ⟨c, hce, .base rfl rfl⟩
        have hro : Read old [e] c := Read.cons_iff.mpr ⟨c, (hc e).trans hce, .base rfl rfl⟩
        rw [Env.alphaAt_append hr, Env.alphaAt_append hw.read_written, hself]
        rw [show (e :: S) = [e] ++ S from rfl, Value.alphaAt_append hrn, Value.alphaAt_append hro]
        exact hrc.alphaAt_kept (hα _ e)
  case inr.inr =>
    subst hS'
    have heq : Ω'.alphaAt Γ q = Ω.alphaAt Γ q := by
      cases hw with
      | @base root target hlook hwv hΩ =>
          subst hΩ
          have hpos : (q ++ S).pos = q.pos := rfl
          have hprojs : (q ++ S).projs = q.projs ++ S := rfl
          rw [hpos] at hlook ⊢
          simp only [Env.alphaAt, Env.lookup_update_self hlook, hlook]
          rw [hprojs] at hwv
          exact Value.alphaAt_write_prefix hwv (List.prefix_append _ _)
    rw [heq]
    exact LftSetKept.refl _ _

/-- **Cyclic-set coverage reads back** along reads with the same head fields whose anchor
    indices keep the source ones. -/
theorem Env.CyclicSetsCoveredAt.of_headReadsBack {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicSetsCoveredAt Γ Ω) (hb : Env.HeadReadsBack Ω' Ω)
    (hα : ∀ {q : Path} {w' : Value}, EnvRead Ω' q w' →
      LftSetKept Γ (Ω.alphaAt Γ q) (Ω'.alphaAt Γ q)) :
    Env.CyclicSetsCoveredAt Γ Ω' := by
  constructor
  case left =>
    intro π_b π_l ℓ Α_c β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hbr hlr
    obtain ⟨wb, hwb, hheadb, -⟩ := hb hbr
    obtain ⟨wl, hwl, hheadl, -⟩ := hb hlr
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hheadb
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hheadl
    exact (h.1 hwb hwl).of_kept (hα hlr)
  case right =>
    intro π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c hlr hbr
    obtain ⟨wl, hwl, hheadl, -⟩ := hb hlr
    obtain ⟨wb, hwb, hheadb, -⟩ := hb hbr
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hheadl
    obtain ⟨β₂, f₀, f, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hheadb
    exact (h.2 hwl hwb).of_kept ((hα hbr).filterLe _)

/-! ### Hidden lifetimes across subtyping

LLBCα value subtyping keeps the ADT hidden lists (`Subtype.hiddenAdtM_eq`) and only grows the
retained lists (`Subtype.hiddenGrows`). It may grow them: Subtype-ActivatedReservedLoan-Right
wraps a value into an activated reserved loan with an *arbitrary* retained list `η⃗`, so the plain
statement `hidden(v') ⊆ hidden(v)` is false. Every other rule keeps the retained lists (moving
them, for Subtype-ActivatedReservedLoan-Left), and the backward transports use
Subtype-ActivatedReservedLoan-Right with `η⃗ = []` only. The form the `Env.ReorgHiddenInv` sites
need is therefore stated under a bound on the retained lists of the result. -/

/-- A value with at most the ADT hidden lists of `v` and retained lifetimes hidden in `v` has its hidden
    lifetimes in those of `v` (as sets). -/
theorem Value.hiddenOf_toFinset_subset_of {v v' : Value} (hadt : v'.hiddenAdtM ≤ v.hiddenAdtM)
    (hret : v'.retained.toFinset ⊆ v.hiddenOf.toFinset) :
    v'.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset := by
  intro x hx
  rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with h | h
  case inl =>
    have hm : x ∈ v.hiddenAdtM :=
      Multiset.mem_of_le hadt ((Value.mem_hiddenAdtM v').mpr (Finset.mem_val.mp h))
    exact Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr ((Value.mem_hiddenAdtM v).mp hm))))
  case inr => exact hret (Multiset.mem_toFinset.mpr h)

/-- **LLBCα value subtyping adds no hidden lifetimes beyond its retained lists**: the hidden
    lifetimes of `v'` are those of `v` as soon as the retained lifetimes of `v'` are. -/
theorem Subtype.hiddenOf_toFinset_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (h : Subtype D Δ Γ Α Λ v v')
    (hret : v'.retained.toFinset ⊆ v.hiddenOf.toFinset) :
    v'.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset :=
  Value.hiddenOf_toFinset_subset_of h.hiddenAdtM_eq.le hret

/-- Subtyping keeps every hidden lifetime of the source (`Subtype.hiddenGrows`, as sets). -/
theorem Subtype.hiddenOf_toFinset_supset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (h : Subtype D Δ Γ Α Λ v v') :
    v.hiddenOf.toFinset ⊆ v'.hiddenOf.toFinset :=
  Multiset.toFinset_subset.mpr (Multiset.subset_of_le h.hiddenGrows.le)

/-- `Subtype.hiddenOf_toFinset_subset` along a subtyped-value sequence. -/
theorem subtypedValSequence.hiddenOf_toFinset_subset {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v_f)
    (hret : v_f.retained.toFinset ⊆ v.hiddenOf.toFinset) :
    v_f.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset :=
  Value.hiddenOf_toFinset_subset_of h.hiddenAdtM_eq.le hret

/-- **`hidden(Ω) ⊆ S` across two writes** (a move): the hidden lifetimes of the result are
    those of the source environment or of the two written values. -/
theorem EnvWrite.hiddenOf_toFinset_subset₂ {Ω Ω₁ Ω₂ : Env} {π₁ π₂ : Path}
    {old₁ new₁ old₂ new₂ : Value} {S : Finset Lifetime}
    (hw₁ : EnvWrite Ω π₁ new₁ Ω₁) (hr₁ : EnvRead Ω π₁ old₁)
    (hw₂ : EnvWrite Ω₁ π₂ new₂ Ω₂) (hr₂ : EnvRead Ω₁ π₂ old₂)
    (hΩ : Ω.hiddenOf.toFinset ⊆ S) (hnew₁ : new₁.hiddenOf.toFinset ⊆ S)
    (hnew₂ : new₂.hiddenOf.toFinset ⊆ S) : Ω₂.hiddenOf.toFinset ⊆ S :=
  hw₂.hiddenOf_toFinset_subset hr₂ (hw₁.hiddenOf_toFinset_subset hr₁ hΩ hnew₁) hnew₂

/-- **Distinctness across two writes** (a move) whose replacements together have at most the
    hidden lists of the replaced values. -/
theorem EnvWrite.hiddenListsDistinct₂ {Ω Ω₁ Ω₂ : Env} {π₁ π₂ : Path}
    {old₁ new₁ old₂ new₂ : Value}
    (hw₁ : EnvWrite Ω π₁ new₁ Ω₁) (hr₁ : EnvRead Ω π₁ old₁)
    (hw₂ : EnvWrite Ω₁ π₂ new₂ Ω₂) (hr₂ : EnvRead Ω₁ π₂ old₂) (h : Ω.HiddenListsDistinct)
    (hle : new₁.hiddenAdtM + new₂.hiddenAdtM ≤ old₁.hiddenAdtM + old₂.hiddenAdtM) :
    Ω₂.HiddenListsDistinct :=
  h.of_hiddenAdtM_le (EnvWrite.hiddenAdtM_le₂ hw₁ hr₁ hw₂ hr₂ hle)

/-- A write strictly below an ADT value keeps its header and hidden list. -/
theorem Write.adt_source_inv {new out : Value} {S : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime}
    (h : Write (.adt T n cons αs? τs vs ηs) S new out) (hS : S ≠ []) :
    ∃ vs', out = .adt T n cons αs? τs vs' ηs := by
  cases h with
  | base hP _ => exact (hS hP).elim
  | var hv _ _ _ => cases hv
  | derefBox hv _ _ _ => cases hv
  | derefMutBorrow hv _ _ _ => cases hv
  | cyclicMutBorrow hv _ _ _ => cases hv
  | virtualMutLoan hv _ _ _ => cases hv
  | fakeMutLoan hv _ _ _ => cases hv
  | bot hv _ _ _ => cases hv
  | shrLoan hv _ _ _ => cases hv
  | activatedResBorrow hv _ _ _ => cases hv
  | resLoan hv _ _ _ => cases hv
  | activatedResLoan hv _ _ _ => cases hv
  | ghost hv _ _ _ => cases hv
  | cyclicResLoan hv _ _ _ => cases hv
  | fieldTuple hv _ _ _ _ => cases hv
  | fieldAdt hv _ _ hout _ =>
      cases hv
      exact ⟨_, hout⟩
  | ifThenElse hv _ _ _ => cases hv

/-- A relabelling write (same children, the replaced value is not an ADT value) keeps every ADT
    value of the environment at its place, with its hidden list. -/
theorem EnvWrite.adtKept {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hc : ∀ e, old.childAt e = new.childAt e)
    (hnotAdt : ∀ T n cons αs? τs vs ηs, old ≠ .adt T n cons αs? τs vs ηs) :
    ∀ {q₀ : Path} {u' : Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime}, EnvRead Ω q₀ (.adt T n cons αs? τs vs ηs) → EnvRead Ω' q₀ u' →
      ∃ T' n' cons' αs'? τs' vs', u' = .adt T' n' cons' αs'? τs' vs' ηs := by
  intro q₀ u' T n cons αs? τs vs ηs hr₀ hu'
  rcases hw.read_cases hu' with ⟨-, hold⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hS', hS, w, hwq, hwrite⟩
  case inl => exact ⟨T, n, cons, αs?, τs, vs, hold.det hr₀⟩
  case inr.inl =>
    cases S with
    | nil =>
        rw [path_append_nil'] at hr₀
        exact (hnotAdt _ _ _ _ _ _ _ (hr.det hr₀)).elim
    | cons e S =>
        obtain ⟨ch, hce, hrc⟩ := Read.cons_iff.mp hnew
        have hold : Read old (e :: S) u' := Read.cons_iff.mpr ⟨ch, (hc e).trans hce, hrc⟩
        exact ⟨T, n, cons, αs?, τs, vs, (hr.append hold).det hr₀⟩
  case inr.inr =>
    subst hS'
    have hweq := hwq.det hr₀
    subst hweq
    obtain ⟨vs', hout⟩ := Write.adt_source_inv hwrite hS
    exact ⟨T, n, cons, αs?, τs, vs', hout⟩

/-- **Scoped views read back** along a same-path read-back that keeps the ADT values above the
    reads (same hidden lists). -/
theorem Env.ViewsScoped.of_headReadsBack {Hid : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.ViewsScoped Hid Ω) (hb : Env.HeadReadsBack Ω' Ω)
    (hadt : ∀ {q₀ : Path} {u' : Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime}, EnvRead Ω q₀ (.adt T n cons αs? τs vs ηs) → EnvRead Ω' q₀ u' →
      ∃ T' n' cons' αs'? τs' vs', u' = .adt T' n' cons' αs'? τs' vs' ηs) :
    Env.ViewsScoped Hid Ω' := by
  intro q w' k ℓ A b vs hq' hh' x hx hmem
  obtain ⟨w, hw, hhd, hch⟩ := hb hq'
  have hh : w.hiddenInvHead = some (k, ℓ, A, b, vs) := hhd.trans hh'
  have hmem₀ : (∃ σ ∈ vs, x ∈ σ.lifetimes) ∨
      (∃ e c, w.childAt e = some c ∧ x ∈ c.toBC.lifetimes) := by
    rcases hmem with hσ | ⟨e, c', hc', hx'⟩
    case inl => exact Or.inl hσ
    case inr =>
      obtain ⟨c, hc, -, hsub⟩ := hch e c' hc' (by rw [hh']; exact Option.some_ne_none _)
      exact Or.inr ⟨e, c, hc, hsub hx'⟩
  obtain ⟨q₀, S, T, n, cons, αs?, τs, vs₀, ηs, rfl, hS, hr₀, hx₀⟩ := h hw hh x hx hmem₀
  obtain ⟨u', hu', -⟩ := EnvRead.split (π₀ := q₀.projs) (π₁ := S) (pos := q₀.pos) hq'
  obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := hadt hr₀ hu'
  exact ⟨q₀, S, T', n', cons', αs'?, τs', vs', ηs, rfl, hS, hu', hx₀⟩

/-- **Scoped views are disjoint from the ADT hidden lifetimes of a value not above them**: the
    stored views and content images of a head avoid the ADT hidden lifetimes (in `Hid`) of every
    value `u` read at a place `p` that is not a prefix of the head's place. -/
theorem Env.ViewsScoped.disjoint_of_not_below {Hid : Finset Lifetime} {Ω : Env}
    (hs : Env.ViewsScoped Hid Ω) (hd : Ω.HiddenListsDistinct)
    {q p : Path} {w u : Value} {k : Nat} {ℓ : Option LoanId} {A : BC.LftSet}
    {b : Option Lifetime} {vs : List BC.Value}
    (hq : EnvRead Ω q w) (hh : w.hiddenInvHead = some (k, ℓ, A, b, vs))
    (hp : EnvRead Ω p u) (hHid : u.hiddenAdt ⊆ Hid) (hnot : ∀ R : PathElems, q ≠ p ++ R) :
    (∀ σ ∈ vs, Disjoint σ.lifetimes u.hiddenAdt) ∧
      (∀ e c, w.childAt e = some c → Disjoint c.toBC.lifetimes u.hiddenAdt) := by
  have key : ∀ x ∈ u.hiddenAdt, ((∃ σ ∈ vs, x ∈ σ.lifetimes) ∨
      (∃ e c, w.childAt e = some c ∧ x ∈ c.toBC.lifetimes)) → False := by
    intro x hxu hx
    obtain ⟨q₀, S, T, n, cons, αs?, τs, vs₀, ηs, hqeq, -, hr₀, hx₀⟩ := hs hq hh x (hHid hxu) hx
    obtain ⟨P, T', n', cons', αs'?, τs', vs', ηs', hP, hx'⟩ :=
      Value.exists_read_adt_of_mem_hiddenAdt u hxu
    by_cases heq : q₀ = p ++ P
    case pos =>
      apply hnot (P ++ S)
      rw [hqeq, heq]
      show Path.mk p.pos ((p.projs ++ P) ++ S) = Path.mk p.pos (p.projs ++ (P ++ S))
      rw [List.append_assoc]
    case neg =>
      exact Finset.disjoint_left.mp (hd.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr₀ (hp.append hP) heq)
        (List.mem_toFinset.mpr hx₀) (List.mem_toFinset.mpr hx')
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro σ hσ
    exact Finset.disjoint_left.mpr fun {x} hxσ hxu => key x hxu (Or.inl ⟨σ, hσ, hxσ⟩)
  case refine_2 =>
    intro e c hc
    exact Finset.disjoint_left.mpr fun {x} hxc hxu => key x hxu (Or.inr ⟨e, c, hc, hxc⟩)

end BorrowCheck.LLBCA

end
