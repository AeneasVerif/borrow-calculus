module

public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct

@[expose] public section

/-! # Pairwise distinctness of the hidden lists from the multiset form

The read-path form of distinctness (`Env.HiddenListsDistinct`) follows from the absence of
duplicates in the multiset sum of the hidden lists (`Env.HiddenListsDistinct.of_nodup`), the
converse of `Env.HiddenListsDistinct.nodup`. -/

namespace BorrowCheck.LLBCA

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

end BorrowCheck.LLBCA

end
