module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Proofs.Env

/-! # Pairwise-distinct hidden lists inside a value

`hidden(v)` counts each ADT hidden lifetime once (`hidden_adt(v)` is a set), so it is the
sum of the parts' `hidden(·)` only when the hidden lists of the ADT values of `v` are pairwise
distinct. `Value.WellFormed` does not record this; the environment-level `hidden_wf`
(`HiddenWf`) does, for every value of `Ω`, in read-path form (`Env.HiddenListsDistinct`). This
file states the per-value property (`Value.HiddenDistinct`: the multiset sum `Value.hiddenAdtM`
of the hidden lists has no duplicate), derives it from the read-path form
(`Value.HiddenReadsDistinct.toDistinct`) for every value read from `Ω`
(`HiddenWf.hiddenDistinct`), and splits `hidden(v)` over the parts of a tuple or an ADT value
under it. Transports that rebuild forgettability budgets from the parts take
`Value.HiddenDistinct` as a premise. -/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The read-path form of pairwise distinctness: the ADT hidden lists read in `v` have no
    duplicate, and two lists read at distinct paths are disjoint (the per-value part of
    `hidden_wf`). -/
def Value.HiddenReadsDistinct (v : Value) : Prop :=
  (∀ P T n cons αs? τs vs ηs, Read v P (.adt T n cons αs? τs vs ηs) → ηs.Nodup) ∧
  (∀ P P' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs',
    Read v P (.adt T n cons αs? τs vs ηs) →
    Read v P' (.adt T' n' cons' αs'? τs' vs' ηs') →
    P ≠ P' → Disjoint ηs.toFinset ηs'.toFinset)

/-- The multiset sum of the hidden lists of the ADT values of `v`, each list counted once per
    ADT value carrying it; its support is `hidden_adt(v)` (`Value.mem_hiddenAdtM`). -/
def Value.hiddenAdtM : Value → Multiset Lifetime
  | .lit _ _ => 0
  | .var _ v => v.hiddenAdtM
  | .tuple vs => (vs.map fun v => v.hiddenAdtM).sum
  | .mutLoan .. => 0
  | .mutBorrow _ _ _ _ _ v => v.hiddenAdtM
  | .deadMutBorrow .. => 0
  | .cyclicMutLoan .. => 0
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.hiddenAdtM
  | .virtualMutLoan _ _ v _ _ => v.hiddenAdtM
  | .fakeMutLoan _ v => v.hiddenAdtM
  | .shrLoan _ _ _ v => v.hiddenAdtM
  | .shrBorrow .. => 0
  | .deadShrBorrow .. => 0
  | .resBorrow .. => 0
  | .activatedResBorrow _ _ _ _ v_b => v_b.hiddenAdtM
  | .cyclicResBorrow .. => 0
  | .resLoan _ _ _ _ _ v_c _ _ _ _ _ => v_c.hiddenAdtM
  | .activatedResLoan _ _ _ _ _ v_l _ => v_l.hiddenAdtM
  | .cyclicResLoan _ _ _ _ _ _ _ v_c => v_c.hiddenAdtM
  | .box v => v.hiddenAdtM
  | .adt _ _ _ _ _ vs ηs => (vs.map fun v => v.hiddenAdtM).sum + (ηs : Multiset Lifetime)
  | .bot none _ => 0
  | .bot (some v) _ => v.hiddenAdtM
  | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ => v.hiddenAdtM
  | .ghost v _ => v.hiddenAdtM

/-- The ADT hidden lists of `v` are pairwise distinct: their multiset sum `Value.hiddenAdtM v`
    has no duplicate, i.e. each list has no duplicate and the lists of two distinct ADT values
    of `v` are disjoint (the per-value part of `hidden_wf`; implied by the read-path form,
    `Value.HiddenReadsDistinct.toDistinct`). -/
def Value.HiddenDistinct (v : Value) : Prop :=
  v.hiddenAdtM.Nodup

/-- The distinctness conjuncts of `hidden_wf` for an environment: every ADT hidden list of `Ω`
    has no duplicate, and two lists read at distinct paths are disjoint. -/
def Env.HiddenListsDistinct (Ω : Env) : Prop :=
  (∀ π T n cons αs? τs vs ηs, EnvRead Ω π (.adt T n cons αs? τs vs ηs) → ηs.Nodup) ∧
  (∀ π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs',
    EnvRead Ω π (.adt T n cons αs? τs vs ηs) →
    EnvRead Ω π' (.adt T' n' cons' αs'? τs' vs' ηs') →
    π ≠ π' → Disjoint ηs.toFinset ηs'.toFinset)

/-- `hidden_wf` makes the hidden lists of `Ω` pairwise distinct. -/
theorem HiddenWf.hiddenListsDistinct {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    (h : HiddenWf D Γ Ω) : Ω.HiddenListsDistinct :=
  ⟨h.2.1.1, h.2.1.2.1⟩

/-- Pairwise-distinct hidden lists of `Ω`, read-path form, for every value read from `Ω`. -/
theorem Env.HiddenListsDistinct.readsDistinct {Ω : Env} {π : Path} {w : Value}
    (h : Ω.HiddenListsDistinct) (hr : EnvRead Ω π w) : w.HiddenReadsDistinct := by
  obtain ⟨pos, projs⟩ := π
  refine ⟨fun P T n cons αs? τs vs ηs hP => h.1 _ T n cons αs? τs vs ηs (hr.append hP), ?_⟩
  intro P P' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hP hP' hne
  refine h.2 _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
    (hr.append hP) (hr.append hP') ?_
  intro heq
  simp only [Path.mk.injEq, true_and] at heq
  exact hne (List.append_cancel_left heq)

/-- The read-path form is inherited by every value read inside. -/
theorem Value.HiddenReadsDistinct.read {v c : Value} {P : PathElems}
    (h : v.HiddenReadsDistinct) (hr : Read v P c) : c.HiddenReadsDistinct := by
  refine ⟨fun Q T n cons αs? τs vs ηs hQ => h.1 _ T n cons αs? τs vs ηs (hr.append hQ), ?_⟩
  intro Q Q' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hQ hQ' hne
  exact h.2 _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
    (hr.append hQ) (hr.append hQ') (fun heq => hne (List.append_cancel_left heq))

private theorem mem_foldl_hiddenAdt_cases {x : Lifetime} :
    ∀ (l : List Value) (acc : Finset Lifetime),
      x ∈ l.foldl (fun acc v => acc ∪ v.hiddenAdt) acc →
        x ∈ acc ∨ ∃ i, ∃ hi : i < l.length, x ∈ l[i].hiddenAdt
  | [], _, hx => Or.inl hx
  | v :: l, acc, hx => by
      rcases mem_foldl_hiddenAdt_cases l _ hx with hx | ⟨i, hi, hx⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨0, by simp, by simpa using hx⟩
      · exact Or.inr ⟨i + 1, by simpa using hi, by simpa using hx⟩

/-- Every ADT hidden lifetime of `v` belongs to the hidden list of an ADT value read in `v`. -/
theorem Value.exists_read_adt_of_mem_hiddenAdt {x : Lifetime} :
    ∀ (v : Value), x ∈ v.hiddenAdt →
      ∃ P T n cons αs? τs vs ηs, Read v P (.adt T n cons αs? τs vs ηs) ∧ x ∈ ηs
  | .lit _ _, hx | .mutLoan .., hx | .deadMutBorrow .., hx | .cyclicMutLoan .., hx
  | .shrBorrow .., hx | .deadShrBorrow .., hx | .resBorrow .., hx | .cyclicResBorrow .., hx
  | .bot none _, hx | .fnPtr .., hx => by
      simp [Value.hiddenAdt] at hx
  | .var _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .var rfl rfl hr, hm⟩
  | .mutBorrow _ _ _ _ _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .derefMutBorrow rfl rfl hr, hm⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .cyclicMutBorrow rfl rfl hr, hm⟩
  | .virtualMutLoan _ _ v _ _, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .virtualMutLoan rfl rfl hr, hm⟩
  | .fakeMutLoan _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .fakeMutLoan rfl rfl hr, hm⟩
  | .shrLoan _ _ _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .shrLoan rfl rfl hr, hm⟩
  | .activatedResBorrow _ _ _ _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .activatedResBorrow rfl rfl hr, hm⟩
  | .resLoan _ _ _ _ _ v _ _ _ _ _, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .resLoan rfl rfl hr, hm⟩
  | .activatedResLoan _ _ _ _ _ v _, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .activatedResLoan rfl rfl hr, hm⟩
  | .cyclicResLoan _ _ _ _ _ _ _ v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .cyclicResLoan rfl rfl hr, hm⟩
  | .box v, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .derefBox rfl rfl hr, hm⟩
  | .bot (some v) _, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .bot rfl rfl hr, hm⟩
  | .ifThenElse _ _ v _ _, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .ifThenElse rfl rfl hr, hm⟩
  | .ghost v _, hx => by
      obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
        Value.exists_read_adt_of_mem_hiddenAdt v (by simpa [Value.hiddenAdt] using hx)
      exact ⟨_, T, n, cons, αs?, τs, vs, ηs, .ghost rfl rfl hr, hm⟩
  | .tuple ws, hx => by
      simp only [Value.hiddenAdt] at hx
      rcases mem_foldl_hiddenAdt_cases ws ∅ hx with hx | ⟨i, hi, hx⟩
      · simp at hx
      · have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
          Value.exists_read_adt_of_mem_hiddenAdt ws[i] hx
        exact ⟨_, T, n, cons, αs?, τs, vs, ηs,
          .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr, hm⟩
  | .adt T₀ n₀ cons₀ αs₀ τs₀ ws ηs₀, hx => by
      simp only [Value.hiddenAdt] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases mem_foldl_hiddenAdt_cases ws ∅ hx with hx | ⟨i, hi, hx⟩
        · simp at hx
        · have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
            Value.exists_read_adt_of_mem_hiddenAdt ws[i] hx
          exact ⟨_, T, n, cons, αs?, τs, vs, ηs,
            .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr, hm⟩
      · exact ⟨[], T₀, n₀, cons₀, αs₀, τs₀, ws, ηs₀, .base rfl rfl, List.mem_toFinset.mp hx⟩
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- The count of a lifetime in a sum of finite multisets. -/
private theorem count_list_sum (ms : List (Multiset Lifetime)) (γ : Lifetime) :
    ms.sum.count γ = (ms.map fun m => m.count γ).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp [ih]

private theorem mem_foldl_hiddenAdt_of_mem {x : Lifetime} {w : Value} :
    ∀ (l : List Value) (acc : Finset Lifetime), w ∈ l → x ∈ w.hiddenAdt →
      x ∈ l.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _, hw, _ => absurd hw (List.not_mem_nil)
  | v :: l, acc, hw, hx => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Finset.mem_of_subset (subset_foldl_union_acc l _) (Finset.mem_union_right _ hx)
      · exact mem_foldl_hiddenAdt_of_mem l _ hw hx
where
  subset_foldl_union_acc : ∀ (l : List Value) (s : Finset Lifetime),
      s ⊆ l.foldl (fun acc v => acc ∪ v.hiddenAdt) s
    | [], _ => subset_refl _
    | v :: l, s => Finset.subset_union_left.trans (subset_foldl_union_acc l _)

/-- The hidden list of an ADT value read in `v` is made of ADT hidden lifetimes of `v`. -/
theorem Value.mem_hiddenAdt_of_read_adt {v : Value} {P : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {x : Lifetime} (h : Read v P (.adt T n cons αs? τs vs ηs))
    (hx : x ∈ ηs) : x ∈ v.hiddenAdt := by
  generalize hw : Value.adt T n cons αs? τs vs ηs = w at h
  induction h with
  | base _ hv =>
      subst hv
      subst hw
      simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset]
      exact Or.inr hx
  | var hv _ _ ih | derefBox hv _ _ ih | derefMutBorrow hv _ _ ih | cyclicMutBorrow hv _ _ ih
  | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih | shrLoan hv _ _ ih
  | activatedResBorrow hv _ _ ih | resLoan hv _ _ ih | activatedResLoan hv _ _ ih
  | ghost hv _ _ ih | cyclicResLoan hv _ _ ih | ifThenElse hv _ _ ih =>
      subst hv
      simpa only [Value.hiddenAdt] using ih hw
  | fieldTuple hv hi _ _ ih =>
      subst hv
      simp only [Value.hiddenAdt]
      exact mem_foldl_hiddenAdt_of_mem _ _ (List.mem_of_getElem? hi) (ih hw)
  | fieldAdt hv hi _ _ ih =>
      subst hv
      simp only [Value.hiddenAdt]
      exact Finset.mem_union_left _ (mem_foldl_hiddenAdt_of_mem _ _ (List.mem_of_getElem? hi) (ih hw))

private theorem mem_list_sum {x : Lifetime} :
    ∀ {l : List (Multiset Lifetime)}, x ∈ l.sum ↔ ∃ m ∈ l, x ∈ m
  | [] => by simp
  | m :: l => by
      rw [List.sum_cons, Multiset.mem_add, mem_list_sum]
      simp

private theorem le_list_sum {m : Multiset Lifetime} :
    ∀ {l : List (Multiset Lifetime)}, m ∈ l → m ≤ l.sum
  | [], h => absurd h List.not_mem_nil
  | m' :: l, h => by
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Multiset.le_add_right _ _
      · exact (le_list_sum h).trans (Multiset.le_add_left _ _)

private theorem nodup_list_sum :
    ∀ {l : List (Multiset Lifetime)}, (∀ m ∈ l, m.Nodup) → l.Pairwise Disjoint → l.sum.Nodup
  | [], _, _ => by simp
  | m :: l, h, hp => by
      rw [List.pairwise_cons] at hp
      rw [List.sum_cons, Multiset.nodup_add]
      refine ⟨h m List.mem_cons_self,
        nodup_list_sum (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) hp.2, ?_⟩
      rw [Multiset.disjoint_left]
      intro a ha hal
      obtain ⟨m', hm', ham'⟩ := mem_list_sum.mp hal
      exact Multiset.disjoint_left.mp (hp.1 m' hm') ha ham'

/-- The support of `Value.hiddenAdtM v` is `hidden_adt(v)`. -/
theorem Value.mem_hiddenAdtM {x : Lifetime} : ∀ (v : Value), x ∈ v.hiddenAdtM ↔ x ∈ v.hiddenAdt
  | .lit _ _ | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp [Value.hiddenAdtM, Value.hiddenAdt]
  | .var _ v => by simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .mutBorrow _ _ _ _ _ v => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .virtualMutLoan _ _ v _ _ => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .fakeMutLoan _ v => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .shrLoan _ _ _ v => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .activatedResBorrow _ _ _ _ v => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .activatedResLoan _ _ _ _ _ v _ => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .box v => by simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .bot (some v) _ => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .ifThenElse _ _ v _ _ => by
      simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .ghost v _ => by simpa only [Value.hiddenAdtM, Value.hiddenAdt] using Value.mem_hiddenAdtM v
  | .tuple ws => by
      simp only [Value.hiddenAdtM, Value.hiddenAdt]
      rw [mem_list_sum]
      constructor
      · rintro ⟨m, hm, hx⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        have hsize := List.sizeOf_lt_of_mem hw
        exact mem_foldl_hiddenAdt_of_mem ws ∅ hw ((Value.mem_hiddenAdtM w).mp hx)
      · intro hx
        rcases mem_foldl_hiddenAdt_cases ws ∅ hx with hx | ⟨i, hi, hx⟩
        · simp at hx
        · have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact ⟨_, List.mem_map_of_mem (List.getElem_mem hi), (Value.mem_hiddenAdtM ws[i]).mpr hx⟩
  | .adt _ _ _ _ _ ws ηs => by
      simp only [Value.hiddenAdtM, Value.hiddenAdt, Multiset.mem_add, Finset.mem_union,
        Multiset.mem_coe, List.mem_toFinset]
      rw [mem_list_sum]
      constructor
      · rintro (⟨m, hm, hx⟩ | hx)
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          have hsize := List.sizeOf_lt_of_mem hw
          exact Or.inl (mem_foldl_hiddenAdt_of_mem ws ∅ hw ((Value.mem_hiddenAdtM w).mp hx))
        · exact Or.inr hx
      · rintro (hx | hx)
        · rcases mem_foldl_hiddenAdt_cases ws ∅ hx with hx | ⟨i, hi, hx⟩
          · simp at hx
          · have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact Or.inl ⟨_, List.mem_map_of_mem (List.getElem_mem hi),
              (Value.mem_hiddenAdtM ws[i]).mpr hx⟩
        · exact Or.inr hx
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A value read inside `v` has at most its hidden lists. -/
theorem Read.hiddenAdtM_le {v c : Value} {P : PathElems} (h : Read v P c) :
    c.hiddenAdtM ≤ v.hiddenAdtM := by
  induction h with
  | base _ hv =>
      subst hv
      exact le_refl _
  | var hv _ _ ih | derefBox hv _ _ ih | derefMutBorrow hv _ _ ih | cyclicMutBorrow hv _ _ ih
  | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih | shrLoan hv _ _ ih
  | activatedResBorrow hv _ _ ih | resLoan hv _ _ ih | activatedResLoan hv _ _ ih
  | ghost hv _ _ ih | cyclicResLoan hv _ _ ih | ifThenElse hv _ _ ih =>
      subst hv
      simpa only [Value.hiddenAdtM] using ih
  | fieldTuple hv hi _ _ ih =>
      subst hv
      simp only [Value.hiddenAdtM]
      exact ih.trans (le_list_sum (List.mem_map_of_mem (List.mem_of_getElem? hi)))
  | fieldAdt hv hi _ _ ih =>
      subst hv
      simp only [Value.hiddenAdtM]
      exact ih.trans ((le_list_sum (List.mem_map_of_mem (List.mem_of_getElem? hi))).trans
        (Multiset.le_add_right _ _))

/-- Pairwise-distinct hidden lists are inherited by every value read inside. -/
theorem Value.HiddenDistinct.read {v c : Value} {P : PathElems} (h : v.HiddenDistinct)
    (hr : Read v P c) : c.HiddenDistinct :=
  Multiset.nodup_of_le hr.hiddenAdtM_le h

private theorem fields_nodup (ws : List Value)
    (hcomp : ∀ i (hi : i < ws.length), ws[i].hiddenAdtM.Nodup)
    (hdisj : ∀ i j (hi : i < ws.length) (hj : j < ws.length), i ≠ j →
      ∀ x, x ∈ ws[i].hiddenAdtM → x ∈ ws[j].hiddenAdtM → False) :
    (ws.map fun (w : Value) => w.hiddenAdtM).sum.Nodup := by
  apply nodup_list_sum
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact hcomp i hi
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map]
    rw [Multiset.disjoint_left]
    intro x hxi hxj
    exact hdisj i j (by simpa using hi) (by simpa using hj) (Nat.ne_of_lt hij) x hxi hxj

/-- **The read-path form of pairwise distinctness implies the multiset form.** -/
theorem Value.HiddenReadsDistinct.toDistinct :
    ∀ (v : Value), v.HiddenReadsDistinct → v.HiddenDistinct
  | .lit _ _, _ | .mutLoan .., _ | .deadMutBorrow .., _ | .cyclicMutLoan .., _ | .shrBorrow .., _
  | .deadShrBorrow .., _ | .resBorrow .., _ | .cyclicResBorrow .., _ | .bot none _, _
  | .fnPtr .., _ => by
      simp [Value.HiddenDistinct, Value.hiddenAdtM]
  | .var _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.var rfl rfl (.base rfl rfl)))
  | .mutBorrow _ _ _ _ _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | .cyclicMutBorrow _ _ _ _ _ _ _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | .virtualMutLoan _ _ c _ _, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | .fakeMutLoan _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | .shrLoan _ _ _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.shrLoan rfl rfl (.base rfl rfl)))
  | .activatedResBorrow _ _ _ _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c
          (h.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.resLoan rfl rfl (.base rfl rfl)))
  | .activatedResLoan _ _ _ _ _ c _, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.activatedResLoan rfl rfl (.base rfl rfl)))
  | .cyclicResLoan _ _ _ _ _ _ _ c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | .box c, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.derefBox rfl rfl (.base rfl rfl)))
  | .bot (some c) _, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.bot rfl rfl (.base rfl rfl)))
  | .ifThenElse _ _ c _ _, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.ifThenElse rfl rfl (.base rfl rfl)))
  | .ghost c _, h => by
      simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using
        Value.HiddenReadsDistinct.toDistinct c (h.read (.ghost rfl rfl (.base rfl rfl)))
  | .tuple ws, h => by
      simp only [Value.HiddenDistinct, Value.hiddenAdtM]
      refine fields_nodup ws (fun i hi => ?_) (fun i j hi hj hij x hxi hxj => ?_)
      · have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact Value.HiddenReadsDistinct.toDistinct ws[i]
          (h.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      · obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
          Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxi)
        obtain ⟨P', T', n', cons', αs'?, τs', vs', ηs', hr', hm'⟩ :=
          Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxj)
        exact Finset.disjoint_left.mp
          (h.2 _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
            (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr)
            (.fieldTuple rfl (List.getElem?_eq_getElem hj) rfl hr')
            (fun heq => hij (by simp only [List.cons.injEq, PathElem.field.injEq] at heq
                                exact heq.1)))
          (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hm')
  | .adt T₀ n₀ cons₀ αs₀ τs₀ ws ηs₀, h => by
      simp only [Value.HiddenDistinct, Value.hiddenAdtM]
      rw [Multiset.nodup_add]
      have hcomp : ∀ i (hi : i < ws.length), ws[i].hiddenAdtM.Nodup := fun i hi => by
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact Value.HiddenReadsDistinct.toDistinct ws[i]
          (h.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      have hdisj : ∀ i j (hi : i < ws.length) (hj : j < ws.length), i ≠ j →
          ∀ x, x ∈ ws[i].hiddenAdtM → x ∈ ws[j].hiddenAdtM → False := by
        intro i j hi hj hij x hxi hxj
        obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
          Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxi)
        obtain ⟨P', T', n', cons', αs'?, τs', vs', ηs', hr', hm'⟩ :=
          Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxj)
        exact Finset.disjoint_left.mp
          (h.2 _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
            (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr)
            (.fieldAdt rfl (List.getElem?_eq_getElem hj) rfl hr')
            (fun heq => hij (by simp only [List.cons.injEq, PathElem.field.injEq] at heq
                                exact heq.1)))
          (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hm')
      refine ⟨fields_nodup ws hcomp hdisj,
        Multiset.coe_nodup.mpr (h.1 [] T₀ n₀ cons₀ αs₀ τs₀ ws ηs₀ (.base rfl rfl)), ?_⟩
      · rw [Multiset.disjoint_left]
        intro x hx hxη
        obtain ⟨m, hm, hxm⟩ := mem_list_sum.mp hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm'⟩ :=
          Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxm)
        exact Finset.disjoint_left.mp
          (h.2 _ [] T T₀ n n₀ cons cons₀ αs? αs₀ τs τs₀ vs ws ηs ηs₀
            (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr) (.base rfl rfl) (by simp))
          (List.mem_toFinset.mpr hm') (List.mem_toFinset.mpr (Multiset.mem_coe.mp hxη))
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Pairwise-distinct hidden lists of `Ω` make those of every value read from `Ω` distinct. -/
theorem Env.HiddenListsDistinct.read {Ω : Env} {π : Path} {w : Value}
    (h : Ω.HiddenListsDistinct) (hr : EnvRead Ω π w) : w.HiddenDistinct :=
  Value.HiddenReadsDistinct.toDistinct w (h.readsDistinct hr)

/-- Pairwise-distinct hidden lists of `Ω` make those of every binding of `Ω` distinct. -/
theorem Env.HiddenListsDistinct.of_mem {Ω : Env} {p : Binder × Value}
    (h : Ω.HiddenListsDistinct) (hp : p ∈ Ω.bindings) : p.2.HiddenDistinct := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
  have hlook : Ω.lookup i = some p.2 := by
    simp only [Env.lookup, List.getElem?_eq_getElem hi, hget, Option.map_some]
  exact h.read (π := ⟨i, []⟩) (.base hlook (.base rfl rfl))

/-- `hidden_wf` makes the hidden lists of every value read from `Ω` pairwise distinct. -/
theorem HiddenWf.hiddenDistinct {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {π : Path} {w : Value}
    (h : HiddenWf D Γ Ω) (hr : EnvRead Ω π w) : w.HiddenDistinct :=
  h.hiddenListsDistinct.read hr

/-- `hidden_wf` makes the hidden lists of every binding of `Ω` pairwise distinct. -/
theorem HiddenWf.hiddenDistinct_of_mem {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    {p : Binder × Value} (h : HiddenWf D Γ Ω) (hp : p ∈ Ω.bindings) : p.2.HiddenDistinct :=
  h.hiddenListsDistinct.of_mem hp

/-- Under pairwise-distinct hidden lists, `hidden_adt(v)` is the multiset sum of the lists. -/
theorem Value.HiddenDistinct.hiddenAdt_val {v : Value} (h : v.HiddenDistinct) :
    v.hiddenAdt.val = v.hiddenAdtM := by
  have hset : v.hiddenAdt = v.hiddenAdtM.toFinset :=
    Finset.ext fun x => by rw [Multiset.mem_toFinset, Value.mem_hiddenAdtM]
  rw [hset, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h]

private theorem foldl_retained_eq_sum :
    ∀ (l : List Value) (acc : Multiset Lifetime),
      l.foldl (fun acc v => acc + v.retained) acc = acc + (l.map Value.retained).sum
  | [], acc => by simp
  | w :: l, acc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_retained_eq_sum l _, add_assoc]

private theorem sum_hiddenOf_split (ws : List Value)
    (h : ∀ w ∈ ws, w.hiddenAdt.val = w.hiddenAdtM) :
    (ws.map fun w => w.hiddenAdtM).sum + (ws.map Value.retained).sum =
      (ws.map Value.hiddenOf).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, Value.hiddenOf,
        ← ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), h w List.mem_cons_self]
      exact add_add_add_comm _ _ _ _

private theorem mem_map_sum {γ : Lifetime} {f : Value → Multiset Lifetime} :
    ∀ {ws : List Value}, γ ∈ (ws.map f).sum → ∃ w ∈ ws, γ ∈ f w
  | [], h => by simp at h
  | w :: ws, h => by
      simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at h
      rcases h with h | h
      · exact ⟨w, List.mem_cons_self, h⟩
      · obtain ⟨u, hu, hγ⟩ := mem_map_sum h
        exact ⟨u, List.mem_cons_of_mem _ hu, hγ⟩

private theorem count_le_map_sum {γ : Lifetime} {f : Value → Multiset Lifetime} :
    ∀ {ws : List Value} {w : Value}, w ∈ ws → (f w).count γ ≤ ((ws.map f).sum).count γ
  | [], _, h => by simp at h
  | u :: ws, w, h => by
      simp only [List.map_cons, List.sum_cons, Multiset.count_add]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right _ _
      · exact (count_le_map_sum h).trans (Nat.le_add_left _ _)

/-- Without distinctness, `hidden(v)` of a tuple is at most the sum over its components. -/
theorem Value.hiddenOf_tuple_le (ws : List Value) :
    (Value.tuple ws).hiddenOf ≤ (ws.map Value.hiddenOf).sum := by
  have hadt : (Value.tuple ws).hiddenAdt.val ≤ (ws.map fun w => w.hiddenAdt.val).sum := by
    rw [Multiset.le_iff_count]
    intro γ
    by_cases hγ : γ ∈ (Value.tuple ws).hiddenAdt
    · rw [Multiset.count_eq_one_of_mem (Value.tuple ws).hiddenAdt.nodup hγ]
      have hm : γ ∈ (ws.map fun w => w.hiddenAdtM).sum := by
        have h := (Value.mem_hiddenAdtM (Value.tuple ws)).mpr hγ
        simpa only [Value.hiddenAdtM] using h
      obtain ⟨w, hw, hγM⟩ := mem_map_sum hm
      have hγw : γ ∈ w.hiddenAdt.val := (Value.mem_hiddenAdtM w).mp hγM
      exact (Multiset.one_le_count_iff_mem.mpr hγw).trans
        (count_le_map_sum (f := fun w => w.hiddenAdt.val) hw)
    · rw [Multiset.count_eq_zero_of_notMem hγ]
      exact Nat.zero_le _
  have hret : (Value.tuple ws).retained = (ws.map Value.retained).sum := by
    rw [Value.retained, foldl_retained_eq_sum ws 0, zero_add]
  have hsplit : (ws.map Value.hiddenOf).sum =
      (ws.map fun w => w.hiddenAdt.val).sum + (ws.map Value.retained).sum := by
    show (ws.map fun w => w.hiddenAdt.val + w.retained).sum = _
    exact List.sum_map_add
  rw [Value.hiddenOf, hret, hsplit]
  exact add_le_add_left hadt _

/-- Without distinctness, `hidden(v)` of an ADT value is at most its hidden list plus the sum
    over its fields. -/
theorem Value.hiddenOf_adt_le (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (ws : List Value)
    (ηs : List Lifetime) :
    (Value.adt T n cons αs? τs ws ηs).hiddenOf ≤
      (ηs : Multiset Lifetime) + (ws.map Value.hiddenOf).sum := by
  have hadt : (Value.adt T n cons αs? τs ws ηs).hiddenAdt.val ≤
      (ηs : Multiset Lifetime) + (ws.map fun w => w.hiddenAdt.val).sum := by
    rw [Multiset.le_iff_count]
    intro γ
    by_cases hγ : γ ∈ (Value.adt T n cons αs? τs ws ηs).hiddenAdt
    · rw [Multiset.count_eq_one_of_mem (Value.adt T n cons αs? τs ws ηs).hiddenAdt.nodup hγ,
        Multiset.count_add]
      have hm := (Value.mem_hiddenAdtM (Value.adt T n cons αs? τs ws ηs)).mpr hγ
      simp only [Value.hiddenAdtM, Multiset.mem_add] at hm
      rcases hm with hm | hm
      · obtain ⟨w, hw, hγM⟩ := mem_map_sum hm
        have hγw : γ ∈ w.hiddenAdt.val := (Value.mem_hiddenAdtM w).mp hγM
        exact ((Multiset.one_le_count_iff_mem.mpr hγw).trans
          (count_le_map_sum (f := fun w => w.hiddenAdt.val) hw)).trans (Nat.le_add_left _ _)
      · exact (Multiset.one_le_count_iff_mem.mpr hm).trans (Nat.le_add_right _ _)
    · rw [Multiset.count_eq_zero_of_notMem hγ]
      exact Nat.zero_le _
  have hret : (Value.adt T n cons αs? τs ws ηs).retained = (ws.map Value.retained).sum := by
    rw [Value.retained, foldl_retained_eq_sum ws 0, zero_add]
  have hsplit : (ws.map Value.hiddenOf).sum =
      (ws.map fun w => w.hiddenAdt.val).sum + (ws.map Value.retained).sum := by
    show (ws.map fun w => w.hiddenAdt.val + w.retained).sum = _
    exact List.sum_map_add
  rw [Value.hiddenOf, hret, hsplit, ← add_assoc]
  exact add_le_add_left hadt _

/-- **`hidden(v)` splits over the components of a tuple** whose hidden lists are pairwise
    distinct. -/
theorem Value.HiddenDistinct.hiddenOf_tuple {ws : List Value}
    (h : (Value.tuple ws).HiddenDistinct) :
    (Value.tuple ws).hiddenOf = (ws.map Value.hiddenOf).sum := by
  have hparts : ∀ w ∈ ws, w.hiddenAdt.val = w.hiddenAdtM := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact (h.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))).hiddenAdt_val
  rw [Value.hiddenOf, h.hiddenAdt_val]
  simp only [Value.hiddenAdtM, Value.retained]
  rw [foldl_retained_eq_sum ws 0, zero_add]
  exact sum_hiddenOf_split ws hparts

/-- **`hidden(v)` splits over the hidden list and the fields of an ADT value** whose hidden
    lists are pairwise distinct. -/
theorem Value.HiddenDistinct.hiddenOf_adt {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {ws : List Value}
    {ηs : List Lifetime} (h : (Value.adt T n cons αs? τs ws ηs).HiddenDistinct) :
    (Value.adt T n cons αs? τs ws ηs).hiddenOf = (ηs : Multiset Lifetime) + (ws.map Value.hiddenOf).sum := by
  have hparts : ∀ w ∈ ws, w.hiddenAdt.val = w.hiddenAdtM := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact (h.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))).hiddenAdt_val
  rw [Value.hiddenOf, h.hiddenAdt_val]
  simp only [Value.hiddenAdtM, Value.retained]
  rw [foldl_retained_eq_sum ws 0, zero_add, ← sum_hiddenOf_split ws hparts, add_right_comm]
  exact add_comm _ _

/-- A value without ADT hidden lifetimes has (trivially) pairwise-distinct hidden lists. -/
theorem Value.HiddenDistinct.of_hiddenAdt_eq_empty {v : Value} (h : v.hiddenAdt = ∅) :
    v.HiddenDistinct := by
  have hzero : v.hiddenAdtM = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
    have hx' := (Value.mem_hiddenAdtM v).mp hx
    rw [h] at hx'
    exact Finset.notMem_empty x hx'
  simp only [Value.HiddenDistinct, hzero, Multiset.nodup_zero]

/-- `hidden(tuple(v⃗))` as a budget: the sum of the components' roots. -/
theorem Value.HiddenDistinct.hiddenOf_tuple_budget {ws : List Value}
    (h : (Value.tuple ws).HiddenDistinct) :
    ((Value.tuple ws).hiddenOf : LftMultiset) =
      LftMultiset.sum (ws.map fun w => (w.hiddenOf : LftMultiset)) := by
  rw [h.hiddenOf_tuple]
  simp only [LftMultiset.ofMultiset, LftMultiset.sum, List.map_map]
  congr 1
  funext γ
  rw [count_list_sum]
  simp [Function.comp_def]

/-! ### Transport of the hidden lists along subtyping, writes and environments -/

/-- **LLBCα value subtyping keeps the ADT hidden lists**: the hidden lists of `v'` are those of
    `v` (as a multiset). -/
theorem Subtype.hiddenAdtM_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : v'.hiddenAdtM = v.hiddenAdtM := by
  apply Subtype.rec (t := h)
    (motive := fun _ _ v v' _ => v'.hiddenAdtM = v.hiddenAdtM)
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₁.trans ih₀
  case refl =>
    intros
    subst_vars
    rfl
  case literalValue | deadMutBorrow | shrBorrow | deadShrBorrow | mutLoan |
    cyclicMutLoan | resBorrow | cyclicResBorrow | activatedResBorrowRight | fnPtr |
    botBotEmpty | symbolicElim | symbolicSubtype | activatedResLoanRight =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow | resLoan | box |
    botBotValue | ifThenElse | fakeMutLoanDeadLeft | activatedResBorrowLeft | shrLoanDeadLeft |
    bot | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight | activatedResLoan |
    activatedResLoanLeft | ghost | cyclicMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
    assumption
  case virtualMutLoanDeadLeft =>
    intros
    subst_vars
    rename_i vl _ hlen _ _ ih
    have hchain : ∀ k (hk : k < vl.length),
        vl[k].hiddenAdtM = (vl[0]'(by omega)).hiddenAdtM := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
          intro hk
          rw [ih k (by omega)]
          exact ihk (by omega)
    simp only [Value.hiddenAdtM]
    exact hchain _ (by omega)
  case tuple =>
    intros
    subst_vars
    rename_i hlen _ ih
    simp only [Value.hiddenAdtM]
    congr 1
    refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
    simp only [List.getElem_map]
    exact ih i (by simpa using h₂)
  case adt =>
    intros
    subst_vars
    rename_i hlen _ _ ih
    simp only [Value.hiddenAdtM]
    congr 2
    refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
    simp only [List.getElem_map]
    exact ih i (by simpa using h₂)

/-- A subtyped-value sequence keeps the ADT hidden lists. -/
theorem subtypedValSequence.hiddenAdtM_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v_f) : v_f.hiddenAdtM = v.hiddenAdtM := by
  induction τs generalizing v Λ with
  | nil => subst h; rfl
  | cons τ τs ih =>
      obtain ⟨v', hsub, _, _, hrest⟩ := h
      exact (ih hrest).trans hsub.hiddenAdtM_eq

private theorem sum_map_set_add {α : Type} (f : α → Multiset Lifetime) :
    ∀ (l : List α) (i : Nat) (a b : α), l[i]? = some a →
      ((l.set i b).map f).sum + f a = (l.map f).sum + f b
  | [], i, a, b, h => by simp at h
  | x :: l, 0, a, b, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      refine Multiset.ext.mpr fun y => ?_
      simp only [Multiset.count_add]
      omega
  | x :: l, i + 1, a, b, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, add_assoc]
      rw [sum_map_set_add f l i a b h]

/-- **A write moves the hidden lists**: the target gains those of the written value and loses
    those of the replaced one. -/
theorem Write.hiddenAdtM_add {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) :
    target.hiddenAdtM + old.hiddenAdtM = source.hiddenAdtM + new.hiddenAdtM := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact add_comm _ _
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | ghost hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.hiddenAdtM] using ih (hread.after_child rfl)
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      have hs := sum_map_set_add (fun w : Value => w.hiddenAdtM) vs i v_i v_i' hget
      simp only [Value.hiddenAdtM]
      refine Multiset.ext.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) hb
      have h2 := congrArg (Multiset.count x) hs
      simp only [Multiset.count_add] at h1 h2 ⊢
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs f projs Pi hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      have hs := sum_map_set_add (fun w : Value => w.hiddenAdtM) υs f υ_f υ' hget
      simp only [Value.hiddenAdtM]
      refine Multiset.ext.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) hb
      have h2 := congrArg (Multiset.count x) hs
      simp only [Multiset.count_add] at h1 h2 ⊢
      omega

/-- **A write moves the retained lists**: the target gains those of the written value and
    loses those of the replaced one. -/
theorem Write.retained_add {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) :
    target.retained + old.retained = source.retained + new.retained := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact add_comm _ _
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.retained] using ih (hread.after_child rfl)
  | activatedResLoan hv hP hout hinner ih
  | ghost hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl)
      simp only [Value.retained]
      refine Multiset.ext.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) hb
      simp only [Multiset.count_add] at h1 ⊢
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      have hs := sum_map_set_add Value.retained vs i v_i v_i' hget
      simp only [Value.retained]
      rw [foldl_retained_eq_sum, foldl_retained_eq_sum, zero_add, zero_add]
      refine Multiset.ext.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) hb
      have h2 := congrArg (Multiset.count x) hs
      simp only [Multiset.count_add] at h1 h2 ⊢
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs f projs Pi hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      have hs := sum_map_set_add Value.retained υs f υ_f υ' hget
      simp only [Value.retained]
      rw [foldl_retained_eq_sum, foldl_retained_eq_sum, zero_add, zero_add]
      refine Multiset.ext.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) hb
      have h2 := congrArg (Multiset.count x) hs
      simp only [Multiset.count_add] at h1 h2 ⊢
      omega

/-- **Exact growth of the hidden lifetimes along a write** (P3, the `hgrow` hypothesis of the
    growth write-backs `HasTypeY.write_back_grow` / `ForgettableU.write_back_grow`): when the
    source and the target have pairwise-distinct hidden lists (so `hidden(·)` is the additive
    `hidden_adt_M(·) ⊎ retained(·)`) and the written value has at least the hidden lifetimes of
    the replaced one, the target gains exactly what the write adds. -/
theorem Write.hiddenOf_grow_exact {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hs : source.HiddenDistinct) (ht : target.HiddenDistinct)
    (hle : old.hiddenOf ≤ new.hiddenOf) :
    target.hiddenOf = source.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  have ho : old.HiddenDistinct := hs.read hread
  have hn : new.HiddenDistinct := ht.read hwrite.readback
  have hadd : target.hiddenOf + old.hiddenOf = source.hiddenOf + new.hiddenOf := by
    simp only [Value.hiddenOf, ht.hiddenAdt_val, ho.hiddenAdt_val, hs.hiddenAdt_val,
      hn.hiddenAdt_val]
    have h1 := hwrite.hiddenAdtM_add hread
    have h2 := hwrite.retained_add hread
    refine Multiset.ext.mpr fun x => ?_
    have c1 := congrArg (Multiset.count x) h1
    have c2 := congrArg (Multiset.count x) h2
    simp only [Multiset.count_add] at c1 c2 ⊢
    omega
  refine Multiset.ext.mpr fun x => ?_
  have c := congrArg (Multiset.count x) hadd
  have cle := Multiset.count_le_of_le x hle
  simp only [Multiset.count_add, Multiset.count_sub] at c ⊢
  omega

/-- `Write.hiddenOf_grow_exact` at every node of the write path: the `hgrow` hypothesis of
    `HasTypeY.write_back_grow` / `ForgettableU.write_back_grow`, with
    `S = hidden(new) ∖ hidden(old)`. -/
theorem Write.hiddenOf_grow_path {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hs : source.HiddenDistinct) (ht : target.HiddenDistinct)
    (hle : old.hiddenOf ≤ new.hiddenOf) :
    ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  intro Q c R c' hrc hQR hwc
  subst hQR
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hwrite
  have hc : v₁ = c := hr₁.det hrc
  subst hc
  have hc' : v₁' = c' := hw₁.det hwc
  subst hc'
  obtain ⟨w, hrw, hrold⟩ := Read.split hread
  have hw : w = v₁ := hrw.det hr₁
  subst hw
  exact hwc.hiddenOf_grow_exact hrold (hs.read hr₁) (ht.read hw₀.readback) hle

/-- The multiset sum of the ADT hidden lists of the values of `Ω`. -/
def Env.hiddenAdtM (Ω : Env) : Multiset Lifetime :=
  (Ω.bindings.map fun bv => bv.2.hiddenAdtM).sum

private theorem mem_foldl_union_iff {α : Type} (f : α → Finset Lifetime) {x : Lifetime} :
    ∀ (l : List α) (s : Finset Lifetime),
      x ∈ l.foldl (fun acc a => acc ∪ f a) s ↔ x ∈ s ∨ ∃ a ∈ l, x ∈ f a
  | [], s => by simp
  | a :: l, s => by
      rw [List.foldl_cons, mem_foldl_union_iff f l, Finset.mem_union]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- The support of `Env.hiddenAdtM Ω` is `hidden_adt(Ω)`. -/
theorem Env.mem_hiddenAdtM {Ω : Env} {x : Lifetime} : x ∈ Ω.hiddenAdtM ↔ x ∈ Ω.hiddenAdt := by
  unfold Env.hiddenAdtM Env.hiddenAdt
  rw [mem_list_sum, mem_foldl_union_iff]
  simp only [Finset.notMem_empty, false_or, List.mem_map]
  constructor
  · rintro ⟨_, ⟨bv, hbv, rfl⟩, hx⟩
    exact ⟨bv, hbv, (Value.mem_hiddenAdtM _).mp hx⟩
  · rintro ⟨bv, hbv, hx⟩
    exact ⟨_, ⟨bv, hbv, rfl⟩, (Value.mem_hiddenAdtM _).mpr hx⟩

/-- A value read from `Ω` has at most the hidden lists of `Ω`. -/
theorem EnvRead.hiddenAdtM_le {Ω : Env} {π : Path} {w : Value} (h : EnvRead Ω π w) :
    w.hiddenAdtM ≤ Ω.hiddenAdtM := by
  obtain ⟨hlook, hr⟩ := h
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
  exact hr.hiddenAdtM_le.trans (le_list_sum (List.mem_map_of_mem (f := fun bv : Binder × Value =>
    bv.2.hiddenAdtM) hb))

/-- **An environment write moves the hidden lists** (`Write.hiddenAdtM_add`). -/
theorem EnvWrite.hiddenAdtM_add {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    Ω'.hiddenAdtM + old.hiddenAdtM = Ω.hiddenAdtM + new.hiddenAdtM := by
  obtain ⟨hlook, hwrite, rfl⟩ := hw
  rename_i v v'
  obtain ⟨hlook', hread⟩ := hr
  rw [hlook] at hlook'
  obtain rfl := Option.some.inj hlook'
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hlook
  obtain ⟨b, w⟩ := p
  simp only at hpv
  subst hpv
  have hb := hwrite.hiddenAdtM_add hread
  have hs := sum_map_set_add (fun bv : Binder × Value => bv.2.hiddenAdtM) Ω.bindings π.pos
    (b, w) (b, v') hp
  unfold Env.hiddenAdtM
  rw [Env.bindings_update Ω π.pos v' hp]
  refine Multiset.ext.mpr fun x => ?_
  have h1 := congrArg (Multiset.count x) hb
  have h2 := congrArg (Multiset.count x) hs
  simp only [Multiset.count_add] at h1 h2 ⊢
  omega

/-- Pairwise-distinct hidden lists of `Ω` (read-path form) make the multiset sum of the hidden
    lists of `Ω` duplicate-free. -/
theorem Env.HiddenListsDistinct.nodup {Ω : Env} (h : Ω.HiddenListsDistinct) :
    Ω.hiddenAdtM.Nodup := by
  have hlook : ∀ i (hi : i < Ω.bindings.length), Ω.lookup i = some Ω.bindings[i].2 :=
    fun i hi => by simp only [Env.lookup, List.getElem?_eq_getElem hi, Option.map_some]
  apply nodup_list_sum
  · intro m hm
    obtain ⟨bv, hbv, rfl⟩ := List.mem_map.mp hm
    exact h.of_mem hbv
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map]
    rw [Multiset.disjoint_left]
    intro x hxi hxj
    have hi' : i < Ω.bindings.length := by simpa using hi
    have hj' : j < Ω.bindings.length := by simpa using hj
    obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hm⟩ :=
      Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxi)
    obtain ⟨P', T', n', cons', αs'?, τs', vs', ηs', hr', hm'⟩ :=
      Value.exists_read_adt_of_mem_hiddenAdt _ ((Value.mem_hiddenAdtM _).mp hxj)
    exact Finset.disjoint_left.mp
      (h.2 ⟨i, P⟩ ⟨j, P'⟩ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
        (.base (hlook i hi') hr) (.base (hlook j hj') hr')
        (fun heq => Nat.ne_of_lt hij (by simp only [Path.mk.injEq] at heq; exact heq.1)))
      (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hm')

/-- **Freshness after a write under pairwise-distinct hidden lists**: an ADT hidden lifetime
    of the replaced value that the written value does not carry is gone from the target
    environment. -/
theorem EnvWrite.notMem_hiddenAdt_of_replaced {Ω Ω' : Env} {π : Path} {old new : Value}
    (hdist : Ω.HiddenListsDistinct) (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    {x : Lifetime} (hold : x ∈ old.hiddenAdt) (hnew : x ∉ new.hiddenAdt) :
    x ∉ Ω'.hiddenAdt := by
  intro hx
  have hcount := congrArg (Multiset.count x) (hw.hiddenAdtM_add hr)
  have h1 : 1 ≤ Ω'.hiddenAdtM.count x :=
    Multiset.one_le_count_iff_mem.mpr (Env.mem_hiddenAdtM.mpr hx)
  have h2 : 1 ≤ old.hiddenAdtM.count x :=
    Multiset.one_le_count_iff_mem.mpr ((Value.mem_hiddenAdtM old).mpr hold)
  have h3 : new.hiddenAdtM.count x = 0 :=
    Multiset.count_eq_zero.mpr (fun hm => hnew ((Value.mem_hiddenAdtM new).mp hm))
  have h4 : Ω.hiddenAdtM.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hdist.nodup x
  simp only [Multiset.count_add] at hcount
  omega


end BorrowCheck.LLBCA

end
