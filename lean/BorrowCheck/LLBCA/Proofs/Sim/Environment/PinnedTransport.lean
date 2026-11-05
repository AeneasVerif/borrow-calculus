module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

@[expose] public section

/-! # Transport of the self-referential invariants

`hidden_pinned`, `pinned_links` and `frozen_kill_steps` (`doc/Proofs/llbca.typ`,
§ Self-referential values) only read the pinned mutable borrows, the mutable loans and the
mutable borrows of an environment, the visibility and the frame of their paths, and the
initial lifetimes of the named bindings. This module proves the facts about visible paths
(`Value.VisibleAlong`) that the steps moving values need, and a generic transport
(`Env.selfrefFields_transport`): the three invariants survive any change of the environment
that keeps the hidden lifetimes and relates the reads of these values by paths, preserving
their content and the premise of `frozen_kill_steps`. -/

namespace BorrowCheck.LLBCA

/-! ### Visible paths in a value -/

/-- The child value that `toBC` converts at the path element `e`, if any: the step
    `Value.VisibleAlong` enters. -/
def Value.visibleChildAt : Value → PathElem → Option Value
  | .tuple vs, .field i => vs[i]?
  | .mutBorrow _ _ _ _ _ v, .deref => some v
  | .fakeMutLoan _ v, .loan => some v
  | .shrLoan _ _ _ v, .loan => some v
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan => some v
  | .box v, .deref => some v
  | .adt _ _ true _ _ vs _ _ _, .field i => vs[i]?
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | _, _ => none

theorem Value.visibleAlong_nil (v : Value) : v.VisibleAlong [] := by
  simp [Value.VisibleAlong]

theorem Value.visibleAlong_cons {v : Value} {e : PathElem} {P : PathElems} :
    v.VisibleAlong (e :: P) ↔ ∃ c, v.visibleChildAt e = some c ∧ c.VisibleAlong P := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | mutBorrow =>
      cases e with
      | deref => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | fakeMutLoan =>
      cases e with
      | loan => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | shrLoan =>
      cases e with
      | loan => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.VisibleAlong, Value.visibleChildAt]
          | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
      | false => simp [Value.VisibleAlong, Value.visibleChildAt]
  | box =>
      cases e with
      | deref => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i => simp [Value.VisibleAlong, Value.visibleChildAt]
          | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
      | false => simp [Value.VisibleAlong, Value.visibleChildAt]
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | _ => simp [Value.VisibleAlong, Value.visibleChildAt]

theorem Value.childAt_of_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.childAt e = some c := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan =>
      cases e with
      | loan => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simpa [Value.visibleChildAt, Value.childAt] using h
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i => simpa [Value.visibleChildAt, Value.childAt] using h
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- Visibility along `P ++ Q` splits at the value read at `P`. -/
theorem Read.visibleAlong_append {v r : Value} {P : PathElems} (h : Read v P r)
    (Q : PathElems) : v.VisibleAlong (P ++ Q) ↔ v.VisibleAlong P ∧ r.VisibleAlong Q := by
  induction P generalizing v with
  | nil =>
      have he := Read.det h (.base rfl rfl)
      subst he
      simp [Value.visibleAlong_nil]
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      have hvc : ∀ c', v.visibleChildAt e = some c' → c' = c := fun c' h' =>
        Option.some.inj ((Value.childAt_of_visibleChildAt h').symm.trans hc)
      simp only [List.cons_append, Value.visibleAlong_cons]
      constructor
      · rintro ⟨c', hc', hv⟩
        obtain rfl := hvc c' hc'
        exact ⟨⟨c', hc', ((ih hcr).mp hv).1⟩, ((ih hcr).mp hv).2⟩
      · rintro ⟨⟨c', hc', hv⟩, hr⟩
        obtain rfl := hvc c' hc'
        exact ⟨c', hc', (ih hcr).mpr ⟨hv, hr⟩⟩

theorem Values.initLfts_subset_of_getElem? {vs : List Value} {i : Nat} {c : Value}
    (h : vs[i]? = some c) : c.initLfts ⊆ Values.initLfts vs := by
  induction vs generalizing i with
  | nil => simp at h
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp only [Values.initLfts]
          exact Finset.subset_union_left
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          simp only [Values.initLfts]
          exact (ih h).trans Finset.subset_union_right

theorem Value.initLfts_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : c.initLfts ⊆ v.initLfts := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simpa [Value.initLfts] using Values.initLfts_subset_of_getElem? h
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.initLfts]
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.initLfts]
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.initLfts]
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              intro x hx
              simp [Value.initLfts, hx]
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.initLfts]
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simpa [Value.initLfts] using Values.initLfts_subset_of_getElem? h
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.initLfts]
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- The initial lifetimes of a value read along a visible path are initial lifetimes of the
    root. -/
theorem Read.initLfts_subset {v r : Value} {P : PathElems} (h : Read v P r)
    (hv : v.VisibleAlong P) : r.initLfts ⊆ v.initLfts := by
  induction P generalizing v with
  | nil =>
      have he := Read.det h (.base rfl rfl)
      subst he
      exact Finset.Subset.refl _
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hv
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact (ih hcr hv').trans (Value.initLfts_visibleChildAt hc')

/-- A mutable borrow read along a visible path has its initial lifetime among the initial
    lifetimes of the root. -/
theorem Read.mutBorrow_initLft {v : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (h : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hv : v.VisibleAlong P) :
    α₀ ∈ v.initLfts :=
  h.initLfts_subset hv (by simp [Value.initLfts])

theorem Value.visibleChildAt_eraseCyclicSets (v : Value) (e : PathElem) :
    v.eraseCyclicSets.visibleChildAt e = (v.visibleChildAt e).map Value.eraseCyclicSets := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp [Value.eraseCyclicSets, Value.visibleChildAt, Values.eraseCyclicSets_eq_map]
      | _ => simp [Value.eraseCyclicSets, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp [Value.eraseCyclicSets, Value.visibleChildAt, Values.eraseCyclicSets_eq_map]
          | _ => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | false => simp [Value.eraseCyclicSets, Value.visibleChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.eraseCyclicSets, Value.visibleChildAt]
          | _ => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | false => simp [Value.eraseCyclicSets, Value.visibleChildAt]
  | mutBorrow | fakeMutLoan | shrLoan =>
      cases e with
      | deref => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | loan => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | _ => simp [Value.eraseCyclicSets, Value.visibleChildAt]
  | box | ifThenElse =>
      cases e with
      | deref => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | ifThenElse => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | _ => simp [Value.eraseCyclicSets, Value.visibleChildAt]
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseCyclicSets, Value.visibleChildAt]
      | some u => simp [Value.eraseCyclicSets, Value.visibleChildAt]
  | _ => simp [Value.eraseCyclicSets, Value.visibleChildAt]

theorem Value.visibleAlong_eraseCyclicSets (v : Value) (P : PathElems) :
    v.eraseCyclicSets.VisibleAlong P ↔ v.VisibleAlong P := by
  induction P generalizing v with
  | nil => simp [Value.visibleAlong_nil]
  | cons e P ih =>
      simp only [Value.visibleAlong_cons, Value.visibleChildAt_eraseCyclicSets,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨c, ⟨u, hu, rfl⟩, hv⟩
        exact ⟨u, hu, (ih u).mp hv⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u.eraseCyclicSets, ⟨u, hu, rfl⟩, (ih u).mpr hv⟩

/-- A mutable place reached through constructor applications and without virtual bottoms is
    visible from its root. -/
theorem MutRead.visibleAlong {v r : Value} {P : PathElems} (h : MutRead v P r)
    (hu : v.UnfoldedPath P) (hbot : PathElem.bot ∉ P) : v.VisibleAlong P := by
  induction h with
  | base hP hv =>
      subst hP
      exact Value.visibleAlong_nil _
  | derefBox hv hP hi ih =>
      subst hv hP
      have hu' := hu.tail rfl
      exact Value.visibleAlong_cons.mpr ⟨_, by simp [Value.visibleChildAt],
        ih hu' (fun hm => hbot (List.mem_cons_of_mem _ hm))⟩
  | derefMutBorrow hv hP hi ih =>
      subst hv hP
      have hu' := hu.tail rfl
      exact Value.visibleAlong_cons.mpr ⟨_, by simp [Value.visibleChildAt],
        ih hu' (fun hm => hbot (List.mem_cons_of_mem _ hm))⟩
  | fakeMutLoan hv hP hi ih =>
      subst hv hP
      have hu' := hu.tail rfl
      exact Value.visibleAlong_cons.mpr ⟨_, by simp [Value.visibleChildAt],
        ih hu' (fun hm => hbot (List.mem_cons_of_mem _ hm))⟩
  | resLoan hv hP hi ih =>
      subst hv hP
      have hu' := hu.tail rfl
      exact Value.visibleAlong_cons.mpr ⟨_, by simp [Value.visibleChildAt],
        ih hu' (fun hm => hbot (List.mem_cons_of_mem _ hm))⟩
  | virtualBottom hv hP hi ih =>
      subst hP
      exact absurd List.mem_cons_self hbot
  | fieldTuple hv hg hP hi ih =>
      subst hv hP
      have hu' := hu.tail (by simpa [Value.childAt] using hg)
      exact Value.visibleAlong_cons.mpr ⟨_, by simpa [Value.visibleChildAt] using hg,
        ih hu' (fun hm => hbot (List.mem_cons_of_mem _ hm))⟩
  | @fieldAdt v₀ v_i v' T n cons αs τs vs i P₀ Q ηs ζ φ hv hg hP hi ih =>
      subst hv hP
      have hchild : (Value.adt T n cons αs τs vs ηs ζ φ).childAt (.field i) = some v_i := hg
      have hcons : cons = true := by
        cases hu with
        | nil hPi => simp at hPi
        | step hPi _ hc _ =>
            injection hPi with he
            exact hc rfl he.symm
      have hu' := hu.tail hchild
      subst hcons
      exact Value.visibleAlong_cons.mpr ⟨_, hg,
        ih hu' (fun hm => hbot (List.mem_cons_of_mem _ hm))⟩

/-- A write at `P` keeps the visibility of every path that does not strictly extend `P`: the
    values above the written position keep their constructors. -/
theorem Write.visibleAlong_iff {v nv out : Value} {P : PathElems} (h : Write v P nv out)
    (Q : PathElems) (hQ : ∀ e S, Q ≠ P ++ e :: S) :
    out.VisibleAlong Q ↔ v.VisibleAlong Q := by
  induction h generalizing Q with
  | base hP hout =>
      subst hP
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e S => exact absurd rfl (hQ e S)
  | var hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | derefBox hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases e with
          | deref =>
              simp only [Value.visibleAlong_cons, Value.visibleChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | _ => simp [Value.VisibleAlong]
  | derefMutBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases e with
          | deref =>
              simp only [Value.visibleAlong_cons, Value.visibleChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | _ => simp [Value.VisibleAlong]
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | pinnedMutBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | virtualMutLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | fakeMutLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases e with
          | loan =>
              simp only [Value.visibleAlong_cons, Value.visibleChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | _ => simp [Value.VisibleAlong]
  | bot hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | shrLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases e with
          | loan =>
              simp only [Value.visibleAlong_cons, Value.visibleChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | _ => simp [Value.VisibleAlong]
  | activatedResBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | @resLoan v₀ nv₀ out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs P₀ Pi hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.visibleAlong_cons, Value.visibleChildAt, Option.some.injEq,
                    exists_eq_left']
                  exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              | _ => simp [Value.VisibleAlong]
          | false => simp [Value.VisibleAlong]
  | activatedResLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | cyclicResLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q => simp [Value.VisibleAlong]
  | @fieldTuple v₀ nv₀ out₀ v_i v_i' vs i P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : i = j
              · subst hj
                simp only [Value.visibleAlong_cons, Value.visibleChildAt,
                  List.getElem?_set_self hlt, hg, Option.some.injEq, exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.visibleAlong_cons, Value.visibleChildAt, List.getElem?_set_ne hj]
          | _ => simp [Value.VisibleAlong]
  | @fieldAdt v₀ nv₀ out₀ υ_f υ' T n cons αs τs υs ηs ζ φ f P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases cons with
          | true =>
              cases e with
              | field j =>
                  by_cases hj : f = j
                  · subst hj
                    simp only [Value.visibleAlong_cons, Value.visibleChildAt,
                      List.getElem?_set_self hlt, hg, Option.some.injEq, exists_eq_left']
                    exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
                  · simp [Value.visibleAlong_cons, Value.visibleChildAt,
                      List.getElem?_set_ne hj]
              | _ => simp [Value.VisibleAlong]
          | false => simp [Value.VisibleAlong]
  | ifThenElse hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlong_nil]
      | cons e Q =>
          cases e with
          | ifThenElse =>
              simp only [Value.visibleAlong_cons, Value.visibleChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | _ => simp [Value.VisibleAlong]

/-! ### Visible paths in an environment -/

theorem Env.visiblePath_consAnon_succ {w : Value} {Ω : Env} {k : Nat} {P : PathElems} :
    (Env.consAnon w Ω).VisiblePath ⟨k + 1, P⟩ ↔ Ω.VisiblePath ⟨k, P⟩ := by
  simp [Env.VisiblePath, Env.bindings_consAnon]

theorem Env.not_visiblePath_consAnon_zero {w : Value} {Ω : Env} {P : PathElems} :
    ¬ (Env.consAnon w Ω).VisiblePath ⟨0, P⟩ := by
  simp [Env.VisiblePath, Env.bindings_consAnon]

theorem Env.outsideCurFrame_consAnon_succ {w : Value} {Ω : Env} {k : Nat} {P : PathElems} :
    (Env.consAnon w Ω).OutsideCurFrame ⟨k + 1, P⟩ ↔ Ω.OutsideCurFrame ⟨k, P⟩ := by
  simp [Env.OutsideCurFrame, Env.curFrame_consAnon, Env.bindings_consAnon]

theorem Env.not_outsideCurFrame_consAnon_zero {w : Value} {Ω : Env} {P : PathElems} :
    ¬ (Env.consAnon w Ω).OutsideCurFrame ⟨0, P⟩ := by
  simp [Env.OutsideCurFrame, Env.curFrame_consAnon, Env.bindings_consAnon]

/-- A write strictly below a folded value not hiding `α₀` keeps it so, and keeps the
    visibility of the paths of its fields that do not strictly extend the write path. -/
theorem Write.foldedNotHiding_iff {old nv r : Value} {e₀ : PathElem} {S₀ : PathElems} {k : Nat}
    {S : PathElems} {α₀ : Lifetime} (h : Write old (e₀ :: S₀) nv r)
    (hext : e₀ = .field k → ∀ (e : PathElem) (T : PathElems), S ≠ S₀ ++ e :: T) :
    (∃ Tau n αs τs υs ηs ζ φ υ, r = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∉ ηs ∧
        υs[k]? = some υ ∧ υ.VisibleAlong S) ↔
      (∃ Tau n αs τs υs ηs ζ φ υ, old = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∉ ηs ∧
        υs[k]? = some υ ∧ υ.VisibleAlong S) := by
  cases h with
  | base hP => cases hP
  | @fieldAdt v v_n out υ_f υ' Tau n cons αs τs υs ηs ζ φ f projs Pi hv hf hP hout hw =>
      subst hv hout
      simp only [List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      by_cases hk : k = f
      · subst hk
        have hvis := hw.visibleAlong_iff S (hext rfl)
        constructor
        · rintro ⟨_, _, _, _, _, _, _, _, υ, he, hη, hυ, hvυ⟩
          cases he
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hυ
          cases hυ
          exact ⟨_, _, _, _, _, _, _, _, υ_f, rfl, hη, hf, hvis.mp hvυ⟩
        · rintro ⟨_, _, _, _, _, _, _, _, υ, he, hη, hυ, hvυ⟩
          cases he
          rw [hf] at hυ
          cases hυ
          exact ⟨_, _, _, _, _, _, _, _, υ', rfl, hη,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1, hvis.mpr hvυ⟩
      · constructor
        · rintro ⟨_, _, _, _, _, _, _, _, υ, he, hη, hυ, hvυ⟩
          cases he
          rw [List.getElem?_set_ne (Ne.symm hk)] at hυ
          exact ⟨_, _, _, _, _, _, _, _, υ, rfl, hη, hυ, hvυ⟩
        · rintro ⟨_, _, _, _, _, _, _, _, υ, he, hη, hυ, hvυ⟩
          cases he
          exact ⟨_, _, _, _, _, _, _, _, υ, rfl, hη,
            by rw [List.getElem?_set_ne (Ne.symm hk)]; exact hυ, hvυ⟩
  | _ => simp_all

/-- `inside_folded_no_hidden` is unchanged by a write at `π` on the paths that do not strictly
    extend `π`. -/
theorem EnvWrite.insideFoldedNotHiding_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) {α₀ : Lifetime} :
    Ω'.InsideFoldedNotHiding q α₀ ↔ Ω.InsideFoldedNotHiding q α₀ := by
  have hext : ∀ (Q : PathElems) (k : Nat) (S : PathElems) (s₀ : PathElem) (S'' : PathElems),
      q.projs = Q ++ .field k :: S → π = (⟨q.pos, Q⟩ : Path) ++ (s₀ :: S'') →
      s₀ = .field k → ∀ (e : PathElem) (T : PathElems), S ≠ S'' ++ e :: T := by
    intro Q k S s₀ S'' hQ hπ hs e T hS
    apply hq e T
    subst hs hS
    obtain ⟨qp, qP⟩ := q
    simp only at hQ
    subst hQ hπ
    change (⟨qp, Q ++ PathElem.field k :: (S'' ++ e :: T)⟩ : Path) =
      ⟨qp, (Q ++ PathElem.field k :: S'') ++ e :: T⟩
    simp
  constructor
  · rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hr, hη, hυ, hvυ⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    rcases EnvWrite.read_cases hw hr with ⟨-, hr₀⟩ | ⟨S', hρ, -⟩ |
        ⟨S', hπ, hne, old, hold, hW⟩
    · exact ⟨⟨q.pos, Q⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hQ, hr₀, hη, hυ, hvυ⟩
    · obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hQ hρ
      exact absurd he (hq e' S'')
    · cases S' with
      | nil => exact absurd rfl hne
      | cons s₀ S'' =>
          obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', υ', rfl, hη', hυ', hvυ'⟩ :=
            (Write.foldedNotHiding_iff hW (hext Q k S s₀ S'' hQ hπ)).mp
              ⟨T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hη, hυ, hvυ⟩
          exact ⟨⟨q.pos, Q⟩, k, S, T', n', αs', τs', υs', ηs', ζ', φ', υ', rfl, hQ, hold, hη', hυ', hvυ'⟩
  · rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hr, hη, hυ, hvυ⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    by_cases h1 : π.IsPrefix ⟨q.pos, Q⟩
    · obtain ⟨hp1, R, hR⟩ := h1
      have hρ : (⟨q.pos, Q⟩ : Path) = π ++ R := by
        obtain ⟨πp, πP⟩ := π
        simp only at hp1 hR
        subst hp1 hR
        rfl
      obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hQ hρ
      exact absurd he (hq e' S'')
    · by_cases h2 : (⟨q.pos, Q⟩ : Path).IsPrefix π
      · obtain ⟨hp2, R, hR⟩ := h2
        have hπeq : π = (⟨q.pos, Q⟩ : Path) ++ R := by
          obtain ⟨πp, πP⟩ := π
          simp only at hp2 hR
          subst hp2 hR
          rfl
        cases R with
        | nil => exact absurd ⟨hπeq ▸ rfl, by rw [hπeq]; simp⟩ h1
        | cons r₀ R' =>
            rw [hπeq] at hw
            obtain ⟨v₁, v₁', hr₁, hW, hw₀⟩ := EnvWrite.split hw
            have he := EnvRead.det hr₁ hr
            subst he
            obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', υ', hv', hη', hυ', hvυ'⟩ :=
              (Write.foldedNotHiding_iff hW (hext Q k S r₀ R' hQ hπeq)).mpr
                ⟨T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hη, hυ, hvυ⟩
            subst hv'
            exact ⟨⟨q.pos, Q⟩, k, S, T', n', αs', τs', υs', ηs', ζ', φ', υ', rfl, hQ,
              EnvWrite.read_written hw₀, hη', hυ', hvυ'⟩
      · exact ⟨⟨q.pos, Q⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hQ,
          (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hr, hη, hυ, hvυ⟩

theorem Env.insideFoldedNotHiding_consAnon_succ {v : Value} {Ω : Env} {k : Nat}
    {P : PathElems} {α₀ : Lifetime} :
    (Env.consAnon v Ω).InsideFoldedNotHiding ⟨k + 1, P⟩ α₀ ↔
      Ω.InsideFoldedNotHiding ⟨k, P⟩ α₀ := by
  constructor
  · rintro ⟨ρ, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hr, hη, hυ, hvυ⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    exact ⟨⟨k, Q⟩, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hQ, consAnon_envRead_succ.mp hr,
      hη, hυ, hvυ⟩
  · rintro ⟨ρ, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hr, hη, hυ, hvυ⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst ρp
    exact ⟨⟨k + 1, Q⟩, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hQ, consAnon_envRead_succ.mpr hr,
      hη, hυ, hvυ⟩

/-- A folded ancestor without hidden lifetimes of a path into a value read at `π` (with the path
    read below `π`) is read below `π` too. -/
theorem Env.InsideFoldedNotHiding.of_inner {Ω Ω' : Env} {π' : Path} {v : Value} {P : PathElems}
    {k₀ : Nat} {α₀ : Lifetime}
    (hv : ∀ {Q : PathElems} {r : Value}, Read v Q r → EnvRead Ω' ⟨π'.pos, π'.projs ++ Q⟩ r)
    (h : Ω.InsideFoldedNotHiding ⟨k₀, P⟩ α₀)
    (hin : ∀ {Q : PathElems} {r : Value}, EnvRead Ω ⟨k₀, Q⟩ r → Q.IsPrefix P → Read v Q r) :
    Ω'.InsideFoldedNotHiding ⟨π'.pos, π'.projs ++ P⟩ α₀ := by
  obtain ⟨ρ, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hr, hη, hυ, hvυ⟩ := h
  obtain ⟨ρp, Q⟩ := ρ
  simp only at hpos hQ
  subst hpos
  have hrQ := hin hr ⟨_, hQ.symm⟩
  refine ⟨⟨π'.pos, π'.projs ++ Q⟩, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, ?_, hv hrQ, hη, hυ,
    hvυ⟩
  change π'.projs ++ P = (π'.projs ++ Q) ++ PathElem.field i :: S
  rw [hQ, List.append_assoc]

/-- A write keeps the visibility of every path that does not strictly extend the written
    one. -/
theorem EnvWrite.visiblePath_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path) (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Ω'.VisiblePath q ↔ Ω.VisiblePath q := by
  cases hw with
  | @base v v' hl hwrite hΩ =>
      subst hΩ
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, r⟩ := p
      change r = v at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r) := hp
      unfold Env.VisiblePath
      rw [Env.bindings_update Ω π.pos v' hget]
      by_cases hpos : π.pos = q.pos
      · rw [← hpos, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1, hget]
        have hQ : ∀ e S, q.projs ≠ π.projs ++ e :: S := by
          intro e S he
          apply hq e S
          obtain ⟨qp, qP⟩ := q
          obtain ⟨πp, πP⟩ := π
          simp only at hpos he
          subst hpos he
          rfl
        constructor
        · rintro ⟨x, u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨x, r, rfl, (hwrite.visibleAlong_iff q.projs hQ).mp hvis⟩
        · rintro ⟨x, u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨x, v', rfl, (hwrite.visibleAlong_iff q.projs hQ).mpr hvis⟩
      · rw [List.getElem?_set_ne hpos]

/-- The paths below the written one are visible exactly when the written path is, and the
    written value is visible along the rest. -/
theorem EnvWrite.visiblePath_append {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (S : PathElems) :
    Ω'.VisiblePath (π ++ S) ↔ Ω.VisiblePath π ∧ nv.VisibleAlong S := by
  have hπ := hw.visiblePath_iff π (fun e S he => by
    have h : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h)
  cases hw with
  | @base v v' hl hwrite hΩ =>
      subst hΩ
      have hread := hwrite.readback
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, r⟩ := p
      change r = v at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r) := hp
      have hget' : (Ω.update π.pos v').bindings[π.pos]? = some (b, v') := by
        rw [Env.bindings_update Ω π.pos v' hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      rw [← hπ]
      unfold Env.VisiblePath
      change (∃ x u, (Ω.update π.pos v').bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlong (π.projs ++ S)) ↔
        (∃ x u, (Ω.update π.pos v').bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlong π.projs) ∧ nv.VisibleAlong S
      rw [hget']
      constructor
      · rintro ⟨x, u, hu, hvis⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨x, v', rfl, ((hread.visibleAlong_append S).mp hvis).1⟩,
          ((hread.visibleAlong_append S).mp hvis).2⟩
      · rintro ⟨⟨x, u, hu, hvis⟩, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨x, v', rfl, (hread.visibleAlong_append S).mpr ⟨hvis, hS⟩⟩

/-- `hidden_pinned` makes the initial lifetime of a visible mutable borrow not hidden. -/
theorem Env.HiddenPinned.not_hidden_of_visible {Ω : Env} (hp : Ω.HiddenPinned) {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hv : Ω.VisiblePath π) :
    α₀ ∉ Ω.hidden := by
  intro hα
  obtain ⟨x, root, hget, hvis⟩ := hv
  cases hr with
  | @base root' hl hread =>
      have hroot : root' = root := by
        unfold Env.lookup at hl
        rw [hget] at hl
        exact (Option.some.inj hl).symm
      subst hroot
      have hmem := hp x root' (List.mem_of_getElem? hget)
      have hin := hread.mutBorrow_initLft hvis
      have : α₀ ∈ Ω.hidden.toFinset ∩ root'.initLfts :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hα, hin⟩
      rw [hmem] at this
      simp at this

/-- The premise of `frozen_kill_steps` holds at a mutable borrow whose initial lifetime is
    hidden: `hidden_pinned` makes its path invisible. -/
theorem Env.frozenKillPremise_of_hidden {Γ : BC.LftCtx} {Ω : Env} (hp : Ω.HiddenPinned)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα : α₀ ∈ Ω.hidden) :
    ¬ Ω.VisiblePath π ∧ (α₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen)) :=
  ⟨fun hv => hp.not_hidden_of_visible hr hv hα, Or.inl hα⟩

theorem Env.CyclicSetsEq.visiblePath_iff {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    (π : Path) : Ω.VisiblePath π ↔ Ω'.VisiblePath π := by
  have hb := congrArg (fun Ω₀ : Env => Ω₀.bindings[π.pos]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map] at hb
  have dir : ∀ {Ω₁ Ω₂ : Env},
      Ω₁.bindings[π.pos]?.map (fun p => (p.1, p.2.eraseCyclicSets)) =
        Ω₂.bindings[π.pos]?.map (fun p => (p.1, p.2.eraseCyclicSets)) →
      Ω₁.VisiblePath π → Ω₂.VisiblePath π := by
    intro Ω₁ Ω₂ he ⟨x, v, hv, hvis⟩
    rw [hv] at he
    obtain ⟨⟨b, u⟩, hu, hbu⟩ := Option.map_eq_some_iff.mp he.symm
    simp only [Prod.mk.injEq] at hbu
    obtain ⟨rfl, hvu⟩ := hbu
    refine ⟨x, u, hu, ?_⟩
    rw [← Value.visibleAlong_eraseCyclicSets, hvu, Value.visibleAlong_eraseCyclicSets]
    exact hvis
  exact ⟨dir hb, dir hb.symm⟩

theorem Env.CyclicSetsEq.outsideCurFrame_iff {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    (π : Path) : Ω.OutsideCurFrame π ↔ Ω'.OutsideCurFrame π := by
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  unfold Env.OutsideCurFrame
  rw [← hlen Ω, ← hlen Ω', heq]

theorem Env.visiblePath_consAnonList_add {vs : List Value} {Ω : Env} {k : Nat}
    {P : PathElems} :
    (Env.consAnonList vs Ω).VisiblePath ⟨k + vs.length, P⟩ ↔ Ω.VisiblePath ⟨k, P⟩ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [List.length_cons, ← Nat.add_assoc, Env.consAnonList_cons,
        Env.visiblePath_consAnon_succ, ih]

theorem Env.outsideCurFrame_consAnonList_add {vs : List Value} {Ω : Env} {k : Nat}
    {P : PathElems} :
    (Env.consAnonList vs Ω).OutsideCurFrame ⟨k + vs.length, P⟩ ↔ Ω.OutsideCurFrame ⟨k, P⟩ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [List.length_cons, ← Nat.add_assoc, Env.consAnonList_cons,
        Env.outsideCurFrame_consAnon_succ, ih]

theorem Env.not_visiblePath_consAnonList_lt {vs : List Value} {Ω : Env} {k : Nat}
    {P : PathElems} (hk : k < vs.length) :
    ¬ (Env.consAnonList vs Ω).VisiblePath ⟨k, P⟩ := by
  rintro ⟨x, v, hget, -⟩
  rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hk)] at hget
  simp at hget

theorem Env.not_outsideCurFrame_consAnonList_lt {vs : List Value} {Ω : Env} {k : Nat}
    {P : PathElems} (hk : k < vs.length) :
    ¬ (Env.consAnonList vs Ω).OutsideCurFrame ⟨k, P⟩ := by
  induction vs generalizing k with
  | nil => simp at hk
  | cons v vs ih =>
      cases k with
      | zero => exact Env.not_outsideCurFrame_consAnon_zero
      | succ k =>
          rw [Env.consAnonList_cons, Env.outsideCurFrame_consAnon_succ]
          exact ih (by simpa using hk)

/-! ### Generic transport -/

/-- **Transport of `pinned_links` and `frozen_kill_steps`, up to BC views.** Both survive a
    change of the environment that keeps the hidden lifetimes, finds every pinned mutable borrow
    of the new environment in the old one, finds every mutable loan of the old environment in
    the new one, and finds every mutable borrow subject to `frozen_kill_steps` in the new
    environment at a path of the old one where it was subject to it. The contents may differ, as
    long as their BC views agree: the links and the kill-steps only type them. -/
theorem Env.selfrefLinks_transport' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hpmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value}, EnvRead Ω' π' (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v_c) →
      ∃ π v_c₀, EnvRead Ω π (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v_c₀) ∧
        v_c.toBC = v_c₀.toBC)
    (hml : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value}, EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs) →
      ∃ π', EnvRead Ω' π' (.mutLoan vis ℓ α₀ α τ_f τs))
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      (α₀ ∈ Ω'.hidden ∨ (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen)) →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ (α₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen)) ∧
        (Ω.InsideFoldedHiding π α₀ → Ω'.InsideFoldedHiding π' α₀) ∧
        (Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π α₀))
    (h : Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    Env.PinnedLinks D Δ Γ Ω' ∧ Env.FrozenKillSteps D Δ Γ Ω' := by
  have hext : Γ.extend Ω'.hidden [] = Γ.extend Ω.hidden [] := BC.LftCtx.extend_nil_congr Γ hH
  have hty : ∀ {Γ₀ : BC.LftCtx} {v v₀ : Value} {τ : BC.Value}, v.toBC = v₀.toBC →
      HasType D Δ Γ₀ ∅ v₀ τ → HasType D Δ Γ₀ ∅ v τ := by
    intro Γ₀ v v₀ τ he ht
    unfold HasType at ht ⊢
    rw [he]
    exact ht
  refine ⟨?_, ?_⟩
  · intro π_b ℓ α₀ τ_p_0 τ_p τ_c v_c hr
    obtain ⟨π, v_c₀, hr₀, he⟩ := hpmb hr
    obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hs, ht⟩ := h.1 π ℓ α₀ τ_p_0 τ_p τ_c v_c₀ hr₀
    obtain ⟨π_l', hl'⟩ := hml hl
    rw [hext]
    exact ⟨π_l', vis, α_l, τ_f, τs, hl', hs, hty he ht⟩
  · rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
    obtain ⟨π, w₀, hr₀, he, hnv₀, hcond₀, hins, hnh⟩ := hmb hr hnv hcond
    rw [hext]
    obtain ⟨hn, hs⟩ := h.2 π ℓ α₀ α τ_p_0 τ_p w₀
      ⟨hr₀, hnv₀, hcond₀, hfold.imp_right fun hn' hi => hn' (hins hi)⟩
    exact ⟨fun hα => hty he (hn (hα.imp_right hnh)), fun hα => hty he (hs hα)⟩

/-- **Transport of `pinned_links` and `frozen_kill_steps`** with unchanged contents
    (`Env.selfrefLinks_transport'`). -/
theorem Env.selfrefLinks_transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hpmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value}, EnvRead Ω' π' (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v_c) →
      ∃ π, EnvRead Ω π (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v_c))
    (hml : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value}, EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs) →
      ∃ π', EnvRead Ω' π' (.mutLoan vis ℓ α₀ α τ_f τs))
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      (α₀ ∈ Ω'.hidden ∨ (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen)) →
      ∃ π, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π ∧
        (α₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen)) ∧
        (Ω.InsideFoldedHiding π α₀ → Ω'.InsideFoldedHiding π' α₀) ∧
        (Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π α₀))
    (h : Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    Env.PinnedLinks D Δ Γ Ω' ∧ Env.FrozenKillSteps D Δ Γ Ω' := by
  refine Env.selfrefLinks_transport' hH (fun hr => ?_) hml (fun hr hnv hcond => ?_) h
  · obtain ⟨π, hr₀⟩ := hpmb hr
    exact ⟨π, _, hr₀, rfl⟩
  · obtain ⟨π, hr₀, hnv₀, hcond₀, hins, hnh⟩ := hmb hr hnv hcond
    exact ⟨π, _, hr₀, rfl, hnv₀, hcond₀, hins, hnh⟩

/-- `hidden_pinned` survives a change of the environment that keeps the hidden lifetimes and
    whose named bindings are named bindings of the old environment up to initial lifetimes
    that are not hidden. -/
theorem Env.HiddenPinned.transport' {Ω Ω' : Env} (hp : Ω.HiddenPinned)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hnamed : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.bindings ∧
        ∀ a ∈ v'.initLfts, a ∈ v.initLfts ∨ a ∉ Ω.hidden) :
    Ω'.HiddenPinned := by
  intro x v' hm
  obtain ⟨v, hv, hsub⟩ := hnamed x v' hm
  have h := hp x v hv
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨haH, haI⟩ := Finset.mem_inter.mp ha
  have haH' : a ∈ Ω.hidden := (hH a).mp (List.mem_toFinset.mp haH)
  rcases hsub a haI with haI' | hn
  · have : a ∈ Ω.hidden.toFinset ∩ v.initLfts :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr haH', haI'⟩
    rw [h] at this
    simp at this
  · exact hn haH'

/-- `hidden_pinned` survives a change of the environment that keeps the hidden lifetimes and
    whose named bindings are named bindings of the old environment, up to their initial
    lifetimes. -/
theorem Env.HiddenPinned.transport {Ω Ω' : Env} (hp : Ω.HiddenPinned)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hnamed : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.bindings ∧ v'.initLfts ⊆ v.initLfts) :
    Ω'.HiddenPinned := by
  intro x v' hm
  obtain ⟨v, hv, hsub⟩ := hnamed x v' hm
  have h := hp x v hv
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨haH, haI⟩ := Finset.mem_inter.mp ha
  have : a ∈ Ω.hidden.toFinset ∩ v.initLfts :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp haH)),
      hsub haI⟩
  rw [h] at this
  simp at this

/-! ### Initial lifetimes under a write -/

/-- Visibility of a path below a read one splits at the read value. -/
theorem EnvRead.visiblePath_append {Ω : Env} {π : Path} {r : Value} (hr : EnvRead Ω π r)
    (S : PathElems) : Ω.VisiblePath (π ++ S) ↔ Ω.VisiblePath π ∧ r.VisibleAlong S := by
  cases hr with
  | @base root hl hread =>
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, r₀⟩ := p
      change r₀ = root at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r₀) := hp
      unfold Env.VisiblePath
      change (∃ x u, Ω.bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlong (π.projs ++ S)) ↔
        (∃ x u, Ω.bindings[π.pos]? = some (BC.Binder.named x, u) ∧ u.VisibleAlong π.projs) ∧
          r.VisibleAlong S
      rw [hget]
      constructor
      · rintro ⟨x, u, hu, hvis⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨x, r₀, rfl, ((hread.visibleAlong_append S).mp hvis).1⟩,
          ((hread.visibleAlong_append S).mp hvis).2⟩
      · rintro ⟨⟨x, u, hu, hvis⟩, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨x, r₀, rfl, (hread.visibleAlong_append S).mpr ⟨hvis, hS⟩⟩

/-- A visible path has no folded ancestor: the folded ancestors of a path below a visible path
    `π` lie inside the value at `π`, so they follow that value wherever it is read. -/
theorem Env.InsideFoldedHiding.of_visible_append {Ω Ω' : Env} {π π' : Path} {P : PathElems}
    {v : Value} {α₀ : Lifetime} (hvis : Ω.VisiblePath π) (hr : EnvRead Ω π v)
    (hmap : ∀ (Q : PathElems) (r : Value), Read v Q r →
      EnvRead Ω' ⟨π'.pos, π'.projs ++ Q⟩ r)
    (h : Ω.InsideFoldedHiding ⟨π.pos, π.projs ++ P⟩ α₀) :
    Ω'.InsideFoldedHiding ⟨π'.pos, π'.projs ++ P⟩ α₀ := by
  refine Env.InsideFoldedHiding.of_prefixReads
    (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) h
  have hinside : ∀ a', Q = π.projs ++ a' → P = a' ++ e :: S →
      ∃ Q' e' S', π'.projs ++ P = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs τs υs ηs ζ φ) := by
    intro a' hQ hP'
    subst hQ hP'
    obtain ⟨m, hm, hmr⟩ := EnvRead.split hrQ
    have he := EnvRead.det hm hr
    subst he
    exact ⟨π'.projs ++ a', e, S, by simp, hmap a' _ hmr⟩
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQ, hP'⟩ | ⟨c', hπ, hc⟩
  · exact hinside a' hQ hP'
  · cases c' with
    | nil =>
        simp only [List.append_nil, List.nil_append] at hπ hc
        exact hinside [] (by simp [hπ]) hc.symm
    | cons c₀ c'' =>
        exfalso
        have hπ' : π = (⟨π.pos, Q⟩ : Path) ++ (c₀ :: c'') := by
          obtain ⟨k, R⟩ := π
          simp only at hπ
          subst hπ
          rfl
        rw [hπ'] at hvis
        have h2 := ((EnvRead.visiblePath_append hrQ (c₀ :: c'')).mp hvis).2
        simp [Value.VisibleAlong] at h2

/-- A write at a visible path keeps the folded ancestors of the paths disjoint from it. -/
theorem Env.InsideFoldedHiding.write_disjoint {Ω Ω' : Env} {π q : Path} {v' : Value}
    {α₀ : Lifetime} (hw : EnvWrite Ω π v' Ω') (hvis : Ω.VisiblePath π)
    (hd : Path.Disjoint π q) (h : Ω.InsideFoldedHiding q α₀) : Ω'.InsideFoldedHiding q α₀ := by
  refine Env.InsideFoldedHiding.of_prefixReads
    (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ⟨Q, e, S, hP, ?_⟩) h
  have hpre : (⟨q.pos, Q⟩ : Path).IsPrefix q := ⟨rfl, e :: S, hP.symm⟩
  refine (EnvWrite.read_disjoint hw ⟨fun h1 => ?_, fun h2 => ?_⟩).mpr hrQ
  · obtain ⟨hpos, R, hR⟩ := h1
    obtain ⟨-, R', hR'⟩ := hpre
    exact hd.1 ⟨hpos, R ++ R', by rw [← List.append_assoc, hR, hR']⟩
  · obtain ⟨hpos, R, hR⟩ := h2
    cases R with
    | nil =>
        simp only [List.append_nil] at hR
        have hπ : π = ⟨q.pos, Q⟩ := by
          obtain ⟨k, P⟩ := π
          simp only at hpos hR
          subst hpos hR
          rfl
        exact hd.1 (hπ ▸ hpre)
    | cons r R' =>
        have hπ : π = (⟨q.pos, Q⟩ : Path) ++ (r :: R') := by
          obtain ⟨k, P⟩ := π
          simp only at hpos hR
          subst hpos hR
          rfl
        rw [hπ] at hvis
        have h2 := ((EnvRead.visiblePath_append hrQ (r :: R')).mp hvis).2
        simp [Value.VisibleAlong] at h2

/-! ### Moves -/

private theorem Read.mutLoan_nil {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {S : PathElems} {r : Value}
    (h : Read (.mutLoan vis ℓ α₀ α τ_f τs) S r) : S = [] := by
  cases S with
  | nil => rfl
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      simp [Value.childAt] at hc

/-- A mutable place of a local variable reached through constructor applications and without
    virtual bottoms is visible. -/
theorem Env.visiblePath_of_mutable {Ω : Env} {x : String} {π : Path} {v : Value}
    (hfind : Ω.findVarPos x = some π.pos) (hmut : Ω.MutablePath π v)
    (hu : Ω.UnfoldedPath π) (hbot : PathElem.bot ∉ π.projs) : Ω.VisiblePath π := by
  have hlt := Env.lt_curFrame_length_of_findVarPos hfind
  have hget : Ω.bindings[π.pos]? = some Ω.curFrame.bindings[π.pos] := by
    rw [← Env.curFrame_bindings_getElem?_of_findVarPos hfind, List.getElem?_eq_getElem hlt]
  have hb := Env.binder_of_findVarPos hfind hget
  have hl : Ω.lookup π.pos = some Ω.curFrame.bindings[π.pos].2 := by
    simp [Env.lookup, hget]
  refine ⟨x, Ω.curFrame.bindings[π.pos].2, ?_, (hmut _ hl).visibleAlong (hu _ hl) hbot⟩
  rw [hget, ← hb]
  rfl

/-- Pushing an anonymous value without hidden lifetimes, mutable borrows or pinned mutable
    borrows (a literal, a copy) preserves `hidden_pinned`, `pinned_links` and
    `frozen_kill_steps`. -/
theorem Env.selfrefFields_consAnon_of_noMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {w : Value} (hhid : w.hidden = [])
    (hmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {u : Value}, ¬ Read w P (.mutBorrow ℓ α₀ α τ_p_0 τ_p u))
    (hpmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {u : Value}, ¬ Read w P (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c u))
    (h : Ω.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    (Env.consAnon w Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon w Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon w Ω) := by
  obtain ⟨hp, hl, hf⟩ := h
  have hH : ∀ a, a ∈ (Env.consAnon w Ω).hidden ↔ a ∈ Ω.hidden := by
    intro a
    rw [Env.hidden_consAnon, hhid, List.nil_append]
  refine ⟨Env.HiddenPinned.transport hp hH ?_, Env.selfrefLinks_transport hH ?_ ?_ ?_ ⟨hl, hf⟩⟩
  · intro x u hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ⟨u, hm, Finset.Subset.refl _⟩
  · intro π' ℓ α₀ τ_p_0 τ_p τ_c v_c hr
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) hpmb
    | succ k => exact ⟨_, consAnon_envRead_succ.mp hr⟩
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨k, P⟩ := π
    exact ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr hr⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p u hr hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) hmb
    | succ k =>
        rw [Env.visiblePath_consAnon_succ] at hnv
        rw [Env.outsideCurFrame_consAnon_succ, hH] at hcond
        exact ⟨_, consAnon_envRead_succ.mp hr, hnv, hcond,
          Env.insideFoldedHiding_consAnon_succ.mpr, Env.insideFoldedNotHiding_consAnon_succ.mp⟩

/-- Unboxing the anonymous value on top of the stack preserves `hidden_pinned`,
    `pinned_links` and `frozen_kill_steps`: the paths into the content lose their `deref`. -/
theorem Env.selfrefFields_consAnon_unbox {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value}
    (h : (Env.consAnon (.box v) Ω).HiddenPinned ∧
      Env.PinnedLinks D Δ Γ (Env.consAnon (.box v) Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon (.box v) Ω)) :
    (Env.consAnon v Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon v Ω) := by
  obtain ⟨hp, hl, hf⟩ := h
  have hH : ∀ a, a ∈ (Env.consAnon v Ω).hidden ↔ a ∈ (Env.consAnon (.box v) Ω).hidden := by
    intro a
    simp only [Env.hidden_consAnon, Value.hidden]
  have hbox : ∀ {S : PathElems} {r : Value},
      Read v S r ↔ Read (.box v) (PathElem.deref :: S) r := fun {S r} => by
    rw [Read.cons_iff]
    simp [Value.childAt]
  refine ⟨Env.HiddenPinned.transport hp hH ?_, Env.selfrefLinks_transport hH ?_ ?_ ?_ ⟨hl, hf⟩⟩
  · intro x u hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ⟨u, by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm,
        Finset.Subset.refl _⟩
  · intro π' ℓ α₀ τ_p_0 τ_p τ_c v_c hr
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        exact ⟨⟨0, PathElem.deref :: P⟩,
          consAnon_envRead_zero.mpr (hbox.mp (consAnon_envRead_zero.mp hr))⟩
    | succ k =>
        exact ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨k, P⟩ := π
    cases k with
    | zero =>
        have hread := consAnon_envRead_zero.mp hr
        cases P with
        | nil => cases Read.det hread (.base rfl rfl)
        | cons e S =>
            obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hread
            cases e with
            | deref =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hcS⟩
            | _ => simp [Value.childAt] at hc
    | succ k =>
        exact ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        have hα : α₀ ∈ (Env.consAnon v Ω).hidden := by
          rcases hcond with hα | ⟨hout, -⟩
          · exact hα
          · exact absurd hout Env.not_outsideCurFrame_consAnon_zero
        refine ⟨⟨0, PathElem.deref :: P⟩,
          consAnon_envRead_zero.mpr (hbox.mp (consAnon_envRead_zero.mp hr)),
          Env.not_visiblePath_consAnon_zero, Or.inl ((hH α₀).mp hα),
          Env.insideFoldedHiding_consAnon_unbox, fun hi => ?_⟩
        exact Env.InsideFoldedNotHiding.of_inner (π' := ⟨0, [PathElem.deref]⟩)
          (fun hQ => consAnon_envRead_zero.mpr (hbox.mp hQ)) hi
          (fun hr' _ => consAnon_envRead_zero.mp hr')
    | succ k =>
        rw [Env.visiblePath_consAnon_succ] at hnv
        rw [Env.outsideCurFrame_consAnon_succ, hH] at hcond
        refine ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr),
          by rwa [Env.visiblePath_consAnon_succ], ?_, fun hi => ?_, fun hi => ?_⟩
        · rwa [Env.outsideCurFrame_consAnon_succ]
        · exact Env.insideFoldedHiding_consAnon_succ.mpr
            (Env.insideFoldedHiding_consAnon_succ.mp hi)
        · exact Env.insideFoldedNotHiding_consAnon_succ.mpr
            (Env.insideFoldedNotHiding_consAnon_succ.mp hi)

/-! ### Writes below a borrow, wraps in place -/

/-- A write through a mutable borrow keeps the borrow and writes its content. -/
theorem Write.cons_inv_mutBorrow {old nv : Value} {e : PathElem} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w' : Value}
    (h : Write old (e :: S) nv (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Write w S nv w' ∧ e = .deref := by
  cases h with
  | derefMutBorrow hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

/-- A write through a pinned mutable borrow keeps the borrow and writes its content. -/
theorem Write.cons_inv_pinnedMutBorrow {old nv : Value} {e : PathElem} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {w' : Value}
    (h : Write old (e :: S) nv (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c w')) :
    ∃ w, old = .pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c w ∧ Write w S nv w' ∧ e = .deref := by
  cases h with
  | pinnedMutBorrow hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

private theorem Values.initLfts_set_subset_union :
    ∀ {vs : List Value} {i : Nat} {x : Value},
      Values.initLfts (vs.set i x) ⊆ Values.initLfts vs ∪ x.initLfts
  | [], _, _ => by simp [Values.initLfts]
  | v :: vs, 0, x => by
      intro a ha
      simp only [List.set_cons_zero, Values.initLfts, Finset.mem_union] at ha ⊢
      tauto
  | v :: vs, i + 1, x => by
      intro a ha
      simp only [List.set_cons_succ, Values.initLfts, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl (Or.inl ha)
      · rcases Finset.mem_union.mp (Values.initLfts_set_subset_union ha) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

private theorem initLfts_child_union {X Y Z W : Finset Lifetime} (h : Y ⊆ Z ∪ W) :
    X ∪ Y ⊆ (X ∪ Z) ∪ W := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  · rcases Finset.mem_union.mp (h ha) with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
    · exact Finset.mem_union_right _ ha

/-- A write adds at most the initial lifetimes of the written value. -/
theorem Write.initLfts_subset_new {source target new : Value} {P : PathElems}
    (hwrite : Write source P new target) : target.initLfts ⊆ source.initLfts ∪ new.initLfts := by
  induction hwrite with
  | base hP hout =>
      subst_vars
      exact Finset.subset_union_right
  | var hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | activatedResLoan hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | activatedResBorrow hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | bot hv hP hout hinner ih =>
      subst_vars
      simp [Value.initLfts]
  | derefBox hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.initLfts] using ih
  | ifThenElse hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.initLfts] using ih
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.initLfts] using ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.initLfts] using ih
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.initLfts]
      exact initLfts_child_union ih
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner
      ih =>
      subst_vars
      cases res with
      | true =>
          simp only [Value.initLfts, if_true]
          exact initLfts_child_union ih
      | false => simp [Value.initLfts]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.initLfts]
      intro a ha
      rcases Finset.mem_union.mp (Values.initLfts_set_subset_union ha) with ha | ha
      · exact Finset.mem_union_left _ ha
      · rcases Finset.mem_union.mp (ih ha) with ha | ha
        · exact Finset.mem_union_left _ (Values.initLfts_subset_of_getElem? hget ha)
        · exact Finset.mem_union_right _ ha
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false => simp [Value.initLfts]
      | true =>
          simp only [Value.initLfts]
          intro a ha
          rcases Finset.mem_union.mp (Values.initLfts_set_subset_union ha) with ha | ha
          · exact Finset.mem_union_left _ ha
          · rcases Finset.mem_union.mp (ih ha) with ha | ha
            · exact Finset.mem_union_left _ (Values.initLfts_subset_of_getElem? hget ha)
            · exact Finset.mem_union_right _ ha

/-! ### The BC view and the initial lifetimes along a path -/

theorem Value.toBC_lifetimes_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : c.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  intro x hx
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.toBC, BC.Value.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨c.toBC, List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩, hx⟩)
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.toBC, BC.Value.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.toBC, BC.Value.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | false => simpa [Value.toBC] using hx
          | true => simp [Value.toBC, BC.Value.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp [Value.toBC, BC.Value.lifetimes, hx]
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simpa [Value.toBC, BC.Value.lifetimes] using hx
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.toBC, BC.Value.lifetimes]
              exact mem_foldl_union_lifetimes.mpr
                (Or.inr ⟨c.toBC, List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩, hx⟩)
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | false => simp [Value.toBC, BC.Value.lifetimes, hx]
          | true => simp [Value.toBC, BC.Value.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- The lifetimes of the BC view of a value read along a visible path are lifetimes of the BC
    view of the root. -/
theorem Read.toBC_lifetimes_subset {v r : Value} {P : PathElems} (h : Read v P r)
    (hv : v.VisibleAlong P) : r.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  induction P generalizing v with
  | nil =>
      have he := Read.det h (.base rfl rfl)
      subst he
      exact Finset.Subset.refl _
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hv
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact (ih hcr hv').trans (Value.toBC_lifetimes_visibleChildAt hc')

/-- A write along a path that is not visible keeps the BC view and the initial lifetimes BC
    sees: it changes a child that neither `toBC` nor `init_lfts` looks at. -/
theorem Write.outer_eq_of_not_visibleAlong {source target new : Value} {P : PathElems}
    (hw : Write source P new target) (hn : ¬ source.VisibleAlong P) :
    target.toBC = source.toBC ∧ target.initLfts = source.initLfts := by
  induction hw with
  | base hP hout =>
      subst_vars
      exact (hn (Value.visibleAlong_nil _)).elim
  | var hv hP hout hinner ih | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      exact ⟨by simp only [Value.toBC], by simp only [Value.initLfts]⟩
  | @cyclicResLoan source new target inner inner' vis ℓ Α_c β₀ β f ts P Q hv hP hout hinner
      ih =>
      subst_vars
      cases vis with
      | false => exact ⟨by simp only [Value.toBC], by simp only [Value.initLfts]⟩
      | true => exact ⟨by simp only [Value.toBC], by simp only [Value.initLfts]⟩
  | derefBox hv hP hout hinner ih =>
      subst_vars
      have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, rfl, h⟩))
      exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, rfl, h⟩))
      exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, rfl, h⟩))
      exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, rfl, h⟩))
      cases vis with
      | false => exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
      | true => exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, rfl, h⟩))
      cases b with
      | false => exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
      | true => exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner
      ih =>
      subst_vars
      cases res with
      | false =>
          have hi : (Value.resLoan false ℓ α₀ α p inner' vis β₀ β f ts).initLfts =
              (Value.resLoan false ℓ α₀ α p inner vis β₀ β f ts).initLfts := by
            simp only [Value.initLfts, Bool.false_eq_true, ↓reduceIte]
          cases vis with
          | false => exact ⟨by simp only [Value.toBC], hi⟩
          | true => exact ⟨by simp only [Value.toBC], hi⟩
      | true =>
          have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, rfl, h⟩))
          exact ⟨by simp only [Value.toBC, hc.1], by simp only [Value.initLfts, hc.2]⟩
  | @fieldTuple source new target inner inner' vs i P Q hv hget hP hout hinner ih =>
      subst_vars
      have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, hget, h⟩))
      have hw₁ : Write (.tuple vs) [.field i] inner' (.tuple (vs.set i inner')) :=
        .fieldTuple rfl hget rfl rfl (.base rfl rfl)
      have hr₁ : Read (.tuple vs) [.field i] inner := .fieldTuple rfl hget rfl (.base rfl rfl)
      exact ⟨hw₁.toBC_congr hr₁ hc.1, hw₁.initLfts_congr hr₁ hc.2⟩
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs ζ φ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false =>
          cases αs with
          | none => exact ⟨by simp only [Value.toBC], by simp only [Value.initLfts]⟩
          | some αs => exact ⟨by simp only [Value.toBC], by simp only [Value.initLfts]⟩
      | true =>
          have hc := ih (fun h => hn (Value.visibleAlong_cons.mpr ⟨_, hget, h⟩))
          have hw₁ : Write (.adt T n true αs τs vs ηs ζ φ) [.field i] inner'
              (.adt T n true αs τs (vs.set i inner') ηs ζ φ) :=
            .fieldAdt rfl hget rfl rfl (.base rfl rfl)
          have hr₁ : Read (.adt T n true αs τs vs ηs ζ φ) [.field i] inner :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          exact ⟨hw₁.toBC_congr hr₁ hc.1, hw₁.initLfts_congr hr₁ hc.2⟩

/-- A write keeps the BC view and the initial lifetimes BC sees of its root within those of the
    root and of the written value, and when it reaches a position BC sees, the value read
    there has its BC view and initial lifetimes within those of the root. -/
theorem Write.outerLfts {source target new old : Value} {P : PathElems}
    (hw : Write source P new target) (hr : Read source P old) :
    target.toBC.lifetimes ∪ target.initLfts ⊆ source.toBC.lifetimes ∪ source.initLfts ∨
      (old.toBC.lifetimes ∪ old.initLfts ⊆ source.toBC.lifetimes ∪ source.initLfts ∧
        target.toBC.lifetimes ∪ target.initLfts ⊆
          (source.toBC.lifetimes ∪ source.initLfts) ∪ (new.toBC.lifetimes ∪ new.initLfts)) := by
  by_cases hvis : source.VisibleAlong P
  · refine .inr ⟨Finset.union_subset_union (hr.toBC_lifetimes_subset hvis)
      (hr.initLfts_subset hvis), ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp (hw.toBC_lifetimes_subset hx) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · rcases Finset.mem_union.mp (hw.initLfts_subset_new hx) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  · obtain ⟨hto, hinit⟩ := hw.outer_eq_of_not_visibleAlong hvis
    exact .inl (by rw [hto, hinit])

/-- **The *outer frames are frozen* invariant transports across an environment write.** The
    written binding is the root of the path. If the path is not visible, the BC view and the
    initial lifetimes of the root are unchanged. Otherwise those of the value read at the path
    are among those of the root, hence frozen when the root is a named outer binding, and the
    rule-specific hypothesis `hnew` turns that into frozenness of those of the value written
    back. See `doc/Proofs/llbca.typ`, § Environments. -/
theorem Env.OuterFramesFrozen.envWrite {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (h : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnew : old.toBC.lifetimes ∪ old.initLfts ⊆ Γ.frozen →
      new.toBC.lifetimes ∪ new.initLfts ⊆ Γ.frozen) :
    Env.OuterFramesFrozen Γ Ω' := by
  obtain ⟨hlook, hw, rfl⟩ := hwrite
  obtain ⟨hlook', hr⟩ := hread
  obtain rfl := Option.some.inj (hlook'.symm.trans hlook)
  refine h.update hlook (fun hroot => ?_)
  rcases hw.outerLfts hr with hsub | ⟨hold, hsub⟩
  · exact hsub.trans hroot
  · exact hsub.trans (Finset.union_subset hroot (hnew (hold.trans hroot)))

theorem Read.leaf_eq {nv r : Value} {S : PathElems} (hleaf : ∀ e, nv.childAt e = none)
    (h : Read nv S r) : r = nv := by
  cases S with
  | nil => exact Read.det h (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      rw [hleaf e] at hc
      cases hc

/-- **Moves out of a place**: moving the value read at a visible path to a new anonymous
    binding, leaving a leaf value without hidden lifetimes nor hidden initial lifetimes behind
    (`⊥` for `Op-Move`, the new mutable loan for `Rv-MutableBorrow`), preserves `hidden_pinned`,
    `pinned_links` and `frozen_kill_steps`. The moved borrows keep their content; those whose
    initial lifetime is hidden were invisible already (`hidden_pinned`). The values above the
    path stay visible, so their changed content is not subject to `frozen_kill_steps`. -/
theorem Env.selfrefFields_moveOut {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v nv : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nv Ω') (hvis : Ω.VisiblePath π)
    (hleaf : ∀ e, nv.childAt e = none)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      Value.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c u ≠ nv)
    (hhid : nv.hidden = []) (hinit : ∀ a ∈ nv.initLfts, a ∉ Ω.hidden)
    (h : Ω.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    (Env.consAnon v Ω').HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v Ω') ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon v Ω') := by
  obtain ⟨hp, hl, hf⟩ := h
  have hH : ∀ a, a ∈ (Env.consAnon v Ω').hidden ↔ a ∈ Ω.hidden :=
    Env.mem_hidden_movePlace hr hw hhid rfl
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvis
  have hlen := hw.curFrame_bindings_length
  -- a read of the written environment at a strict prefix of `π` is visible
  have hprefix : ∀ {q : Path} {S : PathElems} {r : Value}, π = q ++ S →
      EnvRead Ω' q r → Ω'.VisiblePath q ∧ r.VisibleAlong S := by
    intro q S r hπ hrq
    rw [hπ] at hvis'
    exact (hrq.visiblePath_append S).mp hvis'
  -- the disjoint paths keep their visibility and frame
  have hdisj : ∀ {q : Path}, Path.Disjoint π q →
      (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧ (Ω'.OutsideCurFrame q ↔ Ω.OutsideCurFrame q) := by
    intro q hd
    refine ⟨hw.visiblePath_iff q (fun e S he => hd.1 ⟨by rw [he]; rfl, ?_⟩), ?_⟩
    · rw [he]
      exact List.prefix_append _ _
    · unfold Env.OutsideCurFrame
      rw [hlen]
  refine ⟨Env.HiddenPinned.transport' hp hH ?_, Env.selfrefLinks_transport hH ?_ ?_ ?_ ⟨hl, hf⟩⟩
  · intro x u hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · cases hw with
      | @base old out hlook hwrite hΩ =>
          subst hΩ
          obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hlook
          obtain ⟨b, r₀⟩ := q
          change r₀ = old at hqv
          subst hqv
          have hget : Ω.bindings[π.pos]? = some (b, r₀) := hq
          rw [Env.bindings_update Ω π.pos out hget] at hm
          rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact ⟨u, hm, fun a ha => Or.inl ha⟩
          · simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine ⟨r₀, List.mem_of_getElem? hget, fun a ha => ?_⟩
            rcases Finset.mem_union.mp (hwrite.initLfts_subset_new ha) with ha | ha
            · exact Or.inl ha
            · exact Or.inr (hinit a ha)
  · intro π' ℓ α₀ τ_p_0 τ_p τ_c v_c hr'
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        have hread := consAnon_envRead_zero.mp hr'
        obtain ⟨πp, πP⟩ := π
        exact ⟨⟨πp, πP ++ P⟩, hr.append hread⟩
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        rcases EnvWrite.read_cases hw hr₁ with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, hne, -, -, -⟩
        · exact ⟨_, hr₀⟩
        · exact absurd (Read.leaf_eq hleaf hS) hnpmb
        · obtain ⟨-, hvS⟩ := hprefix hπ hr₁
          cases S with
          | nil => exact absurd rfl hne
          | cons e S => simp [Value.VisibleAlong] at hvS
  · intro q vis ℓ α₀ α τ_f τs hq
    by_cases h1 : π.IsPrefix q
    · obtain ⟨hpos, S, hS⟩ := h1
      obtain ⟨qp, qP⟩ := q
      obtain ⟨πp, πP⟩ := π
      simp only at hpos hS
      subst hpos hS
      obtain ⟨m, hm, hmS⟩ := EnvRead.split hq
      have he := EnvRead.det hm hr
      subst he
      exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hmS⟩
    · by_cases h2 : q.IsPrefix π
      · obtain ⟨hpos, S, hS⟩ := h2
        exfalso
        obtain ⟨qp, qP⟩ := q
        obtain ⟨πp, πP⟩ := π
        simp only at hpos hS
        subst hpos hS
        obtain ⟨m, hm, hmS⟩ := EnvRead.split hr
        have he := EnvRead.det hm hq
        subst he
        have hnil := Read.mutLoan_nil hmS
        subst hnil
        exact h1 ⟨rfl, by simp⟩
      · have hq' := (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hq
        obtain ⟨qp, qP⟩ := q
        exact ⟨⟨qp + 1, qP⟩, consAnon_envRead_succ.mpr hq'⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr' hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        have hread := consAnon_envRead_zero.mp hr'
        have hα : α₀ ∈ Ω.hidden := by
          rcases hcond with hα | ⟨hout, -⟩
          · exact (hH α₀).mp hα
          · exact absurd hout Env.not_outsideCurFrame_consAnon_zero
        obtain ⟨πp, πP⟩ := π
        obtain ⟨hnv₀, hcond₀⟩ := Env.frozenKillPremise_of_hidden (Γ := Γ) hp
          (hr.append hread) hα
        refine ⟨⟨πp, πP ++ P⟩, hr.append hread, hnv₀, hcond₀, fun hi => ?_, fun hi => ?_⟩
        · have h0 := Env.InsideFoldedHiding.of_visible_append (Ω' := Env.consAnon v Ω')
            (π' := ⟨0, []⟩) (P := P) hvis hr
            (fun Q r hQ => consAnon_envRead_zero.mpr (by simpa using hQ)) hi
          simpa using h0
        · exact Env.InsideFoldedNotHiding.of_inner (π' := ⟨πp, πP⟩) (fun hQ => hr.append hQ) hi
            (fun hr' _ => consAnon_envRead_zero.mp hr')
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        rw [Env.visiblePath_consAnon_succ] at hnv
        rw [Env.outsideCurFrame_consAnon_succ] at hcond
        rcases EnvWrite.read_cases hw hr₁ with ⟨hd, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, -, -, -, -⟩
        · obtain ⟨hv, ho⟩ := hdisj hd
          have hqext : ∀ (e : PathElem) (S : PathElems), (⟨k, P⟩ : Path) ≠ π ++ (e :: S) :=
            fun e S he => hd.1 ⟨by rw [he]; rfl, by
              rw [he]
              exact List.prefix_append _ _⟩
          refine ⟨_, hr₀, fun hvis₀ => hnv (hv.mpr hvis₀), ?_, fun hi =>
            Env.insideFoldedHiding_consAnon_succ.mpr (hi.write_disjoint hw hvis hd),
            fun hi => (hw.insideFoldedNotHiding_iff _ hqext).mp
              (Env.insideFoldedNotHiding_consAnon_succ.mp hi)⟩
          rcases hcond with hα | ⟨hout, hfr⟩
          · exact Or.inl ((hH α₀).mp hα)
          · exact Or.inr ⟨ho.mp hout, hfr⟩
        · exact absurd (Read.leaf_eq hleaf hS) hnmb
        · exact absurd (hprefix hπ hr₁).1 hnv

/-- **Moves** (`Op-Move`, the moves into the stack): `Env.selfrefFields_moveOut` leaving `⊥`. -/
theorem Env.selfrefFields_move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω') (hvis : Ω.VisiblePath π)
    (h : Ω.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    (Env.consAnon v Ω').HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v Ω') ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon v Ω') :=
  Env.selfrefFields_moveOut hr hw hvis (fun e => by cases e with | _ => rfl) (fun he => by cases he)
    (fun he => by cases he) rfl (by simp [Value.initLfts]) h

/-- A path never strictly extends one of its strict extensions. -/
private theorem Path.not_strict_extends_of_prefix {q π : Path} {S : PathElems}
    (hπ : π = q ++ S) (hne : S ≠ []) : ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := by
  intro e S' he
  have h1 : q.projs = π.projs ++ e :: S' := congrArg Path.projs he
  have h2 : π.projs = q.projs ++ S := congrArg Path.projs hπ
  have h3 := congrArg List.length h1
  rw [h2, List.length_append, List.length_append, List.length_cons] at h3
  have : S.length ≠ 0 := by simpa using hne
  omega

private theorem Path.append_cons_eq (q : Path) (e : PathElem) (S : PathElems) :
    q ++ (e :: S) = q ++ [e] ++ S := by
  obtain ⟨p, P⟩ := q
  show (⟨p, P ++ e :: S⟩ : Path) = ⟨p, (P ++ [e]) ++ S⟩
  simp

/-- Wrapping the value at `π` in a value whose only child it is (visibly): a folded ancestor
    without hidden lifetimes of a path below the wrapper is one of the same path without the
    wrapper's projection. -/
theorem Env.InsideFoldedNotHiding.unwrap {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    {e₀ : PathElem} {S' : PathElems} {α₀ : Lifetime}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (h : Ω'.InsideFoldedNotHiding (π ++ (e₀ :: S')) α₀) :
    Ω.InsideFoldedNotHiding (π ++ S') α₀ := by
  obtain ⟨⟨ρp, Q⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hrQ, hη, hυ, hvυ⟩ := h
  obtain ⟨πp, πP⟩ := π
  change ρp = πp at hpos
  change πP ++ e₀ :: S' = Q ++ PathElem.field k :: S at hQ
  subst hpos
  have hnv : EnvRead Ω' ⟨ρp, πP⟩ nv := EnvWrite.read_written hw
  have hnotNv : ∀ {υs' : List Value}, nv ≠ .adt T n false αs τs υs' ηs ζ φ := by
    intro υs' he
    rw [he] at hvchild
    cases e₀ with
    | field i => simp [Value.visibleChildAt] at hvchild
    | _ => simp [Value.visibleChildAt] at hvchild
  rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hrest⟩ | ⟨c', hπc, hc⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil] at hQa
        subst hQa
        exact absurd (EnvRead.det hrQ hnv).symm hnotNv
    | cons a₀ a'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hQa
        obtain ⟨m, hm, hmr⟩ := EnvRead.split (π₀ := πP) (π₁ := e₀ :: a'') hrQ
        have he := EnvRead.det hm hnv
        subst he
        obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hmr
        obtain ⟨-, rfl⟩ := (hchild _ _).mp hce
        refine ⟨⟨ρp, πP ++ a''⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, ?_, hr.append hcr, hη,
          hυ, hvυ⟩
        change πP ++ (a'' ++ PathElem.field k :: S) = (πP ++ a'') ++ PathElem.field k :: S
        rw [List.append_assoc]
  · cases c' with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq] at hπc hc
        subst hπc
        exact absurd (EnvRead.det hrQ hnv).symm hnotNv
    | cons c₀ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        subst hπc
        obtain ⟨v₁, v₁', hr₁, hW, hw₀⟩ := EnvWrite.split (π₀ := Q) (π₁ := PathElem.field k :: c'') hw
        have he := EnvRead.det (EnvWrite.read_written hw₀) hrQ
        subst he
        cases hW with
        | @fieldAdt v v_n out υ_f υ' Tau' n' cons' αs' τs' υs₀ ηs' ζ' φ' f projs Pi hv hf hP hout hwc =>
            subst hv
            simp only [List.cons.injEq, PathElem.field.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            simp only [Value.adt.injEq] at hout
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hout
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hυ
            cases hυ
            have hrv : Read υ_f c'' v_a := by
              obtain ⟨m, hm, hmr⟩ := EnvRead.split (π₀ := Q) (π₁ := PathElem.field k :: c'') hr
              have := EnvRead.det hm hr₁
              subst this
              obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hmr
              simp only [Value.childAt, hf, Option.some.injEq] at hce
              subst hce
              exact hcr
            have hsplit := (Read.visibleAlong_append hwc.readback (e₀ :: S')).mp hvυ
            obtain ⟨c, hcv, hcS⟩ := Value.visibleAlong_cons.mp hsplit.2
            rw [hvchild] at hcv
            cases hcv
            have hpre : υ_f.VisibleAlong c'' :=
              (hwc.visibleAlong_iff c'' (fun e T he => by
                have := congrArg List.length he
                simp at this)).mp hsplit.1
            refine ⟨⟨ρp, Q⟩, k, c'' ++ S', T, n, αs, τs, υs₀, ηs, ζ, φ, υ_f, rfl, ?_, hr₁, hη, hf,
              (Read.visibleAlong_append hrv S').mpr ⟨hpre, hcS⟩⟩
            change (Q ++ PathElem.field k :: c'') ++ S' = Q ++ PathElem.field k :: (c'' ++ S')
            simp
        | _ => simp_all

/-- **Wraps in place** (`Rv-SharedBorrow-*`, `Rv-ReservedBorrow`, conditional construction):
    replacing the value read at a path by a value holding it as its only, visible child
    (a loan, a conditional value) preserves `hidden_pinned`,
    `pinned_links` and `frozen_kill_steps`. Either the path is visible (the values above it are
    not subject to `frozen_kill_steps`), or the loan keeps the BC view and the initial lifetimes
    (a hidden shared loan). -/
theorem Env.selfrefFields_wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v_a nv : Value} {e₀ : PathElem}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      Value.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c u ≠ nv)
    (hhid : nv.hidden = v_a.hidden)
    (hcase : Ω.VisiblePath π ∨ (nv.toBC = v_a.toBC ∧ nv.initLfts = v_a.initLfts))
    (hinit : ∀ a ∈ nv.initLfts, a ∈ v_a.initLfts ∨ a ∉ Ω.hidden)
    (h : Ω.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    Ω'.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω' ∧ Env.FrozenKillSteps D Δ Γ Ω' := by
  obtain ⟨hp, hl, hf⟩ := h
  have hHeq : Ω'.hidden = Ω.hidden := hw.hidden_eq hr hhid
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hHeq]
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvisπ : Ω.VisiblePath π → Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr
  -- the reads of `nv`
  have hnvread : ∀ {S : PathElems} {r : Value}, Read nv S r →
      r = nv ∨ ∃ S', S = e₀ :: S' ∧ Read v_a S' r := by
    intro S r hS
    cases S with
    | nil => exact Or.inl (Read.det hS (.base rfl rfl))
    | cons e S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := (hchild e c).mp hc
        exact Or.inr ⟨S', rfl, hcS⟩
  -- the value strictly above `π` is the same up to its BC view, when `π` is invisible
  have habove : ∀ {q : Path} {S : PathElems} {old r : Value}, π = q ++ S →
      EnvRead Ω q old → Write old S nv r → nv.toBC = v_a.toBC → r.toBC = old.toBC := by
    intro q S old r hπ hq hW hbc
    have hr' : EnvRead Ω ⟨q.pos, q.projs ++ S⟩ v_a := by
      rw [hπ] at hr
      exact hr
    obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
    have he : m = old := EnvRead.det hm hq
    subst he
    exact hW.toBC_congr hmS hbc
  refine ⟨Env.HiddenPinned.transport' hp hH ?_, Env.selfrefLinks_transport' hH ?_ ?_ ?_ ⟨hl, hf⟩⟩
  · intro x u hm
    cases hw with
    | @base old out hlook hwrite hΩ =>
        subst hΩ
        obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hlook
        obtain ⟨b, r₀⟩ := q
        change r₀ = old at hqv
        subst hqv
        have hget : Ω.bindings[π.pos]? = some (b, r₀) := hq
        rw [Env.bindings_update Ω π.pos out hget] at hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact ⟨u, hm, fun a ha => Or.inl ha⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨r₀, List.mem_of_getElem? hget, fun a ha => ?_⟩
          cases hr with
          | @base root hl' hread =>
              have hroot : root = r₀ := Option.some.inj (hl'.symm.trans hlook)
              subst hroot
              rcases hcase with hvis | ⟨-, heqI⟩
              · obtain ⟨x', u', hu', hvu⟩ := hvis
                rw [hget] at hu'
                simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                obtain ⟨-, rfl⟩ := hu'
                rcases Finset.mem_union.mp (hwrite.initLfts_subset_new ha) with ha | ha
                · exact Or.inl ha
                · rcases hinit a ha with ha | ha
                  · exact Or.inl (hread.initLfts_subset hvu ha)
                  · exact Or.inr ha
              · rw [hwrite.initLfts_congr hread heqI] at ha
                exact Or.inl ha
  · intro q ℓ α₀ τ_p_0 τ_p τ_c v_c hq
    rcases EnvWrite.read_cases hw hq with ⟨-, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
    · exact ⟨q, v_c, hr₀, rfl⟩
    · rcases hnvread hS with he | ⟨S', rfl, hS'⟩
      · exact absurd he hnpmb
      · obtain ⟨πp, πP⟩ := π
        exact ⟨⟨πp, πP ++ S'⟩, v_c, hr.append hS', rfl⟩
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S'' =>
          obtain ⟨w, rfl, hW', rfl⟩ := Write.cons_inv_pinnedMutBorrow hW
          rcases hcase with hvis | ⟨hbc, -⟩
          · rw [hπ] at hvis
            have := ((hold.visiblePath_append _).mp hvis).2
            simp [Value.VisibleAlong] at this
          · refine ⟨q, w, hold, ?_⟩
            have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
              rw [hπ, Path.append_cons_eq]
            have hq' : EnvRead Ω (q ++ [PathElem.deref]) w :=
              hold.append (.pinnedMutBorrow rfl rfl (.base rfl rfl))
            exact habove hπ' hq' hW' hbc
  · intro q vis ℓ α₀ α τ_f τs hq
    by_cases h1 : π.IsPrefix q
    · obtain ⟨hpos, S, hS⟩ := h1
      obtain ⟨qp, qP⟩ := q
      obtain ⟨πp, πP⟩ := π
      simp only at hpos hS
      subst hpos hS
      obtain ⟨m, hm, hmS⟩ := EnvRead.split hq
      have he := EnvRead.det hm hr
      subst he
      refine ⟨⟨πp, πP ++ (e₀ :: S)⟩, (EnvWrite.read_append hw).mpr ?_⟩
      exact Read.cons_iff.mpr ⟨m, (hchild _ _).mpr ⟨rfl, rfl⟩, hmS⟩
    · by_cases h2 : q.IsPrefix π
      · obtain ⟨hpos, S, hS⟩ := h2
        exfalso
        obtain ⟨qp, qP⟩ := q
        obtain ⟨πp, πP⟩ := π
        simp only at hpos hS
        subst hpos hS
        obtain ⟨m, hm, hmS⟩ := EnvRead.split hr
        have he := EnvRead.det hm hq
        subst he
        have hnil := Read.mutLoan_nil hmS
        subst hnil
        exact h1 ⟨rfl, by simp⟩
      · exact ⟨q, (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hq⟩
  · intro q ℓ α₀ α τ_p_0 τ_p w hq hnv hcond
    have hout : Ω'.OutsideCurFrame q ↔ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame
      rw [hlen]
    rw [hout, hHeq] at hcond
    rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
    · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
        hd.1 ⟨by rw [he]; rfl, by
          rw [he]
          exact List.prefix_append _ _⟩
      refine ⟨q, w, hr₀, rfl, fun hv => hnv ?_, hcond,
        (hw.insideFoldedHiding_iff q hqext).mpr, (hw.insideFoldedNotHiding_iff q hqext).mp⟩
      exact (hw.visiblePath_iff q hqext).mpr hv
    · rcases hnvread hS with he | ⟨S', rfl, hS'⟩
      · exact absurd he hnmb
      · have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
          intro e S he
          have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
          simp at h'
        have hnvr : EnvRead Ω' π nv := EnvWrite.read_written hw
        obtain ⟨πp, πP⟩ := π
        refine ⟨⟨πp, πP ++ S'⟩, w, hr.append hS', rfl, fun hv => hnv ?_, hcond, fun hi => ?_,
          fun hi => Env.InsideFoldedNotHiding.unwrap hr hw hchild hvchild hi⟩
        · have hv' := ((hr.visiblePath_append S').mp hv)
          refine (hw.visiblePath_append (e₀ :: S')).mpr ⟨hv'.1, ?_⟩
          exact Value.visibleAlong_cons.mpr ⟨v_a, hvchild, hv'.2⟩
        · rcases Env.InsideFoldedHiding.append_cases (T := S') hr hi with hi | ⟨a, e, S, r, hS', hra, hf⟩
          · exact ((hw.insideFoldedHiding_iff _ hπself).mpr hi).append (e₀ :: S')
          · subst hS'
            have hnva : Read nv (e₀ :: a) r := Read.cons_iff.mpr ⟨v_a, (hchild _ _).mpr ⟨rfl, rfl⟩, hra⟩
            exact Env.InsideFoldedHiding.of_read (a := e₀ :: a) hnvr hnva hf
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S'' =>
          obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
          rcases hcase with hvis | ⟨hbc, -⟩
          · exfalso
            have hv' := hvisπ hvis
            rw [hπ] at hv'
            exact hnv ((hq.visiblePath_append _).mp hv').1
          · have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
              rw [hπ, Path.append_cons_eq]
            have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
              hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
            refine ⟨q, w₀, hold, habove hπ' hq' hW' hbc, fun hv => hnv ?_, hcond,
              (hw.insideFoldedHiding_iff q (Path.not_strict_extends_of_prefix hπ hne)).mpr,
              (hw.insideFoldedNotHiding_iff q (Path.not_strict_extends_of_prefix hπ hne)).mp⟩
            exact (hw.visiblePath_iff q (Path.not_strict_extends_of_prefix hπ hne)).mpr hv

/-- **Wrapping the top of the stack** in a value whose only child it is (`Rv-New`'s box,
    `Rv-MutableBorrow`'s borrow) preserves `hidden_pinned`, `pinned_links` and
    `frozen_kill_steps`, provided the wrapper is not a pinned mutable borrow and, if it is a
    mutable borrow, its initial lifetime is not hidden. -/
theorem Env.selfrefFields_consAnon_wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v u : Value} {e : PathElem}
    (hchild : ∀ e' c, u.childAt e' = some c ↔ e' = e ∧ c = v) (hhid : u.hidden = v.hidden)
    (hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {w : Value},
      u ≠ .pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c w)
    (hmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {w : Value}, u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → α₀ ∉ Ω.hidden ∧ α₀ ∉ v.hidden)
    (hnf : ∀ (Tau : String) (n : Nat) (αs : Option (List (Option Lifetime)))
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), u ≠ .adt Tau n false αs τs υs ηs ζ φ)
    (h : (Env.consAnon v Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon v Ω)) :
    (Env.consAnon u Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon u Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon u Ω) := by
  obtain ⟨hp, hl, hf⟩ := h
  have hH : ∀ a, a ∈ (Env.consAnon u Ω).hidden ↔ a ∈ (Env.consAnon v Ω).hidden := by
    intro a
    simp only [Env.hidden_consAnon, hhid]
  have hu : ∀ {S : PathElems} {r : Value}, Read u S r →
      r = u ∨ ∃ S', S = e :: S' ∧ Read v S' r := by
    intro S r hS
    cases S with
    | nil => exact Or.inl (Read.det hS (.base rfl rfl))
    | cons e' S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := (hchild e' c).mp hc
        exact Or.inr ⟨S', rfl, hcS⟩
  refine ⟨Env.HiddenPinned.transport hp hH ?_, Env.selfrefLinks_transport hH ?_ ?_ ?_ ⟨hl, hf⟩⟩
  · intro x w hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ⟨w, by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm,
        Finset.Subset.refl _⟩
  · intro π' ℓ α₀ τ_p_0 τ_p τ_c v_c hr
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        rcases hu (consAnon_envRead_zero.mp hr) with he | ⟨S', -, hS'⟩
        · exact absurd he.symm hnpmb
        · exact ⟨⟨0, S'⟩, consAnon_envRead_zero.mpr hS'⟩
    | succ k =>
        exact ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨k, P⟩ := π
    cases k with
    | zero =>
        have hread := consAnon_envRead_zero.mp hr
        exact ⟨⟨0, e :: P⟩, consAnon_envRead_zero.mpr
          (Read.cons_iff.mpr ⟨v, (hchild e v).mpr ⟨rfl, rfl⟩, hread⟩)⟩
    | succ k =>
        exact ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        have hα : α₀ ∈ (Env.consAnon v Ω).hidden := by
          rcases hcond with hα | ⟨hout, -⟩
          · exact (hH α₀).mp hα
          · exact absurd hout Env.not_outsideCurFrame_consAnon_zero
        rcases hu (consAnon_envRead_zero.mp hr) with he | ⟨S', hP, hS'⟩
        · obtain ⟨h1, h2⟩ := hmb he.symm
          rw [Env.hidden_consAnon, List.mem_append] at hα
          rcases hα with hα | hα
          · exact absurd hα h2
          · exact absurd hα h1
        · subst hP
          refine ⟨⟨0, S'⟩, consAnon_envRead_zero.mpr hS', Env.not_visiblePath_consAnon_zero,
            Or.inl hα, Env.insideFoldedHiding_consAnon_wrap fun hQ =>
              Read.cons_iff.mpr ⟨v, (hchild _ _).mpr ⟨rfl, rfl⟩, hQ⟩, ?_⟩
          rintro ⟨⟨ρp, Q⟩, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hrQ, hη, hυ, hvυ⟩
          change ρp = 0 at hpos
          change e :: S' = Q ++ PathElem.field i :: S at hQ
          subst hpos
          cases Q with
          | nil =>
              have he := Read.det (consAnon_envRead_zero.mp hrQ) (.base rfl rfl)
              exact absurd he.symm (hnf _ _ _ _ _ _ _ _)
          | cons q₀ Q' =>
              simp only [List.cons_append, List.cons.injEq] at hQ
              obtain ⟨rfl, rfl⟩ := hQ
              obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp (consAnon_envRead_zero.mp hrQ)
              obtain ⟨-, rfl⟩ := (hchild _ _).mp hce
              exact ⟨⟨0, Q'⟩, i, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, rfl,
                consAnon_envRead_zero.mpr hcr, hη, hυ, hvυ⟩
    | succ k =>
        rw [Env.visiblePath_consAnon_succ] at hnv
        rw [Env.outsideCurFrame_consAnon_succ, hH] at hcond
        refine ⟨⟨k + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr),
          by rwa [Env.visiblePath_consAnon_succ], ?_, fun hi => ?_, fun hi => ?_⟩
        · rwa [Env.outsideCurFrame_consAnon_succ]
        · exact Env.insideFoldedHiding_consAnon_succ.mpr
            (Env.insideFoldedHiding_consAnon_succ.mp hi)
        · exact Env.insideFoldedNotHiding_consAnon_succ.mpr
            (Env.insideFoldedNotHiding_consAnon_succ.mp hi)

/-- Pushing an anonymous leaf value without hidden lifetimes that is neither a mutable nor a
    pinned mutable borrow (a new shared or reserved borrow, a function pointer) preserves
    `hidden_pinned`, `pinned_links` and `frozen_kill_steps`. -/
theorem Env.selfrefFields_consAnon_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {w : Value} (hleaf : ∀ e, w.childAt e = none)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ w)
    (hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      Value.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c u ≠ w)
    (hhid : w.hidden = [])
    (h : Ω.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    (Env.consAnon w Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon w Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon w Ω) :=
  Env.selfrefFields_consAnon_of_noMutBorrow hhid (fun hr => hnmb (Read.leaf_eq hleaf hr))
    (fun hr => hnpmb (Read.leaf_eq hleaf hr)) h

/-- Boxing the top of the stack (`Rv-New`) preserves the self-referential invariants. -/
theorem Env.selfrefFields_consAnon_box {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value}
    (h : (Env.consAnon v Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon v Ω)) :
    (Env.consAnon (.box v) Ω).HiddenPinned ∧ Env.PinnedLinks D Δ Γ (Env.consAnon (.box v) Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnon (.box v) Ω) := by
  refine Env.selfrefFields_consAnon_wrap (v := v) (u := .box v) (e := .deref) ?_ rfl
    (fun he => by cases he) (fun he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he) h
  intro e c
  cases e with
  | deref => simp [Value.childAt, eq_comm]
  | _ => simp [Value.childAt]

/-- **Replacing a leaf** at a visible path by another leaf without hidden initial lifetimes
    (retagging a literal) preserves `hidden_pinned`, `pinned_links` and `frozen_kill_steps`. -/
theorem Env.selfrefFields_replaceLeaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old nv : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nv Ω') (hvis : Ω.VisiblePath π)
    (hlo : ∀ e, old.childAt e = none) (hln : ∀ e, nv.childAt e = none)
    (hnml : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value}, Value.mutLoan vis ℓ α₀ α τ_f τs ≠ old)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      Value.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c u ≠ nv)
    (hhid : nv.hidden = old.hidden) (hinit : ∀ a ∈ nv.initLfts, a ∉ Ω.hidden)
    (h : Ω.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillSteps D Δ Γ Ω) :
    Ω'.HiddenPinned ∧ Env.PinnedLinks D Δ Γ Ω' ∧ Env.FrozenKillSteps D Δ Γ Ω' := by
  obtain ⟨hp, hl, hf⟩ := h
  have hHeq : Ω'.hidden = Ω.hidden := hw.hidden_eq hr hhid
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hHeq]
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvis
  have hprefix : ∀ {q : Path} {S : PathElems} {r : Value}, π = q ++ S →
      EnvRead Ω' q r → Ω'.VisiblePath q ∧ r.VisibleAlong S := by
    intro q S r hπ hrq
    rw [hπ] at hvis'
    exact (hrq.visiblePath_append S).mp hvis'
  refine ⟨Env.HiddenPinned.transport' hp hH ?_, Env.selfrefLinks_transport hH ?_ ?_ ?_ ⟨hl, hf⟩⟩
  · intro x u hm
    cases hw with
    | @base o out hlook hwrite hΩ =>
        subst hΩ
        obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hlook
        obtain ⟨b, r₀⟩ := q
        change r₀ = o at hqv
        subst hqv
        have hget : Ω.bindings[π.pos]? = some (b, r₀) := hq
        rw [Env.bindings_update Ω π.pos out hget] at hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact ⟨u, hm, fun a ha => Or.inl ha⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨r₀, List.mem_of_getElem? hget, fun a ha => ?_⟩
          rcases Finset.mem_union.mp (hwrite.initLfts_subset_new ha) with ha | ha
          · exact Or.inl ha
          · exact Or.inr (hinit a ha)
  · intro q ℓ α₀ τ_p_0 τ_p τ_c v_c hq
    rcases EnvWrite.read_cases hw hq with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, hne, -, -, -⟩
    · exact ⟨_, hr₀⟩
    · exact absurd (Read.leaf_eq hln hS) hnpmb
    · obtain ⟨-, hvS⟩ := hprefix hπ hq
      cases S with
      | nil => exact absurd rfl hne
      | cons e S => simp [Value.VisibleAlong] at hvS
  · intro q vis ℓ α₀ α τ_f τs hq
    by_cases h1 : π.IsPrefix q
    · exfalso
      obtain ⟨hpos, S, hS⟩ := h1
      obtain ⟨qp, qP⟩ := q
      obtain ⟨πp, πP⟩ := π
      simp only at hpos hS
      subst hpos hS
      obtain ⟨m, hm, hmS⟩ := EnvRead.split hq
      have he := EnvRead.det hm hr
      subst he
      exact hnml (Read.leaf_eq hlo hmS)
    · by_cases h2 : q.IsPrefix π
      · obtain ⟨hpos, S, hS⟩ := h2
        exfalso
        obtain ⟨qp, qP⟩ := q
        obtain ⟨πp, πP⟩ := π
        simp only at hpos hS
        subst hpos hS
        obtain ⟨m, hm, hmS⟩ := EnvRead.split hr
        have he := EnvRead.det hm hq
        subst he
        have hnil := Read.mutLoan_nil hmS
        subst hnil
        exact h1 ⟨rfl, by simp⟩
      · exact ⟨q, (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hq⟩
  · intro q ℓ α₀ α τ_p_0 τ_p w hq hnv hcond
    have hout : Ω'.OutsideCurFrame q ↔ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame
      rw [hlen]
    rw [hout, hHeq] at hcond
    rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, -, -, -, -⟩
    · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
        hd.1 ⟨by rw [he]; rfl, by
          rw [he]
          exact List.prefix_append _ _⟩
      refine ⟨q, hr₀, fun hv => hnv ?_, hcond, (hw.insideFoldedHiding_iff q hqext).mpr,
        (hw.insideFoldedNotHiding_iff q hqext).mp⟩
      exact (hw.visiblePath_iff q hqext).mpr hv
    · exact absurd (Read.leaf_eq hln hS) hnmb
    · exact absurd (hprefix hπ hq).1 hnv

end BorrowCheck.LLBCA
