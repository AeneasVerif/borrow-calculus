module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

/-! # Hidden lifetimes along reads, writes and moves

The simulation invariant states the local well-formedness of the bindings and the links between
loans and borrows in `Γ ∪ {hidden(Ω), ∅}` (`doc/Proofs/llbca.typ`, § Self-referential values).
A producer that only moves values around, or drops them, does not add hidden lifetimes: the
facts transfer along `BC.Ctx.Le.extend_nil_subset`. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Values.mem_hidden_set {η : Lifetime} {x : Value} :
    ∀ {vs : List Value} {k : Nat}, η ∈ Values.hidden (vs.set k x) →
      η ∈ Values.hidden vs ∨ η ∈ x.hidden
  | [], _, h => by simp [Values.hidden] at h
  | v :: vs, 0, h => by
      simp only [List.set_cons_zero, Values.hidden, List.mem_append] at h ⊢
      tauto
  | v :: vs, k + 1, h => by
      simp only [List.set_cons_succ, Values.hidden, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases Values.mem_hidden_set h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- A read value carries no hidden lifetime that its source does not. -/
theorem Read.hidden_subset {w r : Value} {P : PathElems} (h : Read w P r) :
    ∀ η ∈ r.hidden, η ∈ w.hidden := by
  induction h with
  | base _ hv =>
      subst hv
      exact fun _ h => h
  | fieldTuple hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro η hη
      simp only [Value.hidden]
      exact Values.mem_hidden_of_getElem hi (hget ▸ ih η hη)
  | fieldAdt hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro η hη
      simp only [Value.hidden, List.mem_append]
      exact Or.inr (Values.mem_hidden_of_getElem hi (hget ▸ ih η hη))
  | var hv _ _ ih | derefBox hv _ _ ih | derefMutBorrow hv _ _ ih | pinnedMutBorrow hv _ _ ih | cyclicMutBorrow hv _ _ ih
  | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih | shrLoan hv _ _ ih
  | activatedResBorrow hv _ _ ih | resLoan hv _ _ ih | activatedResLoan hv _ _ ih
  | cyclicResLoan hv _ _ ih | ifThenElse hv _ _ ih =>
      subst hv
      intro η hη
      simpa only [Value.hidden] using ih η hη

/-- A written value carries no hidden lifetime that is neither in the old value nor in the
    written one. -/
theorem Write.hidden_subset {w w' nt : Value} {P : PathElems} (h : Write w P nt w') :
    ∀ η ∈ w'.hidden, η ∈ w.hidden ∨ η ∈ nt.hidden := by
  induction h with
  | base _ hout =>
      subst hout
      exact fun _ h => Or.inr h
  | fieldTuple hv hl _ hout _ ih =>
      subst hv hout
      intro η hη
      simp only [Value.hidden] at hη ⊢
      rcases Values.mem_hidden_set hη with h | h
      · exact Or.inl h
      · rcases ih η h with h | h
        · exact Or.inl (by
            obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
            exact Values.mem_hidden_of_getElem hi (hget ▸ h))
        · exact Or.inr h
  | fieldAdt hv hl _ hout _ ih =>
      subst hv hout
      intro η hη
      simp only [Value.hidden, List.mem_append] at hη ⊢
      rcases hη with h | h
      · exact Or.inl (Or.inl h)
      · rcases Values.mem_hidden_set h with h | h
        · exact Or.inl (Or.inr h)
        · rcases ih η h with h | h
          · exact Or.inl (Or.inr (by
              obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
              exact Values.mem_hidden_of_getElem hi (hget ▸ h)))
          · exact Or.inr h
  | var hv _ hout _ ih | derefBox hv _ hout _ ih | derefMutBorrow hv _ hout _ ih | pinnedMutBorrow hv _ hout _ ih
  | cyclicMutBorrow hv _ hout _ ih | virtualMutLoan hv _ hout _ ih | fakeMutLoan hv _ hout _ ih
  | bot hv _ hout _ ih | shrLoan hv _ hout _ ih | activatedResBorrow hv _ hout _ ih
  | resLoan hv _ hout _ ih | activatedResLoan hv _ hout _ ih | cyclicResLoan hv _ hout _ ih
  | ifThenElse hv _ hout _ ih =>
      subst hv hout
      intro η hη
      simpa only [Value.hidden] using ih η (by simpa only [Value.hidden] using hη)

theorem Values.mem_hidden_set_rev {η : Lifetime} {x y : Value} :
    ∀ {vs : List Value} {k : Nat}, vs[k]? = some x → η ∈ Values.hidden vs →
      η ∈ Values.hidden (vs.set k y) ∨ η ∈ x.hidden
  | [], _, h, _ => by simp at h
  | v :: vs, 0, h, hη => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.hidden, List.mem_append] at hη ⊢
      tauto
  | v :: vs, k + 1, h, hη => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.hidden, List.mem_append] at hη ⊢
      rcases hη with hη | hη
      · exact Or.inl (Or.inl hη)
      · rcases Values.mem_hidden_set_rev h hη with hη | hη
        · exact Or.inl (Or.inr hη)
        · exact Or.inr hη

theorem Values.mem_hidden_set_self {η : Lifetime} {x y : Value} {vs : List Value} {k : Nat}
    (hk : vs[k]? = some x) (h : η ∈ y.hidden) : η ∈ Values.hidden (vs.set k y) := by
  have hlt : k < vs.length := (List.getElem?_eq_some_iff.mp hk).1
  exact Values.mem_hidden_of_getElem (by simpa using hlt) (by simpa using h)

/-- The hidden lifetimes of a value are in the written value or in the overwritten one. -/
theorem Write.hidden_superset {w w' nt : Value} {P : PathElems} (h : Write w P nt w') :
    ∃ r, Read w P r ∧ ∀ η ∈ w.hidden, η ∈ w'.hidden ∨ η ∈ r.hidden := by
  induction h with
  | base hP _ => exact ⟨_, .base hP rfl, fun _ h => Or.inr h⟩
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      refine ⟨r, .fieldTuple rfl hl hP hr, fun η hη => ?_⟩
      simp only [Value.hidden] at hη ⊢
      rcases Values.mem_hidden_set_rev hl hη with h | h
      · exact Or.inl h
      · rcases hsup η h with h | h
        · exact Or.inl (Values.mem_hidden_set_self hl h)
        · exact Or.inr h
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      refine ⟨r, .fieldAdt rfl hl hP hr, fun η hη => ?_⟩
      simp only [Value.hidden, List.mem_append] at hη ⊢
      rcases hη with h | h
      · exact Or.inl (Or.inl h)
      · rcases Values.mem_hidden_set_rev hl h with h | h
        · exact Or.inl (Or.inr h)
        · rcases hsup η h with h | h
          · exact Or.inl (Or.inr (Values.mem_hidden_set_self hl h))
          · exact Or.inr h
  | var hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .var rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | derefBox hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .derefBox rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .derefMutBorrow rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .pinnedMutBorrow rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .cyclicMutBorrow rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .virtualMutLoan rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .fakeMutLoan rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | bot hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .bot rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .shrLoan rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .activatedResBorrow rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | resLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .resLoan rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .activatedResLoan rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .cyclicResLoan rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .ifThenElse rfl hP hr, by simpa only [Value.hidden] using hsup⟩

theorem Values.hidden_set_eq {x : Value} :
    ∀ {vs : List Value} {k : Nat} {y : Value}, vs[k]? = some y → x.hidden = y.hidden →
      Values.hidden (vs.set k x) = Values.hidden vs
  | [], _, _, h, _ => by simp at h
  | v :: vs, 0, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.hidden, he]
  | v :: vs, k + 1, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.hidden, Values.hidden_set_eq h he]

/-- Writing a value without hidden lifetimes over values without hidden lifetimes keeps the
    hidden list. -/
theorem Write.hidden_eq_of_nil {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hnt : nt.hidden = []) (hold : ∀ r, Read w P r → r.hidden = []) : w'.hidden = w.hidden := by
  induction h with
  | base hP hout =>
      subst hout
      rw [hnt, hold _ (.base hP rfl)]
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact Values.hidden_set_eq hl (ih hnt fun r hr => hold r (.fieldTuple rfl hl hP hr))
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      rw [Values.hidden_set_eq hl (ih hnt fun r hr => hold r (.fieldAdt rfl hl hP hr))]
  | var hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.var rfl hP hr)
  | derefBox hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.derefBox rfl hP hr)
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.derefMutBorrow rfl hP hr)
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.pinnedMutBorrow rfl hP hr)
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.cyclicMutBorrow rfl hP hr)
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.virtualMutLoan rfl hP hr)
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.fakeMutLoan rfl hP hr)
  | bot hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.bot rfl hP hr)
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.shrLoan rfl hP hr)
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.activatedResBorrow rfl hP hr)
  | resLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.resLoan rfl hP hr)
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.activatedResLoan rfl hP hr)
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.cyclicResLoan rfl hP hr)
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.ifThenElse rfl hP hr)

/-- Writing a value with the hidden list of the overwritten one keeps the hidden list. -/
theorem Write.hidden_eq {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hold : ∀ r, Read w P r → nt.hidden = r.hidden) : w'.hidden = w.hidden := by
  induction h with
  | base hP hout =>
      subst hout
      exact hold _ (.base hP rfl)
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact Values.hidden_set_eq hl (ih fun r hr => hold r (.fieldTuple rfl hl hP hr))
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      rw [Values.hidden_set_eq hl (ih fun r hr => hold r (.fieldAdt rfl hl hP hr))]
  | var hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.var rfl hP hr)
  | derefBox hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.derefBox rfl hP hr)
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.derefMutBorrow rfl hP hr)
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.pinnedMutBorrow rfl hP hr)
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.cyclicMutBorrow rfl hP hr)
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.virtualMutLoan rfl hP hr)
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.fakeMutLoan rfl hP hr)
  | bot hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.bot rfl hP hr)
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.shrLoan rfl hP hr)
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.activatedResBorrow rfl hP hr)
  | resLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.resLoan rfl hP hr)
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.activatedResLoan rfl hP hr)
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.cyclicResLoan rfl hP hr)
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.ifThenElse rfl hP hr)

theorem Env.mem_hidden_of_lookup {Ω : Env} {i : Nat} {w : Value} (hl : Ω.lookup i = some w) :
    ∀ η ∈ w.hidden, η ∈ Ω.hidden := by
  intro η hη
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
  simp only [Env.hidden, List.mem_flatMap]
  exact ⟨(b, w), hmem, hη⟩

private theorem List.flatMap_set_eq {α β : Type} (f : α → List β) :
    ∀ {l : List α} {i : Nat} {x y : α}, l[i]? = some y → f x = f y →
      (l.set i x).flatMap f = l.flatMap f
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [he]
  | a :: l, i + 1, x, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp [List.flatMap_set_eq f h he]

/-- An environment write of a value with the hidden list of the overwritten one keeps the
    hidden list of the environment. -/
theorem EnvWrite.hidden_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hnt : new.hidden = old.hidden) :
    Ω'.hidden = Ω.hidden := by
  cases hw with
  | @base root root' hl hw hΩ =>
      subst hΩ
      have hroot : root'.hidden = root.hidden := by
        refine hw.hidden_eq fun r hr' => ?_
        cases hr with
        | base hl' hinner =>
            have he := Option.some.inj (hl'.symm.trans hl)
            subst he
            rw [Read.det hr' hinner, hnt]
      obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, w⟩ := q
      change w = root at hqv
      subst hqv
      rw [Env.hidden, Env.hidden, Env.bindings_update Ω π.pos root' (b := b) (w := w)
        (by simpa using hq)]
      exact List.flatMap_set_eq _ (by simpa using hq) hroot

private theorem List.flatMap_set_perm {α β : Type} (f : α → List β) :
    ∀ {l : List α} {i : Nat} {x y : α}, l[i]? = some y → (f x).Perm (f y) →
      ((l.set i x).flatMap f).Perm (l.flatMap f)
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simpa using he.append_right (l.flatMap f)
  | a :: l, i + 1, x, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simpa using (List.flatMap_set_perm f h he).append_left (f a)

/-- Replacing a binding by a value with the same hidden list keeps the hidden list. -/
theorem Env.hidden_update_eq {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (hh : v'.hidden = v.hidden) :
    (Ω.update i v').hidden = Ω.hidden := by
  rw [Env.hidden, Env.hidden, Env.bindings_update Ω i v' hget]
  exact List.flatMap_set_eq _ hget hh

/-- `hidden_wf` survives replacing a binding by a value with the same hidden lifetimes (up to
    order), hidden fold anchors and, for a named binding, a BC view avoiding the hidden
    lifetimes. -/
theorem Env.HiddenWf.update {Γ : LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value}
    (h : Env.HiddenWf Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hperm : v'.hidden.Perm v.hidden) (hanc : v'.AnchorsHidden)
    (hnamed : ∀ x, b = .named x → Ω.hidden.toFinset ∩ v'.toBC.lifetimes = ∅) :
    (Ω.update i v').hidden.Perm Ω.hidden ∧ Env.HiddenWf Γ (Ω.update i v') := by
  have hp : (Ω.update i v').hidden.Perm Ω.hidden := by
    rw [Env.hidden, Env.hidden, Env.bindings_update Ω i v' hget]
    exact List.flatMap_set_perm _ hget hperm
  have hfin : (Ω.update i v').hidden.toFinset = Ω.hidden.toFinset :=
    Finset.ext fun a => by simp only [List.mem_toFinset, hp.mem_iff]
  obtain ⟨hnd, hdisj, hnm, hanchors⟩ := h
  refine ⟨hp, hp.nodup_iff.mpr hnd, hfin ▸ hdisj, ?_, ?_⟩
  · intro x w hw
    rw [hfin]
    rw [Env.bindings_update Ω i v' hget] at hw
    rcases List.mem_or_eq_of_mem_set hw with hw | he
    · exact hnm x w hw
    · cases he
      exact hnamed x rfl
  · intro b' w hw
    rw [Env.bindings_update Ω i v' hget] at hw
    rcases List.mem_or_eq_of_mem_set hw with hw | he
    · exact hanchors b' w hw
    · cases he
      exact hanc

/-- The hidden lifetimes of a value read in `Ω` are hidden lifetimes of `Ω`. -/
theorem EnvRead.hidden_subset {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v) :
    ∀ η ∈ v.hidden, η ∈ Ω.hidden := by
  cases h with
  | base hl hr => exact fun η hη => Env.mem_hidden_of_lookup hl η (hr.hidden_subset η hη)

/-- The hidden lifetimes of a binding of `Ω` are live in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.hiddenLive_of_lookup {Ω : Env} {i : Nat} {w : Value} (hl : Ω.lookup i = some w)
    (Γ : LftCtx) : w.HiddenLive (Γ.extend Ω.hidden []) :=
  fun η hη => (BC.LftCtx.extend_nil_live Γ Ω.hidden η).2 (Or.inr (Env.mem_hidden_of_lookup hl η hη))

/-- The hidden lifetimes of a value read in `Ω` are live in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem EnvRead.hiddenLive {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (Γ : LftCtx) : v.HiddenLive (Γ.extend Ω.hidden []) :=
  fun η hη => (BC.LftCtx.extend_nil_live Γ Ω.hidden η).2 (Or.inr (h.hidden_subset η hη))

theorem Env.mem_hidden_update {Ω : Env} {i : Nat} {w : Value} :
    ∀ η ∈ (Ω.update i w).hidden, η ∈ Ω.hidden ∨ η ∈ w.hidden := by
  intro η hη
  rcases hget : Ω.bindings[i]? with _ | ⟨b, w₀⟩
  · rw [Env.hidden, Env.bindings_update_of_none Ω i w hget] at hη
    exact Or.inl hη
  · rw [Env.hidden, Env.bindings_update Ω i w hget] at hη
    obtain ⟨p, hp, hηp⟩ := List.mem_flatMap.mp hη
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · exact Or.inl (List.mem_flatMap.mpr ⟨p, hp, hηp⟩)
    · exact Or.inr hηp

theorem Env.mem_hidden_update_rev {Ω : Env} {i : Nat} {w w₀ : Value}
    (hl : Ω.lookup i = some w₀) :
    ∀ η ∈ Ω.hidden, η ∈ (Ω.update i w).hidden ∨ η ∈ w₀.hidden := by
  intro η hη
  obtain ⟨p, hp, hηp⟩ := List.mem_flatMap.mp hη
  obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
  rw [Env.hidden, Env.bindings_update Ω i w (b := q.1) (w := q.2) (by simpa using hq)]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_eq_getElem hj] at hq
    cases Option.some.inj hq
    exact Or.inr (hqv ▸ hηp)
  · refine Or.inl (List.mem_flatMap.mpr ⟨Ω.bindings[j], ?_, hηp⟩)
    rw [List.mem_iff_getElem]
    exact ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

/-- Moving the value at `Pi` out of binding `i` into a new anonymous binding, leaving a value
    without hidden lifetimes behind, keeps the hidden lifetimes of the environment. -/
theorem Env.mem_hidden_move {Ω : Env} {i : Nat} {old v nt out : Value} {Pi : PathElems}
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out)
    (hnt : nt.hidden = []) :
    ∀ η, η ∈ (Env.consAnon v (Ω.update i out)).hidden ↔ η ∈ Ω.hidden := by
  intro η
  rw [Env.hidden_consAnon, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Env.mem_hidden_of_lookup hl η (hr.hidden_subset η h)
    · rcases Env.mem_hidden_update η h with h | h
      · exact h
      · rcases hw.hidden_subset η h with h | h
        · exact Env.mem_hidden_of_lookup hl η h
        · simp [hnt] at h
  · intro h
    rcases Env.mem_hidden_update_rev (w := out) hl η h with h | h
    · exact Or.inr h
    · obtain ⟨r, hr', hsup⟩ := hw.hidden_superset
      obtain rfl := Read.det hr hr'
      rcases hsup η h with h | h
      · exact Or.inr (Env.mem_hidden_of_lookup (Env.lookup_update_self hl) η h)
      · exact Or.inl h

/-- `Env.mem_hidden_move` at a place: moving the value read at `π` into a pushed value with
    the same hidden lifetimes, leaving a value without hidden lifetimes, keeps the hidden
    lifetimes of the environment. -/
theorem Env.mem_hidden_movePlace {Ω Ω' : Env} {π : Path} {v nt w : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nt Ω') (hnt : nt.hidden = [])
    (hwv : w.hidden = v.hidden) :
    ∀ η, η ∈ (Env.consAnon w Ω').hidden ↔ η ∈ Ω.hidden := by
  cases hr with
  | base hlook hread =>
      cases hw with
      | base hlook' hwrite hΩ =>
          have hold := Option.some.inj (hlook'.symm.trans hlook)
          subst hold
          subst hΩ
          intro η
          rw [← Env.mem_hidden_move hlook hread hwrite hnt η, Env.hidden_consAnon,
            Env.hidden_consAnon, hwv]

/-- Replacing the value at `Pi` of binding `i` by a value with the same hidden lifetimes (for
    instance a loan retaining it) keeps the hidden lifetimes of the environment. -/
theorem Env.mem_hidden_nest {Ω : Env} {i : Nat} {old v nt out : Value} {Pi : PathElems}
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out)
    (hnt : ∀ η, η ∈ nt.hidden ↔ η ∈ v.hidden) :
    ∀ η, η ∈ (Ω.update i out).hidden ↔ η ∈ Ω.hidden := by
  intro η
  constructor
  · intro h
    rcases Env.mem_hidden_update η h with h | h
    · exact h
    · rcases hw.hidden_subset η h with h | h
      · exact Env.mem_hidden_of_lookup hl η h
      · exact Env.mem_hidden_of_lookup hl η (hr.hidden_subset η ((hnt η).1 h))
  · intro h
    rcases Env.mem_hidden_update_rev (w := out) hl η h with h | h
    · exact h
    · obtain ⟨r, hr', hsup⟩ := hw.hidden_superset
      obtain rfl := Read.det hr hr'
      have hout := Env.mem_hidden_of_lookup (Env.lookup_update_self (t' := out) hl)
      rcases hsup η h with h | h
      · exact hout η h
      · exact hout η (hw.readback.hidden_subset η ((hnt η).2 h))

theorem Values.hidden_eq_of_get :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), vs'[i].hidden = vs[i].hidden) →
      Values.hidden vs' = Values.hidden vs
  | [], [], _, _ => rfl
  | v :: vs, v' :: vs', hlen, h => by
      simp only [Values.hidden]
      have h0 : v'.hidden = v.hidden := h 0 (by simp) (by simp)
      rw [h0, Values.hidden_eq_of_get (by simpa using hlen)
        (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi'))]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Ending lifetimes keeps the hidden lists (EndValue-Adt keeps `η⃗`). -/
theorem Value.EndLifetimes.hidden_eq {D : BC.DeclCtx} {Γ : LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Γ v') : v'.hidden = v.hidden := by
  induction h with
  | lit => subst_vars; rfl
  | var => subst_vars; simp only [Value.hidden]; assumption
  | mutLoan => subst_vars; rfl
  | cyclicMutLoan => subst_vars; rfl
  | fakeMutLoan => subst_vars; simp only [Value.hidden]; assumption
  | shrLoan => subst_vars; simp only [Value.hidden]; assumption
  | shrBorrow => subst_vars; rfl
  | deadShrBorrow => subst_vars; rfl
  | resBorrow => subst_vars; rfl
  | activatedResBorrow => subst_vars; simp only [Value.hidden]; assumption
  | cyclicResBorrow => subst_vars; rfl
  | resLoan => subst_vars; simp only [Value.hidden]; assumption
  | activatedResLoan => subst_vars; simp only [Value.hidden]; assumption
  | cyclicResLoan => subst_vars; simp only [Value.hidden]; assumption
  | box => subst_vars; simp only [Value.hidden]; assumption
  | botNone => subst_vars; rfl
  | botSome => subst_vars; simp only [Value.hidden]; assumption
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      exact Values.hidden_eq_of_get hlen fun i hi _ => ih i hi
  | mutBorrow => subst_vars; simp only [Value.hidden]; assumption
  | deadMutBorrow => subst_vars; rfl
  | cyclicMutBorrow => subst_vars; simp only [Value.hidden]; assumption
  | pinnedMutBorrow => subst_vars; simp only [Value.hidden]; assumption
  | virtualMutLoan => subst_vars; simp only [Value.hidden]; assumption
  | adt hv hv' _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      simp only [Value.hidden]
      rw [Values.hidden_eq_of_get hlen fun i hi _ => ih i hi]
  | cons hv hv' _ _ hlen _ ih =>
      subst hv hv'
      simp only [Value.hidden]
      exact Values.hidden_eq_of_get hlen fun i hi _ => ih i hi
  | fnPtr => subst_vars; rfl
  | ifThenElse => subst_vars; simp only [Value.hidden]; assumption

theorem Values.AnchorsHidden.of_get :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsHidden) →
      Values.AnchorsHidden vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨h 0 (by simp), Values.AnchorsHidden.of_get fun k hk => h (k + 1) (by simpa using hk)⟩

/-- Ending lifetimes keeps the fold anchors hidden: it only ends an anchor, never sets one. -/
theorem Value.EndLifetimes.anchorsHidden {D : BC.DeclCtx} {Γ : LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Γ v') : v.AnchorsHidden → v'.AnchorsHidden := by
  induction h with
  | lit => subst_vars; intro; trivial
  | var hv hv' _ ih => subst hv hv'; exact ih
  | mutLoan => subst_vars; intro; trivial
  | cyclicMutLoan => subst_vars; intro; trivial
  | fakeMutLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrBorrow => subst_vars; intro; trivial
  | deadShrBorrow => subst_vars; intro; trivial
  | resBorrow => subst_vars; intro; trivial
  | activatedResBorrow hv hv' _ _ _ ih => subst hv hv'; exact ih
  | cyclicResBorrow => subst_vars; intro; trivial
  | resLoan => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | activatedResLoan => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | cyclicResLoan => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | box hv hv' _ ih => subst hv hv'; exact ih
  | botNone => subst_vars; intro; trivial
  | botSome => subst_vars; intro; trivial
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro ha
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsHidden.get ha k (by omega))
  | mutBorrow => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | deadMutBorrow => subst_vars; intro; trivial
  | cyclicMutBorrow => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | pinnedMutBorrow => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | virtualMutLoan hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | adt hv hv' _ _ _ _ hlen _ hζ ih =>
      subst hv hv' hζ
      rintro ⟨rfl, ha⟩
      refine ⟨by simp [BC.LftCtx.endLft], ?_⟩
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsHidden.get ha k (by omega))
  | cons hv hv' _ _ hlen _ ih =>
      subst hv hv'
      rintro ⟨-, ha⟩
      refine ⟨rfl, ?_⟩
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsHidden.get ha k (by omega))
  | fnPtr => subst_vars; intro; trivial
  | ifThenElse hv hv' _ _ _ ih => subst hv hv'; exact ih

/-- Ending lifetimes resets the fold anchors that are dead in its context. -/
theorem Value.EndLifetimes.anchorsHidden_of_dead {D : BC.DeclCtx} {Γ : LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Γ v') : v.AnchorsDead Γ → v'.AnchorsHidden := by
  induction h with
  | lit => subst_vars; intro; trivial
  | var hv hv' _ ih => subst hv hv'; exact ih
  | mutLoan => subst_vars; intro; trivial
  | cyclicMutLoan => subst_vars; intro; trivial
  | fakeMutLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrBorrow => subst_vars; intro; trivial
  | deadShrBorrow => subst_vars; intro; trivial
  | resBorrow => subst_vars; intro; trivial
  | activatedResBorrow hv hv' _ _ _ ih => subst hv hv'; exact ih
  | cyclicResBorrow => subst_vars; intro; trivial
  | resLoan => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | activatedResLoan => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | cyclicResLoan => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | box hv hv' _ ih => subst hv hv'; exact ih
  | botNone => subst_vars; intro; trivial
  | botSome => subst_vars; intro; trivial
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro ha
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsDead.get ha k (by omega))
  | mutBorrow => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | deadMutBorrow => subst_vars; intro; trivial
  | cyclicMutBorrow => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | pinnedMutBorrow => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | virtualMutLoan hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | adt hv hv' _ _ _ _ hlen _ hζ ih =>
      subst hv hv' hζ
      rintro ⟨hd, ha⟩
      refine ⟨by simp [BC.LftCtx.endLft, hd], ?_⟩
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsDead.get ha k (by omega))
  | cons hv hv' _ _ hlen _ ih =>
      subst hv hv'
      rintro ⟨-, ha⟩
      refine ⟨rfl, ?_⟩
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsDead.get ha k (by omega))
  | fnPtr => subst_vars; intro; trivial
  | ifThenElse hv hv' _ _ _ ih => subst hv hv'; exact ih

theorem Values.AnchorsHidden.set {vs : List Value} {i : Nat} {x : Value}
    (h : Values.AnchorsHidden vs) (hx : x.AnchorsHidden) :
    Values.AnchorsHidden (vs.set i x) := by
  refine Values.AnchorsHidden.of_get fun k hk => ?_
  by_cases hki : k = i
  · subst hki
    simpa using hx
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact Values.AnchorsHidden.get h k (by simpa using hk)

/-- Writing a value with hidden fold anchors keeps the fold anchors hidden. -/
theorem Write.anchorsHidden {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hnt : nt.AnchorsHidden) : w.AnchorsHidden → w'.AnchorsHidden := by
  induction h with
  | base _ hout => subst hout; intro; exact hnt
  | var hv _ hout _ ih => subst hv hout; exact ih hnt
  | derefBox hv _ hout _ ih => subst hv hout; exact ih hnt
  | derefMutBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | pinnedMutBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | cyclicMutBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | virtualMutLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | fakeMutLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | bot hv _ hout _ _ => subst hv hout; intro; trivial
  | shrLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | activatedResBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | resLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | activatedResLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | cyclicResLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | fieldTuple hv hl _ hout _ ih =>
      subst hv hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsHidden.set ha (ih hnt (hget ▸ Values.AnchorsHidden.get ha _ hi))
  | fieldAdt hv hl _ hout _ ih =>
      subst hv hout
      rintro ⟨hζ, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ⟨hζ, Values.AnchorsHidden.set ha (ih hnt (hget ▸ Values.AnchorsHidden.get ha _ hi))⟩
  | ifThenElse hv _ hout _ ih => subst hv hout; exact ih hnt

/-- `Write.anchorsHidden` when the written value has hidden fold anchors only if the
    overwritten one has: below a bottom nothing is required. -/
theorem Write.anchorsHidden_of_read {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hold : ∀ r, Read w P r → r.AnchorsHidden → nt.AnchorsHidden) :
    w.AnchorsHidden → w'.AnchorsHidden := by
  induction h with
  | base hP hout => subst hout; exact hold _ (.base hP rfl)
  | var hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.var rfl hP hr)
  | derefBox hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.derefBox rfl hP hr)
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.derefMutBorrow rfl hP hr)
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.pinnedMutBorrow rfl hP hr)
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.cyclicMutBorrow rfl hP hr)
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.virtualMutLoan rfl hP hr)
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.fakeMutLoan rfl hP hr)
  | bot hv _ hout _ _ => subst hv hout; intro; trivial
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.shrLoan rfl hP hr)
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.activatedResBorrow rfl hP hr)
  | resLoan hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.resLoan rfl hP hr)
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.activatedResLoan rfl hP hr)
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.cyclicResLoan rfl hP hr)
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsHidden.set ha (ih (fun r hr => hold r (.fieldTuple rfl hl hP hr))
        (hget ▸ Values.AnchorsHidden.get ha _ hi))
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      rintro ⟨hζ, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ⟨hζ, Values.AnchorsHidden.set ha (ih (fun r hr => hold r (.fieldAdt rfl hl hP hr))
        (hget ▸ Values.AnchorsHidden.get ha _ hi))⟩
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      exact ih fun r hr => hold r (.ifThenElse rfl hP hr)

/-- A read along a path without bottoms keeps the fold anchors hidden. -/
theorem Read.anchorsHidden {w r : Value} {P : PathElems} (h : Read w P r)
    (hP : PathElem.bot ∉ P) : w.AnchorsHidden → r.AnchorsHidden := by
  induction h with
  | base _ hv => subst hv; exact id
  | var hv hp _ ih | derefBox hv hp _ ih | derefMutBorrow hv hp _ ih | pinnedMutBorrow hv hp _ ih
  | cyclicMutBorrow hv hp _ ih | virtualMutLoan hv hp _ ih | fakeMutLoan hv hp _ ih
  | shrLoan hv hp _ ih | activatedResBorrow hv hp _ ih | resLoan hv hp _ ih
  | activatedResLoan hv hp _ ih | cyclicResLoan hv hp _ ih | ifThenElse hv hp _ ih =>
      subst hv hp
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
  | bot _ hp _ _ =>
      subst hp
      exact absurd List.mem_cons_self hP
  | fieldTuple hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
        (hget ▸ Values.AnchorsHidden.get ha _ hi)
  | fieldAdt hv hl hp _ ih =>
      subst hv hp
      rintro ⟨-, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
        (hget ▸ Values.AnchorsHidden.get ha _ hi)

theorem Values.AnchorsDead.of_get {Γ : LftCtx} :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsDead Γ) →
      Values.AnchorsDead Γ vs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h 0 (by simp), Values.AnchorsDead.of_get fun k hk => h (k + 1) (by simpa using hk)⟩

theorem Values.AnchorsDead.set {Γ : LftCtx} {vs : List Value} {i : Nat} {x : Value}
    (h : Values.AnchorsDead Γ vs) (hx : x.AnchorsDead Γ) :
    Values.AnchorsDead Γ (vs.set i x) := by
  refine Values.AnchorsDead.of_get fun k hk => ?_
  by_cases hki : k = i
  · subst hki
    simpa using hx
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact Values.AnchorsDead.get h k (by simpa using hk)

/-- Writing a value whose fold anchors are dead keeps the fold anchors dead. -/
theorem Write.anchorsDead {Γ : LftCtx} {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hnt : nt.AnchorsDead Γ) : w.AnchorsDead Γ → w'.AnchorsDead Γ := by
  induction h with
  | base _ hout => subst hout; intro; exact hnt
  | var hv _ hout _ ih => subst hv hout; exact ih hnt
  | derefBox hv _ hout _ ih => subst hv hout; exact ih hnt
  | derefMutBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | pinnedMutBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | cyclicMutBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | virtualMutLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | fakeMutLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | bot hv _ hout _ _ => subst hv hout; intro; trivial
  | shrLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | activatedResBorrow hv _ hout _ ih => subst hv hout; exact ih hnt
  | resLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | activatedResLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | cyclicResLoan hv _ hout _ ih => subst hv hout; exact ih hnt
  | fieldTuple hv hl _ hout _ ih =>
      subst hv hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsDead.set ha (ih hnt (hget ▸ Values.AnchorsDead.get ha _ hi))
  | fieldAdt hv hl _ hout _ ih =>
      subst hv hout
      rintro ⟨hζ, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ⟨hζ, Values.AnchorsDead.set ha (ih hnt (hget ▸ Values.AnchorsDead.get ha _ hi))⟩
  | ifThenElse hv _ hout _ ih => subst hv hout; exact ih hnt

/-- A read along a path without bottoms keeps the fold anchors dead. -/
theorem Read.anchorsDead {Γ : LftCtx} {w r : Value} {P : PathElems} (h : Read w P r)
    (hP : PathElem.bot ∉ P) : w.AnchorsDead Γ → r.AnchorsDead Γ := by
  induction h with
  | base _ hv => subst hv; exact id
  | var hv hp _ ih | derefBox hv hp _ ih | derefMutBorrow hv hp _ ih | pinnedMutBorrow hv hp _ ih
  | cyclicMutBorrow hv hp _ ih | virtualMutLoan hv hp _ ih | fakeMutLoan hv hp _ ih
  | shrLoan hv hp _ ih | activatedResBorrow hv hp _ ih | resLoan hv hp _ ih
  | activatedResLoan hv hp _ ih | cyclicResLoan hv hp _ ih | ifThenElse hv hp _ ih =>
      subst hv hp
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
  | bot _ hp _ _ =>
      subst hp
      exact absurd List.mem_cons_self hP
  | fieldTuple hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
        (hget ▸ Values.AnchorsDead.get ha _ hi)
  | fieldAdt hv hl hp _ ih =>
      subst hv hp
      rintro ⟨-, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
        (hget ▸ Values.AnchorsDead.get ha _ hi)

theorem Values.hidden_set_perm {x y : Value} {R N : List Lifetime}
    (he : (x.hidden ++ R).Perm (y.hidden ++ N)) :
    ∀ {vs : List Value} {k : Nat}, vs[k]? = some y →
      (Values.hidden (vs.set k x) ++ R).Perm (Values.hidden vs ++ N)
  | [], _, h => by simp at h
  | v :: vs, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.perm_iff_count] at he ⊢
      intro a
      have := he a
      simp only [List.set_cons_zero, Values.hidden, List.count_append] at this ⊢
      omega
  | v :: vs, k + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.hidden, List.append_assoc]
      exact (Values.hidden_set_perm he h).append_left v.hidden

/-- Writing `nt` over the value `r` read at the same path exchanges their hidden lifetimes:
    `hidden(w') ++ hidden(r)` is a permutation of `hidden(w) ++ hidden(nt)`. -/
theorem Write.hidden_perm {w w' nt : Value} {P : PathElems} (h : Write w P nt w') :
    ∃ r, Read w P r ∧ (w'.hidden ++ r.hidden).Perm (w.hidden ++ nt.hidden) := by
  induction h with
  | base hP hout =>
      subst hout
      exact ⟨_, .base hP rfl, List.perm_append_comm⟩
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldTuple rfl hl hP hr, by
        simpa only [Value.hidden] using Values.hidden_set_perm hp hl⟩
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      refine ⟨r, .fieldAdt rfl hl hP hr, ?_⟩
      simp only [Value.hidden, List.append_assoc]
      exact (Values.hidden_set_perm hp hl).append_left _
  | var hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .var rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | derefBox hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .derefBox rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .derefMutBorrow rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .pinnedMutBorrow rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .cyclicMutBorrow rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .virtualMutLoan rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fakeMutLoan rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | bot hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .bot rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .shrLoan rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .activatedResBorrow rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | resLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .resLoan rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .activatedResLoan rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .cyclicResLoan rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .ifThenElse rfl hP hr, by simpa only [Value.hidden] using hp⟩

private theorem List.flatMap_set_perm_append {α β : Type} [DecidableEq β] (f : α → List β)
    {x y : α} :
    ∀ {l : List α} {i : Nat}, l[i]? = some y →
      ((l.set i x).flatMap f ++ f y).Perm (l.flatMap f ++ f x)
  | [], _, h => by simp at h
  | a :: l, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.perm_iff_count]
      intro c
      simp only [List.set_cons_zero, List.flatMap_cons, List.count_append]
      omega
  | a :: l, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.flatMap_cons, List.append_assoc]
      exact (List.flatMap_set_perm_append f h).append_left (f a)

/-- Swapping the value `v` at `Pi` of binding `i` with the head anonymous value `nt` permutes
    the hidden list of the environment. -/
theorem Env.hidden_swap_perm {Ω : Env} {i : Nat} {old v nt out : Value} {Pi : PathElems}
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out) :
    (v.hidden ++ (Ω.update i out).hidden).Perm (nt.hidden ++ Ω.hidden) := by
  obtain ⟨r, hr', hp⟩ := hw.hidden_perm
  obtain rfl := Read.det hr hr'
  obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b, w⟩ := q
  change w = old at hqv
  subst hqv
  have hget : Ω.bindings[i]? = some (b, w) := by simpa using hq
  have hs : ((Ω.update i out).hidden ++ w.hidden).Perm (Ω.hidden ++ out.hidden) := by
    rw [Env.hidden, Env.hidden, Env.bindings_update Ω i out hget]
    exact List.flatMap_set_perm_append _ hget
  rw [List.perm_iff_count] at hs hp ⊢
  intro c
  have h1 := hs c
  have h2 := hp c
  simp only [List.count_append] at h1 h2 ⊢
  omega

/-- Ending lifetimes keeps the hidden list of the environment. -/
theorem Env.EndLifetimes.hidden_eq {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Ω'.hidden = Ω.hidden := by
  unfold Env.hidden
  obtain ⟨-, h⟩ := h
  generalize Ω.bindings = bs at h ⊢
  generalize Ω'.bindings = bs' at h ⊢
  induction h with
  | nil => rfl
  | cons hhead _ ih =>
      simp only [List.flatMap_cons]
      rw [hhead.2.hidden_eq, ih]

/-- Frozen-ness only depends on the frozen lifetimes of the context. -/
theorem BC.Value.AllFrozen.mono
    {Γ Γ' : BC.LftCtx} {τ : BC.Value}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (h : τ.AllFrozen Γ) :
    τ.AllFrozen Γ' := by
  have hopt : ∀ α : Option BC.LftVar,
      BC.LftFrozenOptOrBound Γ α → BC.LftFrozenOptOrBound Γ' α := by
    intro α hα
    match α, hα with
    | none, hα => exact hα
    | some (.free a), hα => exact hfrozen hα
    | some (.bound b), hα => exact hα
  induction τ using BC.Value.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Value.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨fun α hα => hfrozen (h.1 α hα), fun τ' hmem => ihs τ' hmem (h.2.1 τ' hmem),
        ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact ihs τ hmem (h.2 τ hmem)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact fun υ hmem => ihυ υ hmem (h υ hmem)

/-- Dropping hidden lifetimes is a weakening. -/
theorem BC.Ctx.Le.extend_nil_subset (Γ : LftCtx) {X Y : List Lifetime}
    (h : ∀ a ∈ Y, a ∈ X) : BC.Ctx.Le (Γ.extend X []) (Γ.extend Y []) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' : c ∈ Γ.constraints := by
      simpa [LftCtx.extend, LftCtx.killSet] using hc
    exact BC.LftLe.assum (by simpa [LftCtx.extend, LftCtx.killSet] using hc')
  · intro x hx
    refine BC.LftDead.mem fun hY => hx ?_
    rcases (BC.LftCtx.extend_nil_live Γ Y x).1 hY with hΓ | hY
    · exact (BC.LftCtx.extend_nil_live Γ X x).2 (Or.inl hΓ)
    · exact (BC.LftCtx.extend_nil_live Γ X x).2 (Or.inr (h x hY))

/-- Membership in the lifetimes of a list of types. -/
theorem mem_foldl_union_lifetimes {l : List BC.Value} {acc : Finset Lifetime}
    {x : Lifetime} :
    x ∈ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ↔ x ∈ acc ∨ ∃ τ ∈ l, x ∈ τ.lifetimes := by
  induction l generalizing acc with
  | nil => simp
  | cons τ l ih =>
      rw [List.foldl_cons, ih, Finset.mem_union]
      constructor
      · rintro ((h | h) | ⟨σ, hσ, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, List.mem_cons_self, h⟩
        · exact Or.inr ⟨σ, List.mem_cons_of_mem _ hσ, h⟩
      · rintro (h | ⟨σ, hσ, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hσ with rfl | hσ
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨σ, hσ, h⟩

private theorem lifetimes_foldl_set_subset {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) {S : Finset Lifetime}
    (h : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ S) :
    ((vs.set i new).map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ⊆
      (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∪ S := by
  intro x hx
  obtain ⟨hi, hold⟩ := List.getElem?_eq_some_iff.mp hget
  rcases mem_foldl_union_lifetimes.mp hx with hx | ⟨τ, hτ, hxτ⟩
  · simp at hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hj' : j < vs.length := by simpa using hj
  by_cases hji : j = i
  · subst j
    simp only [List.getElem_set_self] at hxτ
    rcases Finset.mem_union.mp (h hxτ) with h' | h'
    · refine Finset.mem_union_left _ (mem_foldl_union_lifetimes.mpr (Or.inr ⟨old.toBC, ?_, h'⟩))
      exact List.mem_map.mpr ⟨old, hold ▸ List.getElem_mem hi, rfl⟩
    · exact Finset.mem_union_right _ h'
  · simp only [List.getElem_set_ne (Ne.symm hji)] at hxτ
    exact Finset.mem_union_left _ (mem_foldl_union_lifetimes.mpr
      (Or.inr ⟨vs[j].toBC, List.mem_map.mpr ⟨vs[j], List.getElem_mem hj', rfl⟩, hxτ⟩))

/-- Writing a subvalue adds to the lifetimes of the BC view at most those of the BC view of
    the written value. -/
theorem Write.toBC_lifetimes_subset {source target new : Value} {P : PathElems}
    (hwrite : Write source P new target) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes ∪ new.toBC.lifetimes := by
  induction hwrite with
  | base hP hout =>
      subst_vars
      exact Finset.subset_union_right
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact Finset.subset_union_left
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      intro x hx
      have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx h ⊢
      tauto
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      cases b with
      | false =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes,
            Finset.mem_union] at hx h ⊢
          tauto
      | true =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes,
            Finset.mem_union] at hx h ⊢
          tauto
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simpa only [Value.toBC] using ih
      | true =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx h ⊢
          tauto
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]; exact Finset.subset_union_left
          | true => simp only [Value.toBC]; exact Finset.subset_union_left
      | true =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx h ⊢
          tauto
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]; exact Finset.subset_union_left
      | true => simp only [Value.toBC]; exact Finset.subset_union_left
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.lifetimes]
      exact lifetimes_foldl_set_subset hget ih
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]; exact Finset.subset_union_left
          | some αs => simp only [Value.toBC]; exact Finset.subset_union_left
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact lifetimes_foldl_set_subset hget ih

private theorem lifetimes_foldl_set_visible {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) {S : Finset Lifetime}
    (h : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∨ S ⊆ old.toBC.lifetimes) :
    ((vs.set i new).map Value.toBC).foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ ⊆
        (vs.map Value.toBC).foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ ∨
      S ⊆ (vs.map Value.toBC).foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ := by
  rcases h with h | h
  · left
    simpa using lifetimes_foldl_set_subset hget (S := ∅) (by simpa using h)
  · right
    intro x hx
    obtain ⟨hi, hold⟩ := List.getElem?_eq_some_iff.mp hget
    exact mem_foldl_union_lifetimes.mpr (Or.inr ⟨old.toBC,
      List.mem_map.mpr ⟨old, hold ▸ List.getElem_mem hi, rfl⟩, h hx⟩)

/-- Visibility-aware form of `Write.toBC_lifetimes_subset`: either the path crosses a position
    whose BC view ignores its child, and the BC view of the written source loses no lifetime
    and gains none, or every position along the path shows its child, and the lifetimes of the
    BC view of the value read there are lifetimes of the BC view of the source. -/
theorem Write.toBC_lifetimes_visible {source target new old : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes ∨
      old.toBC.lifetimes ⊆ source.toBC.lifetimes := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have he := hread.det (.base rfl rfl)
      subst he
      exact .inr (Finset.Subset.refl _)
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      rcases ih (hread.after_child rfl) with h | h
      · left
        intro x hx
        have h' : x ∈ _ → _ := fun hx' => h (x := x) hx'
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx h' ⊢
        tauto
      · right
        intro x hx
        have h' := h hx
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
        tauto
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      rcases ih (hread.after_child rfl) with h | h
      · left
        intro x hx
        have h' : x ∈ _ → _ := fun hx' => h (x := x) hx'
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes,
              Finset.mem_union] at hx h' ⊢
            tauto
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.mem_union] at hx h' ⊢
            tauto
      · right
        intro x hx
        have h' := h hx
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes,
              Finset.mem_union]
            tauto
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.mem_union]
            tauto
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simpa only [Value.toBC] using ih (hread.after_child rfl)
      | true =>
          rcases ih (hread.after_child rfl) with h | h
          · left
            intro x hx
            have h' : x ∈ _ → _ := fun hx' => h (x := x) hx'
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx h' ⊢
            tauto
          · right
            intro x hx
            have h' := h hx
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
            tauto
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases res with
      | false =>
          cases vis with
          | false => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
          | true => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
      | true =>
          rcases ih (hread.after_child rfl) with h | h
          · left
            intro x hx
            have h' : x ∈ _ → _ := fun hx' => h (x := x) hx'
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx h' ⊢
            tauto
          · right
            intro x hx
            have h' := h hx
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
            tauto
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
      | true => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.lifetimes]
      exact lifetimes_foldl_set_visible hget (ih (hread.after_child hget))
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false =>
          cases αs with
          | none => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
          | some αs => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact lifetimes_foldl_set_visible hget (ih (hread.after_child hget))

/-! ### `outer_revealed_covered` from the current state

`Env.OuterRevealedCovered` exempts the hidden lifetimes. A lifetime hidden by a binding other than
the outer root it is read in is live and unconstrained in `Γ ∪ {hidden(Ω), ∅}`; such a lifetime
is covered by the state alone (`reports/bc3-assess-outer-bot.md` §2). This is what a step that
reveals a hidden lifetime (Reorg-Unfold) or drops one (a current-frame subtyping) needs. -/

/-- TODO(selfref): `reports/bc3-assess-outer-bot.md` §2, the inversion lemmas. Below a typed
    container `y` at a visible path of a named outer binding `root`, a node `u` other than a
    mutable borrow, read along a path crossing no forgettability source, with a hard initial
    lifetime `a` hidden by a binding other than `root` (so `a` is live and unconstrained in
    `Ξ = Γ ∪ {hidden(Ω), ∅}`, `hidden_wf`), has an ancestor-or-self `w` below `y` whose BC
    view is forgettable in `Ξ`. Missing, in this order:
    (1) the BC view of `u` mentions `a`: local well-formedness (`Value.WellFormed`, `α₀ ≤ α`
        for an ML, RB and RL, `α₀ ≤ β₀` for an RB) and the liveness of the currents
        (`Value.AllValidLifetimes`) force the current lifetime to be `a`; a cyclic reserved
        borrow lies inside its loan's content (`Env.ClosedCycles`), a forgettability source;
    (2) the stored type of `y` does not mention `a`: `hidden_wf` for the named view of `root`
        gives it for `τ_c` (PMB, CMB) and for the stored arguments of a folded `y`; the field
        types of a folded `y` are built from those and from `y`'s own hidden lifetimes, which do
        not contain `a` (`a ∉ root.hidden`); an anchored `y` is below a bottom (`anchors_hidden`)
        hence never at a visible path;
    (3) the inversion of the content typing (`has_type(Ξ, ∅, v_c, τ_c)`, or the field typing of a
        folded `y`) along the path of `u`: a view mentioning a live unconstrained `a` reaches an
        `a`-free type only through Subtype-Bot (Subtype-MutableLoan needs `a ≤ β`, hence
        `β = a`; Dead-Left needs `a` dead), whose premise is the forgettability of an
        ancestor-or-self, possibly through Forgettable-Subtype at a type argument (§1.3). -/
theorem Env.OuterRevealedCovered.hidden_elsewhere {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hcc : Env.ClosedCycles Ω) {x : String} {root : Value} {Q₀ : PathElems} {e : PathElem}
    {R : PathElems} {y c u : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings)
    (hvis : root.VisibleAlong Q₀) (hy : Read root Q₀ y) (hct : y.IsContentContainer)
    (hyc : y.childAt e = some c) (hu : Read c R u) (hfree : root.ForgetFreeAlong (Q₀ ++ e :: R))
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {a : Lifetime} (ha : a ∈ u.hardInitLfts) (hah : a ∈ Ω.hidden) (hroot : a ∉ root.hidden) :
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC (Γ.extend Ω.hidden []) Α inside w.toBC := by
  sorry

/-- The hard initial lifetimes of a node with valid lifetimes are live. -/
theorem Value.AllValidLifetimes.hardInitLfts_live {Γ : BC.LftCtx} {u : Value}
    (h : Value.AllValidLifetimes Γ u) : ∀ a ∈ u.hardInitLfts, BC.LftLive Γ a := by
  intro a ha
  cases u with
  | mutLoan => simp only [Value.hardInitLfts, Finset.mem_singleton] at ha; exact ha ▸ h.1
  | resLoan res =>
      cases res with
      | true =>
          simp only [Value.hardInitLfts, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact h.1
          · exact h.2.2.1
      | false =>
          simp only [Value.hardInitLfts, Bool.false_eq_true, if_false,
            Finset.mem_singleton] at ha
          exact ha ▸ h.2.2.1
  | resBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2.2.1
  | cyclicResLoan => simp only [Value.hardInitLfts, Finset.mem_singleton] at ha; exact ha ▸ h.1
  | cyclicResBorrow => simp only [Value.hardInitLfts, Finset.mem_singleton] at ha; exact ha ▸ h.1
  | bot o => cases o with | _ => simp [Value.hardInitLfts] at ha
  | _ => simp [Value.hardInitLfts] at ha

/-- **`outer_revealed_covered` holds vacuously when every live lifetime is frozen**: the hard
    initial lifetimes of every node are live in `Γ ∪ {hidden(Ω), ∅}` (`Env.AllValidLifetimes`),
    hence frozen or hidden. This is the state right after `freeze_all` (Eval-Call). -/
theorem Env.OuterRevealedCovered.of_live_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hal : Env.AllValidLifetimes Γ Ω) (hfr : Γ.live ⊆ Γ.frozen) :
    Env.OuterRevealedCovered D Δ Γ Ω := by
  intro x root Q₀ e R y c u hmem _ hy _ hyc hu _ _ ⟨a, ha, hfz, hh⟩
  have hroot := hal _ (Env.mem_bindings_of_mem_outFrames hmem)
  have hu' := Value.AllValidLifetimes.read hroot (hy.append (Read.cons_iff.mpr ⟨c, hyc, hu⟩))
  rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 (hu'.hardInitLfts_live a ha) with hl | hl
  · exact absurd (hfr hl) hfz
  · exact absurd hl hh

theorem Env.hidden_of_mem_bindings {Ω : Env} {b : BC.Binder} {v : Value} (hm : (b, v) ∈ Ω.bindings)
    {a : Lifetime} (ha : a ∈ v.hidden) : a ∈ Ω.hidden :=
  List.mem_flatMap.mpr ⟨(b, v), hm, ha⟩

/-- **A step that keeps the outer frames and may drop or reveal hidden lifetimes keeps
    `outer_revealed_covered`**: a dropped or revealed hidden lifetime was hidden by a binding other
    than the outer root (which the step keeps), so `Env.OuterRevealedCovered.hidden_elsewhere`
    covers it in the source; the covers move to the target context, a weakening. -/
theorem Env.OuterRevealedCovered.of_outFrames_reveal {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hcc : Env.ClosedCycles Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hle : BC.Ctx.Le (Γ.extend Ω.hidden []) (Γ'.extend Ω'.hidden [])) :
    Env.OuterRevealedCovered D Δ Γ' Ω' := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  have hmem₀ := hout _ hmem
  by_cases hah : a ∈ Ω.hidden
  · have hroot : a ∉ root.hidden := fun hr =>
      hh (Env.hidden_of_mem_bindings (Env.mem_bindings_of_mem_outFrames hmem) hr)
    obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := Env.OuterRevealedCovered.hidden_elsewhere hwf
      hhw hcc hmem₀ hvis hy hct hyc hu hfree hmb ha hah hroot
    exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩
  · obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ :=
      h x root Q₀ e R y c u hmem₀ hvis hy hct hyc hu hfree hmb
        ⟨a, ha, fun hf => hfz (hfrozen hf), hah⟩
    exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩

end BorrowCheck.LLBCA

end
