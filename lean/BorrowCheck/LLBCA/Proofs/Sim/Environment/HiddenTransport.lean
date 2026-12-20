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
  | fieldVariants hv hl _ _ ih =>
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
  | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih | deadShrBorrow hv _ _ ih | deadMutBorrow hv _ _ ih | shrLoan hv _ _ ih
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
  | fieldVariants hv hl _ hout _ ih =>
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
  | bot hv _ hout _ ih | deadShrBorrow hv _ hout _ ih | deadMutBorrow hv _ hout _ ih | shrLoan hv _ hout _ ih | activatedResBorrow hv _ hout _ ih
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
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      refine ⟨r, .fieldVariants rfl hl hP hr, fun η hη => ?_⟩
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
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .deadShrBorrow rfl hP hr, by simpa only [Value.hidden] using hsup⟩
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hsup⟩ := ih
      exact ⟨r, .deadMutBorrow rfl hP hr, by simpa only [Value.hidden] using hsup⟩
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
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact Values.hidden_set_eq hl (ih hnt fun r hr => hold r (.fieldVariants rfl hl hP hr))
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
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.deadShrBorrow rfl hP hr)
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih hnt fun r hr => hold r (.deadMutBorrow rfl hP hr)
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
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact Values.hidden_set_eq hl (ih fun r hr => hold r (.fieldVariants rfl hl hP hr))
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
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.deadShrBorrow rfl hP hr)
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.hidden]
      exact ih fun r hr => hold r (.deadMutBorrow rfl hP hr)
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
  | deadShrBorrowNone => subst_vars; rfl
  | resBorrow => subst_vars; rfl
  | activatedResBorrow => subst_vars; simp only [Value.hidden]; assumption
  | cyclicResBorrow => subst_vars; rfl
  | resLoan => subst_vars; simp only [Value.hidden]; assumption
  | activatedResLoan => subst_vars; simp only [Value.hidden]; assumption
  | cyclicResLoan => subst_vars; simp only [Value.hidden]; assumption
  | box => subst_vars; simp only [Value.hidden]; assumption
  | botNone => subst_vars; rfl
  | botSome | deadMutBorrowSome | deadShrBorrowSome => subst_vars; simp only [Value.hidden]; assumption
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      exact Values.hidden_eq_of_get hlen fun i hi _ => ih i hi
  | variants hv hv' hlen _ _ ih =>
      subst hv hv'
      exact Values.hidden_eq_of_get hlen fun i hi _ => ih i hi
  | mutBorrow => subst_vars; simp only [Value.hidden]; assumption
  | deadMutBorrowNone => subst_vars; rfl
  | cyclicMutBorrow => subst_vars; simp only [Value.hidden]; assumption
  | pinnedMutBorrow => subst_vars; simp only [Value.hidden]; assumption
  | virtualMutLoan => subst_vars; simp only [Value.hidden]; assumption
  | adt hv hv' _ _ _ _ _ hlen _ _ ih =>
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
  | deadShrBorrowNone => subst_vars; intro; trivial
  | resBorrow => subst_vars; intro; trivial
  | activatedResBorrow hv hv' _ _ _ ih => subst hv hv'; exact ih
  | cyclicResBorrow => subst_vars; intro; trivial
  | resLoan => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | activatedResLoan => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | cyclicResLoan => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | box hv hv' _ ih => subst hv hv'; exact ih
  | botNone => subst_vars; intro; trivial
  | botSome | deadMutBorrowSome | deadShrBorrowSome => subst_vars; intro; trivial
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro ha
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsHidden.get ha k (by omega))
  | variants hv hv' hlen _ _ ih =>
      subst hv hv'
      intro ha
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsHidden.get ha k (by omega))
  | mutBorrow => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | deadMutBorrowNone => subst_vars; intro; trivial
  | cyclicMutBorrow => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | pinnedMutBorrow => subst_vars; simp only [Value.AnchorsHidden]; assumption
  | virtualMutLoan hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | adt hv hv' _ _ _ _ _ hlen _ hζ ih =>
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
  | deadShrBorrowNone => subst_vars; intro; trivial
  | resBorrow => subst_vars; intro; trivial
  | activatedResBorrow hv hv' _ _ _ ih => subst hv hv'; exact ih
  | cyclicResBorrow => subst_vars; intro; trivial
  | resLoan => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | activatedResLoan => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | cyclicResLoan => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | box hv hv' _ ih => subst hv hv'; exact ih
  | botNone => subst_vars; intro; trivial
  | botSome | deadMutBorrowSome | deadShrBorrowSome => subst_vars; intro; trivial
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro ha
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsDead.get ha k (by omega))
  | variants hv hv' hlen _ _ ih =>
      subst hv hv'
      intro ha
      exact Values.AnchorsHidden.of_get fun k hk =>
        ih k (by omega) (Values.AnchorsDead.get ha k (by omega))
  | mutBorrow => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | deadMutBorrowNone => subst_vars; intro; trivial
  | cyclicMutBorrow => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | pinnedMutBorrow => subst_vars; simp only [Value.AnchorsHidden, Value.AnchorsDead]; assumption
  | virtualMutLoan hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | adt hv hv' _ _ _ _ _ hlen _ hζ ih =>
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
  | bot hv _ hout _ _ | deadShrBorrow hv _ hout _ _ | deadMutBorrow hv _ hout _ _ => subst hv hout; intro; trivial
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
  | fieldVariants hv hl _ hout _ ih =>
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
  | bot hv _ hout _ _ | deadShrBorrow hv _ hout _ _ | deadMutBorrow hv _ hout _ _ => subst hv hout; intro; trivial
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
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsHidden.set ha (ih (fun r hr => hold r (.fieldVariants rfl hl hP hr))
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
  | bot _ hp _ _ | deadShrBorrow _ hp _ _ | deadMutBorrow _ hp _ _ =>
      subst hp
      exact absurd List.mem_cons_self hP
  | fieldTuple hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
        (hget ▸ Values.AnchorsHidden.get ha _ hi)
  | fieldVariants hv hl hp _ ih =>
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
  | bot hv _ hout _ _ | deadShrBorrow hv _ hout _ _ | deadMutBorrow hv _ hout _ _ => subst hv hout; intro; trivial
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
  | fieldVariants hv hl _ hout _ ih =>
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
  | bot _ hp _ _ | deadShrBorrow _ hp _ _ | deadMutBorrow _ hp _ _ =>
      subst hp
      exact absurd List.mem_cons_self hP
  | fieldTuple hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (fun h => hP (List.mem_cons_of_mem _ h))
        (hget ▸ Values.AnchorsDead.get ha _ hi)
  | fieldVariants hv hl hp _ ih =>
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
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldVariants rfl hl hP hr, by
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
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .deadShrBorrow rfl hP hr, by simpa only [Value.hidden] using hp⟩
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .deadMutBorrow rfl hP hr, by simpa only [Value.hidden] using hp⟩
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

theorem Values.folds_set_perm {x y : Value} {R N : List (List Lifetime × Option Lifetime)}
    (he : (x.folds ++ R).Perm (y.folds ++ N)) :
    ∀ {vs : List Value} {k : Nat}, vs[k]? = some y →
      (Values.folds (vs.set k x) ++ R).Perm (Values.folds vs ++ N)
  | [], _, h => by simp at h
  | v :: vs, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.perm_iff_count] at he ⊢
      intro a
      have := he a
      simp only [List.set_cons_zero, Values.folds, List.count_append] at this ⊢
      omega
  | v :: vs, k + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.folds, List.append_assoc]
      exact (Values.folds_set_perm he h).append_left v.folds

/-- Writing `nt` over the value `r` read at the same path exchanges their folds:
    `folds(w') ++ folds(r)` is a permutation of `folds(w) ++ folds(nt)`. -/
theorem Write.folds_perm {w w' nt : Value} {P : PathElems} (h : Write w P nt w') :
    ∃ r, Read w P r ∧ (w'.folds ++ r.folds).Perm (w.folds ++ nt.folds) := by
  induction h with
  | base hP hout =>
      subst hout
      exact ⟨_, .base hP rfl, List.perm_append_comm⟩
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldTuple rfl hl hP hr, by
        simpa only [Value.folds] using Values.folds_set_perm hp hl⟩
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldVariants rfl hl hP hr, by
        simpa only [Value.folds, List.cons_append] using (Values.folds_set_perm hp hl).cons _⟩
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      refine ⟨r, .fieldAdt rfl hl hP hr, ?_⟩
      simp only [Value.folds, List.cons_append]
      exact (Values.folds_set_perm hp hl).cons _
  | var hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .var rfl hP hr, by simpa only [Value.folds] using hp⟩
  | derefBox hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .derefBox rfl hP hr, by simpa only [Value.folds] using hp⟩
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .derefMutBorrow rfl hP hr, by simpa only [Value.folds] using hp⟩
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .pinnedMutBorrow rfl hP hr, by simpa only [Value.folds] using hp⟩
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .cyclicMutBorrow rfl hP hr, by simpa only [Value.folds] using hp⟩
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .virtualMutLoan rfl hP hr, by simpa only [Value.folds] using hp⟩
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fakeMutLoan rfl hP hr, by simpa only [Value.folds] using hp⟩
  | bot hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .bot rfl hP hr, by simpa only [Value.folds] using hp⟩
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .deadShrBorrow rfl hP hr, by simpa only [Value.folds] using hp⟩
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .deadMutBorrow rfl hP hr, by simpa only [Value.folds] using hp⟩
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .shrLoan rfl hP hr, by simpa only [Value.folds] using hp⟩
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .activatedResBorrow rfl hP hr, by simpa only [Value.folds] using hp⟩
  | resLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .resLoan rfl hP hr, by simpa only [Value.folds] using hp⟩
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .activatedResLoan rfl hP hr, by simpa only [Value.folds] using hp⟩
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .cyclicResLoan rfl hP hr, by simpa only [Value.folds] using hp⟩
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .ifThenElse rfl hP hr, by simpa only [Value.folds] using hp⟩

/-- Swapping the value `v` at `Pi` of binding `i` with the head anonymous value `nt` permutes
    the folds of the environment. -/
theorem Env.folds_swap_perm {Ω : Env} {i : Nat} {old v nt out : Value} {Pi : PathElems}
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out) :
    (v.folds ++ (Ω.update i out).folds).Perm (nt.folds ++ Ω.folds) := by
  obtain ⟨r, hr', hp⟩ := hw.folds_perm
  obtain rfl := Read.det hr hr'
  obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b, w⟩ := q
  change w = old at hqv
  subst hqv
  have hget : Ω.bindings[i]? = some (b, w) := by simpa using hq
  have hs : ((Ω.update i out).folds ++ w.folds).Perm (Ω.folds ++ out.folds) := by
    rw [Env.folds, Env.folds, Env.bindings_update Ω i out hget]
    exact List.flatMap_set_perm_append _ hget
  rw [List.perm_iff_count] at hs hp ⊢
  intro c
  have h1 := hs c
  have h2 := hp c
  simp only [List.count_append] at h1 h2 ⊢
  omega


/-- Moving a value out of a binding into a new anonymous binding, leaving a value without folds,
    keeps `Γ^Ω`. -/
theorem Env.hctx_move (Γ : LftCtx) {Ω : Env} {i : Nat} {old v nt out : Value} {Pi : PathElems}
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out)
    (hnt : nt.folds = []) : Env.hctx Γ (Env.consAnon v (Ω.update i out)) = Env.hctx Γ Ω := by
  have hp := Env.folds_swap_perm hl hr hw
  rw [hnt, List.nil_append] at hp
  exact Env.hctx_eq_of_folds_mem fun f => by
    rw [Env.folds_consAnon]
    exact hp.mem_iff

/-- **P5 (anchor-set invariance), base case.** A write keeps the hidden lifetimes and the anchor
    pairs of the environment when the written value has the folds of the overwritten one, up to
    permutation. -/
theorem Env.hctx_eq_of_folds_perm {Γ : LftCtx} {Ω₁ Ω₂ : Env} (h : Ω₁.folds.Perm Ω₂.folds)
    (hu : Ω₁.upConstraints = Ω₂.upConstraints := by rfl) :
    Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂ :=
  Env.hctx_congr (fun x => by
      rw [Env.hidden_eq_folds, Env.hidden_eq_folds, List.mem_flatMap, List.mem_flatMap]
      exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, h.mem_iff.mp hf, hx⟩,
        fun ⟨f, hf, hx⟩ => ⟨f, h.mem_iff.mpr hf, hx⟩⟩)
    (fun p => by
      simp only [Env.anchors, List.mem_flatMap]
      exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, h.mem_iff.mp hf, hx⟩,
        fun ⟨f, hf, hx⟩ => ⟨f, h.mem_iff.mpr hf, hx⟩⟩) hu

/-- A write whose new value has the folds of the overwritten one keeps `Γ^Ω`. -/
theorem EnvWrite.hctx_eq {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hf : new.folds = old.folds) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          have h := Env.folds_swap_perm hl hinner hwv
          rw [hf] at h
          exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp h)

/-- `Γ^Ω` is unchanged by folds without hidden lifetimes (they add neither hidden lifetimes nor
    anchor pairs). -/
theorem Env.hctx_eq_of_folds_perm_nil {Γ : LftCtx} {Ω₁ Ω₂ : Env}
    {L : List (List Lifetime × Option Lifetime)}
    (h : Ω₁.folds.Perm (L ++ Ω₂.folds)) (hL : ∀ f ∈ L, f.1 = [])
    (hu : Ω₁.upConstraints = Ω₂.upConstraints := by rfl) :
    Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂ :=
  Env.hctx_congr
    (fun x => by
      rw [Env.hidden_eq_folds, Env.hidden_eq_folds, List.mem_flatMap, List.mem_flatMap]
      constructor
      · rintro ⟨f, hf, hx⟩
        rcases List.mem_append.mp (h.mem_iff.mp hf) with hf' | hf'
        · rw [hL f hf'] at hx
          cases hx
        · exact ⟨f, hf', hx⟩
      · rintro ⟨f, hf, hx⟩
        exact ⟨f, h.mem_iff.mpr (List.mem_append_right _ hf), hx⟩)
    (fun p => by
      simp only [Env.anchors, List.mem_flatMap]
      constructor
      · rintro ⟨f, hf, hx⟩
        rcases List.mem_append.mp (h.mem_iff.mp hf) with hf' | hf'
        · simp [foldAnchors, hL f hf'] at hx
        · exact ⟨f, hf', hx⟩
      · rintro ⟨f, hf, hx⟩
        exact ⟨f, h.mem_iff.mpr (List.mem_append_right _ hf), hx⟩) hu

/-- The folds of a value without hidden lifetimes have empty hidden lists. -/
theorem Value.folds_fst_nil_of_hidden_nil {v : Value} (h : v.hidden = []) :
    ∀ f ∈ v.folds, f.1 = [] := by
  rw [Value.hidden_eq_folds, List.flatMap_eq_nil_iff] at h
  exact h

/-- Moving the value at `π` into a new anonymous binding, leaving a value without hidden
    lifetimes, keeps `Γ^Ω`. -/
theorem Env.hctx_movePlace (Γ : LftCtx) {Ω Ω' : Env} {π : Path} {v nv : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nv Ω') (hnv : nv.hidden = []) :
    Env.hctx Γ (Env.consAnon v Ω') = Env.hctx Γ Ω := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          refine Env.hctx_eq_of_folds_perm_nil (L := nv.folds) ?_
            (Value.folds_fst_nil_of_hidden_nil hnv)
          rw [Env.folds_consAnon]
          exact Env.folds_swap_perm hl hinner hwv

/-- `Γ^Ω` after pushing a value only depends on its folds. -/
theorem Env.hctx_consAnon_congr (Γ : LftCtx) {Ω : Env} {v w : Value} (h : w.folds = v.folds) :
    Env.hctx Γ (Env.consAnon w Ω) = Env.hctx Γ (Env.consAnon v Ω) :=
  Env.hctx_eq_of_folds_mem fun f => by rw [Env.folds_consAnon, Env.folds_consAnon, h]

/-- `Env.hctx_movePlace`, pushing a value with the folds of the moved one. -/
theorem Env.hctx_movePlaceWith (Γ : LftCtx) {Ω Ω' : Env} {π : Path} {v nv w : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nv Ω') (hnv : nv.hidden = [])
    (hwv : w.folds = v.folds) : Env.hctx Γ (Env.consAnon w Ω') = Env.hctx Γ Ω := by
  rw [← Env.hctx_movePlace Γ hr hw hnv]
  exact Env.hctx_eq_of_folds_mem fun f => by rw [Env.folds_consAnon, Env.folds_consAnon, hwv]

mutual
/-- The fold anchors of a value with valid lifetimes are valid. -/
theorem Value.AllValidLifetimes.foldAnchor_live {Γ : BC.LftCtx} :
    ∀ (v : Value), v.AllValidLifetimes Γ → ∀ f ∈ v.folds, BC.LftValid Γ f.2
  | .lit _ _, _, f, hf => by simp [Value.folds] at hf
  | .var _ v, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h f hf
  | .tuple vs, h, f, hf => Values.AllValidLifetimes.foldAnchor_live vs h f hf
  | .variants _ _ _ vs _, h, f, hf => by
      simp only [Value.folds, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact BC.LftValid_none
      · exact Values.AllValidLifetimes.foldAnchor_live vs h.1 f hf
  | .mutLoan .., _, f, hf => by simp [Value.folds] at hf
  | .mutBorrow _ _ _ _ _ v, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h.2.2.2.2 f hf
  | .deadMutBorrow _ _ _ _ _ none, _, f, hf => by simp [Value.folds] at hf
  | .deadMutBorrow _ _ _ _ _ (some v), h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.2.2.2 f hf
  | .cyclicMutLoan .., _, f, hf => by simp [Value.folds] at hf
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.2.2.2.2 f hf
  | .pinnedMutBorrow _ _ _ _ _ _ v, h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.2.2.2 f hf
  | .virtualMutLoan _ _ v _ _, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h.2.2.1 f hf
  | .fakeMutLoan _ v, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h.2 f hf
  | .shrLoan _ _ _ v, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h.2 f hf
  | .shrBorrow .., _, f, hf => by simp [Value.folds] at hf
  | .deadShrBorrow _ _ _ none, _, f, hf => by simp [Value.folds] at hf
  | .deadShrBorrow _ _ _ (some v), h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.2 f hf
  | .resBorrow .., _, f, hf => by simp [Value.folds] at hf
  | .activatedResBorrow _ _ _ _ v, h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.1 f hf
  | .cyclicResBorrow .., _, f, hf => by simp [Value.folds] at hf
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.2.2.1 f hf
  | .activatedResLoan _ _ _ _ _ v, h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.1 f hf
  | .cyclicResLoan _ _ _ _ _ _ _ v, h, f, hf =>
      Value.AllValidLifetimes.foldAnchor_live v h.2.2.2.1 f hf
  | .box v, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h f hf
  | .adt _ _ _ none _ vs _ _ _, h, f, hf => by
      simp only [Value.folds, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact h.1
      · exact Values.AllValidLifetimes.foldAnchor_live vs h.2 f hf
  | .adt _ _ _ (some _) _ vs _ _ _, h, f, hf => by
      simp only [Value.folds, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact h.2.2.2.1
      · exact Values.AllValidLifetimes.foldAnchor_live vs h.2.2.2.2 f hf
  | .bot none _, _, f, hf => by simp [Value.folds] at hf
  | .bot (some v) _, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h f hf
  | .fnPtr .., _, f, hf => by simp [Value.folds] at hf
  | .ifThenElse _ _ v _ _, h, f, hf => Value.AllValidLifetimes.foldAnchor_live v h.1 f hf

theorem Values.AllValidLifetimes.foldAnchor_live {Γ : BC.LftCtx} :
    ∀ (vs : List Value), Values.AllValidLifetimes Γ vs → ∀ f ∈ Values.folds vs, BC.LftValid Γ f.2
  | [], _, f, hf => by simp [Values.folds] at hf
  | v :: vs, h, f, hf => by
      simp only [Values.folds, List.mem_append] at hf
      rcases hf with hf | hf
      · exact Value.AllValidLifetimes.foldAnchor_live v h.1 f hf
      · exact Values.AllValidLifetimes.foldAnchor_live vs h.2 f hf
end

/-- A lifetime that is neither live in `Γ` nor hidden anchors no fold of an environment with
    valid lifetimes. -/
theorem Env.AllValidLifetimes.anchor_ne {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (h : Env.AllValidLifetimes Γ Ω) (hα : α ∉ Γ.live) (hαX : α ∉ Ω.hidden) :
    ∀ p ∈ Ω.anchors, p.1 ≠ α := by
  rintro ⟨ζ, η⟩ hp rfl
  obtain ⟨ηs, hf, -⟩ := Env.mem_anchors.mp hp
  obtain ⟨b, hb, hfb⟩ := List.mem_flatMap.mp hf
  have hl : BC.LftValid (Env.hctx Γ Ω) (some ζ) :=
    Value.AllValidLifetimes.foldAnchor_live b.2 (h b hb) _ hfb
  rcases Finset.mem_union.mp (BC.LftValid_some.mp hl) with hl | hl
  · exact hα hl
  · exact hαX (List.mem_toFinset.mp hl)

/-- Adding a live lifetime that anchors no fold and is no upward hidden target commutes with the
    hidden extension. -/
theorem Env.hctx_addLive {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hanch : ∀ p ∈ Ω.anchors, p.1 ≠ α)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ≠ α) :
    Env.hctx (Γ.addLive α) Ω = (Env.hctx Γ Ω).addLive α := by
  apply BC.LftCtx.ext
  · ext x
    change x ∈ insert α Γ.live ∪ Ω.hidden.toFinset ↔ x ∈ insert α (Γ.live ∪ Ω.hidden.toFinset)
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  · rfl
  · ext c
    change c ∈ (Env.hctx (Γ.addLive α) Ω).constraints ↔ c ∈ (Env.hctx Γ Ω).constraints
    simp only [Env.mem_hctx_constraints]
    constructor
    · rintro (hc | ⟨hp, hs⟩ | ⟨hcu, hsh, hll, hnh⟩)
      · exact .inl hc
      · refine .inr (.inl ⟨hp, ?_⟩)
        rcases hs with hs | hs
        · rcases Finset.mem_insert.mp hs with hs | hs
          · exact absurd hs (hanch _ hp)
          · exact .inl hs
        · exact .inr hs
      · refine .inr (.inr ⟨hcu, hsh, ?_, hnh⟩)
        rcases Finset.mem_insert.mp hll with hll | hll
        · exact absurd hll (hup c hcu)
        · exact hll
    · rintro (hc | ⟨hp, hs⟩ | ⟨hcu, hsh, hll, hnh⟩)
      · exact .inl hc
      · refine .inr (.inl ⟨hp, ?_⟩)
        rcases hs with hs | hs
        · exact .inl (Finset.mem_insert_of_mem hs)
        · exact .inr hs
      · exact .inr (.inr ⟨hcu, hsh, Finset.mem_insert_of_mem hll, hnh⟩)

/-- A fresh lifetime that is not hidden and anchors no fold is fresh in `Γ^Ω`. -/
theorem Env.hctx_fresh {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime} (hfresh : Γ.fresh α)
    (hαX : α ∉ Ω.hidden) (hanch : ∀ p ∈ Ω.anchors, p.1 ≠ α) : (Env.hctx Γ Ω).fresh α := by
  refine ⟨fun hl => ?_, fun hf => ?_, fun c hc => ?_⟩
  · rcases Finset.mem_union.mp hl with hl | hl
    · exact hfresh.1 hl
    · exact hαX (List.mem_toFinset.mp hl)
  · rcases Finset.mem_union.mp hf with hf | hf
    · exact hfresh.2.1 hf
    · exact hαX (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hf))
  · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hp, -⟩ | ⟨-, hsh, hll, -⟩
    · exact hfresh.2.2 c hc
    · exact ⟨hanch _ hp, fun he => hαX (he ▸ Env.mem_hidden_of_mem_anchors hp)⟩
    · exact ⟨fun he => hαX (he ▸ hsh), fun he => hfresh.1 (he ▸ hll)⟩

/-- Ending lifetimes keeps the hidden list of the environment. -/
theorem Env.EndLifetimes.hidden_eq {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Ω'.hidden = Ω.hidden := by
  unfold Env.hidden
  obtain ⟨-, h, -⟩ := h
  generalize Ω.bindings = bs at h ⊢
  generalize Ω'.bindings = bs' at h ⊢
  induction h with
  | nil => rfl
  | cons hhead _ ih =>
      simp only [List.flatMap_cons]
      rw [hhead.2.hidden_eq, ih]

/-- Frozen-ness only depends on the frozen lifetimes of the context. -/
theorem BC.Ty.AllFrozen.mono
    {Γ Γ' : BC.LftCtx} {τ : BC.Ty}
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
  induction τ using BC.Ty.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Ty.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨fun α hα => hfrozen (h.1 α hα), fun τ' hmem => ihs τ' hmem (h.2.1 τ' hmem),
        ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | tuple τs ihs =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | variants T τs V _ ihV =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun υs hυs υ hmem => ihV υs hυs υ hmem (h υs hυs υ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ihs =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact ihs τ hmem (h.2 τ hmem)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun υ hmem => ihυ υ hmem (h υ hmem)

/-- Dropping hidden lifetimes is a weakening. -/
theorem BC.Ctx.Le.extend_nil_subset (Γ : LftCtx) {X Y : List Lifetime}
    (h : ∀ a ∈ Y, a ∈ X) : BC.Ctx.Le (Γ.extend X []) (Γ.extend Y []) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' : c ∈ Γ.constraints := by
      simpa [LftCtx.extend, LftCtx.kill] using hc
    exact BC.LftLe.assum (by simpa [LftCtx.extend, LftCtx.kill] using hc')
  · intro x hx
    refine BC.LftDead.dead rfl fun hY => hx ?_
    rcases (BC.LftCtx.extend_nil_live Γ Y x).1 hY with hΓ | hY
    · exact (BC.LftCtx.extend_nil_live Γ X x).2 (Or.inl hΓ)
    · exact (BC.LftCtx.extend_nil_live Γ X x).2 (Or.inr (h x hY))

/-- Membership in the lifetimes of a list of types. -/
theorem mem_foldl_union_lifetimes {l : List BC.Ty} {acc : Finset Lifetime}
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

/-- Rewriting the fields of the actual constructor of a set of variants adds to the lifetimes of
    its BC view at most the lifetimes `S` that the new fields add. Positional: the other entries
    of the list of variants are kept by `List.set`. -/
private theorem variants_set_lifetimes_subset {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {n : Nat} {vs vs' : List Value} {S : Finset Lifetime}
    (h : ∀ x, ∀ w ∈ vs', x ∈ w.toBC.lifetimes → (∃ w₀ ∈ vs, x ∈ w₀.toBC.lifetimes) ∨ x ∈ S) :
    (BC.Ty.variants T τs (V.set n (some (vs'.map Value.toBC)))).lifetimes ⊆
      (BC.Ty.variants T τs (V.set n (some (vs.map Value.toBC)))).lifetimes ∪ S := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hxυ⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  by_cases hmn : m = n
  · subst hmn
    rw [List.getElem_set_self] at he
    cases he
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
    rcases h x w hw hxυ with ⟨w₀, hw₀, hx₀⟩ | hS
    · refine Finset.mem_union_left _ (BC.Ty.mem_lifetimes_variants.mpr
        ⟨vs.map Value.toBC, ?_, w₀.toBC, List.mem_map_of_mem hw₀, hx₀⟩)
      exact List.mem_iff_getElem.mpr ⟨m, by simpa using hm,
        List.getElem_set_self ..⟩
    · exact Finset.mem_union_right _ hS
  · refine Finset.mem_union_left _ (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, ?_, υ, hυ, hxυ⟩)
    refine List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩
    rw [List.getElem_set_ne (Ne.symm hmn)] at he ⊢
    exact he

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
  | bot hv hP hout hinner ih | deadShrBorrow hv hP hout hinner ih | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact Finset.subset_union_left
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      intro x hx
      have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
      simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx h ⊢
      tauto
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      cases b with
      | false =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes,
            Finset.mem_union] at hx h ⊢
          tauto
      | true =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes,
            Finset.mem_union] at hx h ⊢
          tauto
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simpa only [Value.toBC] using ih
      | true =>
          intro x hx
          have h : x ∈ _ → _ := fun hx' => Finset.mem_union.mp (ih (x := x) hx')
          simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx h ⊢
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
          simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx h ⊢
          tauto
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]; exact Finset.subset_union_left
      | true => simp only [Value.toBC]; exact Finset.subset_union_left
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact lifetimes_foldl_set_subset hget ih
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      obtain ⟨hi, hold⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.toBC]
      refine variants_set_lifetimes_subset fun x w hw hx => ?_
      rcases List.mem_or_eq_of_mem_set hw with hw | rfl
      · exact .inl ⟨w, hw, hx⟩
      · rcases Finset.mem_union.mp (ih hx) with h | h
        · exact .inl ⟨_, hold ▸ List.getElem_mem hi, h⟩
        · exact .inr h
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]; exact Finset.subset_union_left
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp only [Value.toBC]; exact Finset.subset_union_left
      | true =>
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact lifetimes_foldl_set_subset hget ih

private theorem lifetimes_foldl_set_visible {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) {S : Finset Lifetime}
    (h : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∨ S ⊆ old.toBC.lifetimes) :
    ((vs.set i new).map Value.toBC).foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) ∅ ⊆
        (vs.map Value.toBC).foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) ∅ ∨
      S ⊆ (vs.map Value.toBC).foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) ∅ := by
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
  | bot hv hP hout hinner ih | deadShrBorrow hv hP hout hinner ih | deadMutBorrow hv hP hout hinner ih =>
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
        simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx h' ⊢
        tauto
      · right
        intro x hx
        have h' := h hx
        simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
        tauto
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      rcases ih (hread.after_child rfl) with h | h
      · left
        intro x hx
        have h' : x ∈ _ → _ := fun hx' => h (x := x) hx'
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes,
              Finset.mem_union] at hx h' ⊢
            tauto
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes, Finset.mem_union] at hx h' ⊢
            tauto
      · right
        intro x hx
        have h' := h hx
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes,
              Finset.mem_union]
            tauto
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes, Finset.mem_union]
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
            simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx h' ⊢
            tauto
          · right
            intro x hx
            have h' := h hx
            simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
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
            simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx h' ⊢
            tauto
          · right
            intro x hx
            have h' := h hx
            simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
            tauto
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
      | true => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact lifetimes_foldl_set_visible hget (ih (hread.after_child hget))
  | @fieldVariants source new target υ_f υ' T n τs vs V f P Q hv hget hP hout hinner ih =>
      subst_vars
      obtain ⟨hi, hold⟩ := List.getElem?_eq_some_iff.mp hget
      rcases ih (hread.after_child hget) with h | h
      · refine .inl ?_
        simp only [Value.toBC]
        have hsub := variants_set_lifetimes_subset (T := T) (τs := τs) (V := V) (n := n)
          (vs := vs) (vs' := vs.set f υ') (S := ∅) fun x w hw hx => by
            rcases List.mem_or_eq_of_mem_set hw with hw | rfl
            · exact .inl ⟨w, hw, hx⟩
            · exact .inl ⟨_, hold ▸ List.getElem_mem hi, h hx⟩
        simpa using hsub
      · by_cases hn : n < V.length
        · refine .inr fun x hx => ?_
          simp only [Value.toBC]
          exact BC.Ty.mem_lifetimes_variants.mpr ⟨vs.map Value.toBC,
            List.mem_iff_getElem.mpr ⟨n, by rw [List.length_set]; exact hn,
              List.getElem_set_self ..⟩,
            υ_f.toBC, List.mem_map_of_mem (hold ▸ List.getElem_mem hi), h hx⟩
        · refine .inl (Finset.subset_of_eq ?_)
          simp only [Value.toBC, List.set_eq_of_length_le (Nat.le_of_not_lt hn)]
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false =>
          cases αs with
          | none => exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              exact .inl (Finset.subset_of_eq (by simp only [Value.toBC]))
      | true =>
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact lifetimes_foldl_set_visible hget (ih (hread.after_child hget))

/-! ### `outer_revealed_covered` from the current state

`Env.OuterRevealedCovered` exempts the hidden lifetimes. A lifetime hidden by a binding other than
the outer root it is read in is live and unconstrained in `Γ ∪ {hidden(Ω), ∅}`; such a lifetime
is covered by the state alone (`reports/bc3-assess-outer-bot.md` §2). This is what a step that
reveals a hidden lifetime (Reorg-Unfold) or drops one (a current-frame subtyping) needs: see
`Env.OuterRevealedCovered.hidden_elsewhere` (`Environment/RevealCover.lean`). -/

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
  | virtualMutLoan => simp only [Value.hardInitLfts, Finset.mem_singleton] at ha; exact ha ▸ h.1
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
  rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 (BC.LftLive.hctx_iff.mp (hu'.hardInitLfts_live a ha)) with hl | hl
  · exact absurd (hfr hl) hfz
  · exact absurd hl hh

theorem Env.hidden_of_mem_bindings {Ω : Env} {b : BC.Binder} {v : Value} (hm : (b, v) ∈ Ω.bindings)
    {a : Lifetime} (ha : a ∈ v.hidden) : a ∈ Ω.hidden :=
  List.mem_flatMap.mpr ⟨(b, v), hm, ha⟩

/-- The anchor pairs of the folds of a value (`anchors(v)` as a list). -/
def Value.anchorList (v : Value) : List (Lifetime × Lifetime) := v.folds.flatMap foldAnchors

/-- The anchor pairs of the folds of a list of values. -/
def Values.anchorList (vs : List Value) : List (Lifetime × Lifetime) :=
  (Values.folds vs).flatMap foldAnchors

theorem Values.anchorList_eq_of_get :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), vs'[i].anchorList = vs[i].anchorList) →
      Values.anchorList vs' = Values.anchorList vs
  | [], [], _, _ => rfl
  | v :: vs, v' :: vs', hlen, h => by
      simp only [Values.anchorList, Values.folds, List.flatMap_append] at h ⊢
      have h0 : v'.anchorList = v.anchorList := h 0 (by simp) (by simp)
      simp only [Value.anchorList] at h0
      rw [h0]
      have ht := Values.anchorList_eq_of_get (vs := vs) (vs' := vs') (by simpa using hlen)
        (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi'))
      simp only [Values.anchorList] at ht
      rw [ht]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- **P5 for writes.** A write of a value with the anchor pairs of the overwritten one keeps the
    anchor pairs, up to permutation. -/
theorem Write.anchorList_perm {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hold : ∀ r, Read w P r → nt.anchorList.Perm r.anchorList) :
    w'.anchorList.Perm w.anchorList := by
  obtain ⟨r, hr, hp⟩ := h.folds_perm
  have hp' := hp.flatMap_right foldAnchors
  simp only [List.flatMap_append] at hp'
  change (w'.anchorList ++ r.anchorList).Perm (w.anchorList ++ nt.anchorList) at hp'
  exact (List.perm_append_right_iff _).mp (hp'.trans ((hold r hr).append_left _))

/-- **P5 for environment writes.** An environment write exchanges the anchor pairs of the
    overwritten and written values. -/
theorem EnvWrite.anchors_perm {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    (Ω'.anchors ++ old.anchorList).Perm (Ω.anchors ++ new.anchorList) := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          have h := (Env.folds_swap_perm hl hinner hwv).flatMap_right foldAnchors
          simp only [List.flatMap_append] at h
          change (old.anchorList ++ Env.anchors _).Perm (new.anchorList ++ Ω.anchors) at h
          exact List.perm_append_comm.trans (h.trans List.perm_append_comm)

/-- A value without hidden lifetimes has no anchor pair. -/
theorem Value.anchorList_eq_nil_of_hidden {v : Value} (h : v.hidden = []) : v.anchorList = [] := by
  rw [Value.hidden_eq_folds, List.flatMap_eq_nil_iff] at h
  exact List.flatMap_eq_nil_iff.mpr fun f hf => by simp [foldAnchors, h f hf]

theorem Env.anchors_eq_flatMap (Ω : Env) :
    Ω.anchors = Ω.bindings.flatMap fun p => p.2.anchorList := by
  simp only [Env.anchors, Env.folds, List.flatMap_assoc, Value.anchorList]

theorem Env.anchors_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).anchors = v.anchorList ++ Ω.anchors := by
  simp [Env.anchors, Env.folds, Value.anchorList, List.flatMap_append]

theorem Env.anchors_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).anchors = vs.flatMap Value.anchorList ++ Ω.anchors := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Env.consAnonList, Env.anchors_consAnon, ih]

/-- Pushing a value without hidden lifetimes keeps `Γ^Ω`. -/
theorem Env.hctx_consAnon_of_hidden_nil {Γ : LftCtx} {Ω : Env} {v : Value} (hv : v.hidden = []) :
    Env.hctx Γ (Env.consAnon v Ω) = Env.hctx Γ Ω :=
  Env.hctx_congr (fun x => by rw [Env.hidden_consAnon, hv, List.nil_append])
    (fun p => by rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hv, List.nil_append])

/-- An anchor pair of the environment before a write is one after it, or one of the overwritten
    value. -/
theorem EnvWrite.anchors_mem {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors ∨ p ∈ old.anchorList := fun _ hp =>
  List.mem_append.mp ((hw.anchors_perm hr).mem_iff.mpr (List.mem_append_left _ hp))

/-- A write of a value with at least the anchor pairs of the overwritten one keeps every anchor
    pair of the environment. -/
theorem EnvWrite.anchors_sub {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (ha : old.anchorList.Subperm new.anchorList) : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := by
  intro p hp
  have e := (hw.anchors_perm hr).count_eq p
  have hc := ha.count_le p
  have hpos := List.count_pos_iff.mpr hp
  simp only [List.count_append] at e
  exact List.count_pos_iff.mp (by omega)

/-- Replacing a binding exchanges the anchor pairs of the old and new values. -/
theorem Env.anchors_update_perm {Ω : Env} {i : Nat} {v v' : Value} (hlook : Ω.lookup i = some v) :
    ((Ω.update i v').anchors ++ v.anchorList).Perm (Ω.anchors ++ v'.anchorList) := by
  obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hlook
  change w = v at hw
  subst hw
  have hs : ((Ω.update i v').folds ++ w.folds).Perm (Ω.folds ++ v'.folds) := by
    rw [Env.folds, Env.folds, Env.bindings_update Ω i v' hget]
    exact List.flatMap_set_perm_append _ hget
  have h := hs.flatMap_right foldAnchors
  simp only [List.flatMap_append] at h
  exact h

theorem Values.folds_eq_flatMap : ∀ vs : List Value, Values.folds vs = vs.flatMap Value.folds
  | [] => rfl
  | v :: vs => by simp [Values.folds, Values.folds_eq_flatMap vs]

theorem Value.anchorList_tuple (vs : List Value) :
    (Value.tuple vs).anchorList = vs.flatMap Value.anchorList := by
  simp [Value.anchorList, Value.folds, Values.folds_eq_flatMap, List.flatMap_assoc]
  rfl

/-- A constructor application has the anchor pairs of its fields. -/
theorem Value.anchorList_cons (T : String) (n : Nat) (τs : List BC.Ty) (vs : List Value) :
    (Value.adt T n true none τs vs [] none false).anchorList = vs.flatMap Value.anchorList := by
  simp [Value.anchorList, Value.folds, Values.folds_eq_flatMap, List.flatMap_assoc, foldAnchors]
  rfl

end BorrowCheck.LLBCA

end
