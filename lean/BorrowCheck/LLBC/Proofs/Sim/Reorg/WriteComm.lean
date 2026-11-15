/-
  BorrowCheck.LLBC.Proofs.Sim.Reorg.WriteComm — writes at disjoint LLBC paths commute
-/
module

public import BorrowCheck.LLBC.Path

@[expose] public section

namespace BorrowCheck.LLBC

/-- The child of an LLBC value selected by one path element. -/
def Value.childAtElem : Value → PathElem → Option Value
  | .box _ u, .deref => some u
  | .mutBorrow _ u, .deref => some u
  | .shrLoan _ u, .loan => some u
  | .resLoan _ u _, .loan => some u
  | .cyclicResLoan _ _ u, .loan => some u
  | .cyclicMutBorrow _ _ u, .cycle => some u
  | .tuple vs, .field i => vs[i]?
  | .adt _ _ _ vs, .field i => vs[i]?
  | _, _ => none

/-- Replaces the child of an LLBC value selected by one path element. -/
def Value.setChildAt : Value → PathElem → Value → Value
  | .box b _, .deref, c => .box b c
  | .mutBorrow ℓ _, .deref, c => .mutBorrow ℓ c
  | .shrLoan ℓ _, .loan, c => .shrLoan ℓ c
  | .resLoan ℓ _ τ, .loan, c => .resLoan ℓ c τ
  | .cyclicResLoan ℓ τ _, .loan, c => .cyclicResLoan ℓ τ c
  | .cyclicMutBorrow ℓ τ _, .cycle, c => .cyclicMutBorrow ℓ τ c
  | .tuple vs, .field i, c => .tuple (vs.set i c)
  | .adt T n τs vs, .field i, c => .adt T n τs (vs.set i c)
  | v, _, _ => v

theorem Write.cons_inv {v w out : Value} {e : PathElem} {Q : PathElems}
    (h : Write v (e :: Q) w out) :
    ∃ c c', v.childAtElem e = some c ∧ Write c Q w c' ∧ out = v.setChildAt e c' := by
  cases h with
  | base hp _ => cases hp
  | derefBox hv hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, rfl, hw, rfl⟩
  | mutBorrow hv hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, rfl, hw, rfl⟩
  | shrLoan hv hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, rfl, hw, rfl⟩
  | cyclicMutBorrow hv hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, rfl, hw, rfl⟩
  | resLoan hv hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, rfl, hw, rfl⟩
  | cyclicResLoan hv hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, rfl, hw, rfl⟩
  | fieldTuple hv hg hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, hg, hw, rfl⟩
  | fieldAdt hv hg hp hout hw =>
      subst hv; subst hout; cases hp
      exact ⟨_, _, hg, hw, rfl⟩

theorem Write.of_child {v c c' w : Value} {e : PathElem} {Q : PathElems}
    (hc : v.childAtElem e = some c) (hw : Write c Q w c') :
    Write v (e :: Q) w (v.setChildAt e c') := by
  unfold Value.childAtElem at hc
  split at hc
  · cases hc; exact .derefBox rfl rfl rfl hw
  · cases hc; exact .mutBorrow rfl rfl rfl hw
  · cases hc; exact .shrLoan rfl rfl rfl hw
  · cases hc; exact .resLoan rfl rfl rfl hw
  · cases hc; exact .cyclicResLoan rfl rfl rfl hw
  · cases hc; exact .cyclicMutBorrow rfl rfl rfl hw
  · exact .fieldTuple rfl hc rfl rfl hw
  · exact .fieldAdt rfl hc rfl rfl hw
  · cases hc

theorem Value.childAtElem_set_self {v c x : Value} {e : PathElem}
    (hc : v.childAtElem e = some c) : (v.setChildAt e x).childAtElem e = some x := by
  unfold Value.childAtElem at hc
  split at hc
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Value.setChildAt, Value.childAtElem]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).1
  · simp only [Value.setChildAt, Value.childAtElem]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).1
  · cases hc

theorem Value.setChildAt_set {v c x y : Value} {e : PathElem}
    (hc : v.childAtElem e = some c) : (v.setChildAt e x).setChildAt e y = v.setChildAt e y := by
  unfold Value.childAtElem at hc
  split at hc
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [Value.setChildAt]
  · simp [Value.setChildAt]
  · cases hc

theorem Value.childAtElem_set_ne {v c x : Value} {e e' : PathElem}
    (hc : v.childAtElem e = some c) (hne : e ≠ e') :
    (v.setChildAt e x).childAtElem e' = v.childAtElem e' := by
  unfold Value.childAtElem at hc
  split at hc
  · cases e' with
    | deref => exact (hne rfl).elim
    | loan | cycle | field _ => rfl
  · cases e' with
    | deref => exact (hne rfl).elim
    | loan | cycle | field _ => rfl
  · cases e' with
    | loan => exact (hne rfl).elim
    | deref | cycle | field _ => rfl
  · cases e' with
    | loan => exact (hne rfl).elim
    | deref | cycle | field _ => rfl
  · cases e' with
    | loan => exact (hne rfl).elim
    | deref | cycle | field _ => rfl
  · cases e' with
    | cycle => exact (hne rfl).elim
    | deref | loan | field _ => rfl
  · cases e' with
    | field j =>
        have hij : _ ≠ j := fun h => hne (h ▸ rfl)
        simp only [Value.setChildAt, Value.childAtElem]
        exact List.getElem?_set_ne hij
    | deref | loan | cycle => rfl
  · cases e' with
    | field j =>
        have hij : _ ≠ j := fun h => hne (h ▸ rfl)
        simp only [Value.setChildAt, Value.childAtElem]
        exact List.getElem?_set_ne hij
    | deref | loan | cycle => rfl
  · cases hc

theorem Value.setChildAt_comm {v x y : Value} {i j : Nat}
    (hshape : (∃ vs, v = .tuple vs) ∨ ∃ T n τs vs, v = .adt T n τs vs) (hij : i ≠ j) :
    (v.setChildAt (.field j) y).setChildAt (.field i) x =
      (v.setChildAt (.field i) x).setChildAt (.field j) y := by
  rcases hshape with ⟨vs, rfl⟩ | ⟨T, n, τs, vs, rfl⟩
  · simp only [Value.setChildAt, List.set_comm y x (Ne.symm hij)]
  · simp only [Value.setChildAt, List.set_comm y x (Ne.symm hij)]

/-- Two distinct path elements that both select a child select two fields of one tuple or one
    constructor application. -/
theorem Value.childAtElem_two {v c d : Value} {e e' : PathElem}
    (hc : v.childAtElem e = some c) (hd : v.childAtElem e' = some d) (hne : e ≠ e') :
    ∃ i j, e = .field i ∧ e' = .field j ∧
      ((∃ vs, v = .tuple vs) ∨ ∃ T n τs vs, v = .adt T n τs vs) := by
  unfold Value.childAtElem at hc
  split at hc
  · cases e' with
    | deref => exact (hne rfl).elim
    | loan | cycle | field _ => simp [Value.childAtElem] at hd
  · cases e' with
    | deref => exact (hne rfl).elim
    | loan | cycle | field _ => simp [Value.childAtElem] at hd
  · cases e' with
    | loan => exact (hne rfl).elim
    | deref | cycle | field _ => simp [Value.childAtElem] at hd
  · cases e' with
    | loan => exact (hne rfl).elim
    | deref | cycle | field _ => simp [Value.childAtElem] at hd
  · cases e' with
    | loan => exact (hne rfl).elim
    | deref | cycle | field _ => simp [Value.childAtElem] at hd
  · cases e' with
    | cycle => exact (hne rfl).elim
    | deref | loan | field _ => simp [Value.childAtElem] at hd
  · cases e' with
    | field j => exact ⟨_, j, rfl, rfl, .inl ⟨_, rfl⟩⟩
    | deref | loan | cycle => simp [Value.childAtElem] at hd
  · cases e' with
    | field j => exact ⟨_, j, rfl, rfl, .inr ⟨_, _, _, _, rfl⟩⟩
    | deref | loan | cycle => simp [Value.childAtElem] at hd
  · cases hc

/-- **Writes at disjoint paths of a value commute.** -/
theorem Write.comm_disjoint : ∀ {P Q : PathElems} {v v₁ v₂ a b : Value},
    ¬ P <+: Q → ¬ Q <+: P → Write v P a v₁ → Write v₁ Q b v₂ →
    ∃ v₃, Write v Q b v₃ ∧ Write v₃ P a v₂
  | [], _, _, _, _, _, _, hPQ, _, _, _ => (hPQ List.nil_prefix).elim
  | _ :: _, [], _, _, _, _, _, _, hQP, _, _ => (hQP List.nil_prefix).elim
  | e :: P, e' :: Q, v, _, _, a, b, hPQ, hQP, h₁, h₂ => by
      obtain ⟨c, c₁, hc, hw₁, rfl⟩ := Write.cons_inv h₁
      obtain ⟨d, d₂, hd, hw₂, rfl⟩ := Write.cons_inv h₂
      by_cases hee : e = e'
      · subst e'
        rw [Value.childAtElem_set_self hc] at hd
        cases hd
        have hPQ' : ¬ P <+: Q := fun h => hPQ ((List.prefix_cons_inj e).mpr h)
        have hQP' : ¬ Q <+: P := fun h => hQP ((List.prefix_cons_inj e).mpr h)
        obtain ⟨c₃, hq, hp⟩ := Write.comm_disjoint hPQ' hQP' hw₁ hw₂
        refine ⟨v.setChildAt e c₃, Write.of_child hc hq, ?_⟩
        have h := Write.of_child (Value.childAtElem_set_self (x := c₃) hc) hp
        rw [Value.setChildAt_set hc] at h
        rw [Value.setChildAt_set hc]
        exact h
      · rw [Value.childAtElem_set_ne hc hee] at hd
        obtain ⟨i, j, rfl, rfl, hshape⟩ := Value.childAtElem_two hc hd hee
        have hij : i ≠ j := fun h => hee (h ▸ rfl)
        refine ⟨v.setChildAt (.field j) d₂, Write.of_child hd hw₂, ?_⟩
        have hc' : (v.setChildAt (.field j) d₂).childAtElem (.field i) = some c := by
          rw [Value.childAtElem_set_ne hd (Ne.symm hee)]
          exact hc
        have h := Write.of_child hc' hw₁
        rwa [Value.setChildAt_comm hshape hij] at h

private theorem Env.lookup_update_self' {Ω : Env} {i : Nat} {old new : Value}
    (h : Ω.lookup i = some old) : (Ω.update i new).lookup i = some new := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.lookup, hg] at h
  | some e =>
      cases e with
      | frame => simp [Env.lookup, hg] at h
      | binding b v =>
          have hi := (List.getElem?_eq_some_iff.mp hg).1
          simp [Env.update, Env.lookup, hg, List.getElem?_set_self hi]

private theorem Env.lookup_update_ne' {Ω : Env} {i j : Nat} {new : Value}
    (hne : i ≠ j) : (Ω.update i new).lookup j = Ω.lookup j := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.update, hg]
  | some e =>
      cases e with
      | frame => simp [Env.update, hg]
      | binding b v =>
          simp [Env.update, Env.lookup, hg, List.getElem?_set_ne hne]

private theorem Env.update_update {Ω : Env} {i : Nat} {old x y : Value}
    (h : Ω.lookup i = some old) : (Ω.update i x).update i y = Ω.update i y := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.lookup, hg] at h
  | some e =>
      cases e with
      | frame => simp [Env.lookup, hg] at h
      | binding b v =>
          have hi := (List.getElem?_eq_some_iff.mp hg).1
          simp [Env.update, hg, List.getElem?_set_self hi]

private theorem Env.update_comm {Ω : Env} {i j : Nat} {x y : Value} (hne : i ≠ j) :
    (Ω.update i x).update j y = (Ω.update j y).update i x := by
  cases hi : Ω.elems[i]? with
  | none =>
      cases hj : Ω.elems[j]? with
      | none => simp [Env.update, hi, hj]
      | some f =>
          cases f with
          | frame => simp [Env.update, hi, hj]
          | binding c w => simp [Env.update, hi, hj, List.getElem?_set_ne (Ne.symm hne)]
  | some e =>
      cases e with
      | frame =>
          cases hj : Ω.elems[j]? with
          | none => simp [Env.update, hi, hj]
          | some f =>
              cases f with
              | frame => simp [Env.update, hi, hj]
              | binding c w => simp [Env.update, hi, hj, List.getElem?_set_ne (Ne.symm hne)]
      | binding b v =>
          cases hj : Ω.elems[j]? with
          | none => simp [Env.update, hi, hj, List.getElem?_set_ne hne]
          | some f =>
              cases f with
              | frame => simp [Env.update, hi, hj, List.getElem?_set_ne hne]
              | binding c w =>
                  simp [Env.update, hi, hj, List.getElem?_set_ne hne,
                    List.getElem?_set_ne (Ne.symm hne), List.set_comm _ _ hne]

/-- **Writes at disjoint paths of an environment commute.** -/
theorem EnvWrite.comm_disjoint {Ω Ω₁ Ω₂ : Env} {π ρ : Path} {a b : Value}
    (hd : π.Disjoint ρ) (h₁ : EnvWrite Ω π a Ω₁) (h₂ : EnvWrite Ω₁ ρ b Ω₂) :
    ∃ Ω₃, EnvWrite Ω ρ b Ω₃ ∧ EnvWrite Ω₃ π a Ω₂ := by
  cases h₁ with
  | @base r r₁ hl hw₁ he₁ =>
      subst he₁
      cases h₂ with
      | @base s s₂ hl' hw₂ he₂ =>
          subst he₂
          by_cases hp : π.pos = ρ.pos
          · rw [← hp, Env.lookup_update_self' hl] at hl'
            cases hl'
            obtain ⟨r₃, hq, hpw⟩ := Write.comm_disjoint
              (fun h => hd.1 ⟨hp, h⟩) (fun h => hd.2 ⟨hp.symm, h⟩) hw₁ hw₂
            refine ⟨Ω.update π.pos r₃, .base (hp ▸ hl) hq (by rw [hp]), ?_⟩
            refine .base (Env.lookup_update_self' hl) hpw ?_
            rw [Env.update_update hl, ← hp, Env.update_update hl]
          · rw [Env.lookup_update_ne' hp] at hl'
            refine ⟨Ω.update ρ.pos s₂, .base hl' hw₂ rfl, ?_⟩
            refine .base (by rw [Env.lookup_update_ne' (Ne.symm hp)]; exact hl) hw₁ ?_
            exact Env.update_comm hp

/-- Two successive writes at the same path of a value are the last one. -/
theorem Write.write_write : ∀ {P : PathElems} {v v₁ v₂ a b : Value},
    Write v P a v₁ → Write v₁ P b v₂ → Write v P b v₂
  | [], _, _, _, _, _, h₁, h₂ => by
      cases h₁ with
      | base _ he₁ =>
          subst he₁
          cases h₂ with
          | base _ he₂ => exact .base rfl he₂
          | derefBox _ hp | mutBorrow _ hp | shrLoan _ hp | cyclicMutBorrow _ hp | resLoan _ hp
          | cyclicResLoan _ hp => cases hp
          | fieldTuple _ _ hp | fieldAdt _ _ hp => cases hp
      | derefBox _ hp | mutBorrow _ hp | shrLoan _ hp | cyclicMutBorrow _ hp | resLoan _ hp
      | cyclicResLoan _ hp => cases hp
      | fieldTuple _ _ hp | fieldAdt _ _ hp => cases hp
  | e :: P, v, _, _, a, b, h₁, h₂ => by
      obtain ⟨c, c₁, hc, hw₁, rfl⟩ := Write.cons_inv h₁
      obtain ⟨d, d₂, hd, hw₂, rfl⟩ := Write.cons_inv h₂
      rw [Value.childAtElem_set_self hc] at hd
      cases hd
      rw [Value.setChildAt_set hc]
      exact Write.of_child hc (Write.write_write hw₁ hw₂)

/-- Two successive writes at the same path of an environment are the last one. -/
theorem EnvWrite.write_write {Ω Ω₁ Ω₂ : Env} {π : Path} {a b : Value}
    (h₁ : EnvWrite Ω π a Ω₁) (h₂ : EnvWrite Ω₁ π b Ω₂) : EnvWrite Ω π b Ω₂ := by
  cases h₁ with
  | @base r r₁ hl hw₁ he₁ =>
      subst he₁
      cases h₂ with
      | @base s s₂ hl' hw₂ he₂ =>
          subst he₂
          rw [Env.lookup_update_self' hl] at hl'
          cases hl'
          exact .base hl (Write.write_write hw₁ hw₂) (Env.update_update hl)

end BorrowCheck.LLBC

end
