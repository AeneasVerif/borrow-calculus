module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Region

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # PL writes

Reads after a PL write and the layout of a written PL value. -/

variable {D : BC.DeclCtx}

/-- `v'` has a layout compatible with that of `v` whenever `v` has one. -/
def PLayRel (D : BC.DeclCtx) (v v' : Value) : Prop :=
  ∀ τ, v.layout D = some τ → ∃ τ', v'.layout D = some τ' ∧ BC.Compat D τ τ'

theorem PLayRel.refl (v : Value) : PLayRel D v v := fun τ h => ⟨τ, h, .refl rfl⟩

theorem mapM_rel {α : Type} (f : α → Option BC.Value) :
    ∀ {vs vs' : List α} (hlen : vs.length = vs'.length),
      (∀ i (hi : i < vs.length) τ, f vs[i] = some τ →
        ∃ τ', f (vs'[i]'(hlen ▸ hi)) = some τ' ∧ BC.Compat D τ τ') →
      ∀ τs, vs.mapM f = some τs →
        ∃ τs', vs'.mapM f = some τs' ∧ ∃ hτ : τs.length = τs'.length,
          ∀ i (hi : i < τs.length), BC.Compat D τs[i] (τs'[i]'(hτ ▸ hi))
  | [], [], _, _, τs, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | v :: vs, v' :: vs', hlen, h, τs, hm => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hm
      obtain ⟨τ, hτ, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨τs₀, hτs₀, hm⟩ := Option.bind_eq_some_iff.mp hm
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨τ', hτ', hc⟩ := h 0 (Nat.succ_pos _) τ hτ
      obtain ⟨τs', hτs', hlenτ, hall⟩ := mapM_rel f (vs := vs) (vs' := vs')
        (Nat.succ.inj hlen) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) τs₀ hτs₀
      refine ⟨τ' :: τs', ?_, by simp [hlenτ], ?_⟩
      · simp only [List.getElem_cons_zero] at hτ'
        simp [List.mapM_cons, hτ', hτs']
      · intro i hi
        cases i with
        | zero => exact hc
        | succ i => exact hall i (by simpa using hi)

/-! ## Reads after a write -/

theorem _root_.BorrowCheck.PL.Write.read_self {v w v' : Value} {P : PathElems} (h : Write D v P w v') :
    Read v' P w := by
  induction h with
  | empty hP hv' =>
      subst hP hv'
      exact .empty rfl rfl
  | fieldTuple hv hi hP _ hv' ih =>
      subst hP hv'
      exact .fieldTuple rfl (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1 ▸ rfl) rfl ih
  | fieldAdt hv hi hP _ hv' ih =>
      subst hP hv'
      exact .fieldAdt rfl (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1 ▸ rfl) rfl ih

/-- A read of the written value that is not below the write: either above it
    (the old value was written below) or disjoint (unchanged). -/
theorem _root_.BorrowCheck.PL.Write.read_old {v w v' : Value} {P : PathElems} (h : Write D v P w v') :
    ∀ {Q : PathElems} {x : Value}, Read v Q x → ¬ P <+: Q →
      ∃ x', Read v' Q x' ∧ ((∃ R, P = Q ++ R ∧ R ≠ [] ∧ Write D x R w x') ∨
        (x' = x ∧ ¬ Q <+: P)) := by
  induction h with
  | empty hP _ =>
      intro Q x _ hn
      subst hP
      exact (hn (List.nil_prefix)).elim
  | @fieldTuple v w v' v_i v'_i vs i Pi Q' hv hi hP hw hv' ih =>
      intro Q x hr hn
      subst hv hP hv'
      cases hr with
      | empty hQ hx =>
          subst hQ hx
          exact ⟨_, .empty rfl rfl, .inl ⟨_, rfl, by simp, .fieldTuple rfl hi rfl hw rfl⟩⟩
      | @fieldTuple _ _ v_j _ j _ Q₀ hv₀ hj hQ hrj =>
          cases hv₀
          subst hQ
          by_cases hij : j = i
          · subst hij
            rw [hi] at hj
            cases hj
            have hn' : ¬ Q' <+: _ := fun hp => hn (List.prefix_cons_inj _ |>.mpr hp)
            obtain ⟨x', hx', hc⟩ := ih hrj hn'
            have hset : (vs.set j v'_i)[j]? = some v'_i :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1 ▸ rfl
            refine ⟨x', .fieldTuple rfl hset rfl hx', ?_⟩
            rcases hc with ⟨R, hR, hne, hwr⟩ | ⟨hx, hnp⟩
            · exact .inl ⟨R, by rw [hR]; rfl, hne, hwr⟩
            · exact .inr ⟨hx, fun hp => hnp ((List.prefix_cons_inj _).mp hp)⟩
          · have hset : (vs.set i v'_i)[j]? = vs[j]? := List.getElem?_set_ne (Ne.symm hij)
            refine ⟨x, .fieldTuple rfl (by rw [hset]; exact hj) rfl hrj, .inr ⟨rfl, ?_⟩⟩
            intro hp
            obtain ⟨_, hp⟩ := hp
            simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at hp
            exact hij hp.1
      | fieldAdt hv₀ => cases hv₀
  | @fieldAdt v w v' v_i v'_i T n i τs vs Pi Q' hv hi hP hw hv' ih =>
      intro Q x hr hn
      subst hv hP hv'
      cases hr with
      | empty hQ hx =>
          subst hQ hx
          exact ⟨_, .empty rfl rfl, .inl ⟨_, rfl, by simp, .fieldAdt rfl hi rfl hw rfl⟩⟩
      | @fieldAdt _ _ v_j _ _ j _ _ _ Q₀ hv₀ hj hQ hrj =>
          cases hv₀
          subst hQ
          by_cases hij : j = i
          · subst hij
            rw [hi] at hj
            cases hj
            have hn' : ¬ Q' <+: _ := fun hp => hn (List.prefix_cons_inj _ |>.mpr hp)
            obtain ⟨x', hx', hc⟩ := ih hrj hn'
            have hset : (vs.set j v'_i)[j]? = some v'_i :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1 ▸ rfl
            refine ⟨x', .fieldAdt rfl hset rfl hx', ?_⟩
            rcases hc with ⟨R, hR, hne, hwr⟩ | ⟨hx, hnp⟩
            · exact .inl ⟨R, by rw [hR]; rfl, hne, hwr⟩
            · exact .inr ⟨hx, fun hp => hnp ((List.prefix_cons_inj _).mp hp)⟩
          · have hset : (vs.set i v'_i)[j]? = vs[j]? := List.getElem?_set_ne (Ne.symm hij)
            refine ⟨x, .fieldAdt rfl (by rw [hset]; exact hj) rfl hrj, .inr ⟨rfl, ?_⟩⟩
            intro hp
            obtain ⟨_, hp⟩ := hp
            simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at hp
            exact hij hp.1
      | fieldTuple hv₀ => cases hv₀

/-- The layout of a written value, when the written value's layout is compatible
    with the overwritten one. -/
theorem _root_.BorrowCheck.PL.Write.layRel {v w v' x : Value} {P : PathElems} (h : Write D v P w v')
    (hr : Read v P x) (hxw : PLayRel D x w) : PLayRel D v v' := by
  induction h generalizing x with
  | empty hP hv' =>
      subst hP hv'
      cases hr with
      | empty _ hx =>
          subst hx
          exact hxw
      | fieldTuple _ _ hP => cases hP
      | fieldAdt _ _ hP => cases hP
  | @fieldTuple v w v' v_i v'_i vs i Pi Q hv hi hP _ hv' ih =>
      subst hv hP hv'
      have hrx : Read v_i Q x := by
        cases hr with
        | empty hP => cases hP
        | fieldTuple hv₀ hj hP hrj =>
            cases hv₀
            simp only [List.cons.injEq, PathElem.field.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            rw [hi] at hj
            cases hj
            exact hrj
        | fieldAdt hv₀ => cases hv₀
      have hil : i < vs.length := (List.getElem?_eq_some_iff.mp hi).1
      have hvi : vs[i] = v_i := (List.getElem?_eq_some_iff.mp hi).2
      intro τ hτ
      simp only [Value.layout, Option.bind_eq_bind, Option.pure_def] at hτ
      obtain ⟨τs, hτs, hτe⟩ := Option.bind_eq_some_iff.mp hτ
      simp only [Option.some.injEq] at hτe
      subst hτe
      obtain ⟨τs', hτs', hlen, hall⟩ := mapM_rel (D := D) (Value.layout D)
        (vs := vs) (vs' := vs.set i v'_i) (by simp) (fun j hj τ' hτ' => by
          by_cases hji : j = i
          · subst hji
            have := ih hrx hxw τ' (by rw [← hvi]; exact hτ')
            simpa using this
          · exact ⟨τ', by simpa [List.getElem_set_ne (Ne.symm hji)] using hτ', .refl rfl⟩)
        τs hτs
      refine ⟨.tuple τs', by simp [Value.layout, hτs'], .tuple rfl rfl hlen hall⟩
  | @fieldAdt v w v' v_i v'_i T n i τs vs Pi Q hv hi hP _ hv' _ =>
      subst hv hP hv'
      intro τ hτ
      exact ⟨τ, by simpa [Value.layout] using hτ, .refl rfl⟩

/-! ## Heap reads after a heap write -/

theorem _root_.BorrowCheck.PL.HeapWrite.read_below {H H₂ : Heap} {π : Path} {w x : Value}
    {Y : PathElems} (h : HeapWrite D H π w H₂) (hr : Read w Y x) : HeapRead H₂ (π ++ Y) x := by
  cases h with
  | base hπ hl hw hH =>
      subst hπ hH
      exact .base rfl (Heap.lookup_update_self _ _ _) (hw.read_self.append hr)

/-- A heap read not below the written path survives the write: unchanged if
    disjoint, written below otherwise. -/
theorem _root_.BorrowCheck.PL.HeapWrite.read_old {H H₂ : Heap} {π q : Path} {w x : Value}
    (h : HeapWrite D H π w H₂) (hr : HeapRead H q x)
    (hn : ¬ (q.id_block = π.id_block ∧ π.projs <+: q.projs)) :
    ∃ x', HeapRead H₂ q x' ∧
      ((∃ R, π = q ++ R ∧ R ≠ [] ∧ Write D x R w x') ∨ x' = x) := by
  cases h with
  | @base blk P v v' hπ hl hw hH =>
      subst hπ hH
      cases hr with
      | @base blk' Q u hq hl' hr' =>
          subst hq
          by_cases hb : blk' = blk
          · subst hb
            rw [hl] at hl'
            cases hl'
            obtain ⟨x', hx', hc⟩ := hw.read_old hr' (fun hp => hn ⟨rfl, hp⟩)
            refine ⟨x', .base rfl (Heap.lookup_update_self _ _ _) hx', ?_⟩
            rcases hc with ⟨R, hR, hne, hwr⟩ | ⟨hx, _⟩
            · exact .inl ⟨R, by rw [hR]; rfl, hne, hwr⟩
            · exact .inr hx
          · exact ⟨x, .base rfl (by rw [Heap.lookup_update_ne _ _ hb]; exact hl') hr', .inr rfl⟩

end BorrowCheck.PL.Sim

end
