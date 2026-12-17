/- Reads and writes of PL memory. Moved from the removed `PL/Proofs/Simulation/Proofs/`
   (`Local`, `StoreRel`, `PLWrite`, `VState`), unchanged. -/
module

public import BorrowCheck.PL.Proofs.Determinism.StateLemmas
public import BorrowCheck.PL.Proofs.Determinism.Comparison

@[expose] public section

namespace BorrowCheck.PL

variable {D : BC.DeclCtx} {H : Heap}

theorem _root_.BorrowCheck.PL.Read.append {v w u : Value} {P Q : PathElems} (h : Read v P w) (h' : Read w Q u) :
    Read v (P ++ Q) u := by
  induction h with
  | empty hP hw =>
      subst hP hw
      exact h'
  | fieldTuple hv hi hP _ ih =>
      subst hP
      exact .fieldTuple hv hi rfl (ih h')
  | fieldAdt hv hi hP _ ih =>
      subst hP
      exact .fieldAdt hv hi rfl (ih h')

theorem _root_.BorrowCheck.PL.HeapRead.append {π : Path} {w u : Value} {Q : PathElems} (h : HeapRead H π w)
    (h' : Read w Q u) : HeapRead H (π ++ Q) u := by
  cases h with
  | base hπ hl hr =>
      subst hπ
      exact .base rfl hl (hr.append h')

theorem _root_.BorrowCheck.PL.HeapRead.fieldTuple {π : Path} {vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : HeapRead H π (.tuple vs)) : HeapRead H (π ++ [PathElem.field i]) vs[i] :=
  h.append (.fieldTuple rfl hi rfl (.empty rfl rfl))

theorem _root_.BorrowCheck.PL.HeapRead.fieldAdt {π : Path} {T : String} {c : Nat} {τs : List BC.Ty}
    {vs : List Value} {i : Nat} (hi : i < vs.length) (h : HeapRead H π (.adt T c τs vs)) :
    HeapRead H (π ++ [PathElem.field i]) vs[i] :=
  h.append (.fieldAdt rfl hi rfl (.empty rfl rfl))

theorem Read.write_exists {v x w : Value} {P : PathElems} (h : Read v P x) :
    ∃ v', Write D v P w v' := by
  induction h with
  | empty hP _ =>
      subst hP
      exact ⟨w, .empty rfl rfl⟩
  | fieldTuple hv hi hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .fieldTuple hv hi hP hv' rfl⟩
  | fieldAdt hv hi hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .fieldAdt hv hi hP hv' rfl⟩

theorem HeapRead.write_exists {H : Heap} {π : Path} {x w : Value} (h : HeapRead H π x) :
    ∃ H', HeapWrite D H π w H' := by
  cases h with
  | base hπ hl hr =>
      obtain ⟨v', hv'⟩ := Read.write_exists (D := D) (w := w) hr
      exact ⟨_, .base hπ hl hv' rfl⟩

theorem _root_.BorrowCheck.PL.Write.read_self {v w v' : Value} {P : PathElems} (h : Write D v P w v') :
    Read v' P w := by
  induction h with
  | empty hP hv' =>
      subst hP hv'
      exact .empty rfl rfl
  | fieldTuple hv hi hP _ hv' ih =>
      subst hP hv'
      exact .fieldTuple rfl (by simpa using hi) rfl (by simpa using ih)
  | fieldAdt hv hi hP _ hv' ih =>
      subst hP hv'
      exact .fieldAdt rfl (by simpa using hi) rfl (by simpa using ih)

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
  | @fieldTuple v w v' v'_i vs i Pi Q' hv hi hP hw hv' ih =>
      intro Q x hr hn
      subst hv hP hv'
      cases hr with
      | empty hQ hx =>
          subst hQ hx
          exact ⟨_, .empty rfl rfl, .inl ⟨_, rfl, by simp, .fieldTuple rfl hi rfl hw rfl⟩⟩
      | @fieldTuple _ _ _ j _ Q₀ hv₀ hj hQ hrj =>
          cases hv₀
          subst hQ
          by_cases hij : j = i
          · subst hij
            have hn' : ¬ Q' <+: _ := fun hp => hn (List.prefix_cons_inj _ |>.mpr hp)
            obtain ⟨x', hx', hc⟩ := ih hrj hn'
            refine ⟨x', .fieldTuple rfl (by simpa using hi) rfl (by simpa using hx'), ?_⟩
            rcases hc with ⟨R, hR, hne, hwr⟩ | ⟨hx, hnp⟩
            · exact .inl ⟨R, by rw [hR]; rfl, hne, hwr⟩
            · exact .inr ⟨hx, fun hp => hnp ((List.prefix_cons_inj _).mp hp)⟩
          · refine ⟨x, .fieldTuple rfl (by simpa using hj) rfl
              (by rwa [List.getElem_set_ne (Ne.symm hij)]), .inr ⟨rfl, ?_⟩⟩
            intro hp
            obtain ⟨_, hp⟩ := hp
            simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at hp
            exact hij hp.1
      | fieldAdt hv₀ => cases hv₀
  | @fieldAdt v w v' v'_i T n i τs vs Pi Q' hv hi hP hw hv' ih =>
      intro Q x hr hn
      subst hv hP hv'
      cases hr with
      | empty hQ hx =>
          subst hQ hx
          exact ⟨_, .empty rfl rfl, .inl ⟨_, rfl, by simp, .fieldAdt rfl hi rfl hw rfl⟩⟩
      | @fieldAdt _ _ _ _ j _ _ _ Q₀ hv₀ hj hQ hrj =>
          cases hv₀
          subst hQ
          by_cases hij : j = i
          · subst hij
            have hn' : ¬ Q' <+: _ := fun hp => hn (List.prefix_cons_inj _ |>.mpr hp)
            obtain ⟨x', hx', hc⟩ := ih hrj hn'
            refine ⟨x', .fieldAdt rfl (by simpa using hi) rfl (by simpa using hx'), ?_⟩
            rcases hc with ⟨R, hR, hne, hwr⟩ | ⟨hx, hnp⟩
            · exact .inl ⟨R, by rw [hR]; rfl, hne, hwr⟩
            · exact .inr ⟨hx, fun hp => hnp ((List.prefix_cons_inj _).mp hp)⟩
          · refine ⟨x, .fieldAdt rfl (by simpa using hj) rfl
              (by rwa [List.getElem_set_ne (Ne.symm hij)]), .inr ⟨rfl, ?_⟩⟩
            intro hp
            obtain ⟨_, hp⟩ := hp
            simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at hp
            exact hij hp.1
      | fieldTuple hv₀ => cases hv₀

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

theorem fresh_block (s : Finset BlockId) : ∃ φ : BlockId, φ ∉ s := by
  refine ⟨⟨s.sup BlockId.id + 1⟩, fun h => ?_⟩
  have hle := Finset.le_sup (f := BlockId.id) h
  change s.sup BlockId.id + 1 ≤ s.sup BlockId.id at hle
  omega

end BorrowCheck.PL

end
