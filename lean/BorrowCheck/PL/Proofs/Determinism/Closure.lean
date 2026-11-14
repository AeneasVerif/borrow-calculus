module

public import BorrowCheck.PL.Proofs.Determinism.StateLemmas

@[expose] public section

namespace BorrowCheck.PL

open BorrowCheck

/-! # Closure of states along evaluation

`State.Closed` says that every environment binding points into the heap domain
and that every stored value only mentions identifiers of the heap domain. This
module proves that every PL judgement preserves closure, that the heap domain
only grows, and that a renaming fixing the domain of a closed state acts as the
identity on it. -/

/-! ## A renaming fixing the domain of a closed state is the identity on it -/

theorem Heap.rename_eq_self {σ : BlockRenaming} {H : Heap}
    (hdom : ∀ id_block ∈ H.dom, σ id_block = id_block)
    (hval : ∀ id_block v, H.lookup id_block = some (.value v) → v.ids ⊆ H.dom) :
    H.rename σ = H := by
  apply Heap.ext_lookup
  intro k
  by_cases hk : k ∈ H.dom
  · have hσk : σ k = k := hdom k hk
    have h := Heap.lookup_rename σ H k
    rw [hσk] at h
    rw [h]
    cases hl : H.lookup k with
    | none => rfl
    | some blk =>
        cases blk with
        | freed => rfl
        | value v =>
            simp only [Option.map_some, Block.rename_value, Option.some.injEq,
              Block.value.injEq]
            exact Value.rename_eq_self v (fun j hj => hdom j (hval k v hl hj))
  · have hnone : H.lookup k = none := Heap.lookup_eq_none_of_notMem_dom hk
    have hnone' : (H.rename σ).lookup k = none := by
      apply Heap.lookup_eq_none_of_notMem_dom
      intro hmem
      have hsym : σ.symm k ∈ H.dom := (Heap.mem_dom_rename' σ H k).mp hmem
      have hfix : σ (σ.symm k) = σ.symm k := hdom _ hsym
      rw [Equiv.apply_symm_apply] at hfix
      exact hk (hfix ▸ hsym)
    rw [hnone, hnone']

theorem Env.rename_eq_self {σ : BlockRenaming} {Ω : Env}
    (h : ∀ x id_block, EnvElem.binding x id_block ∈ Ω → σ id_block = id_block) :
    Ω.rename σ = Ω := by
  induction Ω with
  | nil => rfl
  | cons e Ω ih =>
      cases e with
      | frame =>
          simp only [Env.rename_cons, EnvElem.rename_frame,
            List.cons.injEq, true_and]
          exact ih (fun x j hj => h x j (List.mem_cons_of_mem _ hj))
      | binding y j =>
          simp only [Env.rename_cons, EnvElem.rename_binding, List.cons.injEq,
            EnvElem.binding.injEq, true_and]
          refine ⟨h y j List.mem_cons_self, ?_⟩
          exact ih (fun x i hi => h x i (List.mem_cons_of_mem _ hi))

theorem State.rename_eq_self {σ : BlockRenaming} {S : State} (hS : S.Closed)
    (hdom : ∀ id_block ∈ S.heap.dom, σ id_block = id_block) :
    S.rename σ = S := by
  obtain ⟨henv, hheap⟩ := hS
  cases S with
  | mk H Ω =>
      simp only [State.rename_mk, State.mk.injEq]
      exact ⟨Heap.rename_eq_self hdom hheap,
        Env.rename_eq_self (fun x j hj => hdom j (henv x j hj))⟩

/-! ## Closure under heap updates -/

theorem State.Closed.update {S : State} (hS : S.Closed) (id_block : BlockId)
    (blk : Block) (hblk : ∀ v, blk = .value v → v.ids ⊆ S.heap.dom) :
    (State.mk (S.heap.update id_block blk) S.env).Closed := by
  obtain ⟨henv, hheap⟩ := hS
  refine ⟨?_, ?_⟩
  · intro x j hj
    exact Heap.dom_subset_dom_update _ _ _ (henv x j hj)
  · intro j u hu
    by_cases hj : j = id_block
    · subst hj
      rw [Heap.lookup_update_self] at hu
      exact (hblk u (Option.some.inj hu)).trans
        (Heap.dom_subset_dom_update _ _ _)
    · rw [Heap.lookup_update_ne _ _ hj] at hu
      exact (hheap j u hu).trans (Heap.dom_subset_dom_update _ _ _)

/-! ## Reads -/

theorem Read.ids_subset {v : Value} {Pi : PathElems} {w : Value}
    (h : Read v Pi w) : w.ids ⊆ v.ids := by
  induction h with
  | empty hPi hw => subst hw; exact Finset.Subset.refl _
  | fieldTuple hv hi hPi hrec ih =>
      subst hv
      rw [Value.ids_tuple]
      exact ih.trans (Values.ids_subset_of_mem (List.getElem_mem hi))
  | fieldAdt hv hi hPi hrec ih =>
      subst hv
      rw [Value.ids_adt]
      exact ih.trans (Values.ids_subset_of_mem (List.getElem_mem hi))

theorem HeapRead.ids_subset {H : Heap} {π : Path} {w : Value}
    (hH : ∀ id_block v, H.lookup id_block = some (.value v) → v.ids ⊆ H.dom)
    (h : HeapRead H π w) : w.ids ⊆ H.dom := by
  cases h with
  | base hπ hl hr => exact (Read.ids_subset hr).trans (hH _ _ hl)

theorem StateRead.ids_subset {S : State} {π : Path} {w : Value}
    (hS : S.Closed) (h : StateRead S π w) : w.ids ⊆ S.heap.dom :=
  HeapRead.ids_subset hS.2 h

/-! ## Writes -/

theorem Write.ids_subset {D : BC.DeclCtx} {v : Value} {Pi : PathElems}
    {w v' : Value} (h : Write D v Pi w v') : v'.ids ⊆ v.ids ∪ w.ids := by
  induction h with
  | empty hPi hv' =>
      subst hv'
      exact Finset.subset_union_right
  | fieldTuple hv hi hPi hrec hv' ih =>
      subst hv
      subst hv'
      rw [Value.ids_tuple, Value.ids_tuple]
      refine (Values.ids_set _ _ _).trans ?_
      refine Finset.union_subset Finset.subset_union_left ?_
      refine ih.trans (Finset.union_subset ?_ Finset.subset_union_right)
      exact (Values.ids_subset_of_mem (List.getElem_mem hi)).trans Finset.subset_union_left
  | fieldAdt hv hi hPi hrec hv' ih =>
      subst hv
      subst hv'
      rw [Value.ids_adt, Value.ids_adt]
      refine (Values.ids_set _ _ _).trans ?_
      refine Finset.union_subset Finset.subset_union_left ?_
      refine ih.trans (Finset.union_subset ?_ Finset.subset_union_right)
      exact (Values.ids_subset_of_mem (List.getElem_mem hi)).trans Finset.subset_union_left

theorem HeapWrite.closed {D : BC.DeclCtx} {H : Heap} {π : Path} {w : Value}
    {H' : Heap}
    (hH : ∀ id_block v, H.lookup id_block = some (.value v) → v.ids ⊆ H.dom)
    (hw : w.ids ⊆ H.dom) (h : HeapWrite D H π w H') :
    H'.dom = H.dom
      ∧ ∀ id_block v, H'.lookup id_block = some (.value v) → v.ids ⊆ H'.dom := by
  cases h with
  | base hπ hl hwr hH' =>
      rename_i id_block Pi v v'
      have hmem : id_block ∈ H.dom := Heap.mem_dom_of_lookup hl
      have hdom : H'.dom = H.dom := by
        rw [hH']
        exact Heap.dom_update_of_mem hmem
      refine ⟨hdom, ?_⟩
      intro j u hu
      rw [hdom]
      by_cases hj : j = id_block
      · subst hj
        rw [hH', Heap.lookup_update_self] at hu
        have : v' = u := by
          have := Option.some.inj hu
          exact Block.value.inj this
        subst this
        refine (Write.ids_subset hwr).trans ?_
        exact Finset.union_subset (hH _ _ hl) hw
      · rw [hH', Heap.lookup_update_ne _ _ hj] at hu
        exact hH j u hu

theorem StateWrite.closed {D : BC.DeclCtx} {S : State} {π : Path} {v : Value}
    {S' : State} (hS : S.Closed) (hv : v.ids ⊆ S.heap.dom)
    (h : StateWrite D S π v S') : S'.Closed ∧ S'.heap.dom = S.heap.dom := by
  obtain ⟨hHW, henv⟩ := h
  obtain ⟨hdom, hvals⟩ := HeapWrite.closed hS.2 hv hHW
  refine ⟨⟨?_, hvals⟩, hdom⟩
  intro x j hj
  rw [hdom]
  exact hS.1 x j (henv ▸ hj)

/-! ## Places -/

theorem PlaceEval.ids_subset {D : BC.DeclCtx} {S : State} {π : Path} {v : Value}
    {P : BC.Projs} {w : Value} {π' : Path} (hS : S.Closed)
    (h : PlaceEval D S π v P w π') :
    v.ids ⊆ S.heap.dom → π.id_block ∈ S.heap.dom →
      w.ids ⊆ S.heap.dom ∧ π'.id_block ∈ S.heap.dom := by
  induction h with
  | base hP hw hπ' =>
      intro hv hπ
      subst hw
      subst hπ'
      exact ⟨hv, hπ⟩
  | deref hv hP hread hptr hcompat hrec ih =>
      intro hvids hπ
      rename_i π_b _ _ v_b _ _ _ _ _
      subst hv
      have hb : π_b.id_block ∈ S.heap.dom := by
        apply hvids
        rw [Value.ids_ptr]
        exact Finset.mem_singleton_self _
      exact ih (StateRead.ids_subset hS hread) hb
  | fieldTuple hv hi hP hrec ih =>
      intro hvids hπ
      subst hv
      rw [Value.ids_tuple] at hvids
      exact ih ((Values.ids_subset_of_mem (List.getElem_mem hi)).trans hvids) hπ
  | fieldAdt hv hi hP hrec ih =>
      intro hvids hπ
      subst hv
      rw [Value.ids_adt] at hvids
      exact ih ((Values.ids_subset_of_mem (List.getElem_mem hi)).trans hvids) hπ

theorem Place.ids_subset {D : BC.DeclCtx} {S : State} {p : BC.Place} {w : Value}
    {π : Path} (hS : S.Closed) (h : Place D S p w π) :
    w.ids ⊆ S.heap.dom ∧ π.id_block ∈ S.heap.dom := by
  cases h with
  | base hp hlookup hread heval =>
      rename_i x P id_block v
      have hmem : id_block ∈ S.heap.dom :=
        hS.1 x id_block (Env.mem_of_lookup hlookup)
      exact PlaceEval.ids_subset hS heval (StateRead.ids_subset hS hread) hmem

/-! ## Operands -/

theorem EvalOp.ids_subset {D : BC.DeclCtx} {S : State} {op : BC.Operand}
    {v : Value} (hS : S.Closed) (h : EvalOp D S op v) :
    v.ids ⊆ S.heap.dom := by
  induction h with
  | literal hop hv => subst hv; simp
  | move hop hplace => exact (Place.ids_subset hS hplace).1
  | copy hop hplace => exact (Place.ids_subset hS hplace).1
  | tuple hop hv hm hlen hall ih =>
      subst hv
      rw [Value.ids_tuple]
      refine Values.ids_subset_of_forall ?_
      intro i hi
      exact ih i (by omega)
  | cons hop hdecl hn hτs hm hops hfields hall hσ hcompat hv ih =>
      subst hv
      rw [Value.ids_adt]
      refine Values.ids_subset_of_forall ?_
      intro i hi
      exact ih i (by omega)

/-! ## Rvalues -/

theorem EvalRv.closed {D : BC.DeclCtx} {S : State} {rv : BC.Rvalue} {v : Value}
    {S' : State} (hS : S.Closed) (h : EvalRv D S rv v S') :
    S'.Closed ∧ S.heap.dom ⊆ S'.heap.dom ∧ v.ids ⊆ S'.heap.dom := by
  cases h with
  | operand hrv hop hS' =>
      subst hS'
      exact ⟨hS, Finset.Subset.refl _, EvalOp.ids_subset hS hop⟩
  | mutBorrow hrv hplace hlayout hτ hv hS' =>
      subst hS'
      subst hv
      refine ⟨hS, Finset.Subset.refl _, ?_⟩
      rw [Value.ids_ptr, Finset.singleton_subset_iff]
      exact (Place.ids_subset hS hplace).2
  | resBorrow hrv hplace hlayout hτ hv hS' =>
      subst hS'
      subst hv
      refine ⟨hS, Finset.Subset.refl _, ?_⟩
      rw [Value.ids_ptr, Finset.singleton_subset_iff]
      exact (Place.ids_subset hS hplace).2
  | shrBorrow hrv hplace hlayout hτ hv hS' =>
      subst hS'
      subst hv
      refine ⟨hS, Finset.Subset.refl _, ?_⟩
      rw [Value.ids_ptr, Finset.singleton_subset_iff]
      exact (Place.ids_subset hS hplace).2
  | new hrv hop hfresh hπ hlayout hτ hS' hv =>
      have hops := EvalOp.ids_subset hS hop
      subst hπ
      subst hv
      subst hS'
      refine ⟨State.Closed.update hS _ _ ?_, ?_, ?_⟩
      · intro u hu
        rw [← Block.value.inj hu]
        exact hops
      · exact Heap.dom_subset_dom_update _ _ _
      · rw [Value.ids_ptr, Finset.singleton_subset_iff]
        exact Heap.mem_dom_update.mpr (Or.inl rfl)
  | boolNot hrv hop hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | binOpArith hrv hop₀ hop₁ hab hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | binOpCmp hrv hop₀ hop₁ hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | binOpBoolCmp hrv hop₀ hop₁ hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | intNot hrv hop hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | intNeg hrv hop hsigned hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | binOpBit hrv hop₀ hop₁ hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | binOpBoolBit hrv hop₀ hop₁ hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | binOpShift hrv hop₀ hop₁ hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | intCast hrv hop hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | boolCast hrv hop hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩
  | fnPtr hrv hdecl hαs hτs hv hS' =>
      subst hS'
      subst hv
      exact ⟨hS, Finset.Subset.refl _, by simp⟩

/-! ## Frames -/

theorem AllocFrame.closed {S : State} {vars : List (String × Value)} {S' : State}
    (h : AllocFrame S vars S') :
    S.Closed → (∀ q ∈ vars, q.2.ids ⊆ S.heap.dom) →
      S'.Closed ∧ S.heap.dom ⊆ S'.heap.dom := by
  induction h with
  | empty hS hvars hS' =>
      intro hclosed _
      subst hS
      subst hS'
      obtain ⟨henv, hheap⟩ := hclosed
      refine ⟨⟨?_, hheap⟩, Finset.Subset.refl _⟩
      intro x j hj
      rcases List.mem_cons.mp hj with hj' | hj'
      · exact absurd hj' (by simp)
      · exact henv x j hj'
  | cons hS hvars hrec hfresh hH'' hΩ'' hS'' ih =>
      rename_i vars' H H' H'' Ω Ω' Ω'' x v id_block
      intro hclosed hvals
      subst hS
      subst hS''
      have hrecClosed : (State.mk H' Ω').Closed ∧
          (State.mk H Ω).heap.dom ⊆ (State.mk H' Ω').heap.dom := by
        refine ih hclosed ?_
        intro q hq
        exact hvals q (by rw [hvars]; exact List.mem_cons_of_mem _ hq)
      obtain ⟨hclosed', hdom'⟩ := hrecClosed
      obtain ⟨henv', hheap'⟩ := hclosed'
      have hv : v.ids ⊆ H'.dom := by
        refine (hvals (x, v) ?_).trans hdom'
        rw [hvars]
        exact List.mem_cons_self
      subst hH''
      subst hΩ''
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro y j hj
        rcases List.mem_cons.mp hj with hj' | hj'
        · have : j = id_block := (EnvElem.binding.inj hj').2
          subst this
          exact Heap.mem_dom_update.mpr (Or.inl rfl)
        · exact Heap.dom_subset_dom_update _ _ _ (henv' y j hj')
      · intro j u hu
        by_cases hj : j = id_block
        · subst hj
          rw [Heap.lookup_update_self] at hu
          have : v = u := Block.value.inj (Option.some.inj hu)
          subst this
          exact hv.trans (Heap.dom_subset_dom_update _ _ _)
        · rw [Heap.lookup_update_ne _ _ hj] at hu
          exact (hheap' j u hu).trans (Heap.dom_subset_dom_update _ _ _)
      · exact hdom'.trans (Heap.dom_subset_dom_update _ _ _)

theorem PopFrame.closed {S S' : State} (h : PopFrame S S') :
    S.Closed → S'.Closed ∧ S'.heap.dom = S.heap.dom := by
  induction h with
  | frame hS hS' =>
      intro hclosed
      subst hS
      subst hS'
      obtain ⟨henv, hheap⟩ := hclosed
      refine ⟨⟨?_, hheap⟩, rfl⟩
      intro x j hj
      exact henv x j (List.mem_cons_of_mem _ hj)
  | binding hS hrec hH'' hS' ih =>
      rename_i H H' H'' Ω Ω' x id_block
      intro hclosed
      subst hS
      subst hS'
      obtain ⟨henv, hheap⟩ := hclosed
      have hmem : id_block ∈ H.dom := henv x id_block List.mem_cons_self
      have hrecClosed : (State.mk H Ω).Closed := by
        refine ⟨?_, hheap⟩
        intro y j hj
        exact henv y j (List.mem_cons_of_mem _ hj)
      obtain ⟨hclosed', hdom'⟩ := ih hrecClosed
      obtain ⟨henv', hheap'⟩ := hclosed'
      have hmem' : id_block ∈ H'.dom := by rw [hdom']; exact hmem
      have hdom'' : H''.dom = H.dom := by
        rw [hH'', Heap.dom_update_of_mem hmem']
        exact hdom'
      refine ⟨⟨?_, ?_⟩, hdom''⟩
      · intro y j hj
        rw [hdom'']
        rw [hdom'] at henv'
        exact henv' y j hj
      · intro j u hu
        rw [hdom'']
        by_cases hj : j = id_block
        · subst hj
          rw [hH'', Heap.lookup_update_self] at hu
          exact absurd hu (by simp)
        · rw [hH'', Heap.lookup_update_ne _ _ hj] at hu
          rw [← hdom']
          exact hheap' j u hu

theorem CallInit.closed {D : BC.DeclCtx} {S : State} {f : String}
    {αs : List BC.Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
    {S_e : State} {b : BC.Block} (hS : S.Closed)
    (h : CallInit D S f αs τs ops S_e b) :
    S_e.Closed ∧ S.heap.dom ⊆ S_e.heap.dom := by
  cases h with
  | init hdecl hinputs hlocals hαs hτs hm hops hlen hall hσ hcompat hvars halloc hb =>
      rename_i f_d inputs locals m vs σ vars
      refine AllocFrame.closed halloc hS ?_
      intro q hq
      rw [List.mem_reverse] at hq
      rw [hvars] at hq
      rcases List.mem_cons.mp hq with hq' | hq'
      · rw [hq']
        simp
      · rcases List.mem_append.mp hq' with hq'' | hq''
        · obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq''
          have hmem : r.2 ∈ vs := (List.of_mem_zip hr).2
          obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hmem
          rw [← hrq]
          simp only
          rw [← hkr]
          exact EvalOp.ids_subset hS (hall k (by omega))
        · obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq''
          rw [← hrq]
          simp

/-! ## Statements and blocks -/

/-- Closure and heap-domain growth from `S` to the state carried by `o`.

The statement is wrapped in a definition so that the mutual recursor's
alternatives do not auto-introduce its binders. -/
def ClosedStep (S : State) (o : Outcome) : Prop :=
  S.Closed → ∀ (r : BC.Result) (S' : State), o = .state r S' →
    S'.Closed ∧ S.heap.dom ⊆ S'.heap.dom

theorem ClosedStep.of_notState {S : State} {o : Outcome}
    (h : ∀ (r : BC.Result) (S' : State), o ≠ .state r S') : ClosedStep S o := by
  intro _ r S' hEq
  exact absurd hEq (h r S')

theorem ClosedStep.refl {S : State} (r : BC.Result) : ClosedStep S (.state r S) := by
  intro hclosed r' S' hEq
  rw [← (Outcome.state.inj hEq).2]
  exact ⟨hclosed, Finset.Subset.refl _⟩

theorem EvalStmt.closed {D : BC.DeclCtx} {S : State} {n : Nat}
    {s : BC.Statement} {o : Outcome} (h : EvalStmt D S n s o) :
    ClosedStep S o := by
  induction h using EvalStmt.rec
    (motive_2 := fun S _ _ o (_ : EvalBlock D S _ _ o) => ClosedStep S o) with
  | abort hs ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | «return» hs ho => subst ho; exact ClosedStep.refl _
  | «break» hs ho => subst ho; exact ClosedStep.refl _
  | «continue» hs ho => subst ho; exact ClosedStep.refl _
  | assign hs hrv hplace hcompat hwrite ho =>
      intro hclosed r S' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2]
      obtain ⟨hclosed₁, hdom₁, hids⟩ := EvalRv.closed hclosed hrv
      obtain ⟨hclosed₂, hdom₂⟩ := StateWrite.closed hclosed₁ hids hwrite
      exact ⟨hclosed₂, by rw [hdom₂]; exact hdom₁⟩
  | assignAbort hs hrv ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | free hs hplace hlookup hnotin hS' ho =>
      intro hclosed r S'' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2, hS']
      refine ⟨State.Closed.update hclosed _ .freed ?_, ?_⟩
      · intro u hu
        exact absurd hu (by simp)
      · exact Heap.dom_subset_dom_update _ _ _
  | nop hs ho => subst ho; exact ClosedStep.refl _
  | switchBranch hs hop hbr hblock ih => exact ih
  | switchFallback hs hop hbr hblock ih => exact ih
  | «match» hs hplace hbr hblock ih => exact ih
  | loopOutOfFuel hs hn ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | loopExit hs hn hblock hlift ih =>
      intro hclosed r S' hEq
      subst hEq
      obtain ⟨r₀, hr₀⟩ := Outcome.eq_state_of_lift hlift
      exact ih hclosed r₀ S' hr₀
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      intro hclosed r S' hEq
      obtain ⟨hclosed₁, hdom₁⟩ := ih₁ hclosed _ _ rfl
      obtain ⟨hclosed', hdom'⟩ := ih₂ hclosed₁ r S' hEq
      exact ⟨hclosed', hdom₁.trans hdom'⟩
  | callOutOfFuel hs hn ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | callPtrOutOfFuel hs hn ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro hclosed r S' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2]
      obtain ⟨hclosed_e, hdom_e⟩ := CallInit.closed hclosed hinit
      obtain ⟨hclosed₁, hdom₁⟩ := ih hclosed_e _ _ rfl
      obtain ⟨hclosed₂, hdom₂⟩ := PopFrame.closed hpop hclosed₁
      have hids := EvalOp.ids_subset hclosed₁ hout
      rw [← hdom₂] at hids
      obtain ⟨hclosed₃, hdom₃⟩ := StateWrite.closed hclosed₂ hids hwrite
      refine ⟨hclosed₃, ?_⟩
      rw [hdom₃, hdom₂]
      exact hdom_e.trans hdom₁
  | callPtrBodyReturn hs hn _ _ hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro hclosed r S' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2]
      obtain ⟨hclosed_e, hdom_e⟩ := CallInit.closed hclosed hinit
      obtain ⟨hclosed₁, hdom₁⟩ := ih hclosed_e _ _ rfl
      obtain ⟨hclosed₂, hdom₂⟩ := PopFrame.closed hpop hclosed₁
      have hids := EvalOp.ids_subset hclosed₁ hout
      rw [← hdom₂] at hids
      obtain ⟨hclosed₃, hdom₃⟩ := StateWrite.closed hclosed₂ hids hwrite
      refine ⟨hclosed₃, ?_⟩
      rw [hdom₃, hdom₂]
      exact hdom_e.trans hdom₁
  | callBodyStop hs hn hinit hbody hstop ih =>
      rcases hstop with hstop | hstop
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
  | callPtrBodyStop hs hn _ _ hinit hbody hstop ih =>
      rcases hstop with hstop | hstop
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
  | empty hb ho => subst ho; exact ClosedStep.refl _
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      intro hclosed r S' hEq
      obtain ⟨hclosed₁, hdom₁⟩ := ih₁ hclosed _ _ rfl
      obtain ⟨hclosed', hdom'⟩ := ih₂ hclosed₁ r S' hEq
      exact ⟨hclosed', hdom₁.trans hdom'⟩
  | seqExit hb hstmt hnotunit ih => exact ih

theorem EvalBlock.closed {D : BC.DeclCtx} {S : State} {n : Nat}
    {b : BC.Block} {o : Outcome} (h : EvalBlock D S n b o) :
    ClosedStep S o := by
  induction h using EvalBlock.rec
    (motive_1 := fun S _ _ o (_ : EvalStmt D S _ _ o) => ClosedStep S o) with
  | abort hs ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | «return» hs ho => subst ho; exact ClosedStep.refl _
  | «break» hs ho => subst ho; exact ClosedStep.refl _
  | «continue» hs ho => subst ho; exact ClosedStep.refl _
  | assign hs hrv hplace hcompat hwrite ho =>
      intro hclosed r S' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2]
      obtain ⟨hclosed₁, hdom₁, hids⟩ := EvalRv.closed hclosed hrv
      obtain ⟨hclosed₂, hdom₂⟩ := StateWrite.closed hclosed₁ hids hwrite
      exact ⟨hclosed₂, by rw [hdom₂]; exact hdom₁⟩
  | assignAbort hs hrv ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | free hs hplace hlookup hnotin hS' ho =>
      intro hclosed r S'' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2, hS']
      refine ⟨State.Closed.update hclosed _ .freed ?_, ?_⟩
      · intro u hu
        exact absurd hu (by simp)
      · exact Heap.dom_subset_dom_update _ _ _
  | nop hs ho => subst ho; exact ClosedStep.refl _
  | switchBranch hs hop hbr hblock ih => exact ih
  | switchFallback hs hop hbr hblock ih => exact ih
  | «match» hs hplace hbr hblock ih => exact ih
  | loopOutOfFuel hs hn ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | loopExit hs hn hblock hlift ih =>
      intro hclosed r S' hEq
      subst hEq
      obtain ⟨r₀, hr₀⟩ := Outcome.eq_state_of_lift hlift
      exact ih hclosed r₀ S' hr₀
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      intro hclosed r S' hEq
      obtain ⟨hclosed₁, hdom₁⟩ := ih₁ hclosed _ _ rfl
      obtain ⟨hclosed', hdom'⟩ := ih₂ hclosed₁ r S' hEq
      exact ⟨hclosed', hdom₁.trans hdom'⟩
  | callOutOfFuel hs hn ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | callPtrOutOfFuel hs hn ho =>
      subst ho
      exact ClosedStep.of_notState (fun r S' => by simp)
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro hclosed r S' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2]
      obtain ⟨hclosed_e, hdom_e⟩ := CallInit.closed hclosed hinit
      obtain ⟨hclosed₁, hdom₁⟩ := ih hclosed_e _ _ rfl
      obtain ⟨hclosed₂, hdom₂⟩ := PopFrame.closed hpop hclosed₁
      have hids := EvalOp.ids_subset hclosed₁ hout
      rw [← hdom₂] at hids
      obtain ⟨hclosed₃, hdom₃⟩ := StateWrite.closed hclosed₂ hids hwrite
      refine ⟨hclosed₃, ?_⟩
      rw [hdom₃, hdom₂]
      exact hdom_e.trans hdom₁
  | callPtrBodyReturn hs hn _ _ hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro hclosed r S' hEq
      rw [ho] at hEq
      rw [← (Outcome.state.inj hEq).2]
      obtain ⟨hclosed_e, hdom_e⟩ := CallInit.closed hclosed hinit
      obtain ⟨hclosed₁, hdom₁⟩ := ih hclosed_e _ _ rfl
      obtain ⟨hclosed₂, hdom₂⟩ := PopFrame.closed hpop hclosed₁
      have hids := EvalOp.ids_subset hclosed₁ hout
      rw [← hdom₂] at hids
      obtain ⟨hclosed₃, hdom₃⟩ := StateWrite.closed hclosed₂ hids hwrite
      refine ⟨hclosed₃, ?_⟩
      rw [hdom₃, hdom₂]
      exact hdom_e.trans hdom₁
  | callBodyStop hs hn hinit hbody hstop ih =>
      rcases hstop with hstop | hstop
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
  | callPtrBodyStop hs hn _ _ hinit hbody hstop ih =>
      rcases hstop with hstop | hstop
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
      · subst hstop
        exact ClosedStep.of_notState (fun r S' => by simp)
  | empty hb ho => subst ho; exact ClosedStep.refl _
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      intro hclosed r S' hEq
      obtain ⟨hclosed₁, hdom₁⟩ := ih₁ hclosed _ _ rfl
      obtain ⟨hclosed', hdom'⟩ := ih₂ hclosed₁ r S' hEq
      exact ⟨hclosed', hdom₁.trans hdom'⟩
  | seqExit hb hstmt hnotunit ih => exact ih

end BorrowCheck.PL

end
