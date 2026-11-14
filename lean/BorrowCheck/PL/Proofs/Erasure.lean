module

public import BorrowCheck.PL.Proofs.Determinism.Closure
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PLEnv

@[expose] public section

namespace BorrowCheck.PL

/-! ### Erasing an unreachable outer binding

Evaluation in a state `S` extended, below all its frames, with a binding
`x ↦ b₀` whose block `b₀` is unreachable from `S`, can be replayed in `S`
itself. Used to relate a call made from a one-binding wrapper state to the
program evaluation from the empty state (`doc/PL.typ`, § Program evaluation). -/

/-- `S` extended with the outer binding `x ↦ b₀`, the block `b₀` holding `blk₀`. -/
def State.attach (S : State) (b₀ : BlockId) (blk₀ : Block) (x : String) : State :=
  ⟨S.heap.update b₀ blk₀, S.env ++ [.binding x b₀]⟩

/-- The block `b₀` is unreachable from `S`: it is not allocated in `S`, no value
    of `S` points to it, and no binding of `S` refers to it. -/
structure Detached (b₀ : BlockId) (S : State) : Prop where
  notMem : b₀ ∉ S.heap.dom
  noPtr : ∀ id_block v, S.heap.lookup id_block = some (.value v) → b₀ ∉ v.ids
  noBinding : ∀ y, EnvElem.binding y b₀ ∉ S.env

/-- Outcomes related by erasing the outer binding `x ↦ b₀`; an erased state is
    detached from `b₀` and contains a frame. -/
def OutErased (b₀ : BlockId) (blk₀ : Block) (x : String) : Outcome → Outcome → Prop
  | .abort, o => o = .abort
  | .outOfFuel, o => o = .outOfFuel
  | .state r S_big, o => ∃ S, o = .state r S ∧ S_big = S.attach b₀ blk₀ x ∧
      Detached b₀ S ∧ EnvElem.frame ∈ S.env

/-! #### Attached states -/

@[simp] theorem State.attach_heap (S : State) (b₀ : BlockId) (blk₀ : Block)
    (x : String) : (S.attach b₀ blk₀ x).heap = S.heap.update b₀ blk₀ := rfl

@[simp] theorem State.attach_env (S : State) (b₀ : BlockId) (blk₀ : Block)
    (x : String) : (S.attach b₀ blk₀ x).env = S.env ++ [.binding x b₀] := rfl

theorem State.attach_mk_eq {H H' : Heap} {Ω Ω' : Env} {b₀ : BlockId}
    {blk₀ : Block} {x : String}
    (h : State.mk H Ω = (State.mk H' Ω').attach b₀ blk₀ x) :
    H = H'.update b₀ blk₀ ∧ Ω = Ω' ++ [.binding x b₀] := by
  simp only [State.attach, State.mk.injEq] at h
  exact h

/-- Updating a block other than `b₀` commutes with attaching `b₀`. -/
theorem State.attach_update (H : Heap) (Ω : Env) {b₀ id_block : BlockId}
    (blk₀ blk : Block) (x : String) (hne : id_block ≠ b₀) :
    (State.mk (H.update id_block blk) Ω).attach b₀ blk₀ x =
      ⟨(H.update b₀ blk₀).update id_block blk, Ω ++ [.binding x b₀]⟩ := by
  simp only [State.attach, Heap.update, State.mk.injEq, and_true]
  exact Finmap.insert_insert_of_ne _ hne

/-- Lookup stops at the first frame, so bindings appended below a frame are
    invisible. -/
theorem Env.lookup_append_of_frame {Ω : Env} (L : Env) (y : String)
    (hf : EnvElem.frame ∈ Ω) : Env.lookup (Ω ++ L) y = Ω.lookup y := by
  induction Ω with
  | nil => simp at hf
  | cons e Ω ih =>
      cases e with
      | frame => rfl
      | binding z j =>
          have hf' : EnvElem.frame ∈ Ω := by
            rcases List.mem_cons.mp hf with h | h
            · cases h
            · exact h
          simp only [List.cons_append, Env.lookup]
          rw [ih hf']

theorem Heap.ne_and_notMem_of_notMem_update {H : Heap} {b₀ id_block : BlockId}
    {blk : Block} (h : id_block ∉ (H.update b₀ blk).dom) :
    id_block ≠ b₀ ∧ id_block ∉ H.dom := by
  refine ⟨fun he => h (Heap.mem_dom_update.mpr (Or.inl he)), ?_⟩
  exact fun hm => h (Heap.mem_dom_update.mpr (Or.inr hm))

/-! #### Detached blocks -/

theorem Detached.update {b₀ : BlockId} {H : Heap} {Ω : Env}
    (hd : Detached b₀ ⟨H, Ω⟩) {id_block : BlockId} (hne : id_block ≠ b₀)
    (blk : Block) (hblk : ∀ v, blk = .value v → b₀ ∉ v.ids) :
    Detached b₀ ⟨H.update id_block blk, Ω⟩ := by
  refine ⟨?_, ?_, hd.noBinding⟩
  · intro hm
    rcases Heap.mem_dom_update.mp hm with h | h
    · exact hne h.symm
    · exact hd.notMem h
  · intro j u hu
    by_cases hj : j = id_block
    · subst hj
      rw [Heap.lookup_update_self] at hu
      exact hblk u (Option.some.inj hu)
    · rw [Heap.lookup_update_ne _ _ hj] at hu
      exact hd.noPtr j u hu

theorem Detached.of_env {b₀ : BlockId} {H : Heap} {Ω Ω' : Env}
    (hd : Detached b₀ ⟨H, Ω⟩)
    (hΩ : ∀ y, EnvElem.binding y b₀ ∈ Ω' → EnvElem.binding y b₀ ∈ Ω) :
    Detached b₀ ⟨H, Ω'⟩ :=
  ⟨hd.notMem, hd.noPtr, fun y hy => hd.noBinding y (hΩ y hy)⟩

/-! #### Reads and places -/

theorem StateRead.erase {S : State} {b₀ : BlockId} {blk₀ : Block} {x : String}
    {π : Path} {w : Value} (hd : Detached b₀ S) (hπ : π.id_block ≠ b₀)
    (h : StateRead (S.attach b₀ blk₀ x) π w) : StateRead S π w ∧ b₀ ∉ w.ids := by
  cases h with
  | base hπ' hl hr =>
      rename_i id_block Pi v
      subst hπ'
      have hid : id_block ≠ b₀ := hπ
      rw [State.attach_heap, Heap.lookup_update_ne _ _ hid] at hl
      exact ⟨.base rfl hl hr, fun hm => hd.noPtr _ _ hl (Read.ids_subset hr hm)⟩

theorem PlaceEval.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId}
    {blk₀ : Block} {x : String} {π : Path} {v : Value} {P : BC.Projs}
    {w : Value} {π' : Path} (hd : Detached b₀ S)
    (h : PlaceEval D (S.attach b₀ blk₀ x) π v P w π') :
    π.id_block ≠ b₀ → b₀ ∉ v.ids →
      PlaceEval D S π v P w π' ∧ π'.id_block ≠ b₀ ∧ b₀ ∉ w.ids := by
  induction h with
  | base hP hw hπ' =>
      intro hπ hv
      subst hw hπ'
      exact ⟨.base hP rfl rfl, hπ, hv⟩
  | deref hv hP hread hptr hcompat hrec ih =>
      rename_i π_b _ _ v_b _ _ _ _ _
      intro hπ hvids
      subst hv
      have hb : π_b.id_block ≠ b₀ := by
        intro he
        apply hvids
        rw [Value.ids_ptr, he]
        exact Finset.mem_singleton_self _
      obtain ⟨hread', hvb⟩ := StateRead.erase hd hb hread
      obtain ⟨hrec', hπ', hw⟩ := ih hb hvb
      exact ⟨.deref rfl hP hread' hptr hcompat hrec', hπ', hw⟩
  | fieldTuple hv hi hP hrec ih =>
      intro hπ hvids
      subst hv
      have hvi : _ := fun hm => hvids (Values.ids_subset_of_mem (List.getElem_mem hi) hm)
      obtain ⟨hrec', hπ', hw⟩ := ih hπ hvi
      exact ⟨.fieldTuple rfl hi hP hrec', hπ', hw⟩
  | fieldAdt hv hi hP hrec ih =>
      intro hπ hvids
      subst hv
      have hvi : _ := fun hm => hvids (Values.ids_subset_of_mem (List.getElem_mem hi) hm)
      obtain ⟨hrec', hπ', hw⟩ := ih hπ hvi
      exact ⟨.fieldAdt rfl hi hP hrec', hπ', hw⟩

theorem Place.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {p : BC.Place} {w : Value} {π : Path} (hd : Detached b₀ S)
    (hf : EnvElem.frame ∈ S.env) (h : Place D (S.attach b₀ blk₀ x) p w π) :
    Place D S p w π ∧ π.id_block ≠ b₀ ∧ b₀ ∉ w.ids := by
  cases h with
  | base hp hlookup hread heval =>
      rename_i y P id_block v
      rw [State.attach_env, Env.lookup_append_of_frame _ _ hf] at hlookup
      have hid : id_block ≠ b₀ := by
        intro he
        subst he
        exact hd.noBinding _ (Env.mem_of_lookup hlookup)
      obtain ⟨hread', hv⟩ := StateRead.erase hd hid hread
      obtain ⟨heval', hπ, hw⟩ := PlaceEval.erase hd heval hid hv
      exact ⟨.base hp hlookup hread' heval', hπ, hw⟩

/-! #### Operands -/

theorem EvalOp.erase_aux {D : BC.DeclCtx} {B : State} {b₀ : BlockId}
    {blk₀ : Block} {x : String} {op : BC.Operand} {v : Value}
    (h : EvalOp D B op v) :
    ∀ S : State, B = S.attach b₀ blk₀ x → Detached b₀ S →
      EnvElem.frame ∈ S.env → EvalOp D S op v ∧ b₀ ∉ v.ids := by
  induction h with
  | literal hop hv =>
      intro S _ _ _
      subst hv
      exact ⟨.literal hop rfl, by simp⟩
  | move hop hplace =>
      intro S hB hd hf
      subst hB
      obtain ⟨hplace', -, hw⟩ := Place.erase hd hf hplace
      exact ⟨.move hop hplace', hw⟩
  | copy hop hplace =>
      intro S hB hd hf
      subst hB
      obtain ⟨hplace', -, hw⟩ := Place.erase hd hf hplace
      exact ⟨.copy hop hplace', hw⟩
  | tuple hop hv hm hlen hall ih =>
      intro S hB hd hf
      subst hv
      refine ⟨.tuple hop rfl hm hlen (fun i hi => (ih i hi S hB hd hf).1), ?_⟩
      intro hm
      rw [Value.ids_tuple] at hm
      obtain ⟨u, hu, hmu⟩ := Values.mem_ids_iff.mp hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact (ih i (by omega) S hB hd hf).2 hmu
  | cons hop hdecl hn hτs hm hops hfields hall hσ hcompat hv ih =>
      intro S hB hd hf
      subst hv
      refine ⟨.cons hop hdecl hn hτs hm hops hfields
        (fun k hk => (ih k hk S hB hd hf).1) hσ hcompat rfl, ?_⟩
      intro hm
      rw [Value.ids_adt] at hm
      obtain ⟨u, hu, hmu⟩ := Values.mem_ids_iff.mp hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact (ih i (by omega) S hB hd hf).2 hmu

/-- Operand evaluation is preserved by erasing the outer binding. -/
theorem EvalOp.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {op : BC.Operand} {v : Value}
    (h : EvalOp D (S.attach b₀ blk₀ x) op v) (hd : Detached b₀ S)
    (hf : EnvElem.frame ∈ S.env) :
    EvalOp D S op v :=
  (EvalOp.erase_aux h S rfl hd hf).1

/-! #### Rvalues and writes -/

theorem EvalRv.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {rv : BC.Rvalue} {v : Value} {B' : State} (hd : Detached b₀ S)
    (hf : EnvElem.frame ∈ S.env) (h : EvalRv D (S.attach b₀ blk₀ x) rv v B') :
    ∃ S', EvalRv D S rv v S' ∧ B' = S'.attach b₀ blk₀ x ∧ Detached b₀ S' ∧
      S'.env = S.env ∧ b₀ ∉ v.ids := by
  cases h with
  | operand hrv hop hS' =>
      subst hS'
      obtain ⟨hop', hv⟩ := EvalOp.erase_aux hop S rfl hd hf
      exact ⟨S, .operand hrv hop' rfl, rfl, hd, rfl, hv⟩
  | mutBorrow hrv hplace hlayout hτ hv hS' =>
      subst hS' hv
      obtain ⟨hplace', hπ, -⟩ := Place.erase hd hf hplace
      refine ⟨S, .mutBorrow hrv hplace' hlayout hτ rfl rfl, rfl, hd, rfl, ?_⟩
      simpa using hπ.symm
  | shrBorrow hrv hplace hlayout hτ hv hS' =>
      subst hS' hv
      obtain ⟨hplace', hπ, -⟩ := Place.erase hd hf hplace
      refine ⟨S, .shrBorrow hrv hplace' hlayout hτ rfl rfl, rfl, hd, rfl, ?_⟩
      simpa using hπ.symm
  | resBorrow hrv hplace hlayout hτ hv hS' =>
      subst hS' hv
      obtain ⟨hplace', hπ, -⟩ := Place.erase hd hf hplace
      refine ⟨S, .resBorrow hrv hplace' hlayout hτ rfl rfl, rfl, hd, rfl, ?_⟩
      simpa using hπ.symm
  | new hrv hop hfresh hπ hlayout hτ hS' hv =>
      rename_i v_op id_block π τ τ_op
      obtain ⟨hop', hvop⟩ := EvalOp.erase_aux hop S rfl hd hf
      obtain ⟨hne, hfresh'⟩ := Heap.ne_and_notMem_of_notMem_update hfresh
      subst hS' hv hπ
      refine ⟨⟨S.heap.update id_block (.value v_op), S.env⟩,
        .new hrv hop' hfresh' rfl hlayout hτ rfl rfl, ?_, ?_, rfl, ?_⟩
      · rw [State.attach_update _ _ _ _ _ hne]
        rfl
      · refine Detached.update hd hne _ ?_
        intro u hu
        rw [← Block.value.inj hu]
        exact hvop
      · simpa using hne.symm
  | boolNot hrv hop hv hS' =>
      subst hS' hv
      exact ⟨S, .boolNot hrv (EvalOp.erase_aux hop S rfl hd hf).1 rfl rfl, rfl, hd,
        rfl, by simp⟩
  | binOpArith hrv hop₀ hop₁ hab hv hS' =>
      subst hS' hv
      exact ⟨S, .binOpArith hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 hab rfl rfl, rfl, hd, rfl, by simp⟩
  | binOpCmp hrv hop₀ hop₁ hv hS' =>
      subst hS' hv
      exact ⟨S, .binOpCmp hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 rfl rfl, rfl, hd, rfl, by simp⟩
  | binOpBoolCmp hrv hop₀ hop₁ hv hS' =>
      subst hS' hv
      exact ⟨S, .binOpBoolCmp hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 rfl rfl, rfl, hd, rfl, by simp⟩
  | intNot hrv hop hv hS' =>
      subst hS' hv
      exact ⟨S, .intNot hrv (EvalOp.erase_aux hop S rfl hd hf).1 rfl rfl, rfl, hd,
        rfl, by simp⟩
  | intNeg hrv hop hsigned hv hS' =>
      subst hS' hv
      exact ⟨S, .intNeg hrv (EvalOp.erase_aux hop S rfl hd hf).1 hsigned rfl rfl, rfl,
        hd, rfl, by simp⟩
  | binOpBit hrv hop₀ hop₁ hv hS' =>
      subst hS' hv
      exact ⟨S, .binOpBit hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 rfl rfl, rfl, hd, rfl, by simp⟩
  | binOpBoolBit hrv hop₀ hop₁ hv hS' =>
      subst hS' hv
      exact ⟨S, .binOpBoolBit hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 rfl rfl, rfl, hd, rfl, by simp⟩
  | binOpShift hrv hop₀ hop₁ hv hS' =>
      subst hS' hv
      exact ⟨S, .binOpShift hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 rfl rfl, rfl, hd, rfl, by simp⟩
  | intCast hrv hop hv hS' =>
      subst hS' hv
      exact ⟨S, .intCast hrv (EvalOp.erase_aux hop S rfl hd hf).1 rfl rfl, rfl, hd,
        rfl, by simp⟩
  | boolCast hrv hop hv hS' =>
      subst hS' hv
      exact ⟨S, .boolCast hrv (EvalOp.erase_aux hop S rfl hd hf).1 rfl rfl, rfl, hd,
        rfl, by simp⟩
  | fnPtr hrv hdecl hκs hτs hv hS' =>
      subst hS' hv
      exact ⟨S, .fnPtr hrv hdecl hκs hτs rfl rfl, rfl, hd, rfl, by simp⟩

theorem EvalRvAbort.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {rv : BC.Rvalue} (hd : Detached b₀ S) (hf : EnvElem.frame ∈ S.env)
    (h : EvalRvAbort D (S.attach b₀ blk₀ x) rv) : EvalRvAbort D S rv := by
  cases h with
  | binOpAbort hrv hop₀ hop₁ hab =>
      exact .binOpAbort hrv (EvalOp.erase_aux hop₀ S rfl hd hf).1
        (EvalOp.erase_aux hop₁ S rfl hd hf).1 hab

theorem StateWrite.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId}
    {blk₀ : Block} {x : String} {π : Path} {w : Value} {B₂ : State}
    (hd : Detached b₀ S) (hπ : π.id_block ≠ b₀) (hw : b₀ ∉ w.ids)
    (h : StateWrite D (S.attach b₀ blk₀ x) π w B₂) :
    ∃ S₂, StateWrite D S π w S₂ ∧ B₂ = S₂.attach b₀ blk₀ x ∧ Detached b₀ S₂ ∧
      S₂.env = S.env := by
  obtain ⟨hHW, henv⟩ := h
  cases hHW with
  | base hπ' hl hwr hH' =>
      rename_i id_block Pi v v'
      subst hπ'
      have hid : id_block ≠ b₀ := hπ
      rw [State.attach_heap, Heap.lookup_update_ne _ _ hid] at hl
      have hv' : b₀ ∉ v'.ids := by
        intro hm
        rcases Finset.mem_union.mp (Write.ids_subset hwr hm) with hm' | hm'
        · exact hd.noPtr _ _ hl hm'
        · exact hw hm'
      refine ⟨⟨S.heap.update id_block (.value v'), S.env⟩, ⟨.base rfl hl hwr rfl, rfl⟩,
        ?_, ?_, rfl⟩
      · obtain ⟨H₂, Ω₂⟩ := B₂
        simp only [State.attach_heap, State.attach_env] at hH' henv
        subst hH' henv
        rw [State.attach_update _ _ _ _ _ hid]
      · refine Detached.update hd hid _ ?_
        intro u hu
        rw [← Block.value.inj hu]
        exact hv'

/-! #### Frames -/

theorem AllocFrame.erase_aux {B B' : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {vars : List (String × Value)} (h : AllocFrame B vars B') :
    ∀ S : State, B = S.attach b₀ blk₀ x → Detached b₀ S →
      (∀ p ∈ vars, b₀ ∉ p.2.ids) →
      ∃ S', AllocFrame S vars S' ∧ B' = S'.attach b₀ blk₀ x ∧
        Detached b₀ S' ∧ EnvElem.frame ∈ S'.env := by
  induction h with
  | empty hS hvars hS' =>
      intro S hB hd _
      subst hS hS'
      obtain ⟨hH, hΩ⟩ := State.attach_mk_eq hB
      subst hH hΩ
      refine ⟨⟨S.heap, .frame :: S.env⟩, .empty rfl hvars rfl, rfl, ?_,
        List.mem_cons_self⟩
      refine Detached.of_env hd ?_
      intro z hz
      rcases List.mem_cons.mp hz with hz' | hz'
      · cases hz'
      · exact hz'
  | cons hS hvars hrec hfresh hH'' hΩ'' hS'' ih =>
      rename_i vars' H H' H'' Ω Ω' Ω'' y v id_block
      intro S hB hd hv
      subst hS hS'' hH'' hΩ''
      obtain ⟨S₁, halloc, hB₁, hd₁, hf₁⟩ :=
        ih S hB hd (fun p hp => hv p (by rw [hvars]; exact List.mem_cons_of_mem _ hp))
      obtain ⟨hH₁, hΩ₁⟩ := State.attach_mk_eq hB₁
      subst hH₁ hΩ₁
      obtain ⟨hne, hfresh'⟩ := Heap.ne_and_notMem_of_notMem_update hfresh
      have hvb : b₀ ∉ v.ids := hv (y, v) (by rw [hvars]; exact List.mem_cons_self)
      refine ⟨⟨S₁.heap.update id_block (.value v), .binding y id_block :: S₁.env⟩,
        .cons rfl hvars halloc hfresh' rfl rfl rfl, ?_, ?_,
        List.mem_cons_of_mem _ hf₁⟩
      · rw [State.attach_update _ _ _ _ _ hne]
        rfl
      · refine Detached.update ?_ hne _ ?_
        · refine ⟨hd₁.notMem, hd₁.noPtr, ?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with hz' | hz'
          · exact hne (EnvElem.binding.inj hz').2.symm
          · exact hd₁.noBinding z hz'
        · intro u hu
          rw [← Block.value.inj hu]
          exact hvb

/-- Frame allocation is preserved by erasing the outer binding. -/
theorem AllocFrame.erase {S S'_big : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {vars : List (String × Value)}
    (h : AllocFrame (S.attach b₀ blk₀ x) vars S'_big) (hd : Detached b₀ S)
    (hv : ∀ p ∈ vars, b₀ ∉ p.2.ids) :
    ∃ S', AllocFrame S vars S' ∧ S'_big = S'.attach b₀ blk₀ x ∧
      Detached b₀ S' ∧ EnvElem.frame ∈ S'.env :=
  AllocFrame.erase_aux h S rfl hd hv

theorem PopFrame.erase {B₁ B₂ : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} (h : PopFrame B₁ B₂) :
    ∀ S₁ : State, B₁ = S₁.attach b₀ blk₀ x → Detached b₀ S₁ →
      EnvElem.frame ∈ S₁.env →
      ∃ S₂, PopFrame S₁ S₂ ∧ B₂ = S₂.attach b₀ blk₀ x ∧ Detached b₀ S₂ := by
  induction h with
  | frame hS hS' =>
      intro S₁ hB hd hf
      subst hS hS'
      obtain ⟨H₁, Ω₁⟩ := S₁
      obtain ⟨hH, hΩ⟩ := State.attach_mk_eq hB
      subst hH
      cases Ω₁ with
      | nil => simp at hf
      | cons e Ω₁ =>
          simp only [List.cons_append, List.cons.injEq] at hΩ
          obtain ⟨he, hΩ⟩ := hΩ
          subst he hΩ
          refine ⟨⟨H₁, Ω₁⟩, .frame rfl rfl, rfl, ?_⟩
          exact Detached.of_env hd (fun _ hz => List.mem_cons_of_mem _ hz)
  | binding hS hrec hH'' hS' ih =>
      rename_i H H' H'' Ω Ω' y id_block
      intro S₁ hB hd hf
      subst hS hS' hH''
      obtain ⟨H₁, Ω₁⟩ := S₁
      obtain ⟨hH, hΩ⟩ := State.attach_mk_eq hB
      subst hH
      cases Ω₁ with
      | nil => simp at hf
      | cons e Ω₁ =>
          simp only [List.cons_append, List.cons.injEq] at hΩ
          obtain ⟨he, hΩ⟩ := hΩ
          subst he hΩ
          have hf' : EnvElem.frame ∈ Ω₁ := by
            rcases List.mem_cons.mp hf with h | h
            · cases h
            · exact h
          have hne : id_block ≠ b₀ := by
            intro he
            subst he
            exact hd.noBinding y List.mem_cons_self
          obtain ⟨S₂, hpop, hB₂, hd₂⟩ := ih ⟨H₁, Ω₁⟩ rfl
            (Detached.of_env hd (fun _ hz => List.mem_cons_of_mem _ hz)) hf'
          obtain ⟨H₂, Ω₂⟩ := S₂
          obtain ⟨hH₂, hΩ₂⟩ := State.attach_mk_eq hB₂
          subst hH₂ hΩ₂
          refine ⟨⟨H₂.update id_block .freed, Ω₂⟩, .binding rfl hpop rfl rfl, ?_, ?_⟩
          · rw [State.attach_update _ _ _ _ _ hne]
          · refine Detached.update hd₂ hne _ ?_
            intro u hu
            cases hu

theorem CallInit.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {f : String} {αs : List BC.Lifetime} {τs : List BC.Ty}
    {ops : List BC.Operand} {B_e : State} {b : BC.Block} (hd : Detached b₀ S)
    (hf : EnvElem.frame ∈ S.env)
    (h : CallInit D (S.attach b₀ blk₀ x) f αs τs ops B_e b) :
    ∃ S_e, CallInit D S f αs τs ops S_e b ∧ B_e = S_e.attach b₀ blk₀ x ∧
      Detached b₀ S_e ∧ EnvElem.frame ∈ S_e.env := by
  cases h with
  | init hdecl hinputs hlocals hαs hτs hm hops hlen hall hσ hcompat hvars halloc hb =>
      rename_i f_d inputs locals m vs σ vars
      have hall' := fun k (hk : k < m) => EvalOp.erase_aux (hall k hk) S rfl hd hf
      have hv : ∀ p ∈ vars.reverse, b₀ ∉ p.2.ids := by
        intro q hq
        rw [List.mem_reverse, hvars] at hq
        rcases List.mem_cons.mp hq with hq' | hq'
        · rw [hq']
          simp
        · rcases List.mem_append.mp hq' with hq'' | hq''
          · obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq''
            have hmem : r.2 ∈ vs := (List.of_mem_zip hr).2
            obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hmem
            rw [← hrq, ← hkr]
            exact (hall' k (by omega)).2
          · obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq''
            rw [← hrq]
            simp
      obtain ⟨S_e, halloc', hB_e, hd_e, hf_e⟩ := AllocFrame.erase halloc hd hv
      exact ⟨S_e, .init hdecl hinputs hlocals hαs hτs hm hops hlen
        (fun k hk => (hall' k hk).1) hσ hcompat hvars halloc' hb, hB_e, hd_e, hf_e⟩

theorem CallInit.env {D : BC.DeclCtx} {S : State} {f : String}
    {αs : List BC.Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
    {S_e : State} {b : BC.Block} (h : CallInit D S f αs τs ops S_e b) :
    ∃ bs : Env, (∀ e ∈ bs, e ≠ .frame) ∧ S_e.env = bs ++ .frame :: S.env := by
  cases h with
  | init _ _ _ _ _ _ _ _ _ _ _ _ halloc _ => exact Sim.AllocFrame.env halloc

/-! #### Outcomes -/

theorem OutErased.lift {b₀ : BlockId} {blk₀ : Block} {x : String}
    {o o₁ o' : Outcome} (h : OutErased b₀ blk₀ x o o₁) (hl : o.lift = some o') :
    ∃ o₁', o₁.lift = some o₁' ∧ OutErased b₀ blk₀ x o' o₁' := by
  cases o with
  | abort =>
      have h' : o₁ = .abort := h
      subst h'
      simp only [Outcome.lift, Option.some.injEq] at hl
      subst hl
      exact ⟨.abort, rfl, rfl⟩
  | outOfFuel =>
      have h' : o₁ = .outOfFuel := h
      subst h'
      simp only [Outcome.lift, Option.some.injEq] at hl
      subst hl
      exact ⟨.outOfFuel, rfl, rfl⟩
  | state r B =>
      obtain ⟨S, rfl, hB, hd, hf⟩ := h
      cases r with
      | unit => simp [Outcome.lift] at hl
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq] at hl
          subst hl
          exact ⟨.state .return S, rfl, S, rfl, hB, hd, hf⟩
      | «break» m =>
          cases m with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq] at hl
              subst hl
              exact ⟨.state .unit S, rfl, S, rfl, hB, hd, hf⟩
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq] at hl
              subst hl
              exact ⟨.state (.break m) S, rfl, S, rfl, hB, hd, hf⟩
      | «continue» m =>
          cases m with
          | zero => simp [Outcome.lift] at hl
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq] at hl
              subst hl
              exact ⟨.state (.continue m) S, rfl, S, rfl, hB, hd, hf⟩

theorem OutErased.not_isUnit {b₀ : BlockId} {blk₀ : Block} {x : String}
    {o o₁ : Outcome} (h : OutErased b₀ blk₀ x o o₁) (hn : ¬ o.isUnit) :
    ¬ o₁.isUnit := by
  rintro ⟨S₁, rfl⟩
  apply hn
  cases o with
  | abort => cases (h : Outcome.state .unit S₁ = .abort)
  | outOfFuel => cases (h : Outcome.state .unit S₁ = .outOfFuel)
  | state r B =>
      obtain ⟨S, he, -, -, -⟩ := h
      cases he
      exact ⟨B, rfl⟩

/-! #### Statements and blocks -/

/-- `EvalStmt.erase`, with the erased state quantified after the derivation, as
    the motive of `EvalStmt.rec` demands. -/
theorem EvalStmt.erase_aux {D : BC.DeclCtx} {B : State} {b₀ : BlockId}
    {blk₀ : Block} {x : String} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D B n s o) :
    ∀ S : State, B = S.attach b₀ blk₀ x → Detached b₀ S → EnvElem.frame ∈ S.env →
      ∃ o', EvalStmt D S n s o' ∧ OutErased b₀ blk₀ x o o' := by
  induction h using EvalStmt.rec
    (motive_2 := fun B n b o _ =>
      ∀ S : State, B = S.attach b₀ blk₀ x → Detached b₀ S →
        EnvElem.frame ∈ S.env →
        ∃ o', EvalBlock D S n b o' ∧ OutErased b₀ blk₀ x o o') with
  | abort hs ho =>
      intro S _ _ _
      subst ho
      exact ⟨.abort, .abort hs rfl, rfl⟩
  | «return» hs ho =>
      intro S hB hd hf
      subst ho hB
      exact ⟨.state .return S, .return hs rfl, S, rfl, rfl, hd, hf⟩
  | «break» hs ho =>
      intro S hB hd hf
      subst ho hB
      exact ⟨.state (.break _) S, .break hs rfl, S, rfl, rfl, hd, hf⟩
  | «continue» hs ho =>
      intro S hB hd hf
      subst ho hB
      exact ⟨.state (.continue _) S, .continue hs rfl, S, rfl, rfl, hd, hf⟩
  | assign hs hrv hplace hcompat hwrite ho =>
      intro S hB hd hf
      subst hB ho
      obtain ⟨S₁, hrv', hB₁, hd₁, henv₁, hv⟩ := EvalRv.erase hd hf hrv
      have hf₁ : EnvElem.frame ∈ S₁.env := henv₁ ▸ hf
      subst hB₁
      obtain ⟨hplace', hπ, -⟩ := Place.erase hd₁ hf₁ hplace
      obtain ⟨S₂, hwrite', hB₂, hd₂, henv₂⟩ := StateWrite.erase hd₁ hπ hv hwrite
      exact ⟨.state .unit S₂, .assign hs hrv' hplace' hcompat hwrite' rfl, S₂, rfl, hB₂,
        hd₂, henv₂ ▸ hf₁⟩
  | assignAbort hs hrv ho =>
      intro S hB hd hf
      subst hB ho
      exact ⟨.abort, .assignAbort hs (EvalRvAbort.erase hd hf hrv) rfl, rfl⟩
  | free hs hplace hlookup hnotin hS' ho =>
      rename_i id_block _ _ _
      intro S hB hd hf
      subst hB ho hS'
      obtain ⟨hplace', -, hids⟩ := Place.erase hd hf hplace
      have hid : id_block ≠ b₀ := by
        intro he
        apply hids
        simp [he]
      rw [State.attach_heap, Heap.lookup_update_ne _ _ hid] at hlookup
      have hnotin' : ∀ y, EnvElem.binding y id_block ∉ S.env := by
        intro y hy
        exact hnotin y (List.mem_append_left _ hy)
      refine ⟨.state .unit ⟨S.heap.update id_block .freed, S.env⟩,
        .free hs hplace' hlookup hnotin' rfl rfl, _, rfl, ?_, ?_, hf⟩
      · rw [State.attach_update _ _ _ _ _ hid]
        rfl
      · refine Detached.update hd hid _ ?_
        intro u hu
        cases hu
  | nop hs ho =>
      intro S hB hd hf
      subst ho hB
      exact ⟨.state .unit S, .nop hs rfl, S, rfl, rfl, hd, hf⟩
  | switchBranch hs hplace hbr hblock ih =>
      intro S hB hd hf
      obtain ⟨o', hblock', ho'⟩ := ih S hB hd hf
      subst hB
      obtain ⟨hplace', -, -⟩ := Place.erase hd hf hplace
      exact ⟨o', .switchBranch hs hplace' hbr hblock', ho'⟩
  | switchFallback hs hplace hbr hblock ih =>
      intro S hB hd hf
      obtain ⟨o', hblock', ho'⟩ := ih S hB hd hf
      subst hB
      obtain ⟨hplace', -, -⟩ := Place.erase hd hf hplace
      exact ⟨o', .switchFallback hs hplace' hbr hblock', ho'⟩
  | «match» hs hplace hbr hblock ih =>
      intro S hB hd hf
      obtain ⟨o', hblock', ho'⟩ := ih S hB hd hf
      subst hB
      obtain ⟨hplace', -, -⟩ := Place.erase hd hf hplace
      exact ⟨o', .match hs hplace' hbr hblock', ho'⟩
  | loopOutOfFuel hs hn ho =>
      intro S _ _ _
      subst ho
      exact ⟨.outOfFuel, .loopOutOfFuel hs hn rfl, rfl⟩
  | loopExit hs hn hblock hlift ih =>
      intro S hB hd hf
      obtain ⟨o₁, hblock', ho₁⟩ := ih S hB hd hf
      obtain ⟨o₁', hlift', ho₁'⟩ := OutErased.lift ho₁ hlift
      exact ⟨o₁', .loopExit hs hn hblock' hlift', ho₁'⟩
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      intro S hB hd hf
      obtain ⟨o₁, hblock', S', ho₁, hB', hd', hf'⟩ := ih₁ S hB hd hf
      subst ho₁
      obtain ⟨o₂, hstmt', ho₂⟩ := ih₂ S' hB' hd' hf'
      exact ⟨o₂, .loopContinue hs hn hblock' hstmt', ho₂⟩
  | callOutOfFuel hs hn ho =>
      intro S _ _ _
      subst ho
      exact ⟨.outOfFuel, .callOutOfFuel hs hn rfl, rfl⟩
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro S hB hd hf
      subst hB ho
      obtain ⟨S_e, hinit', hB_e, hd_e, hf_e⟩ := CallInit.erase hd hf hinit
      obtain ⟨o₁, hbody', S₁, ho₁, hB₁, hd₁, hf₁⟩ := ih S_e hB_e hd_e hf_e
      subst ho₁ hB₁
      obtain ⟨hout', hvout⟩ := EvalOp.erase_aux hout S₁ rfl hd₁ hf₁
      obtain ⟨S₂, hpop', hB₂, hd₂⟩ := PopFrame.erase hpop S₁ rfl hd₁ hf₁
      have henv₂ : S₂.env = S.env := by
        obtain ⟨bs, hbs, he⟩ := CallInit.env hinit'
        exact Sim.PopFrame.env hpop' bs _ ((Sim.EvalBlock.env_eq hbody' _ _ rfl).trans he) hbs
      have hf₂ : EnvElem.frame ∈ S₂.env := henv₂ ▸ hf
      subst hB₂
      obtain ⟨hplace', hπ, -⟩ := Place.erase hd₂ hf₂ hplace
      obtain ⟨S₃, hwrite', hB₃, hd₃, henv₃⟩ := StateWrite.erase hd₂ hπ hvout hwrite
      exact ⟨.state .unit S₃,
        .callBodyReturn hs hn hinit' hbody' hout' hpop' hplace' hcompat hwrite' rfl,
        S₃, rfl, hB₃, hd₃, henv₃ ▸ hf₂⟩
  | callBodyStop hs hn hinit hbody hstop ih =>
      intro S hB hd hf
      subst hB
      obtain ⟨S_e, hinit', hB_e, hd_e, hf_e⟩ := CallInit.erase hd hf hinit
      obtain ⟨o₁, hbody', ho₁⟩ := ih S_e hB_e hd_e hf_e
      rcases hstop with hstop | hstop
      · subst hstop
        have ho₁' : o₁ = .abort := ho₁
        subst ho₁'
        exact ⟨.abort, .callBodyStop hs hn hinit' hbody' (Or.inl rfl), rfl⟩
      · subst hstop
        have ho₁' : o₁ = .outOfFuel := ho₁
        subst ho₁'
        exact ⟨.outOfFuel, .callBodyStop hs hn hinit' hbody' (Or.inr rfl), rfl⟩
  | callPtrOutOfFuel hs hn ho =>
      intro S _ _ _
      subst ho
      exact ⟨.outOfFuel, .callPtrOutOfFuel hs hn rfl, rfl⟩
  | callPtrBodyReturn hs hn hop hdecl hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro S hB hd hf
      subst hB ho
      have hop' := (EvalOp.erase_aux hop S rfl hd hf).1
      obtain ⟨S_e, hinit', hB_e, hd_e, hf_e⟩ := CallInit.erase hd hf hinit
      obtain ⟨o₁, hbody', S₁, ho₁, hB₁, hd₁, hf₁⟩ := ih S_e hB_e hd_e hf_e
      subst ho₁ hB₁
      obtain ⟨hout', hvout⟩ := EvalOp.erase_aux hout S₁ rfl hd₁ hf₁
      obtain ⟨S₂, hpop', hB₂, hd₂⟩ := PopFrame.erase hpop S₁ rfl hd₁ hf₁
      have henv₂ : S₂.env = S.env := by
        obtain ⟨bs, hbs, he⟩ := CallInit.env hinit'
        exact Sim.PopFrame.env hpop' bs _ ((Sim.EvalBlock.env_eq hbody' _ _ rfl).trans he) hbs
      have hf₂ : EnvElem.frame ∈ S₂.env := henv₂ ▸ hf
      subst hB₂
      obtain ⟨hplace', hπ, -⟩ := Place.erase hd₂ hf₂ hplace
      obtain ⟨S₃, hwrite', hB₃, hd₃, henv₃⟩ := StateWrite.erase hd₂ hπ hvout hwrite
      exact ⟨.state .unit S₃,
        .callPtrBodyReturn hs hn hop' hdecl hinit' hbody' hout' hpop' hplace' hcompat
          hwrite' rfl,
        S₃, rfl, hB₃, hd₃, henv₃ ▸ hf₂⟩
  | callPtrBodyStop hs hn hop hdecl hinit hbody hstop ih =>
      intro S hB hd hf
      subst hB
      have hop' := (EvalOp.erase_aux hop S rfl hd hf).1
      obtain ⟨S_e, hinit', hB_e, hd_e, hf_e⟩ := CallInit.erase hd hf hinit
      obtain ⟨o₁, hbody', ho₁⟩ := ih S_e hB_e hd_e hf_e
      rcases hstop with hstop | hstop
      · subst hstop
        have ho₁' : o₁ = .abort := ho₁
        subst ho₁'
        exact ⟨.abort, .callPtrBodyStop hs hn hop' hdecl hinit' hbody' (Or.inl rfl), rfl⟩
      · subst hstop
        have ho₁' : o₁ = .outOfFuel := ho₁
        subst ho₁'
        exact ⟨.outOfFuel,
          .callPtrBodyStop hs hn hop' hdecl hinit' hbody' (Or.inr rfl), rfl⟩
  | empty hb ho =>
      rename_i S hB hd hf
      subst ho hB
      exact ⟨.state .unit S, .empty hb rfl, S, rfl, rfl, hd, hf⟩
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      rename_i S hB hd hf
      obtain ⟨o₁, hstmt', S₁, ho₁, hB₁, hd₁, hf₁⟩ := ih₁ S hB hd hf
      subst ho₁
      obtain ⟨o₂, hblock', ho₂⟩ := ih₂ S₁ hB₁ hd₁ hf₁
      exact ⟨o₂, .seqContinue hb hstmt' hblock', ho₂⟩
  | seqExit hb hstmt hnotunit ih =>
      rename_i S hB hd hf
      obtain ⟨o₁, hstmt', ho₁⟩ := ih S hB hd hf
      exact ⟨o₁, .seqExit hb hstmt' (OutErased.not_isUnit ho₁ hnotunit), ho₁⟩

/-- `EvalBlock.erase`, with the erased state quantified after the derivation, as
    the motive of `EvalBlock.rec` demands. The statement motive is trivial: the
    statement sub-derivations of a block are erased by `EvalStmt.erase_aux`. -/
theorem EvalBlock.erase_aux {D : BC.DeclCtx} {B : State} {b₀ : BlockId}
    {blk₀ : Block} {x : String} {n : Nat} {b : BC.Block} {o : Outcome}
    (h : EvalBlock D B n b o) :
    ∀ S : State, B = S.attach b₀ blk₀ x → Detached b₀ S → EnvElem.frame ∈ S.env →
      ∃ o', EvalBlock D S n b o' ∧ OutErased b₀ blk₀ x o o' := by
  induction h using EvalBlock.rec (motive_1 := fun _ _ _ _ _ => True) with
  | abort => trivial
  | «return» => trivial
  | «break» => trivial
  | «continue» => trivial
  | assign => trivial
  | assignAbort => trivial
  | free => trivial
  | nop => trivial
  | switchBranch => trivial
  | switchFallback => trivial
  | «match» => trivial
  | loopOutOfFuel => trivial
  | loopExit => trivial
  | loopContinue => trivial
  | callOutOfFuel => trivial
  | callBodyReturn => trivial
  | callBodyStop => trivial
  | callPtrOutOfFuel => trivial
  | callPtrBodyReturn => trivial
  | callPtrBodyStop => trivial
  | empty hb ho =>
      intro S hB hd hf
      subst ho hB
      exact ⟨.state .unit S, .empty hb rfl, S, rfl, rfl, hd, hf⟩
  | seqContinue hb hstmt hblock _ ih₂ =>
      intro S hB hd hf
      obtain ⟨o₁, hstmt', S₁, ho₁, hB₁, hd₁, hf₁⟩ := EvalStmt.erase_aux hstmt S hB hd hf
      subst ho₁
      obtain ⟨o₂, hblock', ho₂⟩ := ih₂ S₁ hB₁ hd₁ hf₁
      exact ⟨o₂, .seqContinue hb hstmt' hblock', ho₂⟩
  | seqExit hb hstmt hnotunit _ =>
      intro S hB hd hf
      obtain ⟨o₁, hstmt', ho₁⟩ := EvalStmt.erase_aux hstmt S hB hd hf
      exact ⟨o₁, .seqExit hb hstmt' (OutErased.not_isUnit ho₁ hnotunit), ho₁⟩

/-- Statement evaluation is preserved by erasing the outer binding. -/
theorem EvalStmt.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D (S.attach b₀ blk₀ x) n s o) (hd : Detached b₀ S)
    (hf : EnvElem.frame ∈ S.env) :
    ∃ o', EvalStmt D S n s o' ∧ OutErased b₀ blk₀ x o o' :=
  EvalStmt.erase_aux h S rfl hd hf

/-- Block evaluation is preserved by erasing the outer binding. -/
theorem EvalBlock.erase {D : BC.DeclCtx} {S : State} {b₀ : BlockId} {blk₀ : Block}
    {x : String} {n : Nat} {b : BC.Block} {o : Outcome}
    (h : EvalBlock D (S.attach b₀ blk₀ x) n b o) (hd : Detached b₀ S)
    (hf : EnvElem.frame ∈ S.env) :
    ∃ o', EvalBlock D S n b o' ∧ OutErased b₀ blk₀ x o o' :=
  EvalBlock.erase_aux h S rfl hd hf

end BorrowCheck.PL

end
