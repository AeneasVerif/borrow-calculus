module

public import BorrowCheck.PL.Proofs.Determinism.Closure
public import BorrowCheck.PL.Proofs.Determinism.Equivariance

@[expose] public section

namespace BorrowCheck.PL

open BorrowCheck

/-! # Comparing two derivations of the same judgement

The auxiliary judgements of the PL semantics split into two groups.

* Reads, writes, places and operands are *exactly* deterministic: two
  derivations from the same inputs produce the same outputs.
* Rvalue evaluation, frame allocation and call initialisation allocate fresh
  blocks, so two derivations agree only up to a block renaming that fixes the
  initial heap domain. -/

/-! ## Layouts -/

theorem Value.HasLayout.deterministic {D : BC.DeclCtx} {v : Value}
    {τ τ' : BC.Value} (h : v.HasLayout D τ) (h' : v.HasLayout D τ') : τ = τ' := by
  unfold Value.HasLayout at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-! ## Reads -/

theorem Read.deterministic {v : Value} {Pi : PathElems} {w : Value}
    (h : Read v Pi w) : ∀ w', Read v Pi w' → w = w' := by
  induction h with
  | empty hPi hw =>
      intro w' h'
      cases h' with
      | empty hPi' hw' => rw [hw, hw']
      | fieldTuple hv' hi' hPi' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
      | fieldAdt hv' hi' hPi' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
  | fieldTuple hv hi hPi hrec ih =>
      intro w' h'
      cases h' with
      | empty hPi' hw' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
      | fieldTuple hv' hi' hPi' hrec' =>
          rw [hv] at hv'
          rw [hPi] at hPi'
          injection hPi' with hfield hQ
          injection hfield with hidx
          subst hQ
          subst hidx
          rw [Value.tuple.inj hv'] at hi
          rw [hi] at hi'
          have hvi := Option.some.inj hi'
          subst hvi
          exact ih w' hrec'
      | fieldAdt hv' hi' hPi' => rw [hv] at hv'; exact absurd hv' (by simp)
  | fieldAdt hv hi hPi hrec ih =>
      intro w' h'
      cases h' with
      | empty hPi' hw' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
      | fieldTuple hv' hi' hPi' => rw [hv] at hv'; exact absurd hv' (by simp)
      | fieldAdt hv' hi' hPi' hrec' =>
          rw [hv] at hv'
          rw [hPi] at hPi'
          injection hPi' with hfield hQ
          injection hfield with hidx
          subst hQ
          subst hidx
          injection hv' with _ _ _ hvs
          rw [hvs] at hi
          rw [hi] at hi'
          have hvi := Option.some.inj hi'
          subst hvi
          exact ih w' hrec'

theorem HeapRead.deterministic {H : Heap} {π : Path} {w w' : Value}
    (h : HeapRead H π w) (h' : HeapRead H π w') : w = w' := by
  cases h with
  | base hπ hl hr =>
      cases h' with
      | base hπ' hl' hr' =>
          rw [hπ] at hπ'
          injection hπ' with hid hPi
          subst hid
          subst hPi
          rw [hl] at hl'
          have hv := Block.value.inj (Option.some.inj hl')
          subst hv
          exact Read.deterministic hr w' hr'

theorem StateRead.deterministic {S : State} {π : Path} {w w' : Value}
    (h : StateRead S π w) (h' : StateRead S π w') : w = w' :=
  HeapRead.deterministic h h'

/-! ## Writes -/

theorem Write.deterministic {D : BC.DeclCtx} {v : Value} {Pi : PathElems}
    {w v' : Value} (h : Write D v Pi w v') :
    ∀ v'', Write D v Pi w v'' → v' = v'' := by
  induction h with
  | empty hPi hv' =>
      intro v'' h'
      cases h' with
      | empty hPi' hv'' => rw [hv', hv'']
      | fieldTuple hv' hi' hPi' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
      | fieldAdt hv' hi' hPi' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
  | fieldTuple hv hi hPi hrec hv' ih =>
      intro v'' h'
      cases h' with
      | empty hPi' hv'' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
      | fieldTuple hv₂ hi₂ hPi₂ hrec₂ hv'₂ =>
          rw [hv] at hv₂
          rw [hPi] at hPi₂
          injection hPi₂ with hfield hQ
          injection hfield with hidx
          subst hQ
          subst hidx
          have hvs := Value.tuple.inj hv₂
          rw [hvs] at hi
          rw [hi] at hi₂
          have hvi := Option.some.inj hi₂
          subst hvi
          rw [hv', hv'₂, hvs, ih _ hrec₂]
      | fieldAdt hv₂ hi₂ hPi₂ => rw [hv] at hv₂; exact absurd hv₂ (by simp)
  | fieldAdt hv hi hPi hrec hv' ih =>
      intro v'' h'
      cases h' with
      | empty hPi' hv'' => rw [hPi] at hPi'; exact absurd hPi' (by simp)
      | fieldTuple hv₂ hi₂ hPi₂ => rw [hv] at hv₂; exact absurd hv₂ (by simp)
      | fieldAdt hv₂ hi₂ hPi₂ hrec₂ hv'₂ =>
          rw [hv] at hv₂
          rw [hPi] at hPi₂
          injection hPi₂ with hfield hQ
          injection hfield with hidx
          subst hQ
          subst hidx
          injection hv₂ with hT hn hτs hvs
          subst hT
          subst hn
          subst hτs
          rw [hvs] at hi
          rw [hi] at hi₂
          have hvi := Option.some.inj hi₂
          subst hvi
          rw [hv', hv'₂, hvs, ih _ hrec₂]

theorem HeapWrite.deterministic {D : BC.DeclCtx} {H : Heap} {π : Path}
    {w : Value} {H' H'' : Heap} (h : HeapWrite D H π w H')
    (h' : HeapWrite D H π w H'') : H' = H'' := by
  cases h with
  | base hπ hl hwr hH' =>
      cases h' with
      | base hπ' hl' hwr' hH'' =>
          rw [hπ] at hπ'
          injection hπ' with hid hPi
          subst hid
          subst hPi
          rw [hl] at hl'
          have hv := Block.value.inj (Option.some.inj hl')
          subst hv
          rw [hH', hH'', Write.deterministic hwr _ hwr']

theorem StateWrite.deterministic {D : BC.DeclCtx} {S : State} {π : Path}
    {v : Value} {S' S'' : State} (h : StateWrite D S π v S')
    (h' : StateWrite D S π v S'') : S' = S'' := by
  obtain ⟨hHW, henv⟩ := h
  obtain ⟨hHW', henv'⟩ := h'
  cases S' with
  | mk H₁ Ω₁ =>
      cases S'' with
      | mk H₂ Ω₂ =>
          simp only [State.mk.injEq]
          exact ⟨HeapWrite.deterministic hHW hHW', henv.trans henv'.symm⟩

/-! ## Places -/

theorem PlaceEval.deterministic {D : BC.DeclCtx} {S : State} {π : Path}
    {v : Value} {P : BC.Projs} {w : Value} {π' : Path}
    (h : PlaceEval D S π v P w π') :
    ∀ w₂ π₂, PlaceEval D S π v P w₂ π₂ → w = w₂ ∧ π' = π₂ := by
  induction h with
  | base hP hw hπ' =>
      intro w₂ π₂ h'
      cases h' with
      | base hP' hw' hπ'₂ => exact ⟨by rw [hw, hw'], by rw [hπ', hπ'₂]⟩
      | deref hv' hP' => rw [hP] at hP'; exact absurd hP' (by simp)
      | fieldTuple hv' hi' hP' => rw [hP] at hP'; exact absurd hP' (by simp)
      | fieldAdt hv' hi' hP' => rw [hP] at hP'; exact absurd hP' (by simp)
  | deref hv hP hread hptr hcompat hrec ih =>
      intro w₂ π₂ h'
      cases h' with
      | base hP' hw' hπ'₂ => rw [hP] at hP'; exact absurd hP' (by simp)
      | deref hv₂ hP₂ hread₂ hptr₂ hcompat₂ hrec₂ =>
          rw [hv] at hv₂
          rw [hP] at hP₂
          injection hP₂ with _ hQ
          subst hQ
          injection hv₂ with hπb hτ
          subst hπb
          subst hτ
          have hb := StateRead.deterministic hread hread₂
          subst hb
          exact ih w₂ π₂ hrec₂
      | fieldTuple hv₂ hi₂ hP₂ => rw [hP] at hP₂; exact absurd hP₂ (by simp)
      | fieldAdt hv₂ hi₂ hP₂ => rw [hP] at hP₂; exact absurd hP₂ (by simp)
  | fieldTuple hv hi hP hrec ih =>
      intro w₂ π₂ h'
      cases h' with
      | base hP' hw' hπ'₂ => rw [hP] at hP'; exact absurd hP' (by simp)
      | deref hv₂ hP₂ => rw [hP] at hP₂; exact absurd hP₂ (by simp)
      | fieldTuple hv₂ hi₂ hP₂ hrec₂ =>
          rw [hv] at hv₂
          rw [hP] at hP₂
          injection hP₂ with hfield hQ
          injection hfield with hidx
          subst hQ
          subst hidx
          rw [Value.tuple.inj hv₂] at hi
          rw [hi] at hi₂
          have hvi := Option.some.inj hi₂
          subst hvi
          exact ih w₂ π₂ hrec₂
      | fieldAdt hv₂ hi₂ hP₂ => rw [hv] at hv₂; exact absurd hv₂ (by simp)
  | fieldAdt hv hi hP hrec ih =>
      intro w₂ π₂ h'
      cases h' with
      | base hP' hw' hπ'₂ => rw [hP] at hP'; exact absurd hP' (by simp)
      | deref hv₂ hP₂ => rw [hv] at hv₂; exact absurd hv₂ (by simp)
      | fieldTuple hv₂ hi₂ hP₂ => rw [hv] at hv₂; exact absurd hv₂ (by simp)
      | fieldAdt hv₂ hi₂ hP₂ hrec₂ =>
          rw [hv] at hv₂
          rw [hP] at hP₂
          injection hP₂ with hfield hQ
          injection hfield with hidx
          subst hQ
          subst hidx
          injection hv₂ with _ _ _ hvs
          rw [hvs] at hi
          rw [hi] at hi₂
          have hvi := Option.some.inj hi₂
          subst hvi
          exact ih w₂ π₂ hrec₂

theorem Place.deterministic {D : BC.DeclCtx} {S : State} {p : BC.Place}
    {w w₂ : Value} {π π₂ : Path} (h : Place D S p w π) (h' : Place D S p w₂ π₂) :
    w = w₂ ∧ π = π₂ := by
  cases h with
  | base hlookup hread heval =>
      cases h' with
      | base hlookup' hread' heval' =>
          rw [hlookup] at hlookup'
          have hid := Option.some.inj hlookup'
          subst hid
          have hv := StateRead.deterministic hread hread'
          subst hv
          exact PlaceEval.deterministic heval w₂ π₂ heval'

/-! ## Operands -/

theorem EvalOp.deterministic {D : BC.DeclCtx} {S : State} {op : BC.Operand}
    {v : Value} (h : EvalOp D S op v) : ∀ v', EvalOp D S op v' → v = v' := by
  induction h with
  | lit hop hv =>
      intro v' h'
      cases h' with
      | lit hop' hv' => rw [hop] at hop'; injection hop' with hlv; rw [hv, hv', hlv]
      | move hop' | copy hop' | tuple hop' | cons hop' =>
          rw [hop] at hop'; exact absurd hop' (by simp)
  | move hop hplace =>
      intro v' h'
      cases h' with
      | lit hop' | copy hop' | tuple hop' | cons hop' =>
          rw [hop] at hop'; exact absurd hop' (by simp)
      | move hop' hplace' =>
          rw [hop] at hop'
          injection hop' with hp
          subst hp
          exact (Place.deterministic hplace hplace').1
  | copy hop hplace =>
      intro v' h'
      cases h' with
      | lit hop' | move hop' | tuple hop' | cons hop' =>
          rw [hop] at hop'; exact absurd hop' (by simp)
      | copy hop' hplace' =>
          rw [hop] at hop'
          injection hop' with hp
          subst hp
          exact (Place.deterministic hplace hplace').1
  | tuple hop hv hlen hall ih =>
      intro v' h'
      cases h' with
      | lit hop' | move hop' | copy hop' | cons hop' =>
          rw [hop] at hop'; exact absurd hop' (by simp)
      | tuple hop' hv' hlen' hall' =>
          rw [hop] at hop'
          injection hop' with hops
          subst hops
          rw [hv, hv']
          refine congrArg _ (List.ext_getElem (by omega) ?_)
          intro i h₁ h₂
          exact ih i (by omega) _ (hall' i (by omega))
  | cons hop hdecl hn hαs hτs hops hfields hall hσ hcompat hv ih =>
      intro v' h'
      cases h' with
      | lit hop' | move hop' | copy hop' | tuple hop' =>
          rw [hop] at hop'; exact absurd hop' (by simp)
      | cons hop' hdecl' hn' hαs' hτs' hops' hfields' hall' hσ' hcompat' hv' =>
          rw [hop] at hop'
          injection hop' with hT hn₂ hαs₂ hτs₂ hops₂
          subst hT
          subst hn₂
          subst hαs₂
          subst hτs₂
          subst hops₂
          rw [hv, hv']
          refine congrArg _ (List.ext_getElem (by omega) ?_)
          intro i h₁ h₂
          exact ih i (by omega) _ (hall' i (by omega))

/-! ## Renamings that fix a heap domain -/

theorem BlockRenaming.one_fixes (s : Finset BlockId) :
    ∀ id_block ∈ s, (1 : BlockRenaming) id_block = id_block := by
  intro id_block _
  rfl

theorem BlockRenaming.mul_fixes {σ τ : BlockRenaming} {s : Finset BlockId}
    (hσ : ∀ id_block ∈ s, σ id_block = id_block)
    (hτ : ∀ id_block ∈ s, τ id_block = id_block) :
    ∀ id_block ∈ s, (σ * τ) id_block = id_block := by
  intro id_block hid
  rw [Equiv.Perm.mul_apply, hτ id_block hid, hσ id_block hid]

theorem BlockRenaming.swap_fixes {s : Finset BlockId} {a b : BlockId}
    (ha : a ∉ s) (hb : b ∉ s) :
    ∀ id_block ∈ s, (Equiv.swap a b) id_block = id_block := by
  intro id_block hid
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro hEq
    exact ha (hEq ▸ hid)
  · intro hEq
    exact hb (hEq ▸ hid)

/-! ## Rvalues -/

theorem EvalRv.comparable {D : BC.DeclCtx} {S : State} {rv : BC.Rvalue}
    {v v' : Value} {S₁ S₁' : State} (hS : S.Closed)
    (h : EvalRv D S rv v S₁) (h' : EvalRv D S rv v' S₁') :
    ∃ σ : BlockRenaming, (∀ id_block ∈ S.heap.dom, σ id_block = id_block) ∧
      v' = v.rename σ ∧ S₁' = S₁.rename σ := by
  cases h with
  | operand hrv hop hS₁ =>
      cases h' with
      | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
      | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | operand hrv' hop' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hop₂
          subst hop₂
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one]
            exact (EvalOp.deterministic hop _ hop').symm
          · rw [State.rename_one, hS₁, hS₁']
  | mutBorrow hrv hplace hlayout hτ hv hS₁ =>
      cases h' with
      | operand hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
      | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | mutBorrow hrv' hplace' hlayout' hτ' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hp
          subst hp
          obtain ⟨hvp, hπ⟩ := Place.deterministic hplace hplace'
          subst hvp
          subst hπ
          have hτp := Value.HasLayout.deterministic hlayout hlayout'
          subst hτp
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv', hτ, hτ']
          · rw [State.rename_one, hS₁, hS₁']
  | resBorrow hrv hplace hlayout hτ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
      | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | resBorrow hrv' hplace' hlayout' hτ' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hp
          subst hp
          obtain ⟨hvp, hπ⟩ := Place.deterministic hplace hplace'
          subst hvp
          subst hπ
          have hτp := Value.HasLayout.deterministic hlayout hlayout'
          subst hτp
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv', hτ, hτ']
          · rw [State.rename_one, hS₁, hS₁']
  | shrBorrow hrv hplace hlayout hτ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
      | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | shrBorrow hrv' hplace' hlayout' hτ' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hp
          subst hp
          obtain ⟨hvp, hπ⟩ := Place.deterministic hplace hplace'
          subst hvp
          subst hπ
          have hτp := Value.HasLayout.deterministic hlayout hlayout'
          subst hτp
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv', hτ, hτ']
          · rw [State.rename_one, hS₁, hS₁']
  | @new S₁₀ rv op v v_op id_block π τ τ_op hrv hop hfresh hπ hlayout hτ hS₁ hv =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
      | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | @new S₁₁ rv' op' v'' v_op' id_block' π' τ' τ_op' hrv' hop' hfresh' hπ'
          hlayout' hτ' hS₁' hv' =>
          rw [hrv] at hrv'
          injection hrv' with hop₂
          subst hop₂
          have hvop := EvalOp.deterministic hop _ hop'
          subst hvop
          have hτop := Value.HasLayout.deterministic hlayout hlayout'
          subst hτop
          subst hτ
          subst hτ'
          subst hπ
          subst hπ'
          have hids : v_op.ids ⊆ S.heap.dom := EvalOp.ids_subset hS hop
          refine ⟨Equiv.swap id_block id_block',
            BlockRenaming.swap_fixes hfresh hfresh', ?_, ?_⟩
          · rw [hv, hv', Value.rename_ptr, Path.rename_mk,
              Equiv.swap_apply_left]
          · have hstate : S.rename (Equiv.swap id_block id_block') = S :=
              State.rename_eq_self hS (BlockRenaming.swap_fixes hfresh hfresh')
            have hvop' : v_op.rename (Equiv.swap id_block id_block') = v_op :=
              Value.rename_eq_self v_op (fun j hj =>
                BlockRenaming.swap_fixes hfresh hfresh' j (hids hj))
            rw [hS₁, hS₁', State.rename_mk, Heap.rename_update,
              Block.rename_value, hvop', Equiv.swap_apply_left]
            have hheap : S.heap.rename (Equiv.swap id_block id_block') = S.heap := by
              rw [← State.rename_heap]
              rw [hstate]
            have henv : S.env.rename (Equiv.swap id_block id_block') = S.env := by
              rw [← State.rename_env]
              rw [hstate]
            rw [hheap, henv]
  | boolNot hrv hop hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | new hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | fnPtr hrv'
      | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | intNot hrv' hop' =>
          rw [hrv] at hrv'
          injection hrv' with _ hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          cases hlit
      | boolNot hrv' hop' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          injection hlit with hbool
          subst hbool
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | binOpArith hrv hop₀ hop₁ hab hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | new hrv' | boolNot hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpArith hrv' hop₀' hop₁' hab' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hτa hna
          subst hτa
          have hna' := eq_of_heq hna
          subst hna'
          injection hb with hlitb
          injection hlitb with _ hnb
          subst hnb
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | binOpCmp hrv hop₀ hop₁ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | new hrv' | boolNot hrv' | binOpArith hrv' | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpBoolCmp hrv' hop₀' hop₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hopa
          subst hopa
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          injection ha with hlita
          cases hlita
      | binOpCmp hrv' hop₀' hop₁' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hτa hna
          subst hτa
          have hna' := eq_of_heq hna
          subst hna'
          injection hb with hlitb
          injection hlitb with _ hnb
          subst hnb
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | binOpBoolCmp hrv hop₀ hop₁ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | new hrv' | boolNot hrv' | binOpArith hrv' | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpCmp hrv' hop₀' hop₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hopa
          subst hopa
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          injection ha with hlita
          cases hlita
      | binOpBoolCmp hrv' hop₀' hop₁' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hna
          subst hna
          injection hb with hlitb
          injection hlitb with hnb
          subst hnb
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | intNot hrv hop hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNeg hrv'
      | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv' | intCast hrv'
      | boolCast hrv' | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | boolNot hrv' hop' =>
          rw [hrv] at hrv'
          injection hrv' with _ hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          cases hlit
      | intNot hrv' hop' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          injection hlit with hτ hn
          subst hτ
          have hn' := eq_of_heq hn
          subst hn'
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | intNeg hrv hop hsigned hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv'
      | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv' | intCast hrv'
      | boolCast hrv' | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | intNeg hrv' hop' hsigned' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          injection hlit with hτ hn
          subst hτ
          have hn' := eq_of_heq hn
          subst hn'
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | binOpBit hrv hop₀ hop₁ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv'
      | intNeg hrv' | binOpShift hrv' | intCast hrv' | boolCast hrv' | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpBoolBit hrv' hop₀' hop₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hopa
          subst hopa
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          injection ha with hlita
          cases hlita
      | binOpBit hrv' hop₀' hop₁' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hτa hna
          subst hτa
          have hna' := eq_of_heq hna
          subst hna'
          injection hb with hlitb
          injection hlitb with _ hnb
          subst hnb
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | binOpBoolBit hrv hop₀ hop₁ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv'
      | intNeg hrv' | binOpShift hrv' | intCast hrv' | boolCast hrv' | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpBit hrv' hop₀' hop₁' =>
          rw [hrv] at hrv'
          injection hrv' with _ hopa
          subst hopa
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          injection ha with hlita
          cases hlita
      | binOpBoolBit hrv' hop₀' hop₁' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hna
          subst hna
          injection hb with hlitb
          injection hlitb with hnb
          subst hnb
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | binOpShift hrv hop₀ hop₁ hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv'
      | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | intCast hrv' | boolCast hrv'
      | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpShift hrv' hop₀' hop₁' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hτa hna
          subst hτa
          have hna' := eq_of_heq hna
          subst hna'
          injection hb with hlitb
          injection hlitb with hτb hnb
          subst hτb
          have hnb' := eq_of_heq hnb
          subst hnb'
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | intCast hrv hop hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv'
      | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv' | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | boolCast hrv' hop' =>
          rw [hrv] at hrv'
          injection hrv' with hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          cases hlit
      | intCast hrv' hop' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hop₂ hτ₂
          subst hop₂
          subst hτ₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          injection hlit with hτ hn
          subst hτ
          have hn' := eq_of_heq hn
          subst hn'
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | boolCast hrv hop hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv' | new hrv'
      | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv'
      | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv' | fnPtr hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | intCast hrv' hop' =>
          rw [hrv] at hrv'
          injection hrv' with hop₂
          subst hop₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          cases hlit
      | boolCast hrv' hop' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hop₂ hτ₂
          subst hop₂
          subst hτ₂
          have hb := EvalOp.deterministic hop _ hop'
          injection hb with hlit
          injection hlit with hb'
          subst hb'
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']
  | fnPtr hrv hdecl hαs hτs hv hS₁ =>
      cases h' with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | new hrv' | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | fnPtr hrv' hdecl' hαs' hτs' hv' hS₁' =>
          rw [hrv] at hrv'
          injection hrv' with hf _ _ hτ
          subst hf
          subst hτ
          refine ⟨1, BlockRenaming.one_fixes _, ?_, ?_⟩
          · rw [Value.rename_one, hv, hv']
          · rw [State.rename_one, hS₁, hS₁']

/-- Rvalue evaluation cannot both give back a value and `abort`. -/
theorem EvalRv.not_abort {D : BC.DeclCtx} {S S₁ : State} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D S rv v S₁) (ha : EvalRvAbort D S rv) : False := by
  cases ha with
  | binOpAbort hrv hop₀ hop₁ hab =>
      cases h with
      | operand hrv' | mutBorrow hrv' | resBorrow hrv' | shrBorrow hrv'
      | new hrv' | boolNot hrv' | binOpCmp hrv' | binOpBoolCmp hrv' | fnPtr hrv'
      | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
      | intCast hrv' | boolCast hrv' =>
          rw [hrv] at hrv'; exact absurd hrv' (by simp)
      | binOpArith hrv' hop₀' hop₁' hab' =>
          rw [hrv] at hrv'
          injection hrv' with hbop hopa hopb
          injection hbop with hbop
          subst hbop
          subst hopa
          subst hopb
          have ha := EvalOp.deterministic hop₀ _ hop₀'
          have hb := EvalOp.deterministic hop₁ _ hop₁'
          injection ha with hlita
          injection hlita with hτa hna
          subst hτa
          have hna' := eq_of_heq hna
          subst hna'
          injection hb with hlitb
          injection hlitb with _ hnb
          subst hnb
          exact hab' hab

/-! ## Outcome shapes -/

theorem Outcome.eq_state_of_rename {σ : BlockRenaming} {o : Outcome}
    {r : BC.Result} {S' : State} (h : o.rename σ = .state r S') :
    ∃ S₀, o = .state r S₀ := by
  cases o with
  | abort => exact absurd h (by simp)
  | outOfFuel => exact absurd h (by simp)
  | state r₀ S₀ =>
      rw [Outcome.rename_state] at h
      injection h with hr _
      exact ⟨S₀, by rw [hr]⟩

/-! ## Frames -/

theorem PopFrame.deterministic {S S' : State} (h : PopFrame S S') :
    ∀ S'', PopFrame S S'' → S' = S'' := by
  induction h with
  | frame hS hS' =>
      intro S'' h'
      cases h' with
      | frame hS₂ hS'₂ =>
          rw [hS] at hS₂
          injection hS₂ with hheap henv
          injection henv with _ hΩ
          rw [hS', hS'₂, hΩ, hheap]
      | binding hS₂ =>
          rw [hS] at hS₂
          injection hS₂ with _ henv
          exact absurd henv (by simp)
  | binding hS hrec hH'' hS' ih =>
      intro S'' h'
      cases h' with
      | frame hS₂ hS'₂ =>
          rw [hS] at hS₂
          injection hS₂ with _ henv
          exact absurd henv (by simp)
      | binding hS₂ hrec₂ hH''₂ hS'₂ =>
          rw [hS] at hS₂
          injection hS₂ with hheap henv
          injection henv with hbind hΩ
          injection hbind with _ hid
          subst hheap
          subst hΩ
          subst hid
          have hEq := ih _ hrec₂
          injection hEq with hH' hΩ'
          rw [hS', hS'₂, hH'', hH''₂, hH', hΩ']

theorem AllocFrame.inv_nil {S S' : State} (h : AllocFrame S [] S') :
    S' = ⟨S.heap, .frame :: S.env⟩ := by
  cases h with
  | empty hS hvars hS' => subst hS; subst hS'; rfl
  | cons hS hvars => exact absurd hvars (by simp)

theorem AllocFrame.inv_cons {S S' : State} {x : String} {v : Value}
    {vars' : List (String × Value)} (h : AllocFrame S ((x, v) :: vars') S') :
    ∃ H' Ω' id_block, AllocFrame S vars' ⟨H', Ω'⟩ ∧ id_block ∉ H'.dom ∧
      S' = ⟨H'.update id_block (.value v), .binding x id_block :: Ω'⟩ := by
  cases h with
  | empty hS hvars hS' => exact absurd hvars (by simp)
  | cons hS hvars hrec hfresh hH'' hΩ'' hS'' =>
      injection hvars with hxv hvars'
      injection hxv with hx hv₂
      subst hx
      subst hv₂
      subst hvars'
      subst hS
      exact ⟨_, _, _, hrec, hfresh, by rw [hS'', hH'', hΩ'']⟩

theorem AllocFrame.comparable {S : State} (hS : S.Closed) :
    ∀ (vars : List (String × Value)) (S₁ S₁' : State),
      (∀ q ∈ vars, q.2.ids ⊆ S.heap.dom) →
      AllocFrame S vars S₁ → AllocFrame S vars S₁' →
      ∃ σ : BlockRenaming, (∀ id_block ∈ S.heap.dom, σ id_block = id_block) ∧
        S₁' = S₁.rename σ := by
  intro vars
  induction vars with
  | nil =>
      intro S₁ S₁' _ h h'
      refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
      rw [State.rename_one, AllocFrame.inv_nil h, AllocFrame.inv_nil h']
  | cons q vars ih =>
      obtain ⟨x, v⟩ := q
      intro S₁ S₁' hvals h h'
      obtain ⟨H', Ω', id₁, hrec, hfresh, hS₁⟩ := AllocFrame.inv_cons h
      obtain ⟨H'', Ω'', id₂, hrec', hfresh', hS₁'⟩ := AllocFrame.inv_cons h'
      have hvals' : ∀ q ∈ vars, q.2.ids ⊆ S.heap.dom := fun q hq =>
        hvals q (List.mem_cons_of_mem _ hq)
      obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih _ _ hvals' hrec hrec'
      obtain ⟨hclosed'', hdom''⟩ := AllocFrame.closed hrec' hS hvals'
      obtain ⟨henv'', hheap''⟩ := hclosed''
      have hH'' : H'' = H'.rename σ₁ := by
        rw [State.rename_mk] at hEq₁
        exact (State.mk.inj hEq₁).1
      have hΩ'' : Ω'' = Ω'.rename σ₁ := by
        rw [State.rename_mk] at hEq₁
        exact (State.mk.inj hEq₁).2
      have hfresh₁ : σ₁ id₁ ∉ H''.dom := by
        rw [hH'']
        intro hmem
        exact hfresh ((Heap.mem_dom_rename σ₁ H' id₁).mp hmem)
      have hswap : ∀ id_block ∈ H''.dom,
          (Equiv.swap (σ₁ id₁) id₂) id_block = id_block :=
        BlockRenaming.swap_fixes hfresh₁ hfresh'
      have hsubdom : S.heap.dom ⊆ H''.dom := hdom''
      refine ⟨Equiv.swap (σ₁ id₁) id₂ * σ₁, ?_, ?_⟩
      · refine BlockRenaming.mul_fixes ?_ hfix₁
        exact fun j hj => hswap j (hsubdom hj)
      · have hheapEq : H'.rename (Equiv.swap (σ₁ id₁) id₂ * σ₁) = H'' := by
          rw [← Heap.rename_rename, ← hH'']
          exact Heap.rename_eq_self hswap hheap''
        have henvEq : Ω'.rename (Equiv.swap (σ₁ id₁) id₂ * σ₁) = Ω'' := by
          rw [← Env.rename_rename, ← hΩ'']
          exact Env.rename_eq_self
            (fun y j hj => hswap j (henv'' y j hj))
        have hvEq : v.rename (Equiv.swap (σ₁ id₁) id₂ * σ₁) = v := by
          refine Value.rename_eq_self v (fun j hj => ?_)
          refine BlockRenaming.mul_fixes (fun k hk => hswap k (hsubdom hk))
            hfix₁ j ?_
          exact hvals (x, v) List.mem_cons_self hj
        have hidEq : (Equiv.swap (σ₁ id₁) id₂ * σ₁) id₁ = id₂ := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [hS₁, hS₁', State.rename_mk, Heap.rename_update, Block.rename_value,
          hvEq, hidEq, hheapEq, Env.rename_cons, EnvElem.rename_binding, hidEq,
          henvEq]

/-! ## Call initialisation -/

theorem CallInit.comparable {D : BC.DeclCtx} {S : State} {f : String}
    {αs : List BC.Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {S_e S_e' : State} {b b' : BC.Block} (hS : S.Closed)
    (h : CallInit D S f αs τs ops S_e b)
    (h' : CallInit D S f αs τs ops S_e' b') :
    b' = b ∧ ∃ σ : BlockRenaming,
      (∀ id_block ∈ S.heap.dom, σ id_block = id_block) ∧ S_e' = S_e.rename σ := by
  cases h with
  | init hdecl hinputs hlocals hαs hτs hops hlen hall hσ hcompat hvars halloc
      hb =>
      cases h' with
      | init hdecl' hinputs' hlocals' hαs' hτs' hops' hlen' hall' hσ' hcompat'
          hvars' halloc' hb' =>
          unfold BC.DeclCtx.HasFunDecl at hdecl hdecl'
          rw [hdecl] at hdecl'
          have hfd := Option.some.inj hdecl'
          subst hfd
          rw [hinputs] at hinputs'
          rw [hlocals] at hlocals'
          subst hinputs'
          subst hlocals'
          subst hσ
          subst hσ'
          have hvsEq := List.ext_getElem (by omega) (fun i h₁ h₂ =>
            EvalOp.deterministic (hall i (by omega)) _ (hall' i (by omega)))
          subst hvsEq
          subst hvars
          subst hvars'
          refine ⟨by rw [hb, hb'], ?_⟩
          refine AllocFrame.comparable hS _ _ _ ?_ halloc halloc'
          intro q hq
          rw [List.mem_reverse] at hq
          rcases List.mem_cons.mp hq with hq' | hq'
          · rw [hq']
            simp
          · rcases List.mem_append.mp hq' with hq'' | hq''
            · obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq''
              have hmem : r.2 ∈ _ := (List.of_mem_zip hr).2
              obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hmem
              rw [← hrq]
              simp only
              rw [← hkr]
              exact EvalOp.ids_subset hS (hall k (by omega))
            · obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq''
              rw [← hrq]
              simp

/-! ## Undoing a renaming -/

theorem State.rename_symm (σ : BlockRenaming) (S : State) :
    (S.rename σ).rename (σ⁻¹ : BlockRenaming) = S := by
  rw [State.rename_rename, inv_mul_cancel, State.rename_one]

theorem Outcome.rename_symm (σ : BlockRenaming) (o : Outcome) :
    (o.rename σ).rename (σ⁻¹ : BlockRenaming) = o := by
  rw [Outcome.rename_rename, inv_mul_cancel, Outcome.rename_one]

theorem State.eq_rename_of_rename_inv {σ : BlockRenaming} {S₁ S₂ : State}
    (h : S₁.rename (σ⁻¹ : BlockRenaming) = S₂) : S₁ = S₂.rename σ := by
  rw [← h, State.rename_rename, mul_inv_cancel, State.rename_one]

theorem Outcome.eq_rename_of_rename_inv {σ : BlockRenaming} {o₁ o₂ : Outcome}
    (h : o₁.rename (σ⁻¹ : BlockRenaming) = o₂) : o₁ = o₂.rename σ := by
  rw [← h, Outcome.rename_rename, mul_inv_cancel, Outcome.rename_one]

end BorrowCheck.PL

end
