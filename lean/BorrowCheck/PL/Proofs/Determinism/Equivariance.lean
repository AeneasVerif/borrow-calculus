module

public import BorrowCheck.PL.Proofs.Determinism.StateLemmas

@[expose] public section

namespace BorrowCheck.PL

open BorrowCheck

/-! # Equivariance of the PL judgements under block renaming

Every judgement of the PL semantics is stable under a bijective renaming of
block identifiers: renaming the inputs of a derivation yields a derivation of
the renamed outputs. Types, literals, constructor names and indices, variable
names, result tags and `freed` are untouched, so only the block identifiers
move. -/

/-! ## Reads -/

theorem Read.rename (σ : BlockRenaming) {v : Value} {Pi : PathElems} {w : Value}
    (h : Read v Pi w) : Read (v.rename σ) Pi (w.rename σ) := by
  induction h with
  | empty hPi hw => exact Read.empty hPi (by rw [hw])
  | @fieldTuple v w v_i vs i Pi Q hv hi hPi hrec ih =>
      subst hv
      refine Read.fieldTuple (vs := vs.map (Value.rename σ)) (i := i)
        (Value.rename_tuple σ vs) ?_ hPi ih
      rw [List.getElem?_map, hi, Option.map_some]
  | @fieldAdt v w v_i T n i τs vs Pi Q hv hi hPi hrec ih =>
      subst hv
      refine Read.fieldAdt (vs := vs.map (Value.rename σ)) (i := i)
        (Value.rename_adt σ T n τs vs) ?_ hPi ih
      rw [List.getElem?_map, hi, Option.map_some]

theorem HeapRead.rename (σ : BlockRenaming) {H : Heap} {π : Path} {w : Value}
    (h : HeapRead H π w) :
    HeapRead (H.rename σ) (π.rename σ) (w.rename σ) := by
  cases h with
  | @base id_block Pi v hπ hl hr =>
      refine HeapRead.base (id_block := σ id_block) (Pi := Pi)
        (v := v.rename σ) (by rw [hπ, Path.rename_mk]) ?_ (Read.rename σ hr)
      rw [Heap.lookup_rename, hl, Option.map_some, Block.rename_value]

theorem StateRead.rename (σ : BlockRenaming) {S : State} {π : Path} {w : Value}
    (h : StateRead S π w) :
    StateRead (S.rename σ) (π.rename σ) (w.rename σ) :=
  HeapRead.rename σ h

/-! ## Writes -/

theorem Write.rename (σ : BlockRenaming) {D : BC.DeclCtx} {v : Value}
    {Pi : PathElems} {w v' : Value} (h : Write D v Pi w v') :
    Write D (v.rename σ) Pi (w.rename σ) (v'.rename σ) := by
  induction h with
  | empty hPi hv' => exact Write.empty hPi (by rw [hv'])
  | @fieldTuple v w v' v_i v'_i vs i Pi Q hv hi hPi hrec hv' ih =>
      subst hv
      subst hv'
      refine Write.fieldTuple (vs := vs.map (Value.rename σ)) (i := i)
        (v'_i := v'_i.rename σ) (Value.rename_tuple σ vs) ?_ hPi ih ?_
      · rw [List.getElem?_map, hi, Option.map_some]
      · rw [Value.rename_tuple, List.map_set]
  | @fieldAdt v w v' v_i v'_i T n i τs vs Pi Q hv hi hPi hrec hv' ih =>
      subst hv
      subst hv'
      refine Write.fieldAdt (vs := vs.map (Value.rename σ)) (i := i)
        (v'_i := v'_i.rename σ) (Value.rename_adt σ T n τs vs) ?_ hPi ih ?_
      · rw [List.getElem?_map, hi, Option.map_some]
      · rw [Value.rename_adt, List.map_set]

theorem HeapWrite.rename (σ : BlockRenaming) {D : BC.DeclCtx} {H : Heap}
    {π : Path} {w : Value} {H' : Heap} (h : HeapWrite D H π w H') :
    HeapWrite D (H.rename σ) (π.rename σ) (w.rename σ) (H'.rename σ) := by
  cases h with
  | @base id_block Pi v v' hπ hl hwr hH' =>
      refine HeapWrite.base (id_block := σ id_block) (Pi := Pi)
        (v := v.rename σ) (v' := v'.rename σ)
        (by rw [hπ, Path.rename_mk]) ?_ (Write.rename σ hwr) ?_
      · rw [Heap.lookup_rename, hl, Option.map_some, Block.rename_value]
      · rw [hH', Heap.rename_update, Block.rename_value]

theorem StateWrite.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {π : Path} {v : Value} {S' : State} (h : StateWrite D S π v S') :
    StateWrite D (S.rename σ) (π.rename σ) (v.rename σ) (S'.rename σ) := by
  obtain ⟨hHW, henv⟩ := h
  exact ⟨HeapWrite.rename σ hHW, by rw [State.rename_env, State.rename_env, henv]⟩

/-! ## Places -/

theorem PlaceEval.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {π : Path} {v : Value} {P : BC.Projs} {w : Value} {π' : Path}
    (h : PlaceEval D S π v P w π') :
    PlaceEval D (S.rename σ) (π.rename σ) (v.rename σ) P (w.rename σ)
      (π'.rename σ) := by
  induction h with
  | base hP hw hπ' => exact PlaceEval.base hP (by rw [hw]) (by rw [hπ'])
  | @deref π π_b π' v v_b w τ τ' P Q hv hP hread hptr hcompat hrec ih =>
      subst hv
      exact PlaceEval.deref (π_b := π_b.rename σ) (v_b := v_b.rename σ)
        (τ := τ) (τ' := τ') (Value.rename_ptr σ π_b τ) hP
        (StateRead.rename σ hread) hptr (Value.compatible_rename hcompat) ih
  | @fieldTuple π π' v w v_i vs i P Q hv hi hP hrec ih =>
      subst hv
      refine PlaceEval.fieldTuple (vs := vs.map (Value.rename σ)) (i := i)
        (v_i := v_i.rename σ) (Value.rename_tuple σ vs) ?_ hP ?_
      · rw [List.getElem?_map, hi, Option.map_some]
      · rw [← Path.rename_append]
        exact ih
  | @fieldAdt π π' v w v_i T n i τs vs P Q hv hi hP hrec ih =>
      subst hv
      refine PlaceEval.fieldAdt (vs := vs.map (Value.rename σ)) (i := i)
        (v_i := v_i.rename σ) (Value.rename_adt σ T n τs vs) ?_ hP ?_
      · rw [List.getElem?_map, hi, Option.map_some]
      · rw [← Path.rename_append]
        exact ih

theorem Place.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {p : BC.Place} {w : Value} {π : Path} (h : Place D S p w π) :
    Place D (S.rename σ) p (w.rename σ) (π.rename σ) := by
  cases h with
  | @base id_block v hlookup hread heval =>
      refine Place.base (id_block := σ id_block) (v := v.rename σ) ?_ ?_ ?_
      · rw [State.rename_env, Env.lookup_rename, hlookup, Option.map_some]
      · have := StateRead.rename σ hread
        rwa [Path.rename_mk] at this
      · have := PlaceEval.rename σ heval
        rwa [Path.rename_mk] at this

/-! ## Operands -/

theorem EvalOp.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {op : BC.Operand} {v : Value} (h : EvalOp D S op v) :
    EvalOp D (S.rename σ) op (v.rename σ) := by
  induction h with
  | lit hop hv => exact EvalOp.lit hop (by rw [hv, Value.rename_lit])
  | move hop hplace => exact EvalOp.move hop (Place.rename σ hplace)
  | copy hop hplace => exact EvalOp.copy hop (Place.rename σ hplace)
  | @tuple op v ops vs hop hv hlen hall ih =>
      subst hv
      refine EvalOp.tuple (ops := ops) (vs := vs.map (Value.rename σ)) hop
        (Value.rename_tuple σ vs) (by rw [List.length_map]; exact hlen) ?_
      intro i hi
      rw [List.getElem_map]
      exact ih i hi
  | @cons op v T n T_d τs τ_f ops vs hop hdecl hn hτs hops hfields
      hall hτf hlen hcompat hv ih =>
      subst hv
      refine EvalOp.cons (T_d := T_d) (ops := ops)
        (vs := vs.map (Value.rename σ)) hop hdecl hn hτs
        (by rw [List.length_map]; exact hops)
        (by rw [List.length_map]; exact hfields) ?_ hτf
        (by rw [List.length_map]; exact hlen) ?_
        (Value.rename_adt σ T n τs vs)
      · intro k hk
        rw [List.getElem_map]
        exact ih k hk
      · intro k hk
        rw [List.length_map] at hk
        rw [List.getElem_map]
        exact Value.compatible_rename (hcompat k hk)

/-! ## Rvalues -/

theorem EvalRv.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {rv : BC.Rvalue} {v : Value} {S' : State} (h : EvalRv D S rv v S') :
    EvalRv D (S.rename σ) rv (v.rename σ) (S'.rename σ) := by
  cases h with
  | operand hrv hop hS' =>
      exact EvalRv.operand hrv (EvalOp.rename σ hop) (by rw [hS'])
  | @mutBorrow S' rv p v v_p π τ τ_p hrv hplace hlayout hτ hv hS' =>
      subst hv
      exact EvalRv.mutBorrow (v_p := v_p.rename σ) (π := π.rename σ) (τ := τ)
        (τ_p := τ_p) hrv (Place.rename σ hplace)
        (Value.hasLayout_rename hlayout) hτ (Value.rename_ptr σ π τ)
        (by rw [hS'])
  | @resBorrow S' rv p v v_p π τ τ_p hrv hplace hlayout hτ hv hS' =>
      subst hv
      exact EvalRv.resBorrow (v_p := v_p.rename σ) (π := π.rename σ) (τ := τ)
        (τ_p := τ_p) hrv (Place.rename σ hplace)
        (Value.hasLayout_rename hlayout) hτ (Value.rename_ptr σ π τ)
        (by rw [hS'])
  | @shrBorrow S' rv p v v_p π τ τ_p hrv hplace hlayout hτ hv hS' =>
      subst hv
      exact EvalRv.shrBorrow (v_p := v_p.rename σ) (π := π.rename σ) (τ := τ)
        (τ_p := τ_p) hrv (Place.rename σ hplace)
        (Value.hasLayout_rename hlayout) hτ (Value.rename_ptr σ π τ)
        (by rw [hS'])
  | @new S' rv op v v_op id_block π τ τ_op hrv hop hfresh hπ hlayout hτ
      hS' hv =>
      subst hπ
      subst hv
      refine EvalRv.new (v_op := v_op.rename σ) (id_block := σ id_block)
        (π := (Path.mk id_block []).rename σ) (τ := τ) (τ_op := τ_op) hrv
        (EvalOp.rename σ hop) ?_ (by rw [Path.rename_mk]) ?_ hτ ?_ ?_
      · rw [State.rename_heap]
        intro hmem
        exact hfresh ((Heap.mem_dom_rename σ S.heap id_block).mp hmem)
      · exact Value.hasLayout_rename hlayout
      · rw [hS', State.rename_mk, Heap.rename_update, Block.rename_value]
        rfl
      · rw [Value.rename_ptr]
  | boolNot hrv hop hv hS' =>
      refine EvalRv.boolNot hrv ?_ (by rw [hv, Value.rename_lit]) (by rw [hS'])
      have := EvalOp.rename σ hop
      rwa [Value.rename_lit] at this
  | binOpArith hrv hop₀ hop₁ hab hv hS' =>
      refine EvalRv.binOpArith hrv ?_ ?_ hab (by rw [hv, Value.rename_lit])
        (by rw [hS'])
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this
  | binOpCmp hrv hop₀ hop₁ hv hS' =>
      refine EvalRv.binOpCmp hrv ?_ ?_ (by rw [hv, Value.rename_lit])
        (by rw [hS'])
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this
  | binOpBoolCmp hrv hop₀ hop₁ hv hS' =>
      refine EvalRv.binOpBoolCmp hrv ?_ ?_ (by rw [hv, Value.rename_lit])
        (by rw [hS'])
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this
  | intNot hrv hop hv hS' =>
      refine EvalRv.intNot hrv ?_ (by rw [hv, Value.rename_lit]) (by rw [hS'])
      have := EvalOp.rename σ hop
      rwa [Value.rename_lit] at this
  | intNeg hrv hop hsigned hv hS' =>
      refine EvalRv.intNeg hrv ?_ hsigned (by rw [hv, Value.rename_lit]) (by rw [hS'])
      have := EvalOp.rename σ hop
      rwa [Value.rename_lit] at this
  | binOpBit hrv hop₀ hop₁ hv hS' =>
      refine EvalRv.binOpBit hrv ?_ ?_ (by rw [hv, Value.rename_lit])
        (by rw [hS'])
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this
  | binOpBoolBit hrv hop₀ hop₁ hv hS' =>
      refine EvalRv.binOpBoolBit hrv ?_ ?_ (by rw [hv, Value.rename_lit])
        (by rw [hS'])
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this
  | binOpShift hrv hop₀ hop₁ hv hS' =>
      refine EvalRv.binOpShift hrv ?_ ?_ (by rw [hv, Value.rename_lit])
        (by rw [hS'])
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this
  | intCast hrv hop hv hS' =>
      refine EvalRv.intCast hrv ?_ (by rw [hv, Value.rename_lit]) (by rw [hS'])
      have := EvalOp.rename σ hop
      rwa [Value.rename_lit] at this
  | boolCast hrv hop hv hS' =>
      refine EvalRv.boolCast hrv ?_ (by rw [hv, Value.rename_lit]) (by rw [hS'])
      have := EvalOp.rename σ hop
      rwa [Value.rename_lit] at this
  | fnPtr hrv hdecl hαs hτs hv hS' =>
      exact EvalRv.fnPtr hrv hdecl hαs hτs (by rw [hv, Value.rename_fnPtr]) (by rw [hS'])

theorem EvalRvAbort.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {rv : BC.Rvalue} (h : EvalRvAbort D S rv) : EvalRvAbort D (S.rename σ) rv := by
  cases h with
  | binOpAbort hrv hop₀ hop₁ hab =>
      refine EvalRvAbort.binOpAbort hrv ?_ ?_ hab
      · have := EvalOp.rename σ hop₀
        rwa [Value.rename_lit] at this
      · have := EvalOp.rename σ hop₁
        rwa [Value.rename_lit] at this

/-! ## Frames -/

theorem AllocFrame.rename (σ : BlockRenaming) {S : State}
    {vars : List (String × Value)} {S' : State} (h : AllocFrame S vars S') :
    AllocFrame (S.rename σ) (vars.map (fun q => (q.1, q.2.rename σ)))
      (S'.rename σ) := by
  induction h with
  | @empty S S' vars H Ω hS hvars hS' =>
      subst hS
      subst hS'
      subst hvars
      exact AllocFrame.empty (H := H.rename σ) (Ω := Ω.rename σ) rfl rfl rfl
  | @cons S S'' vars vars' H H' H'' Ω Ω' Ω'' x v id_block hS hvars hrec hfresh
      hH'' hΩ'' hS'' ih =>
      subst hS
      subst hS''
      subst hH''
      subst hΩ''
      subst hvars
      refine AllocFrame.cons (vars' := vars'.map (fun q => (q.1, q.2.rename σ)))
        (H := H.rename σ) (H' := H'.rename σ) (Ω := Ω.rename σ)
        (Ω' := Ω'.rename σ) (x := x) (v := v.rename σ)
        (id_block := σ id_block) rfl rfl ih ?_ ?_ rfl rfl
      · intro hmem
        exact hfresh ((Heap.mem_dom_rename σ H' id_block).mp hmem)
      · rw [Heap.rename_update, Block.rename_value]

theorem PopFrame.rename (σ : BlockRenaming) {S S' : State} (h : PopFrame S S') :
    PopFrame (S.rename σ) (S'.rename σ) := by
  induction h with
  | @frame S S' H Ω hS hS' =>
      subst hS
      subst hS'
      exact PopFrame.frame (H := H.rename σ) (Ω := Ω.rename σ) rfl rfl
  | @binding S S' H H' H'' Ω Ω' x id_block hS hrec hH'' hS' ih =>
      subst hS
      subst hS'
      subst hH''
      refine PopFrame.binding (H := H.rename σ) (H' := H'.rename σ)
        (Ω := Ω.rename σ) (Ω' := Ω'.rename σ) (x := x)
        (id_block := σ id_block) rfl ih ?_ rfl
      rw [Heap.rename_update, Block.rename_freed]

theorem CallInit.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {f : String} {αs : List BC.Lifetime} {τs : List BC.Value}
    {ops : List BC.Operand} {S_e : State} {b : BC.Block}
    (h : CallInit D S f αs τs ops S_e b) :
    CallInit D (S.rename σ) f αs τs ops (S_e.rename σ) b := by
  cases h with
  | @init S_e f f_d inputs locals αs τs ops vs σ_t vars b hdecl hinputs
      hlocals hαs hτs hops hlen hall hσ hcompat hvars halloc hb =>
      refine CallInit.init (f_d := f_d) (inputs := inputs) (locals := locals)
        (vs := vs.map (Value.rename σ)) (σ := σ_t)
        (vars := vars.map (fun q => (q.1, q.2.rename σ)))
        hdecl hinputs hlocals hαs hτs
        (by rw [List.length_map]; exact hops)
        (by rw [List.length_map]; exact hlen) ?_ hσ ?_ ?_ ?_ hb
      · intro k hk
        rw [List.getElem_map]
        exact EvalOp.rename σ (hall k hk)
      · intro k hk
        rw [List.length_map] at hk
        rw [List.getElem_map]
        exact Value.compatible_rename (hcompat k hk)
      · rw [hvars]
        simp only [List.map_cons, List.map_append, List.map_map,
          List.zip_map_right, Function.comp_def, Prod.map, Value.rename_bot,
          id_eq]
      · rw [← List.map_reverse]
        exact AllocFrame.rename σ halloc

/-! ## Statements and blocks -/

theorem EvalStmt.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {n : Nat} {s : BC.Statement} {o : Outcome} (h : EvalStmt D S n s o) :
    EvalStmt D (S.rename σ) n s (o.rename σ) := by
  induction h using EvalStmt.rec
    (motive_2 := fun S n b o (_ : EvalBlock D S n b o) =>
      EvalBlock D (S.rename σ) n b (o.rename σ)) with
  | abort hs ho => exact EvalStmt.abort hs (by rw [ho]; rfl)
  | «return» hs ho => exact EvalStmt.return hs (by rw [ho]; rfl)
  | «break» hs ho => exact EvalStmt.break hs (by rw [ho]; rfl)
  | «continue» hs ho => exact EvalStmt.continue hs (by rw [ho]; rfl)
  | assign hs hrv hplace hcompat hwrite ho =>
      exact EvalStmt.assign hs (EvalRv.rename σ hrv) (Place.rename σ hplace)
        (ValuesCompatible.rename hcompat) (StateWrite.rename σ hwrite)
        (by rw [ho]; rfl)
  | assignAbort hs hrv ho =>
      exact EvalStmt.assignAbort hs (EvalRvAbort.rename σ hrv) (by rw [ho]; rfl)
  | @free S S' n s o p id_block τ π v hs hplace hlookup hnotin hS' ho =>
      subst hS'
      have hp := Place.rename σ hplace
      rw [Value.rename_ptr, Path.rename_mk] at hp
      have hl : (State.rename σ S).heap.lookup (σ id_block)
          = some (Block.value (v.rename σ)) := by
        rw [State.rename_heap, Heap.lookup_rename, hlookup, Option.map_some,
          Block.rename_value]
      refine EvalStmt.free hs hp hl ?_ rfl ?_
      · intro x hmem
        rw [State.rename_env] at hmem
        exact hnotin x ((Env.mem_rename_iff σ S.env x id_block).mp hmem)
      · rw [ho, Outcome.rename_state, State.rename_mk, Heap.rename_update,
          Block.rename_freed]
        rfl
  | nop hs ho => exact EvalStmt.nop hs (by rw [ho]; rfl)
  | switchBranch hs hplace hbr hblock ih =>
      have hp := Place.rename σ hplace
      rw [Value.rename_lit] at hp
      exact EvalStmt.switchBranch hs hp hbr ih
  | switchFallback hs hplace hbr hblock ih =>
      have hp := Place.rename σ hplace
      rw [Value.rename_lit] at hp
      exact EvalStmt.switchFallback hs hp hbr ih
  | «match» hs hplace hbr hblock ih =>
      have hp := Place.rename σ hplace
      rw [Value.rename_adt] at hp
      exact EvalStmt.match hs hp hbr ih
  | loopOutOfFuel hs hn ho => exact EvalStmt.loopOutOfFuel hs hn (by rw [ho]; rfl)
  | loopExit hs hn hblock hlift ih =>
      refine EvalStmt.loopExit hs hn ih ?_
      rw [Outcome.lift_rename, hlift, Option.map_some]
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      rw [Outcome.rename_state] at ih₁
      exact EvalStmt.loopContinue hs hn ih₁ ih₂
  | callOutOfFuel hs hn ho => exact EvalStmt.callOutOfFuel hs hn (by rw [ho]; rfl)
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      rw [Outcome.rename_state] at ih
      exact EvalStmt.callBodyReturn hs hn (CallInit.rename σ hinit) ih
        (EvalOp.rename σ hout) (PopFrame.rename σ hpop)
        (Place.rename σ hplace) (ValuesCompatible.rename hcompat)
        (StateWrite.rename σ hwrite) (by rw [ho]; rfl)
  | callBodyStop hs hn hinit hbody hstop ih =>
      refine EvalStmt.callBodyStop hs hn (CallInit.rename σ hinit) ih ?_
      rcases hstop with hstop | hstop
      · exact Or.inl (by rw [hstop]; rfl)
      · exact Or.inr (by rw [hstop]; rfl)
  | callPtrOutOfFuel hs hn ho => exact EvalStmt.callPtrOutOfFuel hs hn (by rw [ho]; rfl)
  | callPtrBodyReturn hs hn hop hdecl hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      rw [Outcome.rename_state] at ih
      have hop' := EvalOp.rename σ hop
      rw [Value.rename_fnPtr] at hop'
      exact EvalStmt.callPtrBodyReturn hs hn hop' hdecl (CallInit.rename σ hinit) ih
        (EvalOp.rename σ hout) (PopFrame.rename σ hpop)
        (Place.rename σ hplace) (ValuesCompatible.rename hcompat)
        (StateWrite.rename σ hwrite) (by rw [ho]; rfl)
  | callPtrBodyStop hs hn hop hdecl hinit hbody hstop ih =>
      have hop' := EvalOp.rename σ hop
      rw [Value.rename_fnPtr] at hop'
      refine EvalStmt.callPtrBodyStop hs hn hop' hdecl (CallInit.rename σ hinit) ih ?_
      rcases hstop with hstop | hstop
      · exact Or.inl (by rw [hstop]; rfl)
      · exact Or.inr (by rw [hstop]; rfl)
  | empty hb ho => exact EvalBlock.empty hb (by rw [ho]; rfl)
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      rw [Outcome.rename_state] at ih₁
      exact EvalBlock.seqContinue hb ih₁ ih₂
  | seqExit hb hstmt hnotunit ih =>
      refine EvalBlock.seqExit hb ih ?_
      rw [Outcome.isUnit_rename]
      exact hnotunit

theorem EvalBlock.rename (σ : BlockRenaming) {D : BC.DeclCtx} {S : State}
    {n : Nat} {b : BC.Block} {o : Outcome} (h : EvalBlock D S n b o) :
    EvalBlock D (S.rename σ) n b (o.rename σ) := by
  induction h using EvalBlock.rec
    (motive_1 := fun S n s o (_ : EvalStmt D S n s o) =>
      EvalStmt D (S.rename σ) n s (o.rename σ)) with
  | abort hs ho => exact EvalStmt.abort hs (by rw [ho]; rfl)
  | «return» hs ho => exact EvalStmt.return hs (by rw [ho]; rfl)
  | «break» hs ho => exact EvalStmt.break hs (by rw [ho]; rfl)
  | «continue» hs ho => exact EvalStmt.continue hs (by rw [ho]; rfl)
  | assign hs hrv hplace hcompat hwrite ho =>
      exact EvalStmt.assign hs (EvalRv.rename σ hrv) (Place.rename σ hplace)
        (ValuesCompatible.rename hcompat) (StateWrite.rename σ hwrite)
        (by rw [ho]; rfl)
  | assignAbort hs hrv ho =>
      exact EvalStmt.assignAbort hs (EvalRvAbort.rename σ hrv) (by rw [ho]; rfl)
  | @free S S' n s o p id_block τ π v hs hplace hlookup hnotin hS' ho =>
      subst hS'
      have hp := Place.rename σ hplace
      rw [Value.rename_ptr, Path.rename_mk] at hp
      have hl : (State.rename σ S).heap.lookup (σ id_block)
          = some (Block.value (v.rename σ)) := by
        rw [State.rename_heap, Heap.lookup_rename, hlookup, Option.map_some,
          Block.rename_value]
      refine EvalStmt.free hs hp hl ?_ rfl ?_
      · intro x hmem
        rw [State.rename_env] at hmem
        exact hnotin x ((Env.mem_rename_iff σ S.env x id_block).mp hmem)
      · rw [ho, Outcome.rename_state, State.rename_mk, Heap.rename_update,
          Block.rename_freed]
        rfl
  | nop hs ho => exact EvalStmt.nop hs (by rw [ho]; rfl)
  | switchBranch hs hplace hbr hblock ih =>
      have hp := Place.rename σ hplace
      rw [Value.rename_lit] at hp
      exact EvalStmt.switchBranch hs hp hbr ih
  | switchFallback hs hplace hbr hblock ih =>
      have hp := Place.rename σ hplace
      rw [Value.rename_lit] at hp
      exact EvalStmt.switchFallback hs hp hbr ih
  | «match» hs hplace hbr hblock ih =>
      have hp := Place.rename σ hplace
      rw [Value.rename_adt] at hp
      exact EvalStmt.match hs hp hbr ih
  | loopOutOfFuel hs hn ho => exact EvalStmt.loopOutOfFuel hs hn (by rw [ho]; rfl)
  | loopExit hs hn hblock hlift ih =>
      refine EvalStmt.loopExit hs hn ih ?_
      rw [Outcome.lift_rename, hlift, Option.map_some]
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      rw [Outcome.rename_state] at ih₁
      exact EvalStmt.loopContinue hs hn ih₁ ih₂
  | callOutOfFuel hs hn ho => exact EvalStmt.callOutOfFuel hs hn (by rw [ho]; rfl)
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      rw [Outcome.rename_state] at ih
      exact EvalStmt.callBodyReturn hs hn (CallInit.rename σ hinit) ih
        (EvalOp.rename σ hout) (PopFrame.rename σ hpop)
        (Place.rename σ hplace) (ValuesCompatible.rename hcompat)
        (StateWrite.rename σ hwrite) (by rw [ho]; rfl)
  | callBodyStop hs hn hinit hbody hstop ih =>
      refine EvalStmt.callBodyStop hs hn (CallInit.rename σ hinit) ih ?_
      rcases hstop with hstop | hstop
      · exact Or.inl (by rw [hstop]; rfl)
      · exact Or.inr (by rw [hstop]; rfl)
  | callPtrOutOfFuel hs hn ho => exact EvalStmt.callPtrOutOfFuel hs hn (by rw [ho]; rfl)
  | callPtrBodyReturn hs hn hop hdecl hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      rw [Outcome.rename_state] at ih
      have hop' := EvalOp.rename σ hop
      rw [Value.rename_fnPtr] at hop'
      exact EvalStmt.callPtrBodyReturn hs hn hop' hdecl (CallInit.rename σ hinit) ih
        (EvalOp.rename σ hout) (PopFrame.rename σ hpop)
        (Place.rename σ hplace) (ValuesCompatible.rename hcompat)
        (StateWrite.rename σ hwrite) (by rw [ho]; rfl)
  | callPtrBodyStop hs hn hop hdecl hinit hbody hstop ih =>
      have hop' := EvalOp.rename σ hop
      rw [Value.rename_fnPtr] at hop'
      refine EvalStmt.callPtrBodyStop hs hn hop' hdecl (CallInit.rename σ hinit) ih ?_
      rcases hstop with hstop | hstop
      · exact Or.inl (by rw [hstop]; rfl)
      · exact Or.inr (by rw [hstop]; rfl)
  | empty hb ho => exact EvalBlock.empty hb (by rw [ho]; rfl)
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      rw [Outcome.rename_state] at ih₁
      exact EvalBlock.seqContinue hb ih₁ ih₂
  | seqExit hb hstmt hnotunit ih =>
      refine EvalBlock.seqExit hb ih ?_
      rw [Outcome.isUnit_rename]
      exact hnotunit

end BorrowCheck.PL

end
