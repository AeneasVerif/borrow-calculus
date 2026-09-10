/-
  BorrowCheck.LLBCA.Proofs.Sim.Statement — forward simulation of LLBC^α
  *statement* and *block* evaluation against BC.

  See `doc/Proofs/llbca.typ` (§ Statement evaluation) for the LLBC^α rules and
  `doc/BC/13-statements.typ` for the BC rules they simulate. The two contracts
  `StmtSim` and `BlockSim` are stated in `Sim/Contracts.lean`.

  ### The recursion measure

  The BC derivation cannot carry the induction:

  * `Eval-Loop` is a *fixed point* — one BC derivation covers every iteration,
    while the LLBC^α side has to iterate, bounded only by the fuel;
  * `Eval-Call` never evaluates the callee's body, so no sub-derivation for it
    exists; the body's BC derivation comes from the borrow-checking assumption
    `hbchk`, which is not smaller than anything.

  The recursion is therefore well-founded on the lexicographic pair
  `(n, sizeOf s)` (resp. `(n, sizeOf b)`):

  * `Eval-Loop-Continue`, `Eval-Loop-Exit`, `Eval-Call-Body-Return` and
    `Eval-Call-Body-Stop` all conclude at fuel `n' + 1` and recurse at `n'`, so
    the first component strictly decreases and the second is unconstrained —
    which is exactly what lets `Eval-Call-*` recurse into `σ(f_d.body)`, a term
    with no structural relation to the `call` statement;
  * every other rule keeps the fuel and recurses into a structurally smaller
    statement or block: `Eval-Switch-*` and `Eval-Match-*` into a branch block of
    the statement, `Eval-Block-Seq-*` into the head statement and into the tail
    block, `Eval-Block-Empty` not at all.

  Since the fuel is passed *literally* unchanged in the second group,
  `Prod.Lex.right` applies (its first components are definitionally equal), and
  the first group is `Prod.Lex.left`.

  ### Open obligations

  `Eval-Abort`, `-Nop`, `-Return`, `-Break`, `-Continue`, `-Assign`, `-Free`,
  `-Switch-Branch`, `-Switch-Fallback`, `-Match-Cons`, `-Match-Adt`, `-Block-Empty`,
  `-Block-Seq-Continue`, `-Block-Seq-Exit` and `Eval-Loop-*` are proved.
  `Eval-Call-*` remains a documented `sorry`. Two further `sorry`s live in
  `Sim/Acyclic.lean` (`Env.BorrowDepAcyclic.assign_restore`, used by
  `assign_sim`, and `Reorg.borrowDepAcyclic`, used by the three block rules),
  while `Eval-Match-Adt` uses the fully proved `refinePlace_sim`
  (`Sim/RefinePlace.lean`).

  The reviewed loop-entry validity guards exclude the two historical
  counterexamples in `Sim/Loop.lean`. Well-formed concretizations support
  transport of forget constraints when the frozen set grows, through the
  relational lifetime morphism in `Sim/FrozenForgetTransport.lean`. The
  source-context subtype witness, counted acyclicity, smaller-fuel recursion
  and outcome lifting are implemented.

  ### Rule migration and remaining call obstruction

  * **`Eval-Match-Adt`** uses checked physical refinement or finite mixed
    initial/cyclic preparation followed by the selected current-view write.
    Both preserve the original constructor, exact selected BC environment,
    full simulation invariant and counted acyclicity.
  * **`Eval-Call-*`** is blocked by a *rule* defect rather than by missing
    proof work. `SubstFresh` needs a lifetime outside `Γ.live`, and
    `Γ.live` is still an arbitrary `Set Lifetime` in Lean, though the reference
    now requires it finite.

  ### `Eval-Call-*` in detail

  `statement_sim` as stated is **false** for a `call` statement at fuel
  `n' + 1`. `SubstFresh` (`LLBCA/EvalStatement.lean`) requires the renaming `σ`
  to send every lifetime outside `f_d.lifetimes` off `Γ.live`, and `Γ.live` is
  an arbitrary `Set Lifetime`: intrinsic `LftCtx` validity only enforces
  `Γ.frozen ⊆ Γ.live` plus closure of liveness under `≤`. Take
  `Γ.live = Set.univ`; since `Lifetime` is infinite and `f_d.lifetimes` finite,
  no `σ` exists, so neither `Eval-Call-Body-Return` nor `Eval-Call-Body-Stop`
  can fire — and `Eval-Call-OutOfFuel` needs `n = 0` — while BC's `Eval-Call`
  derivation is unaffected. `block_sim` calls `statement_sim`, so it inherits
  the refuted statement.

  This is a **rule/contract defect**, not an open proof obligation, and the
  reference has since fixed it: `doc/BC/04-lifetimes.typ` now declares all three
  sets of a lifetime context *finite*, which supplies the freshness `SubstFresh`
  needs. `BC.LftCtx` (`BC/Lifetime.lean`) has not caught up — its fields are
  still `Set Lifetime` — so the case stays refuted in Lean until that refactor
  lands. Its blocker is `BC.LftCtx.without` (`Sim/Reorg/Fresh.lean`), which is
  cofinite by construction.
-/
module

public import BorrowCheck.BC.Proofs.EvalRvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Assign
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg
public import BorrowCheck.LLBCA.Proofs.Sim.Acyclic
public import BorrowCheck.LLBCA.Proofs.Sim.RefinePlace
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-- An LLBC^α outcome that simulates a BC outcome *set* simulates any larger
    set. `Eval-Block-Seq-Continue` needs this: the tail block is checked against
    the continuation set `cont o`, which BC's `Eval-Block-Seq` only requires to
    be included in the block's own outcome set. -/
private theorem Outcome.Sim.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.Sim D Δ Out out) (hsub : Out ⊆ Out') :
    Outcome.Sim D Δ Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => exact hsub h
  | state r Γ' Ω' => exact ⟨h.1, h.2.1, hsub h.2.2⟩

mutual

/-- **LLBC^α statement evaluation simulates BC statement evaluation.** -/
theorem statement_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : Statement}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    StmtSim D Δ Γ n Ω s := by
  intro hinv hacyc Out hbc
  cases hbc with
  | @assign _ _ _ _ p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs' hrv hacc hdrop hcompat hwr hOut =>
      /- `Eval-Assign` is proved on its own, in `Sim/Assign/Assign.lean`; the BC
         derivation is rebuilt from its premises to feed it. -/
      exact assign_sim hs' hD hinv hacyc Out
        (.assign hs' hrv hacc hdrop hcompat hwr hOut)
  | @abort _ _ _ _ hs' hOut =>
      subst hOut
      exact ⟨.abort, .abort hs' rfl, rfl⟩
  | @nop _ _ _ _ hs' hOut =>
      subst hOut
      exact ⟨.state .unit Γ Ω, .nop hs' rfl, hinv, hacyc, rfl⟩
  | @«return» _ _ _ _ hs' hOut =>
      subst hOut
      exact ⟨.state .«return» Γ Ω, .return hs' rfl, hinv, hacyc, rfl⟩
  | @«break» _ _ _ _ m hs' hOut =>
      subst hOut
      exact ⟨.state (.break m) Γ Ω, .break hs' rfl, hinv, hacyc, rfl⟩
  | @«continue» _ _ _ _ m hs' hOut =>
      subst hOut
      exact ⟨.state (.continue m) Γ Ω, .continue hs' rfl, hinv, hacyc, rfl⟩
  | @free _ _ _ _ p τ π_r τ_b Ω_r' hs' hacc hdrop hcompat hwr hOut =>
      /- **`Eval-Free` simulates BC's `Eval-Free`.**

         BC accesses `p` at `□ τ`, writes `⊥(τ_b)` with `τ_b ~ □ τ` and drops
         the value; LLBC^α writes `⊥(∅, τ_b)` and keeps the *content* of the box
         in a fresh anonymous binding, `Ω' = Ω₁.pushAnon τ v`. Anonymous
         bindings are invisible to `Env.toBC`, so the two environments still
         convert to the same BC environment — which is what `assign_sim`
         (`Sim/Assign/Assign.lean`) already relies on. -/
      subst hOut
      obtain ⟨i_r, Pi⟩ := π_r
      obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed⟩ := hinv
      have hnb : PathElem.bot ∉ BC.PathElems.toLLBCA Pi :=
        BC.PathElems.bot_not_mem_toLLBCA Pi
      have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
        BC.PathElems.cycle_not_mem_toLLBCA Pi
      obtain ⟨v_box, i_l, hpl, hto_box, hal_box, hup⟩ :=
        access_toBC_mut hwf hclosed hacc
      /- A `.mut` place never enters a shared loan, so the accessed value is
         well formed at the *ambient* index `∅` — exactly the step `assign_sim`
         takes for its destination. -/
      have hwf_box : v_box.WellFormed D Δ Γ ∅ := by
        cases hpl with
        | base hfind hlook hpe =>
            rcases place_mut_read hpe rfl with ⟨Pi₀, hπ, hread⟩ | hcyc
            case inr => exact absurd hcyc hnc
            simp only [Path.mk.injEq, List.nil_append] at hπ
            obtain ⟨rfl, rfl⟩ := hπ
            obtain ⟨q, hget, hvalue⟩ := Option.map_eq_some_iff.mp hlook
            have hrootWf := hwf.bindingsWf q (List.mem_of_getElem? hget)
            rw [hvalue] at hrootWf
            exact hrootWf.mutRead hread
      /- `toBC_box_inv` leaves three hidden-loan alternatives, and
         `hidden_absurd_empty` (`Sim/Access.lean`) refutes all three at once at
         a `.mut` access: `ToBc-MutLoan-Hidden` by the dead/live clash on its
         current lifetime, `ToBc-CyclicMutLoan-Hidden` by WF-CYCLE — the loan
         would need a matching cyclic mutable borrow whose path plus a `cycle`
         step is a prefix of the accessed path, and BC paths carry no `cycle`
         step — and `ToBc-SharedLoan-Hidden` because the accessed value is well
         formed at the index `∅`, where a hidden shared loan has no
         justification. -/
      obtain ⟨v, rfl, hto_v⟩ :=
        (toBC_box_inv hto_box).resolve_right
          (hidden_absurd_empty hclosed hnc (place_envRead hpl)
            hwf_box hal_box)
      have hwf_v : v.WellFormed D Δ Γ ∅ := hwf_box
      have hforget_v : Forgettable D Δ Γ ∅ false v :=
        Forgettable.of_toBC hD hwf_v hto_v hdrop
      obtain ⟨Ω₁, hwl⟩ := writeExists_of_place hpl (.bot none τ_b)
      have hΩ₁ : Ω₁.toBC = Ω_r' :=
        envWrite_toBC hpl hacc hwl hwr (ToBC.bot rfl rfl)
          (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq))
      have hwfMoved : Env.WellFormedAndLive D Δ Γ
          (Env.consAnon (.box v) Ω₁) :=
        wf_move_relocate hwf hpl hto_box hcompat hwl hup hnb hnc
      have hclosedMoved : Env.ClosedCycles (Env.consAnon (.box v) Ω₁) :=
        Env.ClosedCycles.movePlace hclosed hpl hnc hwl
          (Value.ClosedCycles.bot (by simp))
      have hclosedOut : Env.ClosedCycles (Ω₁.pushAnon τ v) := by
        have hcons : Env.ClosedCycles (Env.consAnon v Ω₁) :=
          Env.ClosedCycles.consAnon hclosedMoved.tail_consAnon
            (Value.ClosedCycles.unbox
              (Env.ClosedCycles.head_consAnon hclosedMoved))
        intro π_l vis ℓ α τ_f τs hreadLoan
        obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ :=
          hcons hreadLoan.pushAnon_to_consAnon
        exact ⟨π_b, β, τ_p, τ_c, v_c, hborrow.consAnon_to_pushAnon, hpre⟩
      refine ⟨.state .unit Γ (Ω₁.pushAnon τ v),
        EvalStmt.free hs' hpl hto_v hforget_v hcompat hwl rfl rfl,
        ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon
            (wf_consAnon_unbox hwfMoved),
          Env.AnonDroppable.pushAnon (hanon.write_place hpl hnc hwl)
            hforget_v,
          Env.OuterFramesFrozen.pushAnon (hfrozen.write_place hpl hnc hwl)
            _ _⟩,
          hclosedOut⟩,
        Env.BorrowDepAcyclic.free_relocate hacyc hpl hnc hwl, ?_⟩
      simp only [Set.mem_singleton_iff, BC.Outcome.state.injEq, true_and]
      simpa using hΩ₁
  | @switch _ _ _ _ op τ_lit Ω_r' branches fallback outs out_other
      hs' hop hlit hcover hbr hbrsub hfb hfbsub =>
      /- **`Eval-Switch-Branch` and `Eval-Switch-Fallback` simulate BC's
         `Eval-Switch`.**

         BC evaluates the discriminant operand once and then *every* branch,
         collecting all their outcome sets into `Out`; LLBC^α evaluates the
         operand to a concrete literal `lit` and takes the one branch whose
         literal is `lit`, or the fallback when there is none. -/
      obtain ⟨Ω₁, v, hop_l, hinv₁, hacyc₁, hΩ₁, hto_v⟩ :=
        operand_sim hop hinv hacyc
      obtain ⟨lty, rfl⟩ := BC.Value.IsLitType.exists_lit hlit
      obtain ⟨lv, rfl, hty⟩ :=
        (toBC_lit_inv hto_v).resolve_right
          (Env.SimInvariant.head_hiddenMutLoan_elim hinv₁)
      /- The literal is dropped before the branch runs: it holds no loan, so the
         invariant survives dropping the held binding. -/
      have hinv₁' : Env.SimInvariant D Δ Γ [] Ω₁ := simInvariant_tail_lit hinv₁
      have hacyc₁' : Ω₁.BorrowDepAcyclic :=
        Env.BorrowDepAcyclic.tail_consAnonList hacyc₁
      by_cases hbr_ex : ∃ (i : Nat) (b_i : Block),
          branches[i]? = some (lv, b_i)
      case pos =>
        obtain ⟨i, b_i, hget⟩ := hbr_ex
        have hblk : BC.EvalBlock D Δ.toBC Γ Ω₁.toBC b_i (outs i) := by
          rw [hΩ₁]; exact hbr i (lv, b_i) hget
        obtain ⟨out, heval, hsim⟩ :=
          block_sim (Δ := Δ) (Γ := Γ) (n := n) (Ω := Ω₁) (b := b_i)
            hD hbchk hinv₁' hacyc₁' _ hblk
        exact ⟨out, .switchBranch hs' hop_l hget heval,
          hsim.mono (hbrsub i (lv, b_i) hget)⟩
      case neg =>
        have hne : ∀ br ∈ branches, br.1 ≠ lv := by
          intro br hmem heq
          obtain ⟨i, hget⟩ := List.getElem?_of_mem hmem
          exact hbr_ex ⟨i, br.2, by rw [hget, ← heq]⟩
        obtain ⟨b_other, rfl⟩ : ∃ b_other, fallback = some b_other := by
          cases fallback with
          | none =>
              obtain ⟨br, hmem, hbr1⟩ := hcover rfl lv hty
              exact absurd hbr1 (hne br hmem)
          | some b => exact ⟨b, rfl⟩
        have hblk : BC.EvalBlock D Δ.toBC Γ Ω₁.toBC b_other out_other := by
          rw [hΩ₁]; exact hfb b_other rfl
        obtain ⟨out, heval, hsim⟩ :=
          block_sim (Δ := Δ) (Γ := Γ) (n := n) (Ω := Ω₁) (b := b_other)
            hD hbchk hinv₁' hacyc₁' _ hblk
        exact ⟨out, .switchFallback hs' hop_l hne heval,
          hsim.mono (hfbsub b_other rfl)⟩
  | @matchCons _ _ _ _ p π T c αs τs υs branches b_l l Out_l
      hs' hacc hget hblock hsubset =>
      obtain ⟨out, heval, hsim⟩ :=
        block_sim (Δ := Δ) (Γ := Γ) (n := n) (Ω := Ω) (b := b_l)
          hD hbchk hinv hacyc Out_l hblock
      exact ⟨out, .matchCons hs' hacc hget heval, hsim.mono hsubset⟩
  | @matchAdt _ _ _ _ p π T αs τs T_d branches Ωs outs
      hs' hacc hT hbound hcover hwrite hblocks hsubset =>
      /- Exact folded access selects the concrete constructor; coverage gives
         its branch. Shared constructor typing concerns the original endpoint,
         while checked refinement prepares the branch environment. -/
      obtain ⟨c, cons, αs₀, τs₀, vs, π_v, hclt, hpl⟩ :=
        matchPlace_adt hinv hacyc hacc hT
      obtain ⟨br, hmem, hbr1⟩ := hcover c hclt
      obtain ⟨l, hget⟩ := List.getElem?_of_mem hmem
      obtain ⟨n_l, b_l⟩ := br
      subst hbr1
      have hshared := matchPlace_constructor_view hinv hacyc hacc hT hpl
      obtain ⟨Ω_l, huv, hinv_l, hacyc_l, hΩ_l⟩ :=
        refinePlace_sim hD hinv hacyc hacc hT hpl
          (hwrite l (n_l, b_l) hget)
      have hblk : BC.EvalBlock D Δ.toBC Γ Ω_l.toBC b_l (outs l) := by
        rw [hΩ_l]; exact hblocks l (n_l, b_l) hget
      obtain ⟨out, heval, hsim⟩ :=
        block_sim (Δ := Δ) (Γ := Γ) (n := n) (Ω := Ω_l) (b := b_l)
          hD hbchk hinv_l hacyc_l _ hblk
      exact ⟨out, .matchAdt hs' hacc hpl hT hget hshared
        (hwrite l (n_l, b_l) hget) huv hΩ_l heval,
        hsim.mono (hsubset l (n_l, b_l) hget)⟩
  | @loop _ _ _ _ b Γ_f Ω_f Out_b
      hs' hle hsub hall hbody hnonunit hback hOut =>
      subst hOut
      cases n with
      | zero =>
          exact ⟨.outOfFuel, .loopOutOfFuel hs' rfl rfl, trivial⟩
      | succ n' =>
          obtain ⟨Ω₁, hstep, hinv₁, hacyc₁, hto⟩ :=
            Env.exists_loop_entry_source hinv hacyc hle hsub hall
          have hctx : BC.Ctx.Le Γ Γ_f := by
            constructor
            · intro c hc
              exact hle.2.2 _ _ (.assum hc)
            · intro α hα
              exact .leDead .empty (hle.2.2 _ _ (.deadLe (.mem hα)))
          have hdeadBack : ∀ α, BC.LftDead Γ_f α → BC.LftDead Γ α := by
            intro α hα
            cases α with
            | none => exact .empty
            | some α =>
                exact .mem (fun hαlive =>
                  hα.not_live (hle.1 α hαlive))
          have hinv_f : Env.SimInvariant D Δ Γ_f [] Ω₁ := by
            apply hinv₁.mono hctx hle.2.1 hdeadBack hle.1
            · intro name τ hlookup
              exact BC.Value.AllFrozen.mono hle.2.1
                (hinv₁.core.wellFormedAndLive.tyVarsWf.frozen hlookup)
            · intro name inside hconstraint
              obtain ⟨τ, hlookup, hforget⟩ :=
                hinv₁.core.wellFormedAndLive.tyVarsWf.forget hconstraint
              have hfrozen := hinv₁.core.wellFormedAndLive.tyVarsWf.frozen hlookup
              refine ⟨τ, hlookup, ?_⟩
              exact FrozenForget.forget_frozenOnly_mono hD hle
                (hinv₁.core.wellFormedAndLive.tyVarsWf.typesWf hlookup) hfrozen hforget
          have hbody₁ : BC.EvalBlock D Δ.toBC Γ_f Ω₁.toBC b Out_b := by
            rw [hto]
            exact hbody
          obtain ⟨o, heval, hsim⟩ :=
            block_sim (n := n') hD hbchk hinv_f hacyc₁ Out_b hbody₁
          have hexit : ∀ o o',
              EvalBlock D Δ Γ_f Ω₁ n' b o →
              o.Sim D Δ Out_b →
              o.lift = some o' →
              ∃ out, EvalStmt D Δ Γ Ω (n' + 1) s out ∧
                out.Sim D Δ {r | ∃ q ∈ Out_b, q.lift = some r} := by
            intro o o' hb hs hlift
            exact ⟨o', .loopExit hs' rfl hle hstep
              hinv_f.core.wellFormedAndLive.allLive hb hlift, hs.lift hlift⟩
          cases o with
          | outOfFuel => exact hexit _ _ heval hsim rfl
          | abort => exact hexit _ _ heval hsim rfl
          | state r Γ' Ω' =>
              obtain ⟨hinv', hacyc', hmem⟩ := hsim
              cases r with
              | unit => exact (hnonunit _ hmem _ _ _ rfl rfl).elim
              | «return» =>
                  exact hexit _ _ heval ⟨hinv', hacyc', hmem⟩ rfl
              | «break» m =>
                  cases m with
                  | zero => exact hexit _ _ heval ⟨hinv', hacyc', hmem⟩ rfl
                  | succ m => exact hexit _ _ heval ⟨hinv', hacyc', hmem⟩ rfl
              | «continue» m =>
                  cases m with
                  | zero =>
                      obtain ⟨hle', hsub'⟩ := hback _ hmem _ _ rfl
                      have hbc' : BC.EvalStmt D Δ.toBC Γ' Ω'.toBC s
                          {r | ∃ q ∈ Out_b, q.lift = some r} :=
                        .loop hs' hle' hsub' hall hbody hnonunit hback rfl
                      obtain ⟨out, hloop, hout⟩ :=
                        statement_sim (n := n') hD hbchk hinv' hacyc' _ hbc'
                      exact ⟨out, .loopContinue hs' rfl hle hstep
                        hinv_f.core.wellFormedAndLive.allLive heval hloop, hout⟩
                  | succ m => exact hexit _ _ heval ⟨hinv', hacyc', hmem⟩ rfl
  | call =>
      /- **`Eval-Call-OutOfFuel`, `Eval-Call-Body-Return` and
         `Eval-Call-Body-Stop` simulate BC's `Eval-Call`.**

         BC's `Eval-Call` does *not* evaluate the callee's body: it checks the
         signature, evaluates the argument operands, subtypes them to the
         instantiated input types and writes the instantiated output type at the
         destination, producing `Out = {abort, ((), Γ, Ω')}`. LLBC^α actually
         runs the body, which is why `abort` is in BC's outcome set at all.

         What the proof will have to establish:

         * the argument operands, by iterating `operand_sim_held`, giving the
           chain `Ωs` and the values `υs`;
         * a substitution `σ` and the callee frame
           `(FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)`, together with the
           environment subtyping premise that widens it;
         * the body's BC derivation — from `hbchk` applied to `f_d`, i.e. from
           `f_d.BorrowChecks D hwf`, with `hwf` supplied by `hD`, *not* from
           a sub-derivation — transported along
           `σ` and along the frame subtyping;
         * the body's simulation, by `block_sim` at fuel `n'`
           (`Prod.Lex.left`), which is precisely the call for which the second
           component of the measure must be unconstrained: `σ(f_d.body)` has no
           structural relation to the `call` statement;
         * on `return`, the move of `@out`, the forgettability of every
           remaining callee binding, `Ω'₃.popFrame`, and the write at the
           destination; on `abort`/`out_of_fuel`, that the outcome is
           transmitted unchanged, which `Outcome.Sim` discharges against
           `abort ∈ Out` (resp. trivially).

         **Confirmed obstacle: `σ` need not exist.** At `n = 0` the case is
         trivial — `Eval-Call-OutOfFuel` applies and `Outcome.Sim` discharges
         `out_of_fuel` for free. At `n = n' + 1` the only two applicable LLBC^α
         rules are `Eval-Call-Body-Return` and `Eval-Call-Body-Stop`, and both
         demand `SubstFresh σ f_d Γ ᾱ τ⃗ Ω_m`, which requires, for every
         `β ∉ f_d.lifetimes`, that `σ.applyLft β` avoid `Γ.live`, the lifetime
         arguments `ᾱ`, the lifetimes of the type arguments `τ⃗` and
         `lifetimes(Ω_m)`. The last three are finite, but `Γ.live` is a
         `Set Lifetime` with nothing bounding it — intrinsic context validity
         only enforces `Γ.frozen ⊆ Γ.live` and closure of liveness under `≤`.

         Counterexample: take `Γ.live = Set.univ` (with `Γ.frozen = ∅` and
         `Γ.constraints = ∅`, which is well formed), any `f_d` and any call at
         fuel `n' + 1`. `f_d.lifetimes` is a finite list and `Lifetime` is
         infinite, so some `β ∉ f_d.lifetimes` exists, and
         `¬ BC.LftLive Γ (σ.applyLft β)` is false for every `σ`. No LLBC^α
         derivation exists, while BC's `Eval-Call` derivation does — so
         `statement_sim` as stated is **not provable** for the `call` case.

         The theorem needs an extra hypothesis — a freshness supply for `Γ`,
         either `Γ.live` finite or, weaker and enough here, that for every
         finite `F : Finset Lifetime` some lifetime outside `F` is not live in
         `Γ`. Per the task instructions this hypothesis is **not** added here;
         it is reported instead. -/
      -- TODO(eval-call-sim): blocked on constructing `σ`; needs a freshness
      -- hypothesis, `Γ.live` being unbounded. See the comment above.
      sorry
  termination_by (n, sizeOf s)
  decreasing_by
    /- Loops decrease fuel. Switch and match branches retain fuel and are
       strict statement subterms. -/
    all_goals
      remove_invImage_assumptions
      first
        | (apply Prod.Lex.left; omega)
        | subst hs'
          refine Prod.Lex.right _ ?_
          first
            | (have hmem : sizeOf (lv, b_i) < sizeOf branches :=
                 List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
               simp only [Statement.switch.sizeOf_spec, Prod.mk.sizeOf_spec]
                 at hmem ⊢
               omega)
            | (have hmem : sizeOf (n_l, b_l) < sizeOf branches :=
                 List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
               simp only [Statement.«match».sizeOf_spec, Prod.mk.sizeOf_spec]
                 at hmem ⊢
               omega)
            | (have hmem : sizeOf (c, b_l) < sizeOf branches :=
                 List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
               simp only [Statement.«match».sizeOf_spec, Prod.mk.sizeOf_spec]
                 at hmem ⊢
               omega)
            | (simp only [Statement.switch.sizeOf_spec, Option.some.sizeOf_spec]
               omega)

/-- **LLBC^α block evaluation simulates BC block evaluation.** -/
theorem block_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {b : Block}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    BlockSim D Δ Γ n Ω b := by
  intro hinv hacyc Out hbc
  cases hbc with
  | @empty _ _ _ _ Γ' Ω_r' hb hreorg hOut =>
      obtain ⟨Ω', hreorg_l, hinv', hΩ'⟩ := reorganization_sim hinv hreorg hD
      subst hOut
      refine ⟨.state .unit Γ' Ω', .empty hb hreorg_l rfl,
        hinv', Reorg.borrowDepAcyclic hD hinv hinv' hacyc hreorg_l, ?_⟩
      simp [hΩ']
  | @seq _ _ _ _ s b_tail Γ₁ Ω_r₁ Out_s cont hb hreorg hstmt hcont hstop hOut =>
      subst hb
      obtain ⟨Ω₁, hreorg_l, hinv₁, hΩ₁⟩ := reorganization_sim hinv hreorg hD
      have hacyc₁ : Ω₁.BorrowDepAcyclic :=
        Reorg.borrowDepAcyclic hD hinv hinv₁ hacyc hreorg_l
      have hstmt₁ : BC.EvalStmt D Δ.toBC Γ₁ Ω₁.toBC s Out_s := by
        rw [hΩ₁]; exact hstmt
      obtain ⟨out_s, heval_s, hsim_s⟩ :=
        statement_sim (Δ := Δ) (Γ := Γ₁) (n := n) (Ω := Ω₁) (s := s)
          hD hbchk hinv₁ hacyc₁ Out_s hstmt₁
      subst hOut
      cases out_s with
      | outOfFuel =>
          exact ⟨.outOfFuel,
            .seqExit rfl hreorg_l heval_s (by simp [Outcome.isUnit]), trivial⟩
      | abort =>
          refine ⟨.abort,
            .seqExit rfl hreorg_l heval_s (by simp [Outcome.isUnit]), ?_⟩
          refine ⟨BC.Outcome.abort, hsim_s, ?_⟩
          rw [hstop BC.Outcome.abort hsim_s (by simp)]
          rfl
      | state r Γ'' Ω'' =>
          obtain ⟨hinv'', hacyc'', hmem''⟩ := hsim_s
          cases r with
          | unit =>
              obtain ⟨out, heval_b, hsim_b⟩ :=
                block_sim (Δ := Δ) (Γ := Γ'') (n := n) (Ω := Ω'')
                  (b := b_tail) hD hbchk hinv'' hacyc'' _
                  (hcont _ hmem'' Γ'' Ω''.toBC rfl)
              refine ⟨out, .seqContinue rfl hreorg_l heval_s heval_b, ?_⟩
              exact hsim_b.mono (fun o' ho' => ⟨_, hmem'', ho'⟩)
          | «return» =>
              refine ⟨.state .«return» Γ'' Ω'',
                .seqExit rfl hreorg_l heval_s (by simp [Outcome.isUnit]),
                hinv'', hacyc'', ?_⟩
              refine ⟨_, hmem'', ?_⟩
              rw [hstop _ hmem'' (by simp)]
              rfl
          | «break» m =>
              refine ⟨.state (.break m) Γ'' Ω'',
                .seqExit rfl hreorg_l heval_s (by simp [Outcome.isUnit]),
                hinv'', hacyc'', ?_⟩
              refine ⟨_, hmem'', ?_⟩
              rw [hstop _ hmem'' (by simp)]
              rfl
          | «continue» m =>
              refine ⟨.state (.continue m) Γ'' Ω'',
                .seqExit rfl hreorg_l heval_s (by simp [Outcome.isUnit]),
                hinv'', hacyc'', ?_⟩
              refine ⟨_, hmem'', ?_⟩
              rw [hstop _ hmem'' (by simp)]
              rfl
  termination_by (n, sizeOf b)

end

end BorrowCheck.LLBCA

end
