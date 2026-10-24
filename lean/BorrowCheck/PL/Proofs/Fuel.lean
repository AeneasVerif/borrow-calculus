module

public import BorrowCheck.PL.EvalProgram

@[expose] public section

namespace BorrowCheck.PL

/-! ### Fuel monotonicity

`n ≤ m → o ≠ out_of_fuel → 𝒟, S ⊢_n s ⇓ o → 𝒟, S ⊢_m s ⇓ o`, and the same for
blocks and programs (`doc/PL.typ`, § Statements and blocks and § Program
evaluation).

Only `Loop-*`, `Call-*` and `CallPtr-*` look at the fuel: the three `OutOfFuel`
rules are ruled out by `o ≠ out_of_fuel`, and the remaining rules split `m` as
`m' + 1` and rebuild at `m'`. Every other rule threads the fuel through
unchanged.

The side condition is re-established for every sub-derivation: it is immediate
when the sub-derivation's outcome is the conclusion's; otherwise the rule pins
the sub-outcome to a `state`; and in `Loop-Exit` it comes from
`lift out_of_fuel = some out_of_fuel`.

`EvalStmt` and `EvalBlock` are a mutual pair of `Prop` inductives, so the mutual
recursor `EvalStmt.rec` is used directly, with the target fuel and the two side
hypotheses quantified inside the motives. -/

/-- `EvalStmt.fuel_mono`, with the target fuel and the side hypotheses
    quantified after the derivation, as the motive of `EvalStmt.rec` demands. -/
private theorem EvalStmt.fuel_mono_aux {D : BC.DeclCtx} {S : State} {n : Nat}
    {s : BC.Statement} {o : Outcome} (h : EvalStmt D S n s o) :
    ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalStmt D S m s o := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun S n s o _ =>
      ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalStmt D S m s o)
    (motive_2 := fun S n b o _ =>
      ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalBlock D S m b o)
  case abort =>
      intros
      rename_i hs ho _ _ _
      exact .abort hs ho
  case «return» =>
      intros
      rename_i hs ho _ _ _
      exact .return hs ho
  case «break» =>
      intros
      rename_i hs ho _ _ _
      exact .break hs ho
  case «continue» =>
      intros
      rename_i hs ho _ _ _
      exact .continue hs ho
  case assign =>
      intros
      rename_i hs hrv hplace hcompat hwrite ho _ _ _
      exact .assign hs hrv hplace hcompat hwrite ho
  case assignAbort =>
      intros
      rename_i hs hrv ho _ _ _
      exact .assignAbort hs hrv ho
  case free =>
      intros
      rename_i hs hplace hlookup hnotin hS' ho _ _ _
      exact .free hs hplace hlookup hnotin hS' ho
  case nop =>
      intros
      rename_i hs ho _ _ _
      exact .nop hs ho
  case switchBranch =>
      intros
      rename_i hs hplace hbranch _ ih m hle hne
      exact .switchBranch hs hplace hbranch (ih m hle hne)
  case switchFallback =>
      intros
      rename_i hs hplace hother _ ih m hle hne
      exact .switchFallback hs hplace hother (ih m hle hne)
  case «match» =>
      intros
      rename_i hs hplace hbranch _ ih m hle hne
      exact .match hs hplace hbranch (ih m hle hne)
  case loopOutOfFuel =>
      intros
      rename_i _ _ ho _ _ hne
      exact absurd ho hne
  case loopExit =>
      intros
      rename_i hs hn _ hlift ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          refine .loopExit hs rfl (ih m' (by omega) ?_) hlift
          intro hbody
          subst hbody
          simp only [Outcome.lift, Option.some.injEq] at hlift
          exact hne hlift.symm
  case loopContinue =>
      intros
      rename_i hs hn _ _ ihblock ihstmt m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .loopContinue hs rfl
            (ihblock m' (by omega) (by simp))
            (ihstmt m' (by omega) hne)
  case callOutOfFuel =>
      intros
      rename_i _ _ ho _ _ hne
      exact absurd ho hne
  case callBodyReturn =>
      intros
      rename_i hs hn hinit _ hout hpop hplace hcompat hwrite ho ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callBodyReturn hs rfl hinit (ih m' (by omega) (by simp))
            hout hpop hplace hcompat hwrite ho
  case callBodyStop =>
      intros
      rename_i hs hn hinit _ hstop ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callBodyStop hs rfl hinit (ih m' (by omega) hne) hstop
  case callPtrOutOfFuel =>
      intros
      rename_i _ _ ho _ _ hne
      exact absurd ho hne
  case callPtrBodyReturn =>
      intros
      rename_i hs hn hop hdecl hinit _ hout hpop hplace hcompat hwrite ho ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callPtrBodyReturn hs rfl hop hdecl hinit
            (ih m' (by omega) (by simp)) hout hpop hplace hcompat hwrite ho
  case callPtrBodyStop =>
      intros
      rename_i hs hn hop hdecl hinit _ hstop ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callPtrBodyStop hs rfl hop hdecl hinit (ih m' (by omega) hne) hstop
  case empty =>
      intros
      rename_i hb ho _ _ _
      exact .empty hb ho
  case seqContinue =>
      intros
      rename_i hb _ _ ihstmt ihblock m hle hne
      exact .seqContinue hb (ihstmt m hle (by simp)) (ihblock m hle hne)
  case seqExit =>
      intros
      rename_i hb _ hunit ih m hle hne
      exact .seqExit hb (ih m hle hne) hunit

/-- `EvalBlock.fuel_mono`, with the target fuel and the side hypotheses
    quantified after the derivation, as the motive of `EvalBlock.rec` demands.

    The statement motive is trivial here: the statement sub-derivations of a
    block are re-fuelled by `EvalStmt.fuel_mono_aux`. -/
private theorem EvalBlock.fuel_mono_aux {D : BC.DeclCtx} {S : State} {n : Nat}
    {b : BC.Block} {o : Outcome} (h : EvalBlock D S n b o) :
    ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalBlock D S m b o := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun S n b o _ =>
      ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalBlock D S m b o)
  case abort => intros; trivial
  case «return» => intros; trivial
  case «break» => intros; trivial
  case «continue» => intros; trivial
  case assign => intros; trivial
  case assignAbort => intros; trivial
  case free => intros; trivial
  case nop => intros; trivial
  case switchBranch => intros; trivial
  case switchFallback => intros; trivial
  case «match» => intros; trivial
  case loopOutOfFuel => intros; trivial
  case loopExit => intros; trivial
  case loopContinue => intros; trivial
  case callOutOfFuel => intros; trivial
  case callBodyReturn => intros; trivial
  case callBodyStop => intros; trivial
  case callPtrOutOfFuel => intros; trivial
  case callPtrBodyReturn => intros; trivial
  case callPtrBodyStop => intros; trivial
  case empty =>
      intros
      rename_i hb ho _ _ _
      exact .empty hb ho
  case seqContinue =>
      intros
      rename_i hb hstmt _ _ ihblock m hle hne
      exact .seqContinue hb
        (EvalStmt.fuel_mono_aux hstmt m hle (by simp))
        (ihblock m hle hne)
  case seqExit =>
      intros
      rename_i hb hstmt hunit _ m hle hne
      exact .seqExit hb (EvalStmt.fuel_mono_aux hstmt m hle hne) hunit

/-- **Fuel monotonicity for statements**: a statement that reached a definite
    outcome at fuel `n` reaches the same outcome at any larger fuel. -/
theorem EvalStmt.fuel_mono {D : BC.DeclCtx} {S : State} {n m : Nat}
    {s : BC.Statement} {o : Outcome}
    (hle : n ≤ m) (hne : o ≠ .outOfFuel) (h : EvalStmt D S n s o) :
    EvalStmt D S m s o :=
  EvalStmt.fuel_mono_aux h m hle hne

/-- **Fuel monotonicity for blocks**: a block that reached a definite outcome at
    fuel `n` reaches the same outcome at any larger fuel. -/
theorem EvalBlock.fuel_mono {D : BC.DeclCtx} {S : State} {n m : Nat}
    {b : BC.Block} {o : Outcome}
    (hle : n ≤ m) (hne : o ≠ .outOfFuel) (h : EvalBlock D S n b o) :
    EvalBlock D S m b o :=
  EvalBlock.fuel_mono_aux h m hle hne

/-- **Fuel monotonicity for programs**: a program that reached a definite
    outcome at fuel `n` reaches the same outcome at any larger fuel. -/
theorem EvalProgram.fuel_mono {D : BC.DeclCtx} {n m : Nat}
    {f : String} {v : UInt32} {o_p : ProgramOutcome}
    (hle : n ≤ m) (hne : o_p ≠ .outOfFuel) (h : EvalProgram D n f v o_p) :
    EvalProgram D m f v o_p := by
  cases h with
  | «return» hinit hbody hout ho =>
      exact .return hinit (EvalBlock.fuel_mono hle (by simp) hbody) hout ho
  | stop hinit hbody hstop ho =>
      refine .stop hinit (EvalBlock.fuel_mono hle ?_ hbody) hstop ho
      intro hoof
      subst hoof
      exact hne ho

end BorrowCheck.PL

end
