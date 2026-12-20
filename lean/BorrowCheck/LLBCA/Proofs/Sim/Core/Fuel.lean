/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.Fuel — Fuel monotonicity for LLBC^α statement and
  block evaluation.

  See `doc/Proofs/llbca.typ` (§ Statement evaluation): evaluation is indexed by a
  fuel `n`, and raising the fuel preserves every outcome *except* `out_of_fuel` —
  which is precisely the outcome that says the fuel was too low.
-/
module

public import BorrowCheck.LLBCA.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-! ### Fuel monotonicity

`n ≤ m → o ≠ out_of_fuel → 𝒟, Δ, Γ, Ω ⊢_n s ⇓ o → 𝒟, Δ, Γ, Ω ⊢_m s ⇓ o`, and
the same for blocks.

Only `Eval-Loop-*` and `Eval-Call-*` look at the fuel: the two `OutOfFuel` rules
are ruled out by `o ≠ out_of_fuel`, and the four remaining rules split `m` as
`m' + 1` and rebuild at `m'`. Every other rule threads the fuel through
unchanged.

The side condition has to be re-established for every sub-derivation. It is
immediate whenever the sub-derivation's outcome *is* the conclusion's
(`Eval-Switch-*`, `Eval-Match-*`, `Eval-Call-Body-Stop`, `Eval-Block-Seq-Exit`, and
the recursive `loop` of `Eval-Loop-Continue`); otherwise the rule pins the
sub-outcome to a `state` (`Eval-Loop-Continue`'s body, `Eval-Call-Body-Return`'s
body, `Eval-Block-Seq-Continue`'s statement); and in `Eval-Loop-Exit` it comes
from `lift out_of_fuel = some out_of_fuel`, which would make the lifted outcome
`out_of_fuel` too.

`EvalStmt` and `EvalBlock` are a mutual pair of `Prop` inductives, for which Lean
generates no `binductionOn`, so structural recursion is unavailable and the
mutual recursor `EvalStmt.rec` — with both motives spelled out — is used
directly. The target fuel and the two side hypotheses are quantified *inside*
the motives, since they mention the indices `n` and `o` of the derivation. -/

/-- `EvalStmt.fuel_mono`, with the target fuel and the side hypotheses
    quantified after the derivation, as the motive of `EvalStmt.rec` demands. -/
private theorem EvalStmt.fuel_mono_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) :
    ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalStmt D Δ Γ Ω m s o := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ Ω n s o _ =>
      ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalStmt D Δ Γ Ω m s o)
    (motive_2 := fun Γ Ω n b o _ =>
      ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalBlock D Δ Γ Ω m b o)
  case abort =>
      intros
      rename_i hs ho _ _ _
      exact .abort hs ho
  case nop =>
      intros
      rename_i hs ho _ _ _
      exact .nop hs ho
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
      rename_i hs hrv hplace hforget hover hcompat hwrite hΩ' ho _ _ _
      exact .assign hs hrv hplace hforget hover hcompat hwrite hΩ' ho
  case assignAbort =>
      intros
      rename_i hs hrv ho _ _ _
      exact .assignAbort hs hrv ho
  case free =>
      intros
      rename_i hs hplace hforget hcompat hover hwrite hΩ' ho _ _ _
      exact .free hs hplace hforget hcompat hover hwrite hΩ' ho
  case switchBranch =>
      intros
      rename_i hs hplace hbranch hbody ih m hle hne
      exact .switchBranch hs hplace hbranch (ih m hle hne)
  case switchFallback =>
      intros
      rename_i hs hplace hother hbody ih m hle hne
      exact .switchFallback hs hplace hother (ih m hle hne)
  case switchSymbolic =>
      intros
      rename_i hs hdom htrue hfalse haccess hplace hexp hbody ih m hle hne
      exact .switchSymbolic hs hdom htrue hfalse haccess hplace hexp (ih m hle hne)
  case «match» =>
      intros
      rename_i hs hplace hbranch hη hfresh hρ hU hΓ hnil hwrite hrefine hbody hvv ih m hle hne
      exact .match hs hplace hbranch hη hfresh hρ hU hΓ hnil hwrite hrefine (ih m hle hne) hvv
  case matchVariants =>
      intros
      rename_i hs hplace hbranch hrefine hbody hvv ih m hle hne
      exact .matchVariants hs hplace hbranch hrefine (ih m hle hne) hvv
  case loopOutOfFuel =>
      intros
      rename_i _ _ ho _ _ hne
      exact absurd ho hne
  case loopContinue =>
      intros
      rename_i hs hn hleΓ hsubΩ hliveΩ _ _ hvv ihblock ihstmt m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .loopContinue hs rfl hleΓ hsubΩ hliveΩ
            (ihblock m' (by omega) (by simp))
            (ihstmt m' (by omega) hne) hvv
  case loopExit =>
      intros
      rename_i hs hn hleΓ hsubΩ hliveΩ _ hlift hvv ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          refine .loopExit hs rfl hleΓ hsubΩ hliveΩ (ih m' (by omega) ?_) hlift hvv
          intro hbody
          subst hbody
          simp only [Outcome.lift, Option.some.injEq] at hlift
          exact hne hlift.symm
  case callOutOfFuel =>
      intros
      rename_i _ _ ho _ _ hne
      exact absurd ho hne
  case callBodyReturn =>
      intros
      rename_i hs hn hdecl hlen_αs hlen_τs hwargs hm hm_inputs hσ hlfts htys hΩs_zero
        hops hinputs hfresh hΓ₁ hsubE hframe _ hΓ'live hΓ'frz hΓ'le hΓout hplace_o hsub_out
        hwrite_o hover_frame hmove hforget_frame hΩ'₄ hplace_dest hcompat hforget_dest hover_dest
        hwrite_dest hΩ'' ho hvvE hvvO ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callBodyReturn hs rfl hdecl hlen_αs hlen_τs hwargs hm hm_inputs hσ hlfts
            htys hΩs_zero hops hinputs hfresh hΓ₁ hsubE hframe
            (ih m' (by omega) (by simp))
            hΓ'live hΓ'frz hΓ'le hΓout hplace_o hsub_out hwrite_o hover_frame hmove hforget_frame
            hΩ'₄ hplace_dest hcompat hforget_dest hover_dest hwrite_dest hΩ'' ho hvvE hvvO
  case callBodyStop =>
      intros
      rename_i hs hn hdecl hlen_αs hlen_τs hwargs hm hm_inputs hσ hlfts htys hΩs_zero
        hops hinputs hfresh hΓ₁ hsubE hframe _ hstop hvvE ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callBodyStop hs rfl hdecl hlen_αs hlen_τs hwargs hm hm_inputs hσ hlfts
            htys hΩs_zero hops hinputs hfresh hΓ₁ hsubE hframe
            (ih m' (by omega) hne) hstop hvvE
  case callPtrOutOfFuel =>
      intros
      rename_i _ _ ho _ _ hne
      exact absurd ho hne
  case callPtrBodyReturn =>
      intros
      rename_i hs hn hreorg hop hγ hdecl hm hm_inputs hlen_τs hσ hlfts htys hops
        hinputs hwfσ hlc hfresh hΓ₁ hsubE hframe _ hΓ'live hΓ'frz hΓ'le hΓout hplace_o hsub_out
        hwrite_o hover_frame hmove hforget_frame hΩ'₄ hplace_dest hcompat hforget_dest hover_dest
        hwrite_dest hΩ'₆ hreorg' ho hvvE hvvO ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callPtrBodyReturn hs rfl hreorg hop hγ hdecl hm hm_inputs hlen_τs
            hσ hlfts htys hops hinputs hwfσ hlc hfresh hΓ₁ hsubE hframe
            (ih m' (by omega) (by simp))
            hΓ'live hΓ'frz hΓ'le hΓout hplace_o hsub_out hwrite_o hover_frame hmove hforget_frame
            hΩ'₄ hplace_dest hcompat hforget_dest hover_dest hwrite_dest hΩ'₆ hreorg' ho hvvE hvvO
  case callPtrBodyStop =>
      intros
      rename_i hs hn hreorg hop hγ hdecl hm hm_inputs hlen_τs hσ hlfts htys hops
        hinputs hwfσ hlc hfresh hΓ₁ hsubE hframe _ hstop hvvE ih m hle hne
      cases m with
      | zero => exact absurd hle (by omega)
      | succ m' =>
          exact .callPtrBodyStop hs rfl hreorg hop hγ hdecl hm hm_inputs hlen_τs
            hσ hlfts htys hops hinputs hwfσ hlc hfresh hΓ₁ hsubE hframe
            (ih m' (by omega) hne) hstop hvvE
  case empty =>
      intros
      rename_i hb hreorg ho _ _ _
      exact .empty hb hreorg ho
  case seqContinue =>
      intros
      rename_i hb hreorg _ _ ihstmt ihblock m hle hne
      exact .seqContinue hb hreorg (ihstmt m hle (by simp)) (ihblock m hle hne)
  case seqExit =>
      intros
      rename_i hb hreorg _ hunit ih m hle hne
      exact .seqExit hb hreorg (ih m hle hne) hunit

/-- `EvalBlock.fuel_mono`, with the target fuel and the side hypotheses
    quantified after the derivation, as the motive of `EvalBlock.rec` demands.

    The statement motive is trivial here: the statement sub-derivations of a
    block are re-fuelled by `EvalStmt.fuel_mono_aux`, which is already available,
    so no induction hypothesis is needed for them. -/
private theorem EvalBlock.fuel_mono_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
    (h : EvalBlock D Δ Γ Ω n b o) :
    ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalBlock D Δ Γ Ω m b o := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Ω n b o _ =>
      ∀ m : Nat, n ≤ m → o ≠ .outOfFuel → EvalBlock D Δ Γ Ω m b o)
  case abort => intros; trivial
  case nop => intros; trivial
  case «return» => intros; trivial
  case «break» => intros; trivial
  case «continue» => intros; trivial
  case assign => intros; trivial
  case assignAbort => intros; trivial
  case free => intros; trivial
  case switchBranch => intros; trivial
  case switchFallback => intros; trivial
  case switchSymbolic => intros; trivial
  case «match» => intros; trivial
  case matchVariants => intros; trivial
  case loopOutOfFuel => intros; trivial
  case loopContinue => intros; trivial
  case loopExit => intros; trivial
  case callOutOfFuel => intros; trivial
  case callBodyReturn => intros; trivial
  case callBodyStop => intros; trivial
  case callPtrOutOfFuel => intros; trivial
  case callPtrBodyReturn => intros; trivial
  case callPtrBodyStop => intros; trivial
  case empty =>
      intros
      rename_i hb hreorg ho _ _ _
      exact .empty hb hreorg ho
  case seqContinue =>
      intros
      rename_i hb hreorg hstmt _ _ ihblock m hle hne
      exact .seqContinue hb hreorg
        (EvalStmt.fuel_mono_aux hstmt m hle (by simp))
        (ihblock m hle hne)
  case seqExit =>
      intros
      rename_i hb hreorg hstmt hunit _ m hle hne
      exact .seqExit hb hreorg
        (EvalStmt.fuel_mono_aux hstmt m hle hne) hunit

/-- **Fuel monotonicity for statements**: a statement that reached a definite
    outcome at fuel `n` reaches the same outcome at any larger fuel. -/
theorem EvalStmt.fuel_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {n m : Nat} {s : Statement} {o : Outcome}
    (hle : n ≤ m) (hne : o ≠ .outOfFuel) (h : EvalStmt D Δ Γ Ω n s o) :
    EvalStmt D Δ Γ Ω m s o :=
  EvalStmt.fuel_mono_aux h m hle hne

/-- **Fuel monotonicity for blocks**: a block that reached a definite outcome at
    fuel `n` reaches the same outcome at any larger fuel. -/
theorem EvalBlock.fuel_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {n m : Nat} {b : Block} {o : Outcome}
    (hle : n ≤ m) (hne : o ≠ .outOfFuel) (h : EvalBlock D Δ Γ Ω n b o) :
    EvalBlock D Δ Γ Ω m b o :=
  EvalBlock.fuel_mono_aux h m hle hne

end BorrowCheck.LLBCA

end
