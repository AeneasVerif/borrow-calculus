/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrNoHard — the output of a call
  through a function pointer has no hard head at the fresh lifetime `γ`.

  After `Eval-CallPtr`, the output `v` of the simulated `Eval-Call` is written
  at the destination. Its BC view is below the visible output type, which is
  callable in the caller's context `Γ`: every lifetime of the target is live in
  `Γ`. Then no hard head of `v` has lifetime `γ`: a borrow's initial lifetime is
  above its current one, which is above a lifetime of `Γ`, and nothing of `Γ` is
  below `γ` in `Γ.freshBelow γ`; loans, `⊥` and conditional values cannot be
  below a callable type; folded fields are typed by field types below the
  callable fields of the target; type-variable payloads are frozen.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

/-- **No hard `γ` in a value below a callable type.** -/
theorem Value.noHard_of_callable_bound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {γ : Lifetime} (hD : D.WellFormed) (hγ : γ ∉ Γ.live)
    {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool} {T : BC.Value}
    (hw : v.WellFormed D Δ (Γ.freshBelow γ) Α allowDead)
    (hl : v.AllValidLifetimes (Γ.freshBelow γ))
    (hs : BC.Subtype D Δ.toBC (Γ.freshBelow γ) Α' v.toBC T)
    (hT : BC.CallWF D Δ.toBC BC.LftLiveNonempty Γ T) :
    v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
    generalizing v Α Α' allowDead T with
  | h n ih =>
    /- PN-TODO(B18-S4): port gap of the open-binders port (old proof:
       `git show a13f833e~1:lean/BorrowCheck/LLBCA/Proofs/Sim/Call/CallPtrNoHard.lean`). Not used
       at present: in the ghost design (`CallPtr.lean`, `callPtr_ghost_call`), the output of the
       call is below the visible output only in `kill(Γ₀, {γ}) = Γ`, not in BC at
       `Γ.freshBelow γ`, and it may hold the ghost `γ` (collapsed type arguments, the instance
       `lγ`), so the endability of the result (the inline PN-TODO(B18-S4) of
       `callPtr_ghost_call`) needs a variant of this statement: no hard head at `γ` outside the
       parts typed at `γ`, which are endable. Whether this statement is kept, restated, or
       removed is an owner decision (it is an internal B18 lemma). -/
    sorry

end BorrowCheck.LLBCA.Call

end
