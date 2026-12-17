import BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Typing.AdequacyGenI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · -- create: @out = Invariant(0)
    bcf_run
  · -- choose: value = create::<'c>(), for a fresh lifetime 'c:
    -- value holds Invariant<'c>
    bcf_fresh 'c
    bcf_step
    -- if choice, with the join of the document: the frozen lifetimes 'a and 'b
    -- only; value ↦ ⊥, @out ↦ Result<Invariant<'a>, Invariant<'b>>
    bcf_join { value : ⊥(Invariant<'a>), @out : Result<Invariant<'a>, Invariant<'b>> }
    · -- @out = Ok(move value): the field Invariant<'c> must become Invariant<'a>,
      -- and Invariant is invariant in its lifetime: we add 'c ≤ 'a and 'a ≤ 'c,
      -- and fuse 'c with 'a (Reorg-CollapseLifetimes); at the join, Ok(Invariant<'a>)
      -- is a subtype of Result<Invariant<'a>, Invariant<'b>> (Subtype-Cons-Adt)
      bcf_step
      bcf_constraint 'c 'a
      bcf_constraint 'a 'c
      bcf_collapse 'c 'a
      bcf_step
    · -- @out = Err(move value): similarly, 'c is fused with 'b; at the join,
      -- value : ⊥(Invariant<'b>) becomes ⊥(Invariant<'a>) (Subtype-Bot)
      bcf_step
      bcf_constraint 'c 'b
      bcf_constraint 'b 'c
      bcf_collapse 'c 'b
      bcf_step
    · -- after the join, evaluated once: return
      bcf_run


/-- `choose<'a, 'b>(choice)` is safe from its first frame (fresh live atoms for `'a`, `'b`), and ends by a `return`
    with a value of its output type: `bc_sound_frag_entryT_closed`. -/
theorem safe {c : Bool} {S_e : BorrowCheck.PL.State}
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩
      (BorrowCheck.BL.callVars Fn.choose ⟨some, BorrowCheck.BC.Ty.var⟩ [.lit (.bool c)]).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.choose.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.choose.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ f_d v, decls.HasFunDecl "choose" f_d ∧
          BorrowCheck.PL.EvalOp decls S' (.move BorrowCheck.BC.outPlace) v ∧
          BorrowCheck.BL.AdequacyI.OutVal decls (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) [])) v := by
  have hf : decls.HasFunDecl "choose" Fn.choose := rfl
  refine BorrowCheck.BL.AdequacyI.bc_sound_frag_entryT_closed decls frag_borrowChecks'
    (.init (wellFormed'.funDecl hf) hf rfl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (BorrowCheck.BL.AdequacyI.substParams_tyVars_nil rfl _).symm rfl (fun k h₁ _ => ?_) h
      (BorrowCheck.BC.Block.subst_id _).symm)
  obtain rfl : k = 0 := by simpa using h₁
  rw [BorrowCheck.BC.Ty.subst_id]
  exact .lit (.inl rfl)

/-- `create<'a>()` is safe from its first frame, and ends by a `return` with a value of its output type. -/
theorem safe_create {S_e : BorrowCheck.PL.State}
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.callVars Fn.create ⟨some, BorrowCheck.BC.Ty.var⟩ []).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.create.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.create.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ f_d v, decls.HasFunDecl "create" f_d ∧
          BorrowCheck.PL.EvalOp decls S' (.move BorrowCheck.BC.outPlace) v ∧
          BorrowCheck.BL.AdequacyI.OutVal decls (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) [])) v := by
  have hf : decls.HasFunDecl "create" Fn.create := rfl
  exact BorrowCheck.BL.AdequacyI.bc_sound_frag_entryT_closed decls frag_borrowChecks'
    (.init (wellFormed'.funDecl hf) hf rfl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (BorrowCheck.BL.AdequacyI.substParams_tyVars_nil rfl _).symm rfl (fun k h₁ _ => by simp at h₁) h
      (BorrowCheck.BC.Block.subst_id _).symm)

end BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin
