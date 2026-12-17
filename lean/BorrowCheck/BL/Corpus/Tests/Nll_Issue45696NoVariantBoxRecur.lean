import BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_c' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_c.WellFormed (decls ext), Fn.impossible_to_call_c.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold _c_1 : C to access _c_1.0
  bcf_unfold _c_1
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_d' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_d.WellFormed (decls ext), Fn.impossible_to_call_d.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold _d_1 : D to access _d_1.0
  bcf_unfold _d_1
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_e' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_e.WellFormed (decls ext), Fn.impossible_to_call_e.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold _e_1 : E, then its field F, to access _e_1.0.0
  bcf_unfold _e_1
  bcf_unfold _e_1
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_f' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_f.WellFormed (decls ext), Fn.impossible_to_call_f.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold _f_1 : F to access _f_1.0
  bcf_unfold _f_1
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_g' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_g.WellFormed (decls ext), Fn.impossible_to_call_g.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold _g_1 : G, then the two H of its tuple field
  bcf_unfold _g_1
  bcf_unfold _g_1
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop of _g_1.0.0.0 ('_d0), promising ⊥(Box<G>)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_step                     -- leave the empty Ok block
    -- the drop of _g_1.0.1.0 ('_d4)
    bcf_drop_glue
    bcf_step
    · -- Ok
      bcf_run
    · -- Panic
      bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_h' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_h.WellFormed (decls ext), Fn.impossible_to_call_h.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold _h_1 : H to access _h_1.0
  bcf_unfold _h_1
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_i' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_i.WellFormed (decls ext), Fn.impossible_to_call_i.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impossible_to_call_j' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_j.WellFormed (decls ext), Fn.impossible_to_call_j.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); _0 = ();
  bcf_step
  bcf_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur
