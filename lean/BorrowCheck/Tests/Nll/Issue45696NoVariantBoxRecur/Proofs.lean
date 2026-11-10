import BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_c' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_c.WellFormed (decls ext), Fn.impossible_to_call_c.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold _c_1 : C to access _c_1.0
  bc_unfold _c_1
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_d' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_d.WellFormed (decls ext), Fn.impossible_to_call_d.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold _d_1 : D to access _d_1.0
  bc_unfold _d_1
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_e' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_e.WellFormed (decls ext), Fn.impossible_to_call_e.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold _e_1 : E, then its field F, to access _e_1.0.0
  bc_unfold _e_1
  bc_unfold _e_1
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_f' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_f.WellFormed (decls ext), Fn.impossible_to_call_f.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold _f_1 : F to access _f_1.0
  bc_unfold _f_1
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_g' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_g.WellFormed (decls ext), Fn.impossible_to_call_g.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold _g_1 : G, then the two H of its tuple field
  bc_unfold _g_1
  bc_unfold _g_1
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop of _g_1.0.0.0 ('_d0), promising ⊥(Box<G>)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_step                     -- leave the empty Ok block
    -- the drop of _g_1.0.1.0 ('_d4)
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_h' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_h.WellFormed (decls ext), Fn.impossible_to_call_h.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold _h_1 : H to access _h_1.0
  bc_unfold _h_1
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_i' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_i.WellFormed (decls ext), Fn.impossible_to_call_i.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impossible_to_call_j' (ext : Externals) :
    ∀ hwf : Fn.impossible_to_call_j.WellFormed (decls ext), Fn.impossible_to_call_j.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); _0 = ();
  bc_step
  bc_step
  -- the drop: _d0 = &mut … ('_d0), promising ⊥(τ)
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_impossible_to_call_c' ext, borrowChecks_impossible_to_call_d' ext, borrowChecks_impossible_to_call_e' ext, borrowChecks_impossible_to_call_f' ext, borrowChecks_impossible_to_call_g' ext, borrowChecks_impossible_to_call_h' ext, borrowChecks_impossible_to_call_i' ext, borrowChecks_impossible_to_call_j' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur
