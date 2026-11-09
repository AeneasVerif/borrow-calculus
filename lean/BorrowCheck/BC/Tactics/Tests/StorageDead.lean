/-
  Regression tests of `bc_storage_dead` (the end of the storage of a local,
  `_xk = &mut x; _uk = storage_dead::<'static, 'α, τ>(move _xk);`): in one
  step with the derived rule `wpBlock_storageDead`, also when a lifetime of `τ`
  has ended (made live again for the call), and step by step when the rest of
  the environment is not left unchanged by the end of `α` (a function pointer).
-/
import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

open BorrowCheck.BC.Tactics

namespace TacticStorageDeadTests

crate StorageDead begin
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn g<'x>(y: &'x u32) -> u32 {
    @out = copy *y;
    return;
  }

  fn ex<'static>() -> u32 {
    let x: u32;
    let y: u32;
    let r: &'_1 u32;
    let p: for<'x> fn(&'x u32) -> u32;
    let _x0: &'_x0 mut &'_1 u32;
    let _x1: &'_x1 mut u32;
    let _x2: &'_x2 mut u32;
    let _x3: &'_x3 mut for<'x> fn(&'x u32) -> u32;
    let _u: ();

    x = 5u32;
    r = &x;
    @out = copy *r;
    _x0 = &mut r;
    _u = storage_dead::<'static, '_x0, &'_1 u32>(move _x0);
    _x1 = &mut x;
    _u = storage_dead::<'static, '_x1, u32>(move _x1);
    y = 1u32;
    p = for<'x> g::<'x>;
    _x2 = &mut y;
    _u = storage_dead::<'static, '_x2, u32>(move _x2);
    _x3 = &mut p;
    _u = storage_dead::<'static, '_x3, for<'x> fn(&'x u32) -> u32>(move _x3);
    return;
  }
end

example (ext : StorageDead.Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (StorageDead.decls ext).BorrowChecks := by
  have hD : (StorageDead.decls ext).WellFormed := by bc_wf h_wf
  bc_borrow_checks h
  · bc_run
  · bc_run
    bc_fresh '_1
    bc_step with '_1 '_1
    bc_step
    bc_end '_1
    bc_clean
    -- `r` (whose lifetime `'_1` has ended), `x`, `y` (`p` holds a function
    -- pointer: step by step) and `p`
    bc_run

end TacticStorageDeadTests
