/-
  Regression tests of `bc_drop_glue` (the drop of a place,
  `_dk = &mut p; _rk = drop_glue::<'static, 'α, τ>(move _dk);`): in one step
  with the derived rule `wpBlock_dropGlue`, for a local, a field and a field
  through a box, and step by step when the rest of the environment is not left
  unchanged by the end of `α` (a function pointer).
-/
import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

open BorrowCheck.BC.Tactics

namespace TacticDropGlueTests

crate DropGlue begin
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  fn g<'x>(y: &'x u32) -> u32 {
    @out = copy *y;
    return;
  }

  fn ex<'static>() -> Result<()> {
    let _0: ();
    let y: Box<u32>;
    let _1: Box<u32>;
    let x: (u32, Box<u32>);
    let _2: Box<u32>;
    let _3: (Box<u32>, u32);
    let b: Box<(Box<u32>, u32)>;
    let z: Box<u32>;
    let p: for<'x> fn(&'x u32) -> u32;
    let _d0: &'_d0 mut Box<u32>;
    let _d1: &'_d1 mut Box<u32>;
    let _d2: &'_d2 mut Box<u32>;
    let _d3: &'_d3 mut Box<u32>;
    let _r: Result<()>;

    _0 = ();
    y = Box::new(1u32);
    _1 = Box::new(2u32);
    x = (3u32, move _1);
    _2 = Box::new(4u32);
    _3 = (move _2, 5u32);
    b = Box::new(move _3);
    _d0 = &mut y;
    _r = drop_glue::<'static, '_d0, Box<u32>>(move _d0);
    match _r {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _d1 = &mut x.1;
    _r = drop_glue::<'static, '_d1, Box<u32>>(move _d1);
    match _r {
      Result::Ok => {
      },
      Result::Panic => {
        abort;
      },
    }
    _d2 = &mut (*b).0;
    _r = drop_glue::<'static, '_d2, Box<u32>>(move _d2);
    match _r {
      Result::Ok => {
      },
      Result::Panic => {
        abort;
      },
    }
    z = Box::new(6u32);
    p = for<'x> g::<'x>;
    _d3 = &mut z;
    _r = drop_glue::<'static, '_d3, Box<u32>>(move _d3);
    match _r {
      Result::Ok => {
      },
      Result::Panic => {
        abort;
      },
    }
    @out = Result::<()>::Ok(move _0);
    return;
  }
end

example (ext : DropGlue.Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (DropGlue.decls ext).BorrowChecks := by
  have hD : (DropGlue.decls ext).WellFormed := by bc_wf h_wf
  bc_borrow_checks h
  · bc_run
  · bc_run
    -- the drop of the local `y`
    bc_drop_glue
    bc_step
    · bc_run
      -- the drop of the field `x.1`
      bc_drop_glue
      bc_run
      -- the drop of the field `(*b).0`, through a box
      bc_drop_glue
      bc_run
      -- the drop of `z` (`p` holds a function pointer: step by step)
      bc_drop_glue
      bc_run
    · bc_run

end TacticDropGlueTests
