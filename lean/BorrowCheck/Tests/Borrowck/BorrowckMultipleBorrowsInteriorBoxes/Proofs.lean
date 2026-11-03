import BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes

open BorrowCheck.BC.Tactics

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
theorem borrowChecks_test' :
    ∀ hwf : Fn.test.WellFormed decls, Fn.test.BorrowChecks decls hwf := by
  bc_function
  -- _0 = ()
  bc_step
  -- unfold the struct *f into its constructor (Reorg-Subtype, Subtype-Adt-Struct)
  refine wpBlock_directReorg (Ω' := ⟨[
    ("right_5", .bot (.mutBorrow (some (.free ⟨"_6"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] [])))),
    ("left_4", .bot (.mutBorrow (some (.free ⟨"_5"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] [])))),
    ("right_3", .bot (.mutBorrow (some (.free ⟨"_4"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] [])))),
    ("left_2", .bot (.mutBorrow (some (.free ⟨"_3"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] [])))),
    ("_0", .tuple []),
    ("f", .mutBorrow (some (.free ⟨"_s0"⟩)) (.adt "Foo" [] [])
      (.cons "Foo" 0 [] [.adt "Option" [] [.box (.adt "Foo" [] [])],
        .adt "Option" [] [.box (.adt "Foo" [] [])]])),
    ("@out", .bot (.adt "Result" [] [.tuple []]))]⟩)
    (BorrowCheck.BC.DirectReorg.subtype rfl ?_ ?_) ?_
  · bc_solve
  · bc_solve
  -- match (*f).0, joined: f ↦ &'_s0 mut Foo
  bc_join { f : &'_s0 mut Foo }
  · bc_step                     -- None: end of the branch: rejoin
  · -- Some: match (*f).1
    bc_step
    · -- None: end of the branch
      bc_step
      bc_step                   -- end of the branch: rejoin
    · -- Some: left_2 = &mut (*f).0.0, with loan and borrow lifetime 'a
      bc_fresh 'a
      bc_step with 'a 'a
      -- right_3 = &mut (*f).1.0, with loan and borrow lifetime 'b
      bc_fresh 'b
      bc_step with 'b 'b
      -- unfold the struct **left_2 into its constructor (Reorg-Subtype,
      -- Subtype-Adt-Struct)
      refine wpBlock_directReorg (Ω' := ⟨[
        ("right_5", .bot (.mutBorrow (some (.free ⟨"_6"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] [])))),
        ("left_4", .bot (.mutBorrow (some (.free ⟨"_5"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] [])))),
        ("right_3", .mutBorrow (some (.free ⟨"b"⟩)) (.box (.adt "Foo" [] [])) (.box (.adt "Foo" [] []))),
        ("left_2", .mutBorrow (some (.free ⟨"a"⟩)) (.box (.adt "Foo" [] []))
          (.box (.cons "Foo" 0 [] [.adt "Option" [] [.box (.adt "Foo" [] [])],
            .adt "Option" [] [.box (.adt "Foo" [] [])]]))),
        ("_0", .tuple []),
        ("f", .mutBorrow (some (.free ⟨"_s0"⟩)) (.adt "Foo" [] [])
          (.cons "Foo" 0 []
            [.cons "Option" 1 [.box (.adt "Foo" [] [])] [.mutLoan (some (.free ⟨"a"⟩)) (.box (.adt "Foo" [] []))],
             .cons "Option" 1 [.box (.adt "Foo" [] [])] [.mutLoan (some (.free ⟨"b"⟩)) (.box (.adt "Foo" [] []))]])),
        ("@out", .bot (.adt "Result" [] [.tuple []]))]⟩)
        (BorrowCheck.BC.DirectReorg.subtype rfl ?_ ?_) ?_
      · bc_solve
      · bc_solve
      -- match (**left_2).0, joined: left_2 ↦ &'a mut Box<Foo>, 'a 'b live
      bc_join with 'a 'b { left_2 : &'a mut Box<Foo> }
      · bc_step                 -- None: end of the branch: rejoin
      · -- Some: match (**left_2).1
        bc_step
        · -- None: end of the branch
          bc_step
          bc_step               -- end of the branch: rejoin
        · -- Some: left_4 = &mut (**left_2).0.0, with loan and borrow lifetime 'c
          bc_fresh 'c
          bc_step with 'c 'c
          -- right_5 = &mut (**left_2).1.0, with loan and borrow lifetime 'd
          bc_fresh 'd
          bc_step with 'd 'd
          -- end 'c 'd then 'a 'b, panic
          bc_end 'c 'd
          bc_clean
          bc_end 'a 'b
          bc_clean
          bc_run
      · -- after the match: end 'a 'b, panic
        bc_end 'a 'b
        bc_clean
        bc_run
  · -- after the match: panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecks decls hwf := by
  bc_function
  bc_run

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using borrowChecks_test', borrowChecks_main'

end BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes
