import BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping

open BorrowCheck.BC.Tactics

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
theorem borrowChecks_variant_to_span' :
    ∀ hwf : Fn.variant_to_span.WellFormed decls, Fn.variant_to_span.BorrowChecks decls hwf := by
  bc_function
  bc_step                       -- _0 = ()
  -- unfold the struct `variant` into its constructor (Reorg-Subtype,
  -- Subtype-Adt-Struct) so that its field can be accessed
  refine BorrowCheck.BC.Tactics.wpBlock_directReorg
    (Ω' := ⟨[("_span_2", .bot (.adt "Span" [] [])), ("_0", .tuple []),
      ("variant", .cons "Spanned" 0 [.adt "VariantKind" [] []]
        [.adt "VariantKind" [] [], .adt "Span" [] []]),
      (BorrowCheck.BC.outVar, .bot (.adt "Result" [] [.tuple []]))]⟩)
    (BorrowCheck.BC.DirectReorg.subtype rfl ?_ ?_) ?_
  · bc_solve
  · bc_solve
  bc_run                        -- _span_2 = copy variant.1; return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecks decls hwf := by
  bc_function
  bc_run

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using borrowChecks_variant_to_span', borrowChecks_main'

end BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping
