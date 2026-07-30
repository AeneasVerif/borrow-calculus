import BorrowCheck.LLBCA.EvalStatement
import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.DocGen.Attr

/-!
# Mapping LLBC^α declarations to typst macros

Registers the typst macro that renders each LLBC^α declaration. Judgement heads and value
forms whose *rendered shape* coincides with a BC one reuse the BC macro (e.g. `Read` renders
as `jreadty`, a tuple as `tpair`, a box as `tbox`). LLBC^α-specific forms — the loan-tagged
values and the `ToBC`/place-evaluation judgements — get their own macros, defined by hand in
`lean/documents/helpers.typ`.
-/

namespace BorrowCheck.LLBCA

/-! ### Value constructors -/
attribute [typst "avlit"]  Value.lit
attribute [typst "tpair"]  Value.pair
attribute [typst "avml"]   Value.mutLoan
attribute [typst "avmb"]   Value.mutBorrow
attribute [typst "avvml"]  Value.virtualMutLoan
attribute [typst "avsl"]   Value.shrLoan
attribute [typst "avsb"]   Value.shrBorrow
attribute [typst "tbox"]   Value.box
attribute [typst "avbot"]  Value.bot

/-! ### Concrete literal values -/
attribute [typst "lvbool"] BorrowCheck.BC.Literal.Val.bool
attribute [typst "lvu32"]  BorrowCheck.BC.Literal.Val.u32
attribute [typst "lvi32"]  BorrowCheck.BC.Literal.Val.i32

/-! ### Capabilities -/
attribute [typst "kmut"]      Capa.mut
attribute [typst "kimmut"]    Capa.immut
attribute [typst "knoshrderef"] Capa.noShrDeref
attribute [typst "kderef"]    Capa.deref

/-! ### Judgement heads (reuse BC macros where the shape matches) -/
attribute [typst "jreadty"]   Read
attribute [typst "jenvread"]  EnvRead
attribute [typst "jwritety"]  Write
attribute [typst "jenvwrite"] EnvWrite
attribute [typst "jplaceval"] PlaceEval
attribute [typst "jplace"]    Place
attribute [typst "jtobc"]     ToBC
attribute [typst "jshared_type"] SharedSubtypeVT
attribute [typst "jeqssubtype"] EqSharedSubtype
attribute [typst "jcopyable"] Copyable
attribute [typst "jacopy"]    Copy
attribute [typst "jevalop"]   EvalOp
attribute [typst "jevalrv"]   EvalRv
attribute [typst "jevalstmt"] EvalStmt
attribute [typst "jreorg"]    DirectReorg
attribute [typst "jreorgend"] DirectReorgEnd
attribute [typst "jreorgend"] ReorgEnd
attribute [typst "jsubenv"]   EnvSubtype
attribute [typst "jend"]      Value.EndLifetimes
attribute [typst "jend"]      Env.EndLifetimes
attribute [typst "javsubtype"] Subtype
attribute [typst "jpartialsubv"] PartialSubtype
attribute [typst "jpartialforgetv"] PartialForgettable
attribute [typst "jforgetv"] Forgettable
attribute [typst "jcompat"]    Compat
attribute [typst "jalllive"]   Value.AllLive
attribute [typst "jalllive"]   Env.AllLive
attribute [typst "phas_type"]  HasType
attribute [typst "jpartialhastype"] PartialHasType
attribute [typst "pending_has_type"] EndingHasType

/-! ### Helper functions appearing in premises -/
attribute [typst "elookup"]     Env.lookup
attribute [typst "eupdate"]     Env.update
attribute [typst "epushanon"]   Env.pushAnon
attribute [typst "econsanon"]   Env.consAnon
attribute [typst "efindpos"]    Env.findVarPos
attribute [typst "efresh"]      Env.FreshLoan
attribute [typst "loansOf"]     Value.loanSet
attribute [typst "loansOf"]     Env.loanSet
attribute [typst "fsetunion"]   Union.union
attribute [typst "fsetinsert"]  Insert.insert
attribute [typst "vmoveable"]   Value.isMoveable
attribute [typst "vassignable"] Value.isAssignable
attribute [typst "pretgtfixed"] RetargetFixedLft
attribute [typst "pnolft"]      Value.noLifetimeFor
attribute [typst "pnolft"]      Env.noLifetimeFor

end BorrowCheck.LLBCA
