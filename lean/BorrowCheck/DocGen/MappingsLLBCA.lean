import BorrowCheck.LLBCA.EvalStatement
import BorrowCheck.LLBCA.Subtyping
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
attribute [typst "avdmb"]  Value.deadMutBorrow
attribute [typst "avvml"]  Value.virtualMutLoan
attribute [typst "avfml"]  Value.fakeMutLoan
attribute [typst "avsl"]   Value.shrLoan
attribute [typst "avsb"]   Value.shrBorrow
attribute [typst "avdsb"]  Value.deadShrBorrow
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
attribute [typst "jacopy"]    Copy
attribute [typst "jevalop"]   EvalOp
attribute [typst "jevalrv"]   EvalRv
attribute [typst "jevalstmt"] EvalStmt
attribute [typst "javsubtype"] Subtype
attribute [typst "jforgetv"] Forgettable
attribute [typst "jcompat"]    Compat
attribute [typst "jcompat"]    CompatType
attribute [typst "jalllive"]   Value.AllValidLifetimes
attribute [typst "jalllive"]   Env.AllValidLifetimes
attribute [typst "phas_type"]  HasType
attribute [typst "psubtype_sequence"] subtypeSequence
attribute [typst "psubtyped_val_sequence"] subtypedValSequence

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
attribute [typst "pprefix"]     List.IsPrefix
attribute [typst "lltrue"]      Bool.true
attribute [typst "llfalse"]     Bool.false
attribute [typst "vmoveable"]   Value.isMoveable
attribute [typst "vassignable"] Value.isAssignable
attribute [typst "platest"] latestFuture
end BorrowCheck.LLBCA
