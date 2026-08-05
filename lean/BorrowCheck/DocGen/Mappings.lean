import BorrowCheck.BC.Defs
import BorrowCheck.DocGen.Attr

/-!
# Mapping BC declarations to typst macros

Registers, via the `@[typst "..."]` attribute, the typst macro name that renders each
BC declaration (data constructors, judgement heads, helper functions). The macros
themselves are defined by hand in `lean/documents/helpers.typ`.
-/

namespace BorrowCheck.BC

/-! ### Value constructors -/
attribute [typst "tlit"]       Value.lit
attribute [typst "tpair"]      Value.pair
attribute [typst "tmutb"]      Value.mutBorrow
attribute [typst "tshrb"]      Value.shrBorrow
attribute [typst "tmutl"]      Value.mutLoan
attribute [typst "tshrl"]      Value.shrLoan
attribute [typst "tbox"]       Value.box
attribute [typst "tbot"]       Value.bot

/-! ### Literal types -/
attribute [typst "tbool"]      Literal.Ty.bool
attribute [typst "tu32"]       Literal.Ty.u32
attribute [typst "ti32"]       Literal.Ty.i32
attribute [typst "vtype"]      Literal.Val.toType

/-! ### Capabilities -/
attribute [typst "kmut"]       Capa.mut
attribute [typst "kimmut"]     Capa.immut
attribute [typst "knoshrderef"] Capa.noShrDeref
attribute [typst "kderef"]     Capa.deref

/-! ### Path / place projection elements -/
attribute [typst "pderef"]     PathElem.deref
attribute [typst "ploan"]      PathElem.loan
attribute [typst "pbot"]       PathElem.bot
attribute [typst "pfst"]       PathElem.fst
attribute [typst "psnd"]       PathElem.snd
attribute [typst "pderef"]     Proj.deref
attribute [typst "pfst"]       Proj.fst
attribute [typst "psnd"]       Proj.snd

/-! ### Operands, rvalues, statements -/
attribute [typst "omove"]      Operand.move
attribute [typst "ocopy"]      Operand.copy
attribute [typst "olit"]       Operand.lit
attribute [typst "opair"]      Operand.pair
attribute [typst "rop"]        Rvalue.op
attribute [typst "rmutbrw"]    Rvalue.mutBorrow
attribute [typst "rshrbrw"]    Rvalue.shrBorrow
attribute [typst "rbinop"]     Rvalue.binOp
attribute [typst "runop"]      Rvalue.unOp
attribute [typst "rnew"]       Rvalue.new
attribute [typst "badd"]       BinOp.add
attribute [typst "bsub"]       BinOp.sub
attribute [typst "uneg"]       UnOp.neg
attribute [typst "sassign"]    Statement.assign

/-! ### Judgement heads -/
attribute [typst "jreadty"]    Read
attribute [typst "jenvread"]   EnvRead
attribute [typst "jwritety"]   Write
attribute [typst "jenvwrite"]  EnvWrite
attribute [typst "jcompat"]    Compat
attribute [typst "jssubtype"]  SharedSubtype
attribute [typst "jsubtype"]   Subtype
attribute [typst "jplacety"]   Access
attribute [typst "jplace"]     EnvAccess
attribute [typst "jcopyable"]  Copyable
attribute [typst "jcopy"]      Copy
attribute [typst "jevalop"]    EvalOp
attribute [typst "jevalrv"]    EvalRv
attribute [typst "jevalstmt"]  EvalStmt
attribute [typst "jreorg"]     DirectReorg
attribute [typst "jsubenv"]    EnvSubtype
attribute [typst "jend"]       Value.EndLifetimes
attribute [typst "jend"]       Env.EndLifetimes
attribute [typst "jstrongend"] Value.StrongEndLifetimes
attribute [typst "jstrongend"] Env.StrongEndLifetimes
attribute [typst "jlftle"]     LftLe
attribute [typst "jlftdead"]   LftDead
attribute [typst "jlftlive"]   LftLive
attribute [typst "jlftge"]     LftGe

/-! ### Helper functions appearing in premises -/
attribute [typst "lkill"]      LftCtx.kill
attribute [typst "elookup"]    Env.lookup
attribute [typst "eupdate"]    Env.update
attribute [typst "efindpos"]   Env.findVarPos
attribute [typst "tpath"]      Path.mk
attribute [typst "lconstr"]    LftConstraint.mk
attribute [typst "vmoveable"]  Value.isMoveable
attribute [typst "vassignable"] Value.isAssignable
attribute [typst "vcopyable"]  Value.isCopyable
attribute [typst "jalllive"]   Value.AllLive
attribute [typst "jalllive"]   Env.AllLive
attribute [typst "pfresh"]     LftCtx.fresh
attribute [typst "laddlive"]   LftCtx.addLive
attribute [typst "laddconstraint"] LftCtx.addConstraint
attribute [typst "lremoveconstraint"] LftCtx.removeConstraint
attribute [typst "lkillset"]   LftCtx.killSet
attribute [typst "pisendlftgroup"] IsEndableLftGroup
attribute [typst "pallendable"] AllEndable
attribute [typst "jforgetbc"] Forgettable
attribute [typst "jlftlive"] LftLiveOpt
attribute [typst "jlftmem"] LftMem
attribute [typst "lkillset"] LftCtx.endLifetimes
attribute [typst "lsubst"] LftCtx.substLifetimes
attribute [typst "lsubst"] Value.substLifetimes
attribute [typst "lsubst"] Env.substLifetimes

end BorrowCheck.BC
