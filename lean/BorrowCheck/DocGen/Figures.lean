import BorrowCheck.BC.Defs
import BorrowCheck.DocGen.Attr

/-!
# Rule-name and ordering overrides for the generated figures

Each `@[docRule "..."]` gives a constructor its exact rule-name suffix (the figure prefix
from `@[rules ...]` is prepended). The registration order below also fixes the order in
which the rules appear in each figure, so the generated `bc.typ` matches the hand-written
`doc/BC/*.typ` figures as closely as possible.
-/

namespace BorrowCheck.BC

/-! ### Lifetime constraint / dead lifetime rules -/
attribute [docRule "Refl"]    LftLe.refl
attribute [docRule "Assum"]   LftLe.assum
attribute [docRule "Trans"]   LftLe.trans
attribute [docRule "Dead-Le"] LftLe.deadLe

attribute [docRule "Dead"]    LftDead.mem
attribute [docRule "Le-Dead"] LftDead.leDead

/-! ### Path read rules -/
attribute [docRule "Empty"]         Read.base
attribute [docRule "DerefBox"]      Read.derefBox
attribute [docRule "MutableBorrow"] Read.derefMutBorrow
attribute [docRule "MutableLoan"]   Read.mutLoan
attribute [docRule "SharedBorrow"]  Read.derefShrBorrow
attribute [docRule "SharedLoan"]    Read.shrLoan
attribute [docRule "FieldFst"]      Read.fieldFst
attribute [docRule "FieldSnd"]      Read.fieldSnd

attribute [docRule "Base"] EnvRead.base

/-! ### Path write rules -/
attribute [docRule "Empty"]         Write.base
attribute [docRule "DerefBox"]      Write.derefBox
attribute [docRule "MutableBorrow"] Write.derefMutBorrow
attribute [docRule "MutableLoan"]   Write.mutLoan
attribute [docRule "SharedBorrow"]  Write.derefShrBorrow
attribute [docRule "SharedLoan"]    Write.shrLoan
attribute [docRule "FieldFst"]      Write.fieldFst
attribute [docRule "FieldSnd"]      Write.fieldSnd

attribute [docRule "Base"] EnvWrite.base

/-! ### Compatibility rules -/
attribute [docRule "Refl"]                 Compat.refl
attribute [docRule "Symm"]                 Compat.symm
attribute [docRule "Tuple"]                Compat.pair
attribute [docRule "MutableBorrow"]        Compat.mutBorrow
attribute [docRule "SharedBorrow"]         Compat.shrBorrow
attribute [docRule "Box"]                  Compat.box
attribute [docRule "MutableLoan"]          Compat.mutLoan
attribute [docRule "SharedLoan"]           Compat.shrLoan
attribute [docRule "Bot"]                  Compat.bot

/-! ### Shared subtyping rules -/
attribute [docRule "Refl"]                   SharedSubtype.refl
attribute [docRule "MutableBorrow"]          SharedSubtype.mutBorrow
attribute [docRule "SharedBorrow"]           SharedSubtype.shrBorrow
attribute [docRule "MutableLoan"]            SharedSubtype.mutLoan
attribute [docRule "SharedLoan"]             SharedSubtype.shrLoan
attribute [docRule "Box"]                    SharedSubtype.box
attribute [docRule "Tuple"]                  SharedSubtype.pair
attribute [docRule "Bot"]                    SharedSubtype.bot
attribute [docRule "MutableBorrow-Dead-Right"] SharedSubtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SharedSubtype.shrBorrowDeadRight
attribute [docRule "MutableLoan-Dead-Left"]  SharedSubtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Left"]        SharedSubtype.shrLoanLeft
attribute [docRule "MutableLoan-Right"]      SharedSubtype.mutLoanRight
attribute [docRule "SharedLoan-Dead-Right"]  SharedSubtype.shrLoanDeadRight

/-! ### Subtyping rules -/
attribute [docRule "Refl"]                   Subtype.refl
attribute [docRule "MutableBorrow"]          Subtype.mutBorrow
attribute [docRule "SharedBorrow"]           Subtype.shrBorrow
attribute [docRule "MutableLoan"]            Subtype.mutLoan
attribute [docRule "SharedLoan"]             Subtype.shrLoan
attribute [docRule "Box"]                    Subtype.box
attribute [docRule "Tuple"]                  Subtype.pair
attribute [docRule "Bot"]                    Subtype.bot
attribute [docRule "MutableBorrow-Dead-Right"] Subtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] Subtype.shrBorrowDeadRight
attribute [docRule "MutableLoan-Dead-Left"]  Subtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Dead-Left"]   Subtype.shrLoanDeadLeft
attribute [docRule "MutableLoan-Right"]      Subtype.mutLoanRight
attribute [docRule "MutableLoan-Same"]          Subtype.mutLoanSame
attribute [docRule "SharedLoan-Right"]          Subtype.shrLoanRight

/-! ### Forgettable rules -/
attribute [docRule "Box"]                Forgettable.box
attribute [docRule "Tuple"]              Forgettable.pair
attribute [docRule "Literal"]            Forgettable.lit
attribute [docRule "MutableBorrow"]      Forgettable.mutBorrow
attribute [docRule "SharedBorrow"]       Forgettable.shrBorrow
attribute [docRule "MutableLoan"]        Forgettable.mutLoan
attribute [docRule "SharedLoan"]         Forgettable.shrLoan
attribute [docRule "Bot"]                Forgettable.bot

/-! ### Place projection / place evaluation rules -/
attribute [docRule "Base"]                 Access.base
attribute [docRule "Deref-Box"]            Access.derefBox
attribute [docRule "Deref-MutableBorrow"]  Access.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"]   Access.derefSharedBorrow
attribute [docRule "Enter-MutableLoan"]    Access.enterMutableLoan
attribute [docRule "Enter-SharedLoan"]     Access.enterSharedLoan
attribute [docRule "Field-Fst"]            Access.fieldFst
attribute [docRule "Field-Snd"]            Access.fieldSnd

attribute [docRule "Base"] EnvAccess.base

/-! ### Copyable types / copy rules -/
attribute [docRule "Literal"]      Copyable.lit
attribute [docRule "SharedBorrow"] Copyable.shrBorrow
attribute [docRule "Tuple"]        Copyable.pair
attribute [docRule "Loan"]         Copyable.shrLoan

attribute [docRule "Literal"]      Copy.lit
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"]        Copy.pair
attribute [docRule "SharedLoan"]   Copy.shrLoan

/-! ### Operand / rvalue / statement evaluation rules -/
attribute [docRule "Move"]     EvalOp.move
attribute [docRule "Copy"]     EvalOp.copy
attribute [docRule "Literal"]  EvalOp.lit
attribute [docRule "Tuple"]    EvalOp.pair

attribute [docRule "Op"]                   EvalRv.op
attribute [docRule "MutableBorrow"]        EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"]   EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"]  EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"]    EvalRv.shrBorrowLoan
attribute [docRule "BoolNeg"]              EvalRv.boolNeg
attribute [docRule "U32Add"]               EvalRv.u32Add
attribute [docRule "New"]                  EvalRv.new

attribute [docRule "Assign"] EvalStmt.assign

/-! ### Lifetime-ending rules -/
attribute [rules "BC lifetime-ending rules", "End"] Value.EndLifetimes
attribute [docRule "Literal"]           Value.EndLifetimes
attribute [docRule "Pair"]              Value.EndLifetimes
attribute [docRule "MutBorrow-Dead"]    Value.EndLifetimes
attribute [docRule "MutBorrow-Live"]    Value.EndLifetimes
attribute [docRule "SharedBorrow-Dead"] Value.EndLifetimes
attribute [docRule "SharedBorrow-Live"] Value.EndLifetimes
attribute [docRule "MutLoan-Dead"]      Value.EndLifetimes
attribute [docRule "MutLoan-Live"]      Value.EndLifetimes
attribute [docRule "SharedLoan-Dead"]   Value.EndLifetimes
attribute [docRule "SharedLoan-Live"]   Value.EndLifetimes
attribute [docRule "Box"]               Value.EndLifetimes
attribute [docRule "Bottom"]            Value.EndLifetimes

/-! ### Strong lifetime-ending rules -/
/- The reference also has `End-Cons` and `StrongEnd-Cons`; Lean's current BC
   `Value` subset has no constructor form, so those rules are reference-only. -/
attribute [docRule "Literal"]             Value.StrongEndLifetimes.lit
attribute [docRule "Pair"]                Value.StrongEndLifetimes.pair
attribute [docRule "Box"]                 Value.StrongEndLifetimes.box
attribute [docRule "MutBorrow-Dead"]      Value.StrongEndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"]      Value.StrongEndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"]   Value.StrongEndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"]   Value.StrongEndLifetimes.shrBorrowLive
attribute [docRule "MutLoan-Dead"]        Value.StrongEndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"]        Value.StrongEndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"]     Value.StrongEndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"]     Value.StrongEndLifetimes.shrLoanLive
attribute [docRule "Bottom"]              Value.StrongEndLifetimes.bot

/-! ### Reorganization rules -/
attribute [docRule "Subtype"]         DirectReorg.subtype
attribute [docRule "FreshLifetime"]   DirectReorg.freshLifetime
attribute [docRule "AddConstraint"]   DirectReorg.addConstraint
attribute [docRule "SubstLifetimes"]  DirectReorg.substLifetimes
attribute [docRule "EndLifetimes"]    DirectReorg.endLifetimes

end BorrowCheck.BC
