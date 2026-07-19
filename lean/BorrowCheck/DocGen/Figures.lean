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
attribute [docRule "MutableSharedBorrow"]  Compat.mutShrBorrow
attribute [docRule "SharedBorrow"]         Compat.shrBorrow
attribute [docRule "Box"]                  Compat.box
attribute [docRule "MutableLoan"]          Compat.mutLoan
attribute [docRule "SharedLoan"]           Compat.shrLoan
attribute [docRule "Bot"]                  Compat.bot

/-! ### Shared subtyping rules -/
attribute [docRule "Refl"]                   SharedSubtype.refl
attribute [docRule "MutableBorrow"]          SharedSubtype.mutBorrow
attribute [docRule "MutableToSharedBorrow"]  SharedSubtype.mutToShrBorrow
attribute [docRule "SharedBorrow"]           SharedSubtype.shrBorrow
attribute [docRule "MutableLoan"]            SharedSubtype.mutLoan
attribute [docRule "SharedLoan"]             SharedSubtype.shrLoan
attribute [docRule "SharedToMutableLoan"]    SharedSubtype.shrToMutLoan
attribute [docRule "Box"]                    SharedSubtype.box
attribute [docRule "Tuple"]                  SharedSubtype.pair
attribute [docRule "Literal-Bot"]            SharedSubtype.litBot
attribute [docRule "MutableBorrow-Bot"]      SharedSubtype.mutBorrowBot
attribute [docRule "SharedBorrow-Bot"]       SharedSubtype.shrBorrowBot
attribute [docRule "Bot-Bot"]                SharedSubtype.botBot
attribute [docRule "MutableLoan-Dead-Left"]  SharedSubtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Left"]        SharedSubtype.shrLoanLeft
attribute [docRule "MutableLoan-Right"]      SharedSubtype.mutLoanRight
attribute [docRule "SharedLoan-Dead-Right"]  SharedSubtype.shrLoanDeadRight

/-! ### Subtyping rules -/
attribute [docRule "Refl"]                   Subtype.refl
attribute [docRule "MutableBorrow"]          Subtype.mutBorrow
attribute [docRule "MutableToSharedBorrow"]  Subtype.mutToShrBorrow
attribute [docRule "SharedBorrow"]           Subtype.shrBorrow
attribute [docRule "MutableLoan"]            Subtype.mutLoan
attribute [docRule "SharedLoan"]             Subtype.shrLoan
attribute [docRule "Box"]                    Subtype.box
attribute [docRule "Tuple"]                  Subtype.pair
attribute [docRule "Literal-Bot"]            Subtype.litBot
attribute [docRule "MutableBorrow-Bot"]      Subtype.mutBorrowBot
attribute [docRule "SharedBorrow-Bot"]       Subtype.shrBorrowBot
attribute [docRule "Bot-Bot"]                Subtype.botBot
attribute [docRule "MutableLoan-Dead-Left"]  Subtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Dead-Left"]   Subtype.shrLoanDeadLeft
attribute [docRule "MutableLoan-Right"]      Subtype.mutLoanRight
attribute [docRule "SharedLoan-Right"]       Subtype.shrLoanRight

/-! ### Place projection / place evaluation rules -/
attribute [docRule "Base"]                 Access.base
attribute [docRule "Deref-Box"]            Access.derefBox
attribute [docRule "Deref-MutableBorrow"]  Access.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"]   Access.derefSharedBorrow
attribute [docRule "Enter-SharedLoan"]     Access.enterSharedLoan
attribute [docRule "Select-SharedBorrow"]  Access.selectSharedBorrow
attribute [docRule "Select-SharedLoan"]    Access.selectSharedLoan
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
attribute [docRule "SharedBorrow-Loaned"]  EvalRv.shrBorrowLoaned
attribute [docRule "BoolNeg"]              EvalRv.boolNeg
attribute [docRule "U32Add"]               EvalRv.u32Add
attribute [docRule "New"]                  EvalRv.new

attribute [docRule "Assign"] EvalStmt.assign

end BorrowCheck.BC
