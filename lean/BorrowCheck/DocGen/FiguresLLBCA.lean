import BorrowCheck.LLBCA.EvalStatement
import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.DocGen.Attr

/-!
# Rule / figure annotations for the LLBC^α judgements

Applies the doc-generation attributes (`@[rules ...]`, `@[rules_ext ...]`, `@[docRule ...]`)
to the LLBC^α judgements *externally*, so the LLBC^α mechanization itself stays free of any
dependency on `DocGen`. Only the proof-free definition modules are imported.

Rule order within each figure follows the hand-written `doc/Proofs/llbca.typ`.
-/

namespace BorrowCheck.LLBCA

/-! ### Path read rules (`EnvRead` merged in as `Read-Base`) -/
attribute [rules "Path read rules", "Read"] Read
attribute [rules_ext Read "Read"] EnvRead
attribute [docRule "Base"]          EnvRead.base
attribute [docRule "Empty"]         Read.base
attribute [docRule "DerefBox"]      Read.derefBox
attribute [docRule "MutableBorrow"] Read.derefMutBorrow
attribute [docRule "VirtualMutableLoan"] Read.virtualMutLoan
attribute [docRule "VirtualBottom"] Read.bot
attribute [docRule "SharedLoan"]    Read.shrLoan
attribute [docRule "FieldFst"]      Read.fieldFst
attribute [docRule "FieldSnd"]      Read.fieldSnd

/-! ### Path write rules (`EnvWrite` merged in) -/
attribute [rules "Path write rules", "Write"] Write
attribute [rules_ext Write "Write"] EnvWrite
attribute [docRule "Base"]          EnvWrite.base
attribute [docRule "Empty"]         Write.base
attribute [docRule "DerefBox"]      Write.derefBox
attribute [docRule "MutableBorrow"] Write.derefMutBorrow
attribute [docRule "VirtualMutableLoan"] Write.virtualMutLoan
attribute [docRule "VirtualBottom"] Write.bot
attribute [docRule "SharedLoan"]    Write.shrLoan
attribute [docRule "FieldFst"]      Write.fieldFst
attribute [docRule "FieldSnd"]      Write.fieldSnd

/-! ### Place evaluation rules (`Place` merged in as `Place-Base`) -/
attribute [rules "Place evaluation rules", "PlaceProj"] PlaceEval
attribute [rules_ext PlaceEval "Place"] Place
attribute [docRule "Base"]                 Place.base
attribute [docRule "Base"]                 PlaceEval.base
attribute [docRule "Deref-Box"]            PlaceEval.derefBox
attribute [docRule "Deref-MutableBorrow"]  PlaceEval.derefMutBorrow
attribute [docRule "Deref-MutableBorrow-DerefCapa"]
  PlaceEval.derefMutBorrowDerefCapa
attribute [docRule "Deref-SharedBorrow"]   PlaceEval.derefShrBorrow
attribute [docRule "Enter-SharedLoan"]     PlaceEval.enterSharedLoan
attribute [docRule "Enter-VirtualMutableLoan"] PlaceEval.enterVirtualMutLoan
attribute [docRule "Enter-VirtualBottom"]  PlaceEval.enterVirtualBottom
attribute [docRule "Field-Fst"]            PlaceEval.fieldFst
attribute [docRule "Field-Snd"]            PlaceEval.fieldSnd

/-! ### Conversion from LLBC^α to BC -/
attribute [rules "Conversion to BC", "ToBc"] ToBC
attribute [docRule "Literal"]       ToBC.lit
attribute [docRule "Tuple"]         ToBC.pair
attribute [docRule "MutLoan"]       ToBC.mutLoan
attribute [docRule "MutBorrow"]     ToBC.mutBorrow
attribute [docRule "VirtualMutLoan"] ToBC.virtualMutLoan
attribute [docRule "SharedLoan"]    ToBC.shrLoan
attribute [docRule "SharedBorrow"]  ToBC.shrBorrow
attribute [docRule "Box"]           ToBC.box
attribute [docRule "Bottom"]        ToBC.bot

/-! ### Explicit LLBC^α value subtyping -/
attribute [docRule "Refl"]             Subtype.refl
attribute [docRule "MutableBorrow"]    Subtype.mutBorrow
attribute [docRule "SharedBorrow"]     Subtype.shrBorrow
attribute [docRule "MutableLoan"]      Subtype.mutLoan
attribute [docRule "VirtualMutableLoan"] Subtype.virtualMutLoan
attribute [docRule "SharedLoan"]       Subtype.shrLoan
attribute [docRule "Box"]              Subtype.box
attribute [docRule "Tuple"]            Subtype.pair
attribute [docRule "Bot"]              Subtype.bot
attribute [docRule "Bot-Bot-Empty"]    Subtype.botBotEmpty
attribute [docRule "Bot-Bot-Same-Value"] Subtype.botBotSameValue
attribute [docRule "Bot-Bot-Value"]    Subtype.botBotValue
attribute [docRule "MutableLoan-Right"] Subtype.mutLoanRight
attribute [docRule "SharedLoan-Right"]  Subtype.shrLoanRight

/-! ### Direct shared subtyping from LLBC^α values to BC types -/
attribute [rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype"] SharedSubtypeVT
attribute [docRule "Literal"]                    SharedSubtypeVT.lit
attribute [docRule "MutableBorrow"]              SharedSubtypeVT.mutBorrow
attribute [docRule "SharedBorrow"]               SharedSubtypeVT.shrBorrow
attribute [docRule "MutableLoan"]                SharedSubtypeVT.mutLoan
attribute [docRule "VirtualMutableLoan"]         SharedSubtypeVT.virtualMutLoan
attribute [docRule "VirtualMutableLoan-Skip"]    SharedSubtypeVT.virtualMutLoanSkip
attribute [docRule "VirtualMutableLoan-Dead-Left"] SharedSubtypeVT.virtualMutLoanDeadLeft
attribute [docRule "SharedLoan"]                 SharedSubtypeVT.shrLoan
attribute [docRule "Box"]                        SharedSubtypeVT.box
attribute [docRule "Tuple"]                      SharedSubtypeVT.pair
attribute [docRule "Bot-Bot"]                    SharedSubtypeVT.botBot
attribute [docRule "Bot-Enter"]                  SharedSubtypeVT.botEnter
attribute [docRule "Bot"]                        SharedSubtypeVT.bot
attribute [docRule "MutableBorrow-Dead-Right"]  SharedSubtypeVT.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"]   SharedSubtypeVT.shrBorrowDeadRight
attribute [docRule "MutableLoan-Dead-Left"]       SharedSubtypeVT.mutLoanDeadLeft
attribute [docRule "SharedLoan-Left"]            SharedSubtypeVT.shrLoanLeft
attribute [docRule "MutableLoan-Right"]           SharedSubtypeVT.mutLoanRight
attribute [docRule "SharedLoan-Dead-Right"]       SharedSubtypeVT.shrLoanDeadRight

/-! ### Almost-equal shared subtyping on BC types -/
attribute [docRule "Refl"]            EqSharedSubtype.refl
attribute [docRule "MutableBorrow"]   EqSharedSubtype.mutBorrow
attribute [docRule "MutableLoan"]     EqSharedSubtype.mutLoan
attribute [docRule "SharedLoan"]      EqSharedSubtype.shrLoan
attribute [docRule "SharedLoan-Right"] EqSharedSubtype.shrLoanRight
attribute [docRule "Box"]             EqSharedSubtype.box
attribute [docRule "Tuple"]           EqSharedSubtype.pair
attribute [docRule "Bot"]             EqSharedSubtype.bot

/-! ### Copyable / copy rules -/
attribute [rules "Copyable types", "Copyable"] Copyable
attribute [docRule "Literal"]      Copyable.lit
attribute [docRule "SharedBorrow"] Copyable.shrBorrow
attribute [docRule "Tuple"]        Copyable.pair
attribute [docRule "Loan"]         Copyable.shrLoan

attribute [rules "Copy rules", "Copy"] Copy
attribute [docRule "Literal"]      Copy.lit
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"]        Copy.pair
attribute [docRule "SharedLoan"]   Copy.shrLoan
attribute [docRule "VirtualMutableLoan-Skip"] Copy.virtualMutLoanSkip
attribute [docRule "Bottom-Skip"]  Copy.botSkip

/-! ### Operand / rvalue evaluation rules -/
attribute [rules "Operand evaluation rules", "Op"] EvalOp
attribute [docRule "Move"]     EvalOp.move
attribute [docRule "Copy"]     EvalOp.copy
attribute [docRule "Literal"]  EvalOp.lit
attribute [docRule "Tuple"]    EvalOp.pair

attribute [rules "Rvalue evaluation rules", "Rv"] EvalRv
attribute [docRule "Op"]                   EvalRv.op
attribute [docRule "MutableBorrow"]        EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"]   EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"]  EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"]    EvalRv.shrBorrowLoan
attribute [docRule "BoolNeg"]              EvalRv.boolNeg
attribute [docRule "U32Add"]               EvalRv.u32Add
attribute [docRule "New"]                  EvalRv.new

/-! ### Statement (assignment) evaluation rule -/
attribute [rules "Assignment rule", "Eval"] EvalStmt
attribute [docRule "Assign"] EvalStmt.assign

/-! ### Reorganization rules -/
attribute [rules "LLBCα reorganization rules (without reflexivity and transitivity)", "Reorg"] DirectReorg
attribute [docRule "Subtype"]         DirectReorg.subtype
attribute [docRule "FreshLifetime"]   DirectReorg.freshLifetime
attribute [docRule "AddConstraint"]   DirectReorg.addConstraint
attribute [docRule "ClearConstraint"] DirectReorg.clearConstraint
attribute [docRule "EndLifetimes"]    DirectReorg.endLifetimes

attribute [rules "LLBCα auxiliary ending rules", "ReorgEnd"] DirectReorgEnd
attribute [docRule "SharedBorrow"] DirectReorgEnd.shrBorrow
attribute [docRule "SharedBorrow-Keep"] DirectReorgEnd.shrBorrowKeep
attribute [docRule "SharedLoan"] DirectReorgEnd.shrLoan
attribute [docRule "MutBorrow-KeepLoan"] DirectReorgEnd.mutBorrowKeepLoan
attribute [docRule "MutBorrow-KeepBorrow"] DirectReorgEnd.mutBorrowKeepBorrow
attribute [docRule "MutBorrow-KillLoan"] DirectReorgEnd.mutBorrowKillLoan
attribute [docRule "VirtualMutLoan-RetargetFixed"]
  DirectReorgEnd.virtualMutLoanRetargetFixed
attribute [docRule "VirtualMutLoan"] DirectReorgEnd.virtualMutLoan

end BorrowCheck.LLBCA
