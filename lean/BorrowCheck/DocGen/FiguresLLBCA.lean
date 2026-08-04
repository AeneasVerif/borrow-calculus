import BorrowCheck.LLBCA.EvalStatement
import BorrowCheck.LLBCA.Subtyping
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
attribute [docRule "DeadMutableBorrow"] Read.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] Read.deadShrBorrow
attribute [docRule "VirtualMutableLoan"] Read.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Read.fakeMutLoan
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
attribute [docRule "DeadMutableBorrow"] Write.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] Write.deadShrBorrow
attribute [docRule "VirtualMutableLoan"] Write.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Write.fakeMutLoan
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
attribute [docRule "Enter-DeadMutableBorrow"] PlaceEval.enterDeadMutBorrow
attribute [docRule "Enter-DeadSharedBorrow"] PlaceEval.enterDeadShrBorrow
attribute [docRule "Enter-SharedLoan"]     PlaceEval.enterSharedLoan
attribute [docRule "Enter-VirtualMutableLoan"] PlaceEval.enterVirtualMutLoan
attribute [docRule "Enter-FakeMutableLoan"] PlaceEval.enterFakeMutLoan
attribute [docRule "Enter-VirtualBottom"]  PlaceEval.enterVirtualBottom
attribute [docRule "Field-Fst"]            PlaceEval.fieldFst
attribute [docRule "Field-Snd"]            PlaceEval.fieldSnd

/-! ### Conversion from LLBC^α to BC -/
attribute [rules "Conversion to BC", "ToBc"] ToBC
attribute [docRule "Literal"]       ToBC.lit
attribute [docRule "Tuple"]         ToBC.pair
attribute [docRule "MutLoan"]       ToBC.mutLoan
attribute [docRule "MutBorrow"]     ToBC.mutBorrow
attribute [docRule "DeadMutBorrow"] ToBC.deadMutBorrow
attribute [docRule "VirtualMutLoan"] ToBC.virtualMutLoan
attribute [docRule "FakeMutableLoan"] ToBC.fakeMutLoan
attribute [docRule "SharedLoan"]    ToBC.shrLoan
attribute [docRule "SharedBorrow"]  ToBC.shrBorrow
attribute [docRule "DeadSharedBorrow"] ToBC.deadShrBorrow
attribute [docRule "Box"]           ToBC.box
attribute [docRule "Bottom"]        ToBC.bot

/-! ### Explicit LLBC^α value subtyping -/
attribute [docRule "Refl"]             Subtype.refl
attribute [docRule "MutableBorrow"]    Subtype.mutBorrow
attribute [docRule "DeadMutableBorrow"] Subtype.deadMutBorrow
attribute [docRule "SharedBorrow"]     Subtype.shrBorrow
attribute [docRule "DeadSharedBorrow"] Subtype.deadShrBorrow
attribute [docRule "MutableLoan"]      Subtype.mutLoan
attribute [docRule "VirtualMutableLoan"] Subtype.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Subtype.fakeMutLoan
attribute [docRule "VirtualMutableLoan-Dead-Left"] Subtype.virtualMutLoanDeadLeftRule
attribute [docRule "FakeMutableLoan-Dead-Left"] Subtype.fakeMutLoanDeadLeft
attribute [docRule "SharedLoan"]       Subtype.shrLoan
attribute [docRule "SharedLoan-Dead-Left"] Subtype.shrLoanDeadLeft
attribute [docRule "Box"]              Subtype.box
attribute [docRule "Tuple"]            Subtype.pair
attribute [docRule "Bot"]              Subtype.bot
attribute [docRule "Bot-Bot-Empty"]    Subtype.botBotEmpty
attribute [docRule "Bot-Bot-Same-Value"] Subtype.botBotSameValue
attribute [docRule "Bot-Bot-Value"]    Subtype.botBotValue
attribute [docRule "MutableBorrow-Dead-Right"] Subtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] Subtype.shrBorrowDeadRight
attribute [docRule "VirtualMutableLoan-Right"] Subtype.virtualMutLoanRight
attribute [docRule "FakeMutableLoan-Right"] Subtype.fakeMutLoanRight
attribute [docRule "SharedLoan-Right"]  Subtype.shrLoanRight

/-! ### Forgettability -/
attribute [rules "LLBCα forgettability rules", "Forgettable"] Forgettable
attribute [docRule "Literal"]             Forgettable.lit
attribute [docRule "Tuple"]               Forgettable.pair
attribute [docRule "MutableBorrow"]       Forgettable.mutBorrow
attribute [docRule "DeadMutableBorrow"]   Forgettable.deadMutBorrow
attribute [docRule "MutableLoan"]         Forgettable.mutLoan
attribute [docRule "VirtualMutableLoan"]  Forgettable.virtualMutLoan
attribute [docRule "FakeMutableLoan"]     Forgettable.fakeMutLoan
attribute [docRule "SharedLoan"]          Forgettable.shrLoan
attribute [docRule "SharedBorrow"]        Forgettable.shrBorrow
attribute [docRule "DeadSharedBorrow"]    Forgettable.deadShrBorrow
attribute [docRule "Box"]                 Forgettable.box
attribute [docRule "Bottom"]              Forgettable.bot

/-! ### Direct shared subtyping from LLBC^α values to BC types -/
attribute [rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype"] SharedSubtypeVT
attribute [docRule "Literal"]                    SharedSubtypeVT.lit
attribute [docRule "MutableBorrow"]              SharedSubtypeVT.mutBorrow
attribute [docRule "DeadMutableBorrow"]          SharedSubtypeVT.deadMutBorrow
attribute [docRule "DeadMutableBorrow-Skip"]     SharedSubtypeVT.deadMutBorrowSkip
attribute [docRule "SharedBorrow"]               SharedSubtypeVT.shrBorrow
attribute [docRule "DeadSharedBorrow"]           SharedSubtypeVT.deadShrBorrow
attribute [docRule "DeadSharedBorrow-Skip"]      SharedSubtypeVT.deadShrBorrowSkip
attribute [docRule "MutableLoan"]                SharedSubtypeVT.mutLoan
attribute [docRule "VirtualMutableLoan"]         SharedSubtypeVT.virtualMutLoan
attribute [docRule "FakeMutableLoan"]            SharedSubtypeVT.fakeMutLoan
attribute [docRule "VirtualMutableLoan-Skip"]    SharedSubtypeVT.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"]       SharedSubtypeVT.fakeMutLoanSkip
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

attribute [rules "Copy rules", "Copy"] Copy
attribute [docRule "Literal"]      Copy.lit
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"]        Copy.pair
attribute [docRule "SharedLoan"]   Copy.shrLoan
attribute [docRule "VirtualMutableLoan-Skip"] Copy.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] Copy.fakeMutLoanSkip
attribute [docRule "DeadMutableBorrow-Skip"] Copy.deadMutBorrowSkip
attribute [docRule "DeadSharedBorrow-Skip"] Copy.deadShrBorrowSkip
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

end BorrowCheck.LLBCA
