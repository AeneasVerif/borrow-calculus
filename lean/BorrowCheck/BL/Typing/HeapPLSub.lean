module

public import BorrowCheck.BL.Sem.MemSub
public import BorrowCheck.BL.Typing.HeapPL

@[expose] public section

set_option linter.concreteInstances false

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.PL BorrowCheck.PL.Logic

noncomputable instance plMemSub {GF : Iris.BundledGFunctors} [PLHeapGS GF] {D : BC.DeclCtx} [PLDecls D] :
    MemSub GF PLoc Value BC.Shape where
  vsize v := sizeOf v
  vsize_tup h := by
    show sizeOf _ < sizeOf (Value.tuple _)
    have := List.sizeOf_lt_of_mem h
    simp only [Value.tuple.sizeOf_spec]; omega
  vsize_con := by
    rintro v b n vs v' ⟨T, τs, rfl, -⟩ h
    have := List.sizeOf_lt_of_mem h
    simp only [Value.adt.sizeOf_spec]; omega

end BorrowCheck.BL
