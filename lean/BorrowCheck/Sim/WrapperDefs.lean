module

public import BorrowCheck.PL.Env
public import BorrowCheck.LLBCA.Env
public import BorrowCheck.LLBC.Env

@[expose] public section

namespace BorrowCheck.Sim

/-! ### The wrapper call

A program `f(v_u32)` (`doc/PL.typ`, § Program evaluation) is related to the call
statement `x := f(v_u32)` executed from a one-binding environment `x ↦ ⊥(u32)`,
in each of BC, LLBCα, LLBC and PL. The existing statement simulations
BC → LLBCα → LLBC → PL then apply to that statement. -/

/-- The variable receiving the result of the wrapper call. -/
def wrapperVar : String := "x"

/-- The PL block of `wrapperVar`. -/
def wrapperBlock : PL.BlockId := ⟨0⟩

/-- The initial content of `wrapperBlock`. -/
def wrapperBlockValue : PL.Block := .value (.bot (.lit (.int .u32)))

/-- `x := f(v_u32)`. -/
def wrapperStmt (f : String) (v_u32 : UInt32) : BC.Statement :=
  .call ⟨wrapperVar, []⟩ f [] [] [.lit (.int .u32 v_u32.toBitVec)]

/-- The BC wrapper environment `x ↦ ⊥(u32)`. -/
def wrapperBCEnv : BC.Env := ⟨[(wrapperVar, .bot (.lit (.int .u32)))]⟩

/-- The LLBCα wrapper environment `x ↦ ⊥(u32)`. -/
def wrapperLLBCAEnv : LLBCA.Env :=
  ⟨[.binding (.named wrapperVar) (.bot none (.lit (.int .u32)))], ∅⟩

/-- The LLBC wrapper environment `x ↦ ⊥(u32)`. -/
def wrapperLLBCEnv : LLBC.Env :=
  ⟨[.binding (.named wrapperVar) (.bot (.lit (.int .u32)))]⟩

/-- The PL wrapper state `({b₀ ↦ ⊥(u32)}, [x ↦ b₀])`. -/
def wrapperState : PL.State :=
  ⟨(∅ : PL.Heap).update wrapperBlock wrapperBlockValue,
    [.binding wrapperVar wrapperBlock]⟩

end BorrowCheck.Sim

end
