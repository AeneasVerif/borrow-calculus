module

public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Typing.Inst
public import BorrowCheck.BL.Spec.FromBCV
public import BorrowCheck.BL.Sem.World
public import BorrowCheck.BL.Spec.FromBC
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BL.Spec.Formed
public import BorrowCheck.BL.Spec.FnCodesOk
public import BorrowCheck.BL.Typing.SoundTypeHf

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! What the judgements of either stack share, at the level of BC and of PL's heap: where variables live,
    the frame of PL, agreement of type arguments, the outcomes BC's borrow-checking allows, the type-level
    theorems taken as hypotheses, what `main` leaves. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC
open BorrowCheck.PL.Logic (PLHeapGS curEnv pointsTo)
open Iris Iris.BI

section Heap

variable {GF : BundledGFunctors} [PLHeapGS GF]

/-- A variable lives at the root of its block in the current frame, on the stack. -/
def envLoc (E : PL.Env) (x : String) : PLoc := ⟨.stack, ⟨(E.lookup x).getD default, []⟩⟩

/-- The blocks of the variables are laid out as the instances of their types. -/
def frameLaid (D : DeclCtx) [PLDecls D] (σ : Subst) (E : PL.Env) (Ω : Env) : IProp GF :=
  iprop(□ ∀ x τ, ⌜(x, τ) ∈ Ω.bindings⌝ → Mem.laid (GF := GF) (envLoc E x) (layoutOf (τ.subst σ)))

instance {D : DeclCtx} [PLDecls D] {σ : Subst} {E : PL.Env} {Ω : Env} :
    Persistent (frameLaid (GF := GF) D σ E Ω) := by
  unfold frameLaid; infer_instance

/-- What the frame `E` keeps about an environment: its variables have blocks, laid out as their instances. -/
def plFrame (D : DeclCtx) [PLDecls D] (σ : Subst) (E : PL.Env) (Ω : Env) : IProp GF :=
  iprop(curEnv E ∗ ⌜∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome⌝ ∗ frameLaid D σ E Ω)

theorem envLoc_eq {E : PL.Env} {x : String} {b : PL.BlockId} (hb : E.lookup x = some b) :
    envLoc E x = ⟨.stack, ⟨b, []⟩⟩ := by
  simp [envLoc, hb]

/-- What the main function leaves: a return, and a `u32` in its output variable. -/
abbrev mainPost (E : PL.Env) (res : Result) : IProp GF :=
  iprop(⌜res = .return⌝ ∗ ∃ (b : PL.BlockId) (c : Literal.Val), ⌜E.lookup outVar = some b ∧
    c.HasType (.lit (.int .u32))⌝ ∗ curEnv E ∗ pointsTo (envLoc E outVar).kind (envLoc E outVar).path (.lit c))

end Heap

/-- The frame of a callee seen from a later world: same deaths, at least the order. -/
def FrameOf (w₀ : World) (m : Nat) (v : World) : Prop :=
  (∀ x, x < m → (x ∈ v.dead ↔ x ∈ w₀.dead)) ∧
    ∀ x y, x < m → y < m → x ∉ w₀.dead → w₀.le x y → v.le x y

variable (D : DeclCtx) [AdtsDecls D]

/-- The outcomes BC's borrow-checking allows a function (`FunDecl.BorrowChecks`, BC's subtyping). -/
def retOutB (f_d : FunDecl) (hc : LftOk f_d) : Set Outcome :=
  {o | ∃ Γ' Ω', o = .state .return Γ' Ω' ∧
    (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals → ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
    (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧ Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
    Γ'.Le (f_d.lftCtx hc) ∧ Ω'.bindings.map Prod.fst = f_d.env.bindings.map Prod.fst}

/-- The type-level judgements of BC read through any interpretation (at `Α = ∅`, regular mode), in the owner's
    order (P4). -/
abbrev TypeSound (D : DeclCtx) [AdtsDecls D] : Prop := TypeSoundHf D

end BorrowCheck.BL
