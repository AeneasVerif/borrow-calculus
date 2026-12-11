/-
  BorrowCheck.LLBCA.ToBC — Conversion from LLBC^α values to BC types
-/
module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The literal type exposed by its transparency annotation. -/
@[equations "Conversion from LLBCα literals to BC literal types",
  typst "tobc" [false] false]
def Literal.toBC : Literal → BC.Literal.Ty
  | ⟨true, lit⟩ => .val lit
  | ⟨false, lit⟩ => lit.ty

-- The pinned views are named, though unused, so the generated table matches the reference.
set_option linter.unusedVariables false in
/-- Total conversion of an LLBC^α value to its BC type. -/
@[equations "Conversion from LLBCα values to BC types",
  typst "tobc" [false] false]
def Value.toBC : Value → BC.Ty
  | .lit none lv => .lit lv.toBC
  | .lit (some (_, false)) lv => .lit lv.toBC
  | .lit (some (s, true)) lv => .symbolic s lv.toBC
  | .var name _ => .var name
  | .tuple vs => .tuple (vs.map Value.toBC)
  | .mutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .mutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .mutBorrow _ _ α τ_p_0 τ_p v_c => .mutBorrow α τ_p v_c.toBC
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c _ => .mutBorrow α τ_p τ_c
  | .cyclicMutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .cyclicMutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c _ => .mutBorrow β τ_p τ_c
  | .pinnedMutBorrow _ _ β _ τ_p τ_c _ => .mutBorrow β τ_p τ_c
  | .virtualMutLoan _ α _ τ_f τs => .mutLoan (some α) (latestFuture τ_f τs)
  | .fakeMutLoan α v => .mutLoan α v.toBC
  | .shrLoan true _ α v => .shrLoan α v.toBC
  | .shrLoan false _ _ v => v.toBC
  | .shrBorrow _ _ _ α τ => .shrBorrow α τ
  | .deadShrBorrow α τ₀ τ _ => .shrBorrow α τ
  | .resBorrow true _ _ α τ_p τs _ β τ_f_0 τ_f =>
      .resBorrow (some α) (latestFuture τ_p τs) β τ_f
  | .resBorrow false _ _ _ τ_p τs _ β τ_f_0 τ_f =>
      .mutBorrow β τ_f (latestFuture τ_p τs)
  | .activatedResBorrow α τ_p β τ_f _ => .resBorrow α τ_p β τ_f
  | .cyclicResBorrow _ _ _ β τ_f_0 τ_f τ_p τs => .mutBorrow β τ_f (latestFuture τ_p τs)
  | .resLoan true _ _ α τ_p v_c _ _ β τ_f τs =>
      .resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)
  | .resLoan false _ _ _ _ _ true _ β τ_f τs =>
      .mutLoan β (latestFuture τ_f τs)
  | .resLoan false _ _ _ _ _ false _ _ τ_f τs =>
      latestFuture τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f _ => .resLoan α τ_p τ_c β τ_f
  | .cyclicResLoan true _ _ _ β τ_f τs _ => .mutLoan (some β) (latestFuture τ_f τs)
  | .cyclicResLoan false _ _ _ _ τ_f τs _ => latestFuture τ_f τs
  | .box v => .box v.toBC
  | .adt Τ n true _ τs vs _ _ _ =>
      .cons Τ n τs (vs.map Value.toBC)
  | .adt Τ _ false (some (αs, _)) τs _ _ _ _ => .adt Τ αs τs
  | .adt Τ _ false none τs _ _ _ _ => .adt Τ [] τs
  | .variants Τ n τs υs V => .variants Τ τs (V.set n (some (υs.map Value.toBC)))
  | .bot _ τ => .bot τ
  | .fnPtr f τs τ_fn τ_fn_0 => τ_fn
  | .ifThenElse s b v τ_i_0 τ =>
      if b then .ifThenElse s v.toBC τ else .ifThenElse s τ v.toBC

-- The current views are named, though unused, so the generated table matches the reference.
set_option linter.unusedVariables false in
/-- `sharedCore(v)`: the BC type giving the shared view of `v` fixed when its
    borrows were created. Borrows use their initial lifetime and pinned
    initial views, loans their initial lifetime and base future type, and
    wrappers that are invisible to BC are transparent. Literals keep their
    actual value, the inactive branch of a conditional value uses its
    pinned initial view, a set of variants is seen as its actual constructor
    (as an ADT value), and a function pointer uses its visible type. A folded value
    with hidden lifetimes or a fold anchor stays folded. (The
    declaration context `D` is no longer used; it is kept for the existing
    callers.)

    See `doc/Proofs/llbca.typ` (§ Conversion from LLBCα to BC,
    Definition (shared core view)). -/
@[equations "Shared core view of LLBCα values",
  typst "psharedcore" [true, true] false]
def Value.sharedCore (D : BC.DeclCtx) : Value → BC.Ty
  | .lit none lv => .lit (.val lv.lit)
  | .lit (some (s, vis)) lv => .symbolic s (.val lv.lit)
  | .var a v => .var a
  | .tuple vs => .tuple (vs.map (Value.sharedCore D))
  | .box v => .box (v.sharedCore D)
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c => .mutBorrow (some α₀) τ_p_0 (v_c.sharedCore D)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none => .mutBorrow α τ_p_0 τ_c_0
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) => v.sharedCore D
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c => .mutBorrow α τ_p_0 τ_c_0
  | .pinnedMutBorrow ℓ α₀ _ τ_p_0 τ_p τ_c v_c => .mutBorrow (some α₀) τ_p_0 (v_c.sharedCore D)
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow (some α₀) τ₀
  | .deadShrBorrow α τ₀ τ none => .shrBorrow α τ₀
  | .deadShrBorrow α τ₀ τ (some v) => v.sharedCore D
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan (some α₀) τ_f
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs => τ_f
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow (some α₀) τ_p (some β₀) τ_f_0
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => .mutBorrow (some β₀) τ_f_0 τ_p
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan (some α₀) τ_p (v_c.sharedCore D) (some β₀) τ_f
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c => .mutLoan (some β₀) τ_f
  | .virtualMutLoan α₀ α v τ_f τs => v.sharedCore D
  | .fakeMutLoan α v => v.sharedCore D
  | .shrLoan vis ℓ α v => v.sharedCore D
  | .activatedResBorrow α τ_p β τ_f v => v.sharedCore D
  | .activatedResLoan α τ_p τ_c β τ_f v => v.sharedCore D
  | .adt T n false (some (αs, θ₀)) τs υs (η :: ηs) ζ φ => θ₀
  | .adt T n false (some (αs, θ₀)) τs υs [] (some ζ) φ => θ₀
  | .adt T n cons αs τs υs ηs ζ φ => .cons T n τs (υs.map (Value.sharedCore D))
  | .variants T n τs υs V =>
      .cons T n τs (υs.map (Value.sharedCore D))
  | .bot none τ => .bot τ
  | .bot (some v) τ => v.sharedCore D
  | .fnPtr _ _ τ_fn τ_fn_0 => τ_fn_0
  | .ifThenElse s b v τ_i_0 τ =>
      if b then .ifThenElse s (v.sharedCore D) τ_i_0 else .ifThenElse s τ_i_0 (v.sharedCore D)
termination_by v => sizeOf v

mutual
/-- `init_lfts(v)`: the initial lifetimes of the borrows and loans of `v` at the positions that
    `toBC` converts, except those of pinned mutable borrows and those of shared, reserved and
    cyclic reserved borrows whose current lifetime is `∅`; the other values take the union over
    the child values that `toBC` converts (`doc/Proofs/llbca.typ`, § Self-referential
    values). -/
@[typst "pinitlfts" [true] false]
def Value.initLfts : Value → Finset Lifetime
  | .mutBorrow _ α₀ _ _ _ v_c => {α₀} ∪ v_c.initLfts
  | .mutLoan _ _ α₀ _ _ _ => {α₀}
  | .virtualMutLoan α₀ _ _ _ _ => {α₀}
  | .shrBorrow _ α₀ _ α _ => if α = none then ∅ else {α₀}
  | .resBorrow _ _ α₀ _ _ _ β₀ β _ _ => {α₀} ∪ (if β = none then ∅ else {β₀})
  | .cyclicResBorrow _ _ β₀ β _ _ _ _ => if β = none then ∅ else {β₀}
  | .resLoan res _ α₀ _ _ v_c _ β₀ _ _ _ =>
      {α₀, β₀} ∪ (if res then v_c.initLfts else ∅)
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => {β₀}
  | .tuple vs => Values.initLfts vs
  | .fakeMutLoan _ v => v.initLfts
  | .shrLoan _ _ _ v => v.initLfts
  | .box v => v.initLfts
  | .adt _ _ true _ _ vs _ _ _ => Values.initLfts vs
  /- As `toBC`, the fields of the actual constructor `n` of a set of variants are seen only at
     the position `n` of the list of variants (`Value.VisibleAlong`). -/
  | .variants _ n _ vs V => if n < V.length then Values.initLfts vs else ∅
  | .ifThenElse _ _ v _ _ => v.initLfts
  | .lit .. | .var .. | .deadMutBorrow .. | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .pinnedMutBorrow .. | .deadShrBorrow .. | .activatedResBorrow ..
  | .activatedResLoan .. | .adt _ _ false _ _ _ _ _ _ | .bot .. | .fnPtr .. => ∅

def Values.initLfts : List Value → Finset Lifetime
  | [] => ∅
  | v :: vs => v.initLfts ∪ Values.initLfts vs
end

/-- `v.VisibleAlong Π`: every value strictly above the end of `Π` along `Π` converts, through
    `toBC`, the child value that `Π` enters (`doc/Proofs/llbca.typ`, § Self-referential values,
    *Visible positions*). -/
def Value.VisibleAlong : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.VisibleAlong Pi
  | .mutBorrow _ _ _ _ _ v, .deref :: Pi => v.VisibleAlong Pi
  | .fakeMutLoan _ v, .loan :: Pi => v.VisibleAlong Pi
  | .shrLoan _ _ _ v, .loan :: Pi => v.VisibleAlong Pi
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan :: Pi => v.VisibleAlong Pi
  | .box v, .deref :: Pi => v.VisibleAlong Pi
  | .adt _ _ true _ _ vs _ _ _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.VisibleAlong Pi
  /- The fields of a set of variants are converted by `toBC` (at the position `n` of the actual
     constructor in the list of variants, which a well-formed set of variants has). -/
  | .variants _ n _ vs V, .field i :: Pi =>
      n < V.length ∧ ∃ v, vs[i]? = some v ∧ v.VisibleAlong Pi
  | .ifThenElse _ _ v _ _, .ifThenElse :: Pi => v.VisibleAlong Pi
  | _, _ :: _ => False

/-- Convert using the symbolic namespace chosen by the simulation. -/
@[typst "tobcWithSymbols" [true, false] false]
def Value.toBCWithSymbolicIds (σ : SymbolicId → SymbolicId) (v : Value) : BC.Ty :=
  v.toBC.substSymbolicIds σ

/-- Convert a binding list: anonymous bindings are discarded and named values are converted. -/
def bindingsToBC (bindings : List (Binder × Value)) : List (String × BC.Ty) :=
  bindings.filterMap fun (b, v) =>
    match b with
    | .named x => some (x, v.toBC)
    | .anon => none

/-- Exact conversion of an LLBC^α environment: the bindings of the *current
    frame* only, so BC never sees anything beyond the first `Frame`.
    Only named bindings are represented.

    See `doc/Proofs/llbca.typ` (§ Conversion from LLBC^α to BC). -/
@[typst "tobc" [false] false]
def Env.toBC (Ω : Env) : BC.Env :=
  ⟨bindingsToBC Ω.curFrame.bindings⟩

@[typst "tobcWithSymbols" [true, false] false]
def Env.toBCWithSymbolicIds (σ : SymbolicId → SymbolicId) (Ω : Env) : BC.Env :=
  Ω.toBC.substSymbolicIds σ

end BorrowCheck.LLBCA

end
