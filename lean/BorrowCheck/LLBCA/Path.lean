module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Rvalue
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Place

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Proj Projs)

/-! ### Path projections

LLBC^α has its *own* category of path projections `Π^α`: it repeats BC's four productions and
adds four of its own (`bot`, `var`, `cycle`, `ifThenElse`). BC paths are injected into it by `ι`
(`PathElem.toLLBCA` below); there is no map in the other direction, because BC *produces*
paths and LLBC^α *consumes* them. -/

inductive PathElem where
  | deref : PathElem
  | loan : PathElem
  /-- Dive into a virtual bottom. -/
  | bot : PathElem
  /-- Dive into a type-variable wrapper. -/
  | var : PathElem
  /-- Dive into a cyclic mutable borrow. -/
  | cycle : PathElem
  | field : Nat → PathElem
  /-- Dive into a conditional's concrete payload. -/
  | ifThenElse : PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

structure Path where
  pos : Nat
  projs : PathElems
  deriving DecidableEq, Inhabited

/-- Extend a path with further projections: `π ++ pe = ⟨π.pos, π.projs ++ pe⟩`. -/
instance : HAppend Path PathElems Path where
  hAppend π pe := ⟨π.pos, π.projs ++ pe⟩

/-- `ι` on a single projection: every BC projection has an identically named LLBC^α
    counterpart. `bot`, `var`, `cycle`, and `ifThenElse` are not in the image, so a BC path can
    never mention them. -/
def _root_.BorrowCheck.BC.PathElem.toLLBCA : BC.PathElem → PathElem
  | .deref => .deref
  | .loan => .loan
  | .field i => .field i

/-- `ι` on a projection sequence. -/
def _root_.BorrowCheck.BC.PathElems.toLLBCA (Pi : BC.PathElems) : PathElems :=
  Pi.map BC.PathElem.toLLBCA

/-- `ι` on a path: `ι(⟨i, Π⟩) = ⟨i, ι(Π)⟩`. -/
def _root_.BorrowCheck.BC.Path.toLLBCA (π : BC.Path) : Path :=
  ⟨π.pos, BC.PathElems.toLLBCA π.projs⟩

/-- LLBC^α access capability. -/
inductive Capa where
  | mut : Capa
  | immut : Capa
  | noShrDeref : Capa
  | deref : Lifetime → Capa
  deriving DecidableEq, Inhabited

/-! ### Path read/write (no environment jump)

`Read`/`Write` traverse a value along path projections (`PathElems`) without jumping through
the environment. There is no shared-*borrow* rule (dereferencing a shared borrow requires an
environment jump, handled by `PlaceEval`). -/

@[rules "Path read rules", "Read", typst "jreadty" [false, true, true]]
inductive Read : Value → PathElems → Value → Prop where
  | base : ∀ {v v' : Value} {projs : PathElems},
      projs = [] →
      v' = v →
      Read v projs v'
  | var : ∀ {v v' v_inner : Value} {a : String}
      {projs Pi : PathElems},
      v = .var a v_inner →
      projs = .var :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | derefBox : ∀ {v v' v₀ : Value} {projs Pi : PathElems},
      v = .box v₀ →
      projs = .deref :: Pi →
      Read v₀ Pi v' →
      Read v projs v'
  | derefMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value} {projs Pi : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      projs = .deref :: Pi →
      Read v_c Pi v' →
      Read v projs v'
  /-- Read-CyclicMutableBorrow: a cyclic mutable borrow retains its value, which
      is entered through the dedicated `cycle` projection. There is no
      counterpart for a cyclic mutable *loan*: like an ordinary mutable loan it
      stores no value, so paths do not dive into it. -/
  | cyclicMutBorrow : ∀ {v v' v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {projs Pi : PathElems},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      projs = .cycle :: Pi →
      Read v_c Pi v' →
      Read v projs v'
  | pinnedMutBorrow : ∀ {v v' v_c : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Ty} {projs Pi : PathElems},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      projs = .deref :: Pi →
      Read v_c Pi v' →
      Read v projs v'
  | virtualMutLoan : ∀ {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τ_seq : List BC.Ty}
      {projs Pi : PathElems},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | fakeMutLoan : ∀ {v v' v_inner : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .fakeMutLoan α v_inner →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | bot : ∀ {v v' v_inner : Value} {τ : BC.Ty} {projs Pi : PathElems},
      v = .bot (some v_inner) τ →
      projs = .bot :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  /-- Read-DeadMutableBorrow: enter the value retained by a dead mutable borrow. -/
  | deadMutBorrow : ∀ {v v' v_inner : Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {projs Pi : PathElems},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v_inner) →
      projs = .bot :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  /-- Read-DeadSharedBorrow: enter the value retained by a dead shared borrow. -/
  | deadShrBorrow : ∀ {v v' v_inner : Value} {α : Option Lifetime}
      {τ₀ τ : BC.Ty} {projs Pi : PathElems},
      v = .deadShrBorrow α τ₀ τ (some v_inner) →
      projs = .bot :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | shrLoan : ∀ {v v' v_inner : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrLoan vis ℓ α v_inner →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | activatedResBorrow : ∀ {v v' v_b : Value} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} {projs Pi : PathElems},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      projs = .loan :: Pi →
      Read v_b Pi v' → Read v projs v'
  | resLoan : ∀ {v v' v_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
      {τs : List BC.Ty} {projs Pi : PathElems},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      projs = .loan :: Pi →
      Read v_c Pi v' → Read v projs v'
  | activatedResLoan : ∀ {v v' v_l : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Ty} {projs Pi : PathElems},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      projs = .loan :: Pi →
      Read v_l Pi v' → Read v projs v'
  | cyclicResLoan : ∀ {v v' v_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {projs Pi : PathElems},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      projs = .loan :: Pi →
      Read v_c Pi v' → Read v projs v'
  | fieldTuple : ∀ {v v' v_i : Value} {vs : List Value}
      {i : Nat} {projs Pi : PathElems},
      v = .tuple vs →
      vs[i]? = some v_i →
      projs = .field i :: Pi →
      Read v_i Pi v' →
      Read v projs v'
  | fieldAdt : ∀ {v v' υ_f : Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option AdtHeader} {τs : List BC.Ty}
      {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Nat}
      {projs Pi : PathElems},
      v = .adt T n cons αs? τs υs ηs ζ φ →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      Read υ_f Pi v' →
      Read v projs v'
  /-- Read-FieldVariants -/
  | fieldVariants : ∀ {v v' υ_f : Value} {T : String} {n : Nat} {τs : List BC.Ty}
      {υs : List Value} {V : List (Option (List BC.Ty))} {f : Nat} {projs Pi : PathElems},
      v = .variants T n τs υs V →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      Read υ_f Pi v' →
      Read v projs v'
  | ifThenElse : ∀ {source v v' : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
      {projs Pi : PathElems},
      source = .ifThenElse s b v τ_i_0 τ →
      projs = .ifThenElse :: Pi →
      Read v Pi v' →
      Read source projs v'

@[rules_ext Read "Read", typst "jenvread" [true, true, true]]
inductive EnvRead (Ω : Env) (π : Path) (v : Value) : Prop where
  | base : ∀ {v₀ : Value},
      Ω.lookup π.pos = some v₀ →
      Read v₀ π.projs v →
      EnvRead Ω π v

/-- A fold anchor of `Ω`: a folded value of `Ω` with fold anchor `ζ` relates `ζ` to each
    lifetime `η` of its hidden list (`doc/Proofs/llbca.typ`, Eval-CallPtr). -/
def Env.AnchorPair (Ω : Env) (ζ η : Lifetime) : Prop :=
  ∃ π T n αs τs vs ηs φ, EnvRead Ω π (.adt T n false αs τs vs ηs (some ζ) φ) ∧ η ∈ ηs

/-- `va_collapse(ρ, Γ, Ω)`: `ρ` is a visible-anchor collapse of `(Γ, Ω)`: it maps every lifetime
    reached from a live lifetime of `Γ` along the fold anchors of `Ω` to a live lifetime of `Γ`,
    not hidden in `Ω`, from which it is so reached, and every other lifetime to itself
    (`doc/Proofs/llbca.typ`, Eval-CallPtr). -/
@[typst "pvacollapse" [true, true, true] false]
def Env.VisibleAnchorCollapse (ρ : Lifetime → Lifetime) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ η, ((∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η) →
      ρ η ∈ Γ.live ∧ ρ η ∉ Ω.hidden ∧ Relation.TransGen (Env.AnchorPair Ω) (ρ η) η) ∧
    ((¬ ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η) → ρ η = η)

@[rules "Path write rules", "Write", typst "jwritety" [false, true, true, true]]
inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {v v_n out : Value} {projs : PathElems},
      projs = [] →
      out = v_n →
      Write v projs v_n out
  | var : ∀ {v v_n out v_inner out' : Value} {a : String}
      {projs Pi : PathElems},
      v = .var a v_inner →
      projs = .var :: Pi →
      out = .var a out' →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | derefBox : ∀ {v v_n out v₀ out' : Value} {projs Pi : PathElems},
      v = .box v₀ →
      projs = .deref :: Pi →
      out = .box out' →
      Write v₀ Pi v_n out' →
      Write v projs v_n out
  | derefMutBorrow : ∀ {v v_n out : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_cur v'_cur : Value}
      {projs Pi : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_cur →
      projs = .deref :: Pi →
      out = .mutBorrow ℓ α₀ α τ_p_0 τ_p v'_cur →
      Write v_cur Pi v_n v'_cur →
      Write v projs v_n out
  /-- Write-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {v v_n out v_c v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {projs Pi : PathElems},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      projs = .cycle :: Pi →
      out = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v'_c →
      Write v_c Pi v_n v'_c →
      Write v projs v_n out
  | pinnedMutBorrow : ∀ {v v_n out v_cur v'_cur : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Ty} {projs Pi : PathElems},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_cur →
      projs = .deref :: Pi →
      out = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v'_cur →
      Write v_cur Pi v_n v'_cur →
      Write v projs v_n out
  | virtualMutLoan : ∀ {v v_n out v_inner out' : Value}
      {α₀ α : Lifetime} {τ_f : BC.Ty} {τ_seq : List BC.Ty}
      {projs Pi : PathElems},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      projs = .loan :: Pi →
      out = .virtualMutLoan α₀ α out' τ_f τ_seq →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | fakeMutLoan : ∀ {v v_n out v_inner out' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .fakeMutLoan α v_inner →
      projs = .loan :: Pi →
      out = .fakeMutLoan α out' →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | bot : ∀ {v v_n out v_inner out' : Value} {τ : BC.Ty} {projs Pi : PathElems},
      v = .bot (some v_inner) τ →
      projs = .bot :: Pi →
      out = .bot (some out') τ →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  /-- Write-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {v v_n out v_inner out' : Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {projs Pi : PathElems},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v_inner) →
      projs = .bot :: Pi →
      out = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some out') →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  /-- Write-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {v v_n out v_inner out' : Value} {α : Option Lifetime}
      {τ₀ τ : BC.Ty} {projs Pi : PathElems},
      v = .deadShrBorrow α τ₀ τ (some v_inner) →
      projs = .bot :: Pi →
      out = .deadShrBorrow α τ₀ τ (some out') →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | shrLoan : ∀ {v v_n out v_inner out' : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrLoan vis ℓ α v_inner →
      projs = .loan :: Pi →
      out = .shrLoan vis ℓ α out' →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | activatedResBorrow : ∀ {v v_n out v_b v'_b : Value} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} {projs Pi : PathElems},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      projs = .loan :: Pi →
      out = .activatedResBorrow α τ_p β τ_f v'_b →
      Write v_b Pi v_n v'_b → Write v projs v_n out
  | resLoan : ∀ {v v_n out v_c v'_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
      {τs : List BC.Ty} {projs Pi : PathElems},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      projs = .loan :: Pi →
      out = .resLoan res ℓ α₀ α τ_p v'_c vis β₀ β τ_f τs →
      Write v_c Pi v_n v'_c → Write v projs v_n out
  | activatedResLoan : ∀ {v v_n out v_l v'_l : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Ty} {projs Pi : PathElems},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      projs = .loan :: Pi →
      out = .activatedResLoan α τ_p τ_c β τ_f v'_l →
      Write v_l Pi v_n v'_l → Write v projs v_n out
  | cyclicResLoan : ∀ {v v_n out v_c v'_c : Value} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
      {projs Pi : PathElems},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      projs = .loan :: Pi →
      out = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v'_c →
      Write v_c Pi v_n v'_c → Write v projs v_n out
  | fieldTuple : ∀ {v v_n out v_i v_i' : Value}
      {vs : List Value} {i : Nat} {projs Pi : PathElems},
      v = .tuple vs →
      vs[i]? = some v_i →
      projs = .field i :: Pi →
      out = .tuple (vs.set i v_i') →
      Write v_i Pi v_n v_i' →
      Write v projs v_n out
  | fieldAdt : ∀ {v v_n out υ_f υ' : Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option AdtHeader} {τs : List BC.Ty}
      {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Nat}
      {projs Pi : PathElems},
      v = .adt T n cons αs? τs υs ηs ζ φ →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      out = .adt T n cons αs? τs (υs.set f υ') ηs ζ φ →
      Write υ_f Pi v_n υ' →
      Write v projs v_n out
  /-- Write-FieldVariants -/
  | fieldVariants : ∀ {v v_n out υ_f υ' : Value} {T : String} {n : Nat}
      {τs : List BC.Ty} {υs : List Value} {V : List (Option (List BC.Ty))} {f : Nat}
      {projs Pi : PathElems},
      v = .variants T n τs υs V →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      out = .variants T n τs (υs.set f υ') V →
      Write υ_f Pi v_n υ' →
      Write v projs v_n out
  | ifThenElse : ∀ {source v_n target v v' : Value} {s : SymbolicId} {b : Bool}
      {τ_i_0 τ : BC.Ty} {projs Pi : PathElems},
      source = .ifThenElse s b v τ_i_0 τ →
      projs = .ifThenElse :: Pi →
      target = .ifThenElse s b v' τ_i_0 τ →
      Write v Pi v_n v' →
      Write source projs v_n target

@[rules_ext Write "Write", typst "jenvwrite" [true, true, true, true]]
inductive EnvWrite (Ω : Env) (π : Path) (v_n : Value) (Ω' : Env) : Prop where
  | base : ∀ {v v' : Value},
      Ω.lookup π.pos = some v →
      Write v π.projs v_n v' →
      Ω' = Ω.update π.pos v' →
      EnvWrite Ω π v_n Ω'

/-! ### Place evaluation

The judgement `jplaceval(Γ, Ω, π, v, P, k, v', π')` evaluates the place projections `P` over
the value `v` under capability `k` in the lifetime context `Γ`, starting from the value located
at path prefix `π` in the environment `Ω`. It yields the accessed value `v'` and the final path
`π'`. The lifetime context is needed by the capability checks of the dereference rules.

The environment `Ω` and prefix path `π` are threaded because, when dereferencing a shared
borrow, evaluation jumps to a shared loan located elsewhere in the environment (via `EnvRead`)
and continues from there. -/
@[rules "Place evaluation rules", "PlaceProj", typst "jplaceval" [true, true, true, false, true, true, true, true]]
inductive PlaceEval (Γ : BC.LftCtx) (Ω : Env) :
    Path → Value → Projs → Capa → Value → Path → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {π : Path} {v v' : Value} {P : Projs} {k : Capa},
      P = [] →
      v' = v →
      PlaceEval Γ Ω π v P k v' π
  | ifThenElse : ∀ {π π' : Path} {source v w : Value} {s : SymbolicId}
      {b : Bool} {τ_i_0 τ : BC.Ty} {P : Projs} {k : Capa},
      source = .ifThenElse s b v τ_i_0 τ →
      PlaceEval Γ Ω (π ++ [PathElem.ifThenElse]) v P k w π' →
      PlaceEval Γ Ω π source P k w π'
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {π π' : Path} {v v₀ v' : Value} {P Q : Projs} {k : Capa},
      v = .box v₀ →
      P = Proj.deref :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v₀ Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {π π' : Path} {v v_c v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {P Q : Projs} {k : Capa},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      P = Proj.deref :: Q →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref) →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v_c Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | derefMutBorrowDerefCapa : ∀ {π π' : Path}
      {v v_c v' : Value} {ℓ : LoanId} {α₀ γ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {P Q : Projs} {k : Capa},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      P = Proj.deref :: Q →
      k = .deref γ →
      BC.LftLe Γ γ α₀ →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v_c Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Deref-PinnedMutableBorrow: only shared reads (BC never dereferences
      `&∅ mut`). -/
  | derefPinnedMutBorrow : ∀ {π π' : Path} {v v_c v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {P Q : Projs} {k : Capa},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      P = Proj.deref :: Q →
      (k = .immut ∨ ∃ γ, k = .deref γ ∧ BC.LftLe Γ γ α₀) →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v_c Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Deref-SharedBorrow: immutable dereferencing jumps to the matching shared loan and
      continues from its value. -/
  | derefShrBorrow : ∀ {π π_l π'' : Path} {v v_l v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α β : Option Lifetime} {τ : BC.Ty} {vis : Bool}
      {P' : Projs} {k : Capa},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) →
      (k = .immut ∨ ∃ γ, k = .deref γ ∧ BC.LftLe Γ γ α₀) →
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) v_l P' k v' π'' →
      PlaceEval Γ Ω π v (Proj.deref :: P') k v' π''
  /-- PlaceProj-Enter-SharedLoan: for any non-`mut` capability, a shared loan is transparent
      (record a `loan` path element and recurse). -/
  | enterSharedLoan : ∀ {π π' : Path} {v v₀ v' : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime}
      {P : Projs} {k : Capa},
      v = .shrLoan vis ℓ α v₀ →
      k ≠ .mut →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterVirtualMutLoan : ∀ {π π' : Path} {v v₀ v' : Value}
      {α₀ α : Lifetime} {τ_f : BC.Ty} {τ_seq : List BC.Ty}
      {P : Projs} {k : Capa},
      v = .virtualMutLoan α₀ α v₀ τ_f τ_seq →
      (k = .immut ∨ ∃ β, k = .deref β) →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterFakeMutLoan : ∀ {π π' : Path} {v v₀ v' : Value}
      {α : Option Lifetime} {P : Projs} {k : Capa},
      v = .fakeMutLoan α v₀ →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-CyclicMutableLoan: the loan has ended, so we pretend the borrowed
      value has been put back where it belongs and continue from the content of
      the matching cyclic mutable borrow. There is deliberately no rule for
      entering a cyclic mutable *borrow*: the borrow has ended. -/
  | cyclicMutLoan : ∀ {π π_b π' : Path} {v v_c v' : Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_seq : List BC.Ty}
      {P : Projs} {k : Capa},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      PlaceEval Γ Ω (π_b ++ [PathElem.cycle]) v_c P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Enter-VirtualBottom: a virtual bottom is transparent for every capability
      (record a `bot` path element and recurse into the preserved value). -/
  | enterVirtualBottom : ∀ {π π' : Path} {v v₀ v' : Value} {τ : BC.Ty}
      {P : Projs} {k : Capa},
      v = .bot (some v₀) τ →
      PlaceEval Γ Ω (π ++ [PathElem.bot]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Enter-DeadMutableBorrow: enter the value retained by a dead
      mutable borrow (as for a virtual bottom). -/
  | enterDeadMutBorrow : ∀ {π π' : Path} {v v₀ v' : Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {P : Projs} {k : Capa},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀) →
      PlaceEval Γ Ω (π ++ [PathElem.bot]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Enter-DeadSharedBorrow -/
  | enterDeadShrBorrow : ∀ {π π' : Path} {v v₀ v' : Value} {α : Option Lifetime}
      {τ₀ τ : BC.Ty} {P : Projs} {k : Capa},
      v = .deadShrBorrow α τ₀ τ (some v₀) →
      PlaceEval Γ Ω (π ++ [PathElem.bot]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterActivatedResBorrow : ∀ {π π' : Path} {v v_b v' : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {P : Projs} {k : Capa},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v_b P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | cyclicResBorrow : ∀ {π π_l π' : Path} {v v_c v' : Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τs τs' : List BC.Ty} {P Q : Projs} {k : Capa},
      v = .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs' →
      P = Proj.deref :: Q →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ γ, k = .deref γ ∧ BC.LftLe Γ (some γ) (some β₀)) →
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) v_c Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterReservedLoan : ∀ {π π' : Path} {v v_c v' : Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {P : Projs} {k : Capa},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ γ, k = .deref γ ∧ BC.LftLe Γ (some γ) (some α₀)) →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v_c P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterActivatedResLoan : ∀ {π π' : Path} {v v_l v' : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {P : Projs} {k : Capa},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v_l P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Field-Tuple -/
  | fieldTuple : ∀ {π π' : Path} {v v_i v' : Value}
      {vs : List Value} {i : Nat} {P Q : Projs} {k : Capa},
      v = .tuple vs →
      vs[i]? = some v_i →
      P = Proj.tupleField i :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.field i]) v_i Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Field-Adt -/
  | fieldAdt : ∀ {π π' : Path} {v υ_f v' : Value} {T : String} {n : Nat}
      {cons : Bool} {αs? : Option AdtHeader} {τs : List BC.Ty}
      {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Nat}
      {P Q : Projs} {k : Capa},
      v = .adt T n cons αs? τs υs ηs ζ φ →
      υs[f]? = some υ_f →
      P = Proj.consField T n f :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.field f]) υ_f Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Field-Variants -/
  | fieldVariants : ∀ {π π' : Path} {v υ_f v' : Value} {T : String} {n : Nat}
      {τs : List BC.Ty} {υs : List Value} {V : List (Option (List BC.Ty))}
      {f : Nat} {P Q : Projs} {k : Capa},
      v = .variants T n τs υs V →
      υs[f]? = some υ_f →
      P = Proj.consField T n f :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.field f]) υ_f Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'

/-- Place evaluation `Γ, Ω ⊢ p ⇒[k] (v', π)` (Place-Base): look up the place's variable and
    evaluate its projections from the empty prefix path, in `Γ^Ω`. -/
@[rules_ext PlaceEval "Place", typst "jplaceg" [true, true, true, true, true, true]]
inductive Place (Γ : BC.LftCtx) (Ω : Env) (place : BC.Place) (k : Capa)
    (v' : Value) (π : Path) : Prop where
  | base : ∀ {i : Nat} {v : Value},
      Ω.findVarPos place.var = some i →
      Ω.lookup i = some v →
      PlaceEval (Env.hctx Γ Ω) Ω ⟨i, []⟩ v place.projs k v' π →
      Place Γ Ω place k v' π

/-- **Outer shared loans**, `Γ, Ω, Α, π ⊢ v[P] ⇓ Α', π'`.

    Walks from `v` at path `π` along the place projections `P`, accumulating the
    lifetimes of the *visible* shared loans it enters, and returns both that set
    and the path it reached. Dereferencing a mutable borrow, or entering a
    reserved loan, filters the accumulated set with the initial lifetime, as in
    `Subtype-MutableBorrow` and `Subtype-ReservedLoan`. There is no rule for a
    shared borrow: entering one would reset the accumulated set,
    so one simply starts a fresh walk from the borrowed value instead.

    Jumping through a cyclic mutable loan, or dereferencing a cyclic reserved
    borrow, continues with the set `Α_c` stored in the cyclic pair, under which
    the cycle's content is checked. Dead borrows have no value-level child
    and are not entered. -/
@[rules "LLBC\u03b1 rules for the shared loans enclosing a value", "OuterLoans",
  typst "jouterloans" [true, true, true, true, false, true, true, true]]
inductive OuterSharedLoans (Γ : BC.LftCtx) (Ω : Env) :
    BC.LftSet → Path → Value → Projs → BC.LftSet → Path → Prop where
  | base : ∀ {Α : BC.LftSet} {π : Path} {v : Value} {P : Projs},
      P = [] →
      OuterSharedLoans Γ Ω Α π v P Α π
  | ifThenElse : ∀ {Α Α' : BC.LftSet} {π π' : Path} {source v : Value}
      {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty} {P : Projs},
      source = .ifThenElse s b v τ_i_0 τ →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.ifThenElse]) v P Α' π' →
      OuterSharedLoans Γ Ω Α π source P Α' π'
  | derefBox : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value} {P Q : Projs},
      v = .box v₀ →
      P = Proj.deref :: Q →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.deref]) v₀ Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | derefMutBorrow : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v_c : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {P Q : Projs},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      P = Proj.deref :: Q →
      OuterSharedLoans Γ Ω (BC.LftSet.filterLe Γ (some α₀) Α)
        (π ++ [PathElem.deref]) v_c Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | derefPinnedMutBorrow : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v_c : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {P Q : Projs},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      P = Proj.deref :: Q →
      OuterSharedLoans Γ Ω (BC.LftSet.filterLe Γ (some α₀) Α)
        (π ++ [PathElem.deref]) v_c Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterSharedLoan : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {P : Projs},
      v = .shrLoan vis ℓ α v₀ →
      OuterSharedLoans Γ Ω (if vis then insert α Α else Α)
        (π ++ [PathElem.loan]) v₀ P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterVirtualMutLoan : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value}
      {α₀ α : Lifetime} {τ_f : BC.Ty} {τ_seq : List BC.Ty} {P : Projs},
      v = .virtualMutLoan α₀ α v₀ τ_f τ_seq →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.loan]) v₀ P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterFakeMutLoan : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value}
      {α : Option Lifetime} {P : Projs},
      v = .fakeMutLoan α v₀ →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.loan]) v₀ P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | cyclicMutLoan : ∀ {Α Α' Α_c : BC.LftSet} {π π_b π' : Path} {v v_c : Value}
      {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_seq : List BC.Ty} {P : Projs},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      OuterSharedLoans Γ Ω Α_c (π_b ++ [PathElem.cycle]) v_c P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | cyclicResBorrow : ∀ {Α Α' Α_c : BC.LftSet} {π π_l π' : Path} {v v_c : Value}
      {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {β_b : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τs τs' : List BC.Ty} {P Q : Projs},
      v = .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs' →
      P = Proj.deref :: Q →
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      OuterSharedLoans Γ Ω Α_c (π_l ++ [PathElem.loan]) v_c Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterVirtualBottom : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value}
      {τ : BC.Ty} {P : Projs},
      v = .bot (some v₀) τ →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.bot]) v₀ P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  /-- OuterLoans-Enter-DeadMutableBorrow -/
  | enterDeadMutBorrow : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {P : Projs},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀) →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.bot]) v₀ P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  /-- OuterLoans-Enter-DeadSharedBorrow -/
  | enterDeadShrBorrow : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v₀ : Value}
      {α : Option Lifetime} {τ₀ τ : BC.Ty} {P : Projs},
      v = .deadShrBorrow α τ₀ τ (some v₀) →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.bot]) v₀ P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterActivatedResBorrow : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {P : Projs},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.loan]) v_b P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterResLoan : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v_c : Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {P : Projs},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      OuterSharedLoans Γ Ω (BC.LftSet.filterLe Γ (some α₀) Α)
        (π ++ [PathElem.loan]) v_c P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | enterActivatedResLoan : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {P : Projs},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.loan]) v_l P Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | fieldTuple : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v v_i : Value}
      {vs : List Value} {i : Nat} {P Q : Projs},
      v = .tuple vs →
      vs[i]? = some v_i →
      P = Proj.tupleField i :: Q →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.field i]) v_i Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  | fieldAdt : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v υ_f : Value} {T : String}
      {n : Nat} {cons : Bool} {αs? : Option AdtHeader}
      {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {f : Nat} {P Q : Projs},
      v = .adt T n cons αs? τs υs ηs ζ φ →
      υs[f]? = some υ_f →
      P = Proj.consField T n f :: Q →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.field f]) υ_f Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'
  /-- OuterLoans-Field-Variants -/
  | fieldVariants : ∀ {Α Α' : BC.LftSet} {π π' : Path} {v υ_f : Value} {T : String}
      {n : Nat} {τs : List BC.Ty} {υs : List Value} {V : List (Option (List BC.Ty))}
      {f : Nat} {P Q : Projs},
      v = .variants T n τs υs V →
      υs[f]? = some υ_f →
      P = Proj.consField T n f :: Q →
      OuterSharedLoans Γ Ω Α (π ++ [PathElem.field f]) υ_f Q Α' π' →
      OuterSharedLoans Γ Ω Α π v P Α' π'

/-! ### Path prefixes and disjointness

As in BC, list prefix `π <+: π'` (`List.IsPrefix`) is the prefix relation on `PathElems`. -/

/-- Two value paths are disjoint iff neither is a prefix of the other. -/
def PathElems.Disjoint (π π' : PathElems) : Prop :=
  ¬ (π <+: π') ∧ ¬ (π' <+: π)

/-- `p ≺ p'`: environment-path prefix. -/
def Path.IsPrefix (p p' : Path) : Prop :=
  p.pos = p'.pos ∧ p.projs <+: p'.projs

/-- Two environment paths are disjoint iff neither is a prefix of the other. -/
@[typst "pdisjoint" [true, true] false]
def Path.Disjoint (p p' : Path) : Prop :=
  ¬ p.IsPrefix p' ∧ ¬ p'.IsPrefix p

/-- `no_shared(Ω, π)` on LLBC^α environments: `π` enters no shared loan
    (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "pnoshared" [true, true] false]
def Env.NoShared (Ω : Env) (π : Path) : Prop :=
  ∀ (π' : Path) (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (v : Value),
    EnvRead Ω π' (.shrLoan vis ℓ α v) →
    ¬ (π' ++ [PathElem.loan]).IsPrefix π

/-! ### DocGen annotations -/
attribute [typst "kmut"] Capa.mut
attribute [typst "kimmut"] Capa.immut
attribute [typst "knoshrderef"] Capa.noShrDeref
attribute [typst "kderef"] Capa.deref
attribute [typst "pderef"] PathElem.deref
attribute [typst "ploan"] PathElem.loan
attribute [typst "pbot"] PathElem.bot
attribute [typst "pvar"] PathElem.var
attribute [typst "pcycle"] PathElem.cycle
attribute [typst "pfield" [true] false] PathElem.field
attribute [typst "pif"] PathElem.ifThenElse
attribute [typst "tpath"] Path.mk
attribute [typst "pinj" [true] false] _root_.BorrowCheck.BC.PathElem.toLLBCA
attribute [typst "pinj" [true] false] _root_.BorrowCheck.BC.PathElems.toLLBCA
attribute [typst "pinj" [true] false] _root_.BorrowCheck.BC.Path.toLLBCA
attribute [docRule "Base"] EnvRead.base
attribute [docRule "Empty"] Read.base
attribute [docRule "Var"] Read.var
attribute [docRule "DerefBox"] Read.derefBox
attribute [docRule "MutableBorrow"] Read.derefMutBorrow
attribute [docRule "CyclicMutableBorrow"] Read.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] Read.pinnedMutBorrow
attribute [docRule "VirtualMutableLoan"] Read.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Read.fakeMutLoan
attribute [docRule "VirtualBottom"] Read.bot
attribute [docRule "DeadMutableBorrow"] Read.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] Read.deadShrBorrow
attribute [docRule "SharedLoan"] Read.shrLoan
attribute [docRule "ActivatedReservedBorrow"] Read.activatedResBorrow
attribute [docRule "ReservedLoan"] Read.resLoan
attribute [docRule "ActivatedReservedLoan"] Read.activatedResLoan
attribute [docRule "CyclicReservedLoan"] Read.cyclicResLoan
attribute [docRule "FieldTuple"] Read.fieldTuple
attribute [docRule "FieldAdt"] Read.fieldAdt
attribute [docRule "FieldVariants"] Read.fieldVariants
attribute [docRule "IfThenElse"] Read.ifThenElse
attribute [docRule "Base"] EnvWrite.base
attribute [docRule "Empty"] Write.base
attribute [docRule "Var"] Write.var
attribute [docRule "DerefBox"] Write.derefBox
attribute [docRule "MutableBorrow"] Write.derefMutBorrow
attribute [docRule "CyclicMutableBorrow"] Write.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] Write.pinnedMutBorrow
attribute [docRule "VirtualMutableLoan"] Write.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Write.fakeMutLoan
attribute [docRule "VirtualBottom"] Write.bot
attribute [docRule "DeadMutableBorrow"] Write.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] Write.deadShrBorrow
attribute [docRule "SharedLoan"] Write.shrLoan
attribute [docRule "ActivatedReservedBorrow"] Write.activatedResBorrow
attribute [docRule "ReservedLoan"] Write.resLoan
attribute [docRule "ActivatedReservedLoan"] Write.activatedResLoan
attribute [docRule "CyclicReservedLoan"] Write.cyclicResLoan
attribute [docRule "FieldTuple"] Write.fieldTuple
attribute [docRule "FieldAdt"] Write.fieldAdt
attribute [docRule "FieldVariants"] Write.fieldVariants
attribute [docRule "IfThenElse"] Write.ifThenElse
attribute [docRule "Base"] OuterSharedLoans.base
attribute [docRule "IfThenElse"] OuterSharedLoans.ifThenElse
attribute [docRule "Deref-Box"] OuterSharedLoans.derefBox
attribute [docRule "Deref-MutableBorrow"] OuterSharedLoans.derefMutBorrow
attribute [docRule "Deref-PinnedMutableBorrow"] OuterSharedLoans.derefPinnedMutBorrow
attribute [docRule "Enter-SharedLoan"] OuterSharedLoans.enterSharedLoan
attribute [docRule "Enter-VirtualMutableLoan"] OuterSharedLoans.enterVirtualMutLoan
attribute [docRule "Enter-FakeMutableLoan"] OuterSharedLoans.enterFakeMutLoan
attribute [docRule "CyclicMutableLoan"] OuterSharedLoans.cyclicMutLoan
attribute [docRule "CyclicReservedBorrow"] OuterSharedLoans.cyclicResBorrow
attribute [docRule "Enter-VirtualBottom"] OuterSharedLoans.enterVirtualBottom
attribute [docRule "Enter-DeadMutableBorrow"] OuterSharedLoans.enterDeadMutBorrow
attribute [docRule "Enter-DeadSharedBorrow"] OuterSharedLoans.enterDeadShrBorrow
attribute [docRule "Enter-ActivatedReservedBorrow"] OuterSharedLoans.enterActivatedResBorrow
attribute [docRule "Enter-ReservedLoan"] OuterSharedLoans.enterResLoan
attribute [docRule "Enter-ActivatedReservedLoan"] OuterSharedLoans.enterActivatedResLoan
attribute [docRule "Field-Tuple"] OuterSharedLoans.fieldTuple
attribute [docRule "Field-Adt"] OuterSharedLoans.fieldAdt
attribute [docRule "Field-Variants"] OuterSharedLoans.fieldVariants
attribute [docRule "Base"] Place.base
attribute [docRule "Base"] PlaceEval.base
attribute [docRule "IfThenElse"] PlaceEval.ifThenElse
attribute [docRule "Deref-Box"] PlaceEval.derefBox
attribute [docRule "Deref-MutableBorrow"] PlaceEval.derefMutBorrow
attribute [docRule "Deref-MutableBorrow-DerefCapa"] PlaceEval.derefMutBorrowDerefCapa
attribute [docRule "Deref-PinnedMutableBorrow"] PlaceEval.derefPinnedMutBorrow
attribute [docRule "Deref-SharedBorrow"] PlaceEval.derefShrBorrow
attribute [docRule "Enter-SharedLoan"] PlaceEval.enterSharedLoan
attribute [docRule "Enter-VirtualMutableLoan"] PlaceEval.enterVirtualMutLoan
attribute [docRule "Enter-FakeMutableLoan"] PlaceEval.enterFakeMutLoan
attribute [docRule "CyclicMutableLoan"] PlaceEval.cyclicMutLoan
attribute [docRule "Enter-VirtualBottom"] PlaceEval.enterVirtualBottom
attribute [docRule "Enter-DeadMutableBorrow"] PlaceEval.enterDeadMutBorrow
attribute [docRule "Enter-DeadSharedBorrow"] PlaceEval.enterDeadShrBorrow
attribute [docRule "Enter-ActivatedReservedBorrow"] PlaceEval.enterActivatedResBorrow
attribute [docRule "CyclicReservedBorrow"] PlaceEval.cyclicResBorrow
attribute [docRule "Enter-ReservedLoan"] PlaceEval.enterReservedLoan
attribute [docRule "Enter-ActivatedReservedLoan"] PlaceEval.enterActivatedResLoan
attribute [docRule "Field-Tuple"] PlaceEval.fieldTuple
attribute [docRule "Field-Adt"] PlaceEval.fieldAdt
attribute [docRule "Field-Variants"] PlaceEval.fieldVariants

end BorrowCheck.LLBCA

end
