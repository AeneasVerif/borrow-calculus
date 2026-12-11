module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Spines
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # P3D: deep crossability and landed loans (proof layer)

Design R27.36 §1.1 (`reports/bc3-design-r2736.md`) with the fixes F1–F5 of
`reports/bc3-atk-r2736.md`. One value-guided structural walk of an anchor's type,
`Value.StructAtD`, read with type-level loan layers (`lt = true`: landing, `Value.BelowBotD`) or
without (`lt = false`: crossing, `Value.CrossableD`). The two `sim_inv` conjuncts it serves are
`Env.TrackedUncrossableD` (`tracked_uncrossable`) and `Env.LoansLanded` (`loans_landed`), stated in
`doc/Proofs/llbca.typ` (§ Self-referential values). The fixes:

* F1: the conditional steps follow the branch the value holds (`ite`, `vIte`); a type-only
  conditional step (`tyIte`) exists in the landing reading only, at any value, and asks both
  branches (crate CIT). (R-a′, `reports/bc3-wC-m232.md`, `reports/bc3-wC-m235.md`): `tyIte` is
  also allowed at a conditional value. It asks both branches on the same value and path, the held
  one included, so under the stored `Env.WellFormed.conditionalAgreement` every landing it gives
  is a landing of the branch the flags select. It makes the walk the least enlargement of the walk
  with `tyIte` at non-conditional values only that is closed under the removal of a shared loan
  node (`dropDeadHidden`): without it, a `tyIte` taken at a shared loan node above a conditional
  value was lost when the node was removed (edge E1).
* F2: an activated reserved loan anchors the content of the loan it holds at its future type
  `τ_f`, not at `mut_loan β τ_f` (`Value.TypeAnchor`), so the crossing walk can start there.
* F3: `Env.OClass` asks the view not hidden.
* F4: when crossing, a value-level loan step only passes the loan nodes folded spines pass
  (R-VLOAN).
* F5: `Value.CrossTransfer` states the reader-context condition (claim X6).

Design R27.37 §2.4 (`reports/bc3-design-r2737.md`, finding Z0, with Y1 of
`reports/bc3-atk-r2737.md`): `Value.LandedAt` also holds inside a folded value hiding the loan's
initial lifetime or a lifetime of its anchor chain (`Value.InsideFoldedHidingChainAlong`).

F6″ (`reports/bc3-design-f6b.md` §9.1, D1/D2): `tyIte` asks both branches to reach some ⊥
(F6(b)); below a ⊥ type everything is ⊥ (`botBelow`, F6(c)); the landing walk reads a reserved-loan
type at its future (`tyResLoan`) or, at a live reservation, its content at the current type
(`resLoanCur`), and a reserved-borrow type at its current (`resBorrow`); `∅` type-level loan layers
are passed in both readings at any node (`tyMutLoanE`, `tyShrLoanE`, F-WKC2′ with fix N of
`reports/bc3-inv-deadend.md`); the future reading is barred at a node holding a live reservation
through shared, fake mutable loans and conditionals (`Value.HoldsLiveRes`, fix T of
`reports/bc3-inv-deadend.md` with the conditional arm of `reports/bc3-atk-deadend.md`);
the value-level loan step never enters a live reservation (`vLoan`); an activated reserved loan
anchors no live reservation (F2′, `Value.TypeAnchor`); `loans_landed`'s subjects are the hard loans
(`Value.HardLoanAt`: mutable loans and live reservations). -/

/-- A live reservation `RL(true)` (F6″). -/
def Value.IsLiveRes : Value → Prop
  | .resLoan true .. => True
  | _ => False

/-- A live reservation, or a shared loan, a fake mutable loan or a conditional value holding one
    (fix T, `reports/bc3-inv-deadend.md`, `reports/bc3-atk-deadend.md` DE-13): the nodes at which
    the landing walk does not read a reserved-loan type at its future. -/
def Value.HoldsLiveRes : Value → Prop
  | .resLoan true .. => True
  | .shrLoan _ _ _ m => m.HoldsLiveRes
  | .fakeMutLoan _ m => m.HoldsLiveRes
  | .ifThenElse _ _ m _ _ => m.HoldsLiveRes
  | _ => False

/-- A live reservation holds itself. -/
theorem Value.IsLiveRes.holds {v : Value} (h : v.IsLiveRes) : v.HoldsLiveRes := by
  cases v with
  | resLoan res =>
      cases res with
      | true => trivial
      | false => exact h.elim
  | _ => exact h.elim

/-- (Merge with sets of variants) the type `υ` of the field `k` of the variant `n` of `T`, read at
    a structural type of a set-of-variants value: a set of variants `T⟨τs⟩.W` (`W(n) = υs`), the
    constructor application `T::n⟨τs⟩(υs)`, or the ADT `T⟨αs, τs⟩` (its declared field types). -/
inductive Value.VFieldTy (D : BC.DeclCtx) (T : String) (n k : Nat) : BC.Ty → BC.Ty → Prop
  | variants {τs : List BC.Ty} {W : List (Option (List BC.Ty))} {υs : List BC.Ty} {υ : BC.Ty} :
      BC.Variants.lookup W n = some υs → υs[k]? = some υ →
      Value.VFieldTy D T n k (.variants T τs W) υ
  | cons {τs υs : List BC.Ty} {υ : BC.Ty} :
      υs[k]? = some υ → Value.VFieldTy D T n k (.cons T n τs υs) υ
  | adt {T_d : BC.TypeDecl} {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {υ : BC.Ty} :
      D.HasTypeDecl T T_d → (T_d.fieldTypes n αsT τsT)[k]? = some υ →
      Value.VFieldTy D T n k (.adt T (αsT.map BC.LftVar.ofOpt) τsT) υ

/-- Value-guided structural walk of the type `τ` assigned to the value `v`, to the type `u` at
    `P` (design R27.36 §1.1, fixes F1 and F4). With `lt = true` (landing) the walk passes
    type-level loan layers and the conditional type of any value whose two branches reach `u`; with `lt = false` (crossing) it does neither, and a value-level loan step only
    passes the loan nodes folded spines pass. A conditional value is followed in the branch it
    holds (`ite` against a conditional type, `vIte` keeping the type). -/
inductive Value.StructAtD (D : BC.DeclCtx) (lt : Bool) :
    Value → BC.Ty → PathElems → BC.Ty → Prop
  | nil {v : Value} {τ : BC.Ty} : Value.StructAtD D lt v τ [] τ
  /-- (F6″, F6(b), R-a′) both branches of a conditional type at any value (a conditional value
      included) reach some ⊥; the walk ends at branch `0`'s annotation. -/
  | tyIte {v : Value} {s : SymbolicId} {τ₀ τ₁ A₀ A₁ : BC.Ty} {P : PathElems} :
      lt = true →
      Value.StructAtD D lt v τ₀ P (.bot A₀) → Value.StructAtD D lt v τ₁ P (.bot A₁) →
      Value.StructAtD D lt v (.ifThenElse s τ₀ τ₁) P (.bot A₀)
  /-- (F6″, F6(c)) below a ⊥ type everything is ⊥ (landing only). -/
  | botBelow {v : Value} {A : BC.Ty} {P : PathElems} :
      lt = true → Value.StructAtD D lt v (.bot A) P (.bot A)
  | tyMutLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      lt = true → Value.StructAtD D lt v τ P u → Value.StructAtD D lt v (.mutLoan α τ) P u
  | tyShrLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      lt = true → Value.StructAtD D lt v τ P u → Value.StructAtD D lt v (.shrLoan α τ) P u
  /-- (F6″, F-WKC2′, fix N) an `∅` type-level mutable loan layer, in both readings and at any node
      (`kill none = Γ`: the layer is vacuous). -/
  | tyMutLoanE {v : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt v τ P u → Value.StructAtD D lt v (.mutLoan none τ) P u
  /-- (F6″, F-WKC2′, fix N) an `∅` type-level shared loan layer, at any node. -/
  | tyShrLoanE {v : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt v τ P u → Value.StructAtD D lt v (.shrLoan none τ) P u
  /-- (F6″, fix T) a reserved-loan type at a value holding no live reservation: its future type
      (landing only). -/
  | tyResLoan {v : Value} {α : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β : Option BC.LftVar}
      {τ_f u : BC.Ty} {P : PathElems} :
      lt = true → ¬ v.HoldsLiveRes → Value.StructAtD D lt v τ_f P u →
      Value.StructAtD D lt v (.resLoan α τ_p τ_c β τ_f) P u
  /-- (F6″) a live reservation at a reserved-loan type: its content at the current type (landing
      only). -/
  | resLoanCur {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {α' : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β' : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      lt = true → Value.StructAtD D lt w τ_c P u →
      Value.StructAtD D lt (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)
        (.resLoan α' τ_p τ_c β' τ_f) (.loan :: P) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ₀ τ₁ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w (if b then τ₀ else τ₁) P u →
      Value.StructAtD D lt (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁)
        (.ifThenElse :: P) u
  | vIte {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w τ P u →
      Value.StructAtD D lt (.ifThenElse s b w τ_i_0 τ') τ (.ifThenElse :: P) u
  /-- A value-level loan step; (F6″) never through a live reservation (both readings). -/
  | vLoan {v w : Value} {τ u : BC.Ty} {P : PathElems} :
      v.childAt .loan = some w → (lt = false → v.FoldedSpineAlong [.loan]) → ¬ v.IsLiveRes →
      Value.StructAtD D lt w τ P u → Value.StructAtD D lt v τ (.loan :: P) u
  | box {w : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w τ P u → Value.StructAtD D lt (.box w) (.box τ) (.deref :: P) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {β : Option BC.LftVar} {τ_p τ_c u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w τ_c P u →
      Value.StructAtD D lt (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c) (.deref :: P) u
  /-- (F6″) a mutable borrow at a reserved-borrow type: its current (landing only). -/
  | resBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {α' : Option BC.LftVar} {τ_c : BC.Ty} {β : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      lt = true → Value.StructAtD D lt w τ_c P u →
      Value.StructAtD D lt (.mutBorrow ℓ α₀ α τp0 τp w) (.resBorrow α' τ_c β τ_f) (.deref :: P) u
  | tuple {ws : List Value} {τs : List BC.Ty} {i : Nat} {w : Value} {τ u : BC.Ty}
      {P : PathElems} :
      ws[i]? = some w → τs[i]? = some τ → Value.StructAtD D lt w τ P u →
      Value.StructAtD D lt (.tuple ws) (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs υs : List BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty} {P : PathElems} :
      vs[k]? = some w → υs[k]? = some υ → Value.StructAtD D lt w υ P u →
      Value.StructAtD D lt (.adt T n c h τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) u
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
      {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {k : Nat} {w : Value}
      {τ u : BC.Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → vs[k]? = some w →
      (T_d.fieldTypesExists n αsT τsT (if c then [] else ηs.map some))[k]? = some τ →
      Value.StructAtD D lt w τ P u →
      Value.StructAtD D lt (.adt T n c h τs' vs ηs ζ φ) (.adt T (αsT.map BC.LftVar.ofOpt) τsT)
        (.field k :: P) u
  /-- (Merge with sets of variants; landing only) a constructed ADT value at a set of variants
      `T⟨τs⟩.V`: the field types of its actual constructor `n` in the set (`V(n) = υs`). -/
  | variants {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs : List BC.Ty} {V : List (Option (List BC.Ty))} {υs : List BC.Ty} {k : Nat}
      {w : Value} {υ u : BC.Ty} {P : PathElems} :
      lt = true → BC.Variants.lookup V n = some υs → vs[k]? = some w → υs[k]? = some υ →
      Value.StructAtD D lt w υ P u →
      Value.StructAtD D lt (.adt T n c h τs' vs ηs ζ φ) (.variants T τs V) (.field k :: P) u
  /-- (Merge with sets of variants; landing only) a field of a set-of-variants value
      `.variants T n τs₀ vs V₀`, at the type of the field `k` of its variant `n` in a structural
      type (`Value.VFieldTy`). -/
  | vField {T : String} {n : Nat} {τs₀ : List BC.Ty} {vs : List Value}
      {V₀ : List (Option (List BC.Ty))} {τ : BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty}
      {P : PathElems} :
      lt = true → vs[k]? = some w → Value.VFieldTy D T n k τ υ → Value.StructAtD D lt w υ P u →
      Value.StructAtD D lt (.variants T n τs₀ vs V₀) τ (.field k :: P) u

/-- A typing anchor at `Q` (fix F2): the node `v` read at `Q` is typed by `τ`, which BC does not
    see: the declared type of the field `k` of a folded value at `Q₀` (`Q = Q₀ ++ [field k]`), the
    type `&β mut (τ_f | τ_p)` of the content of an activated reserved borrow at `Q₀` (`Q = Q₀ ++ [loan]`), or
    the future type `τ_f` of an activated reserved loan at `Q₀`, typing the content of the loan
    node it holds (`Q = Q₀ ++ [loan, loan]`, that loan node being one folded spines pass). The
    anchor's own position `Q₀` is on a folded spine. -/
def Value.TypeAnchor (D : BC.DeclCtx) (root : Value) (Q : PathElems) (v : Value)
    (τ : BC.Ty) : Prop :=
  ∃ Q₀, root.FoldedSpineAlong Q₀ ∧ Read root Q v ∧
    ((∃ (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
        (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
        (φ : Bool) (T_d : BC.TypeDecl),
        Q = Q₀ ++ [.field k] ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ) ∨
     (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value),
        Q = Q₀ ++ [.loan] ∧ Read root Q₀ (.activatedResBorrow α τ_p β τ_f c) ∧
        τ = .mutBorrow β τ_f τ_p) ∨
     (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value),
        Q = Q₀ ++ [.loan, .loan] ∧ Read root Q₀ (.activatedResLoan α τ_p τ_c β τ_f c) ∧
        c.FoldedSpineAlong [.loan] ∧ ¬ c.HoldsLiveRes ∧ τ = τ_f))

/-- Deep below ⊥ (replaces inv-p3b's `BelowFoldBotD`): from some anchor on a prefix of `S`, the
    landing walk reaches a ⊥ at a prefix of the rest. -/
def Value.BelowBotD (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
    S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧ Value.StructAtD D true v τ S₁ (.bot A)

/-- Crossable (to replace `Value.WrapCrossableAt`): from an anchor not deep below ⊥, the crossing
    walk (no type-level loan step) passes the dereference of the mutable borrow at `S` and reaches
    a ⊥. -/
def Value.CrossableD (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (R P₂ : PathElems) (A : BC.Ty),
    S = Q ++ R ∧ root.TypeAnchor D Q v τ ∧ ¬ root.BelowBotD D Q ∧
      Value.StructAtD D false v τ (R ++ .deref :: P₂) (.bot A)

/-- P3 with the deep crossability (the shape of `Env.TrackedUncrossable`): at every depth `k`, a
    mutable borrow of a named binding of the frames below the current one of `outFrames^[k] Ω`
    whose initial lifetime or view is tracked (in `L k`, outside `Φ k`) is not crossable. At the
    constant families `(Γ.live, Γ.frozen)` it is the `sim_inv` conjunct `tracked_uncrossable`. -/
def Env.TrackedUncrossableD (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.CrossableD D π.projs

/-- A mutable loan (`ML` or `VML`) of initial lifetime `α₀` at `P`. -/
def Value.LoanAt (root : Value) (P : PathElems) (α₀ : Lifetime) : Prop :=
  (∃ (vis : Bool) (ℓ : LoanId) (α : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    Read root P (.mutLoan vis ℓ α₀ α τ_f τs)) ∨
  (∃ (α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
    Read root P (.virtualMutLoan α₀ α v τ_f τs))

/-- A hard loan subject (F6″, I2-RL): a mutable loan of initial lifetime `a` at `P`, or a live
    reservation `RL(true)` at `P` whose initial lifetime or initial future lifetime is `a`. -/
def Value.HardLoanAt (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  root.LoanAt P a ∨ ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty), Read root P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∧
    (a = α₀ ∨ a = β₀)

/-- `P` enters the content of an activated reserved loan or borrow (R-ARL). -/
def Value.InArlArbContent (root : Value) (P : PathElems) : Prop :=
  ∃ (Q₀ R : PathElems) (u : Value), P = Q₀ ++ .loan :: R ∧ Read root Q₀ u ∧
    ((∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), u = .activatedResBorrow α τ_p β τ_f c) ∨
     (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), u = .activatedResLoan α τ_p τ_c β τ_f c))

/-- `P` lies inside a folded value of `root` (a strict prefix of `P`, at any depth, reads a folded
    ADT value) whose hidden lifetimes contain `α₀` or a lifetime of its anchor chain in `Ω`
    (`Env.chain`): the value-level form of `Env.InsideFoldedHidingChain`
    (`Value.InsideFoldedHidingChainAlong.toEnv`). Fix Z0 of design R27.37 §2.4, with the precision
    of `reports/bc3-atk-r2737.md` Y1: any ancestor fold on the path, not only the nearest. -/
def Value.InsideFoldedHidingChainAlong (Ω : Env) (root : Value) (P : PathElems)
    (α₀ : Lifetime) : Prop :=
  ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    P = Q ++ e :: S ∧ Read root Q (.adt Tau n false αs τs υs ηs ζ φ) ∧
      (α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ Env.chain Ω α₀)

/-- The value-level hiding-chain fold of a binding is `Env.InsideFoldedHidingChain` at its
    position. -/
theorem Value.InsideFoldedHidingChainAlong.toEnv {Ω : Env} {i : Nat} {b : BC.Binder}
    {root : Value} {P : PathElems} {α₀ : Lifetime} (hb : Ω.bindings[i]? = some (b, root))
    (h : root.InsideFoldedHidingChainAlong Ω P α₀) : Ω.InsideFoldedHidingChain ⟨i, P⟩ α₀ := by
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  exact ⟨⟨i, Q⟩, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hP, .base (by simp [Env.lookup, hb]) hr,
    hη⟩

/-- (F-QF1, K″ D5) A soft trigger subject: a non-live reservation or a cyclic reserved loan whose
    initial (trigger) lifetime is `a`, at `P`. -/
def Value.SoftLoanAt (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  (∃ (ℓ : LoanId) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      Read root P (.resLoan false ℓ a α τ_p v_c vis β₀ β τ_f τs)) ∨
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β : Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty) (v_c : Value),
      Read root P (.cyclicResLoan vis ℓ Α_c a β τ_f τs v_c))

/-- (K″ D5) The landing subjects: a hard or a soft loan of lifetime `a` at `P`. -/
def Value.LandSubjectAt (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  root.HardLoanAt P a ∨ root.SoftLoanAt P a

/-- The node of a soft trigger subject of lifetime `a`. -/
def Value.SoftNode : Value → Lifetime → Prop
  | .resLoan false _ a' _ _ _ _ _ _ _ _, a => a' = a
  | .cyclicResLoan _ _ _ a' _ _ _ _, a => a' = a
  | _, _ => False

/-- A soft subject is a read of a soft node. -/
theorem Value.softLoanAt_iff {root : Value} {P : PathElems} {a : Lifetime} :
    root.SoftLoanAt P a ↔ ∃ n, Read root P n ∧ n.SoftNode a := by
  constructor
  · rintro (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
    · exact ⟨_, hr, rfl⟩
    · exact ⟨_, hr, rfl⟩
  · rintro ⟨n, hr, hn⟩
    cases n with
    | resLoan res ℓ a' α τ_p v_c vis β₀ β τ_f τs =>
        cases res with
        | false =>
            change a' = a at hn
            subst hn
            exact .inl ⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩
        | true => exact hn.elim
    | cyclicResLoan vis ℓ Α_c a' β τ_f τs v_c =>
        change a' = a at hn
        subst hn
        exact .inr ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩
    | _ => exact hn.elim

/-- Landed (design R27.36 §1.1, corrected by R27.37 §2.4, Z0): the mutable loan of initial
    lifetime `α₀` at `P` is off every folded spine, deep below ⊥, in the content of an activated
    reserved node (R-ARL), or inside a folded value hiding `α₀` or a lifetime of its anchor chain
    in `Ω` (a fold's own existential types its own hidden loan, with no ⊥: crate InvFH8). -/
def Value.LandedAt (D : BC.DeclCtx) (Ω : Env) (root : Value) (P : PathElems)
    (α₀ : Lifetime) : Prop :=
  ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P ∨
    root.InsideFoldedHidingChainAlong Ω P α₀

/-- Per-depth landing at a threaded `Φ` (inv-p3b `OuterLoansLandedD`). The hiding-chain disjunct
    of `Value.LandedAt` is read in the whole environment `Ω` at every depth (Fix B of
    `reports/bc3-inv-entrycut.md`, adopted round 49; it was read in `Env.outFrames^[k] Ω`). -/
def Env.OuterLoansLandedD (D : BC.DeclCtx) (Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ k → root.LandedAt D Ω π.projs α₀

/-- The bundle threaded by E1 and transported by every outer-frame step. -/
def Env.P3D (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  Env.TrackedUncrossableD D L Φ Ω ∧ Env.OuterLoansLandedD D Φ Ω

/-- The `sim_inv` conjunct `loans_landed` (design R27.36 §1.2 I2, corrected by R27.37 §2.4; F6″
    subjects `Value.HardLoanAt`, and the soft subjects `Value.SoftLoanAt` of F-QF1, K11″ D5): a
    landing subject of a binding is landed (`Value.LandedAt`, with the
    hiding-chain disjunct) when its lifetime is hidden, or when the binding is outside the current
    frame and the lifetime is not frozen. -/
def Env.LoansLanded (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    (α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ α₀ ∉ Γ.frozen)) →
    root.LandedAt D Ω P α₀

/-- Proof-only (owner decision 2026-11-30, option A; design `reports/bc3-wI-m393.md` cp. 2): **the
    caller is ready for the callee's entry** — a landed (`Value.LandedAt`) landing subject of a
    hidden, non-frozen lifetime in a named binding of the current frame is landed syntactically, not
    by the type-level burial `BelowBotD` alone: it is off the folded spine or inside a fold hiding
    its lifetime or a lifetime of its anchor chain. Beside `Env.LoansLanded` (which lands every
    hidden subject) it is the extra conjunct of `reports/bc3-wI-m393.md` cp. 2; the frozen exemption
    is that of the callee's stored `outer_nf_syn` (`Env.OuterNFSyn_m349I`), whose current-frame half
    (loan subjects) at the callee's entry it gives (the callee freezes the caller's live lifetimes;
    `callee_entry`, round m411A). The call-time realization pass gives it
    (`Env.CallReady.ofPass_m407B`). Round m411A (`reports/bc3-wA-m411.md`): strengthened in place to
    V1's form — no activated-content disjunct (the pass realizes activated content too, V1's target
    `Env.NoHidDropCurA_m363I`), as the stored clause since round m402A. -/
def Env.CallReady (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    root.LandSubjectAt P α₀ → α₀ ∈ Ω.hidden → α₀ ∉ Γ.frozen → root.LandedAt D Ω P α₀ →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P α₀

/-- Proof-only (round m411A, L3 of `reports/bc3-wI-m393.md`): **the caller's readiness along the
    call arguments** — the syntactic half of `Env.CallReady` (V1's form) at an environment `E` (with
    held values: `Env.consAnonList held Ω`): a landing subject of a hidden, non-frozen lifetime in a
    named binding of the current frame is off the folded spine or chain-landed in `E`. At no held
    value it is `Env.CallReady` given `Env.LoansLanded` (`Env.CallReady.toSyn_m411A`); at the
    post-operand state it gives the current-frame half (loan subjects) of the callee's stored
    `outer_nf_syn` at the entry (`Env.OuterNFSyn_m349I.callEntry_m411A`). -/
def Env.CallReadySyn_m411A (Γ : BC.LftCtx) (E : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    i < E.curFrame.bindings.length → E.bindings[i]? = some (.named x, root) →
    root.LandSubjectAt P a → a ∈ E.hidden → a ∉ Γ.frozen →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a

/-- The `sim_inv` conjunct `held_loans_landed` (`reports/bc3-inv-held.md` §A1 with
    `reports/bc3-atk-held.md`, ADOPTED): a hard loan of a held value whose lifetime is hidden is
    landed relative to the held root (the hidden disjunct of `Env.LoansLanded`, for the anonymous
    held prefix of `Env.consAnonList held Ω`). Vacuous at `held = []`. -/
def Env.HeldLoansLanded (D : BC.DeclCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ (k : Nat) (v : Value) (P : PathElems) (α₀ : Lifetime),
    held[k]? = some v → v.LandSubjectAt P α₀ → α₀ ∈ (Env.consAnonList held Ω).hidden →
    v.LandedAt D (Env.consAnonList held Ω) P α₀

/-- No held value: `held_loans_landed` is vacuous. -/
theorem Env.HeldLoansLanded.nil (D : BC.DeclCtx) (Ω : Env) : Env.HeldLoansLanded D [] Ω :=
  fun _ _ _ _ h => by simp at h

/-! ### K11″ (`reports/bc3-design-k11.md` §K″1, with `reports/bc3-atk-k11c.md`) -/

/-- (K″ D4, with the endpoint repair of `reports/bc3-atk-k11c.md` C4) No live reservation on the
    walked path `S` of `v`, its endpoint included: no node strictly above the end of `S` is a live
    reservation, and the node at `S` holds none (`Value.HoldsLiveRes`). -/
def Value.NoLiveResAlong (v : Value) (S : PathElems) : Prop :=
  (∀ S₁ S₂ y, S = S₁ ++ S₂ → Read v S₁ y → ¬ y.IsLiveRes) ∧
    ∀ y, Read v S y → ¬ y.HoldsLiveRes

/-- (K11 §1.1) The borrow at `S` of `root` is *exposed*: on a folded spine, not deep below ⊥, not
    in activated content (the borrows a walk or an exit wrap may cross from a non-deep anchor). -/
def Value.ExposedMB (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  root.FoldedSpineAlong S ∧ ¬ root.BelowBotD D S ∧ ¬ root.InArlArbContent S

/-- (K″ D1) An activated typing: exactly the second (activated reserved borrow) and third
    (activated reserved loan, F2′ `¬ c.HoldsLiveRes`) disjuncts of `Value.TypeAnchor`. -/
def Value.ActAnchor (root : Value) (Q : PathElems) (v : Value) (σ : BC.Ty) : Prop :=
  ∃ Q₀, root.FoldedSpineAlong Q₀ ∧ Read root Q v ∧
    ((∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value),
        Q = Q₀ ++ [.loan] ∧ Read root Q₀ (.activatedResBorrow α τ_p β τ_f c) ∧
        σ = .mutBorrow β τ_f τ_p) ∨
     (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value),
        Q = Q₀ ++ [.loan, .loan] ∧ Read root Q₀ (.activatedResLoan α τ_p τ_c β τ_f c) ∧
        c.FoldedSpineAlong [.loan] ∧ ¬ c.HoldsLiveRes ∧ σ = τ_f))

/-- An activated typing is a type anchor. -/
theorem Value.ActAnchor.toTypeAnchor {D : BC.DeclCtx} {root : Value} {Q : PathElems}
    {v : Value} {σ : BC.Ty} (h : root.ActAnchor Q v σ) : root.TypeAnchor D Q v σ := by
  obtain ⟨Q₀, hs, hr, hk⟩ := h
  rcases hk with ⟨α, τ_p, β, τ_f, c, hQ, hr₀, hσ⟩ |
      ⟨α, τ_p, τ_c, β, τ_f, c, hQ, hr₀, hcs, hcl, hσ⟩
  · exact ⟨Q₀, hs, hr, .inr (.inl ⟨α, τ_p, β, τ_f, c, hQ, hr₀, hσ⟩)⟩
  · exact ⟨Q₀, hs, hr, .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, hQ, hr₀, hcs, hcl, hσ⟩)⟩

/-- (K11 §1.1) The promise `τ_p` of a mutable borrow covers the path `X` of its content `w`: the
    landing walk of `w` at `τ_p` reaches a ⊥ at a prefix of `X`. -/
def Value.PromiseCovers (D : BC.DeclCtx) (w : Value) (τ_p : BC.Ty) (X : PathElems) : Prop :=
  ∃ (S₁ S₂ : PathElems) (B : BC.Ty), X = S₁ ++ S₂ ∧ Value.StructAtD D true w τ_p S₁ (.bot B)

/-- (K11 §1.1, K″ D9) The landing subject of lifetime `a` at `X` in the content `w` of the borrow
    read at `S` of `root` is landed independently of every typing above the borrow: by the
    borrow's promise, or within `w` (off its spine, deep below ⊥ of an anchor inside `w`, in
    activated content inside `w`), or inside a fold of `root` hiding `a` or a lifetime of its
    anchor chain in `E` (the environment `Value.LandedAt` reads at the use site). -/
def Value.PromiseLanded (D : BC.DeclCtx) (E : Env) (root : Value) (S : PathElems) (w : Value)
    (τ_p : BC.Ty) (X : PathElems) (a : Lifetime) : Prop :=
  Value.PromiseCovers D w τ_p X ∨ ¬ w.FoldedSpineAlong X ∨ w.BelowBotD D X ∨
    w.InArlArbContent X ∨ root.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a

/-- (K11′) The borrow subjects of `promise_landed`: a hidden initial lifetime or view (any frame),
    or a live, non-frozen one (outside the current frame). -/
def Env.PromiseSubject (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (α₀ : Lifetime)
    (α : Option Lifetime) : Prop :=
  (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∨
    (Ω.curFrame.bindings.length ≤ i ∧
      ((α₀ ∈ Γ.live ∧ α₀ ∉ Γ.frozen) ∨ ∃ b, α = some b ∧ b ∈ Γ.live ∧ b ∉ Γ.frozen))

/-- (K11 §1.1, F-K11c; K″ D5, D9) Per-depth form, the P3D half replacing
    `Env.TrackedUncrossableD`: at every depth `k`, an exposed borrow of the frames below the current
    one whose initial lifetime or view is tracked has each of its landing subjects untracked
    against `Φ` promise-landed (the hiding chain read in the whole environment, Fix B). -/
def Env.TrackedCrossPromise (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ Φ k →
    Value.PromiseLanded D Ω root π.projs w τ_p X a

/-- (K11 §1.1, K11′, K″ D5) The `sim_inv` conjunct `promise_landed`: a subject borrow
    (`Env.PromiseSubject`) on an exposed position has each landing subject of its content with a
    hidden lifetime, or (outside the current frame) an unfrozen one, promise-landed. -/
def Env.PromiseLandedInv (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.PromiseSubject Γ Ω i α₀ α → root.ExposedMB D S → w.LandSubjectAt X a →
    (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen)) →
    Value.PromiseLanded D Ω root S w τ_p X a

/-- (K11′, K″ D5) The `sim_inv` conjunct `held_promise_landed`, the held twin of
    `Env.PromiseLandedInv` (hidden subjects only, relative to the held root; vacuous at
    `held = []`), mirroring `Env.HeldLoansLanded`. -/
def Env.HeldPromiseLanded (D : BC.DeclCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ (k : Nat) (v : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    held[k]? = some v → Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ (Env.consAnonList held Ω).hidden ∨
      ∃ b, α = some b ∧ b ∈ (Env.consAnonList held Ω).hidden) →
    v.ExposedMB D S → w.LandSubjectAt X a → a ∈ (Env.consAnonList held Ω).hidden →
    Value.PromiseLanded D (Env.consAnonList held Ω) v S w τ_p X a

/-- No held value: `held_promise_landed` is vacuous. -/
theorem Env.HeldPromiseLanded.nil (D : BC.DeclCtx) (Ω : Env) : Env.HeldPromiseLanded D [] Ω :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => by simp at h

/-- (K11 §1.1, F-K11c) P3D in the K11 form, `Env.TrackedCrossPromise ∧ Env.OuterLoansLandedD`.
    Round 50: introduced beside `Env.P3D` (still `Env.TrackedUncrossableD ∧ …`, threaded by the TU-D
    kit), which it replaces once the kit is migrated (K-KIT). -/
def Env.P3DK (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  Env.TrackedCrossPromise D L Φ Ω ∧ Env.OuterLoansLandedD D Φ Ω

/-- The (O) class of `FksV2Deltas` as a predicate (design R27.36 §2.1, fix F3): an unhidden
    initial lifetime and an unhidden view, one of them not frozen. -/
def Env.OClass (Γ : BC.LftCtx) (Ω : Env) (α₀ : Lifetime) (α : Option Lifetime) : Prop :=
  α₀ ∉ Ω.hidden ∧ ∃ a, α = some a ∧ a ∉ Ω.hidden ∧ (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen)

/-- The crossing fact of a crossed mutable borrow's content rewrite `w ↦ w'` (design R27.36 §2.1):
    every typing at the promise `τ_p` in a context `G` at least as dead as `Θ` is kept.

    Reader-context condition (claim X6, fix F5): a reader at `G` may use the fact produced at
    `Θ` exactly when `BC.Ctx.Le Θ G` (`Value.CrossTransfer.mono`). The readers are
    `FrozenKillStepsPreWrap` (full form at `Θ`, kill forms at `Θ.killOpt a`, `BC.Ctx.Le.kill_self`),
    FKS (O) at `kill(a)`, and `KillCarry` at `Env.hctx Ξ.thaw Ω`; the latter asks
    `BC.Ctx.Le (Env.hctx Γ' Ω) (Env.hctx Ξ.thaw Ω)`, i.e. every constraint of the walk's `Γ'`
    holds in `Ξ`, so `Ξ` must be the callee-side context (in the caller's context a callee-born
    `'m` is dead and a constraint `'y ≤ 'm` with `'y` live does not hold). The leaves
    `BC.Ty.BotPrefixD` and `Env.deepCrossFact` are context-free; the raise's header-crossing
    leaf is produced at `kill(ρ)` with `ρ` the image region (residue R-CTX). -/
def Value.CrossTransfer (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (w w' : Value)
    (τ_p : BC.Ty) : Prop :=
  ∀ G, BC.Ctx.Le Θ G → HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- A crossing fact serves every reader at a context at least as dead. -/
theorem Value.CrossTransfer.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ Θ' : BC.LftCtx}
    {w w' : Value} {τ_p : BC.Ty} (h : Value.CrossTransfer D Δ Θ w w' τ_p)
    (hle : BC.Ctx.Le Θ Θ') : Value.CrossTransfer D Δ Θ' w w' τ_p :=
  fun G hG => h G (hle.trans hG)

/-- The crossing walk is a landing walk. -/
theorem Value.StructAtD.toLanding {D : BC.DeclCtx} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D false v τ P u) : Value.StructAtD D true v τ P u := by
  induction h with
  | nil => exact .nil
  | tyIte hlt | botBelow hlt | tyMutLoan hlt | tyShrLoan hlt | tyResLoan hlt | resLoanCur hlt
  | resBorrow hlt | variants hlt | vField hlt => exact absurd hlt Bool.false_ne_true
  | tyMutLoanE _ ih => exact .tyMutLoanE ih
  | tyShrLoanE _ ih => exact .tyShrLoanE ih
  | ite _ ih => exact .ite ih
  | vIte _ ih => exact .vIte ih
  | vLoan hc _ hres _ ih => exact .vLoan hc (fun h => Bool.noConfusion h) hres ih
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | tuple hw hτ _ ih => exact .tuple hw hτ ih
  | cons hw hυ _ ih => exact .cons hw hυ ih
  | adt hT hw hτ _ ih => exact .adt hT hw hτ ih

end BorrowCheck.LLBCA
