module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CrossVisible100
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv

/-!
# Design KEEP: the crossing clause of the End exit's activated rewrites (round m133A)

`reports/bc3-wA-m131.md` Checkpoint 5 (design KEEP), `reports/bc3-wA-m133.md`. The kill carry of
the outer-frame activated WRAP (`Env.ExitWrapStepAct`) and ActNORM (`Env.ActNormStep`) is proved
from what the step keeps, with no threaded fact:
* `Env.ActCrossKeptT_m131A`: what the carry lemmas consume — every crossed mutable borrow
  satisfying a trackedness predicate `T` keeps, with its new current, its typings against its
  promise in every killed context of `Ξ`;
* `Env.ActCrossKeepG_m131A`: the step clause — every crossed borrow keeps its typings in every
  killed context of `Γ^Ω`, or is in a gap `G` (the producers compute it from the keep lemmas
  `Env.wrapCross_retype_or_recE` / `Env.normCross_retype_or_rec`), with the gaps
  `Env.WrapGap_m133A` (WRAP) and `Env.NormGap_m133A` (ActNORM);
* `Env.CrossGapTracked_m131A`: the statement of the one residue row
  `Env.P3DTransportOpen.crossGapTracked_m131A` (a tracked crossed borrow in the gap keeps its
  typings);
* `Env.ActCrossKeepG_m131A.keptT_thaw`: clause and row give what the carry consumes, in the
  carry's contexts `Γ.thaw^Ω` (`Env.keep_thaw_m131A`).

The gap predicates (`Env.CrossRecGap` and the leaf failures `Env.CrossLbW`, `Env.CrossLbN`,
`Env.CrossLbWE`, with the BC failures `BC.TgtFailQOf`, `BC.SrcFailQOf`, `BC.SrcNFOf` and their
`BC.LftCtx.KillDescCkr`, `BC.Ty.GAtQCkr`) are moved here, unchanged, from `ExitCrossKeepRec.lean`
(round m133A), so that the step definitions and the residue row can name them. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m15): the contexts reached from `Γ₀` by killing. -/
inductive LftCtx.KillDescCkr (Γ₀ : LftCtx) : LftCtx → Prop
  | refl : LftCtx.KillDescCkr Γ₀ Γ₀
  | kill {Γ : LftCtx} (c : Option Lifetime) :
      LftCtx.KillDescCkr Γ₀ Γ → LftCtx.KillDescCkr Γ₀ (Γ.killOpt c)

/-- Proof-only (round m15): **a covariant position of a type** — the structural steps
    (`Ty.StructAt`), and the steps of the right rules and of Subtype-Cons-Adt (the inner type of a
    loan, the mutable loan / borrow behind a reserved type, an instantiated field type of an
    existential-free constructor of a folded ADT). The flag is `true` iff every step is
    structural. Round m26: the mutable-borrow steps carry a side condition `Pm` on their region
    (`Ty.GAtCkr` is `Pm = True`; the keep's own path records that its target borrows are not dead,
    `Ty.GAtLiveCkr`). -/
inductive Ty.GAtQCkr (D : DeclCtx) (Pm : Option LftVar → Prop) : Bool → Ty → Ty → Prop
  | nil {t : Ty} : Ty.GAtQCkr D Pm true t t
  | box {f : Bool} {τ n : Ty} : Ty.GAtQCkr D Pm f τ n → Ty.GAtQCkr D Pm f (.box τ) n
  | tuple {f : Bool} {τs : List Ty} {i : Nat} {τ n : Ty} :
      τs[i]? = some τ → Ty.GAtQCkr D Pm f τ n → Ty.GAtQCkr D Pm f (.tuple τs) n
  | cons {f : Bool} {T : String} {m : Nat} {τs υs : List Ty} {k : Nat} {υ n : Ty} :
      υs[k]? = some υ → Ty.GAtQCkr D Pm f υ n → Ty.GAtQCkr D Pm f (.cons T m τs υs) n
  | mutBorrow {f : Bool} {β : Option LftVar} {p c n : Ty} :
      Pm β → Ty.GAtQCkr D Pm f c n → Ty.GAtQCkr D Pm f (.mutBorrow β p c) n
  | mutLoan {f : Bool} {β : Option LftVar} {τ n : Ty} :
      Ty.GAtQCkr D Pm f τ n → Ty.GAtQCkr D Pm false (.mutLoan β τ) n
  | shrLoan {f : Bool} {β : Option LftVar} {τ n : Ty} :
      Ty.GAtQCkr D Pm f τ n → Ty.GAtQCkr D Pm false (.shrLoan β τ) n
  | resLoan {f : Bool} {α β : Option LftVar} {τ_p τ_c τ_f n : Ty} :
      Ty.GAtQCkr D Pm f (.mutLoan β τ_f) n →
        Ty.GAtQCkr D Pm false (.resLoan α τ_p τ_c β τ_f) n
  | resBorrow {f : Bool} {α β : Option LftVar} {τ_p τ_f n : Ty} :
      Ty.GAtQCkr D Pm f (.mutBorrow β τ_f τ_p) n →
        Ty.GAtQCkr D Pm false (.resBorrow α τ_p β τ_f) n
  | adt {f : Bool} {T : String} {T_d : TypeDecl} {m : Nat} {αs : List (Option LftVar)}
      {τs : List Ty} {k : Nat} {φ n : Ty} :
      D.HasTypeDecl T T_d → (T_d.fieldTypes m (αs.map LftVar.toFree?) τs)[k]? = some φ →
      Ty.GAtQCkr D Pm f φ n → Ty.GAtQCkr D Pm false (.adt T αs τs) n

/-- Proof-only (round m15): **a leaf failure `Lb` at a covariant position of the target `t`**, in
    a kill descendant of `Γ₀`. -/
def TgtFailQOf (D : DeclCtx) (Pm : Option LftVar → Prop) (Γ₀ : LftCtx)
    (Lb : LftCtx → LftSet → Ty → Prop) (t : Ty) : Prop :=
  ∃ (f : Bool) (Γ : LftCtx) (Α : LftSet) (n : Ty), LftCtx.KillDescCkr Γ₀ Γ ∧
    Ty.GAtQCkr D Pm f t n ∧ Lb Γ Α n

/-- Proof-only (round m15): **a leaf failure inside the promise of a mutable borrow of the source
    `s` crossed by the path `P`**. -/
def SrcFailQOf (D : DeclCtx) (Pm : Option LftVar → Prop) (Γ₀ : LftCtx)
    (Lb : LftCtx → LftSet → Ty → Prop) (s : Ty) (P : PathElems) : Prop :=
  ∃ (Q₁ Q₂ : PathElems) (a₁ : Option LftVar) (p₁ c₁ : Ty), P = Q₁ ++ .deref :: Q₂ ∧
    Ty.StructAt s Q₁ (.mutBorrow a₁ p₁ c₁) ∧ TgtFailQOf D Pm Γ₀ Lb p₁

/-- Proof-only (round m26): **a mutable borrow of the source `s` crossed by `P` that is not
    forgettable in a kill descendant of `Γ₀`** — where the keep's Dead-Right switch at a dead
    target borrow is unavailable (crate O3S, `reports/bc3-w4-m26.md` §C1); round m29: with the
    leaf failure `Lb` below the dead target node that the switch was to pass
    (`reports/bc3-inv-liveD.md` §1). -/
def SrcNFOf (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (Lb : LftCtx → LftSet → Ty → Prop)
    (s : Ty) (P : PathElems) : Prop :=
  ∃ (Q₁ Q₂ : PathElems) (a₁ : Option LftVar) (p₁ c₁ : Ty) (Γ : LftCtx) (Α : LftSet),
    P = Q₁ ++ .deref :: Q₂ ∧ Ty.StructAt s Q₁ (.mutBorrow a₁ p₁ c₁) ∧
    LftCtx.KillDescCkr Γ₀ Γ ∧ ¬ Forgettable D Δ Γ Α false (.mutBorrow a₁ p₁ c₁) ∧
    ∃ (Γ' : LftCtx) (Α' : LftSet) (n : Ty), LftCtx.KillDescCkr Γ₀ Γ' ∧ Lb Γ' Α' n

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only (G-out′, round m15): **the WRAP leaf failure, in `Γ^Ω`**: a mutable-borrow type
    whose region is a hidden, unprotected lifetime below the violator's view `α`. -/
def Env.CrossLbW (Γ : BC.LftCtx) (Ω : Env) (α : Lifetime) :
    BC.LftCtx → BC.LftSet → BC.Ty → Prop :=
  fun _ _ n => ∃ (b : Option Lifetime) (b₀ : Lifetime) (p' c' : BC.Ty), b = some b₀ ∧
    n = .mutBorrow b p' c' ∧ b₀ ∈ Ω.hidden ∧ b₀ ∉ Env.prot Γ Ω ∧
    BC.LftLe (Env.hctx Γ Ω) (some b₀) (some α)

/-- Proof-only (G-out′, rounds m15–m16): **the ActNORM index failure, in `Γ^Ω`**: a dead
    mutable-borrow type whose index has, in the filter below `α`, a hidden, unprotected member
    below `α`. -/
def Env.CrossLbNIdx (Γ : BC.LftCtx) (Ω : Env) (α : Lifetime) :
    BC.LftCtx → BC.LftSet → BC.Ty → Prop :=
  fun Γ' Α' n =>
    ∃ (β : Option Lifetime) (p' c' : BC.Ty) (g : Lifetime), n = .mutBorrow β p' c' ∧
      g ∈ Ω.hidden ∧ g ∉ Env.prot Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) (some g) (some α) ∧
      some g ∈ BC.LftSet.filterLe Γ' (some α) Α'

/-- Proof-only (G-out′, round m15): **the ActNORM leaf failure, in `Γ^Ω`**: the WRAP one
    (`Env.CrossLbW`) or the index one (`Env.CrossLbNIdx`). -/
def Env.CrossLbN (Γ : BC.LftCtx) (Ω : Env) (α : Lifetime) :
    BC.LftCtx → BC.LftSet → BC.Ty → Prop :=
  fun Γ' Α' n => Env.CrossLbW Γ Ω α Γ' Α' n ∨ Env.CrossLbNIdx Γ Ω α Γ' Α' n

/-- Proof-only (round m26): the side condition of the keep's covariant positions in `Γ^Ω`: the
    target mutable borrows passed are not dead (a dead one is passed by the Dead-Right switch). -/
def Env.LivePm (Γ : BC.LftCtx) (Ω : Env) : Option BC.LftVar → Prop :=
  fun β => ¬ BC.LftDead (Env.hctx Γ Ω) (BC.LftVar.toFree? β)

/-- Proof-only (G-out′, round m15): **where the replacement of the violator `M` at the
    structural path `P` of a crossed borrow's content `σ₀` may break that borrow's typing
    against its promise `σ`** (`BC.KeepCkr.keep`): the leaf failure `Lb` at a covariant position
    of `σ`, or inside the promise of a mutable borrow of `σ₀` crossed by `P`. -/
def Env.CrossRecGap (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Lb : BC.LftCtx → BC.LftSet → BC.Ty → Prop) (σ₀ : BC.Ty) (P : BC.PathElems) (σ : BC.Ty) :
    Prop :=
  BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Lb σ ∨
    BC.SrcFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Lb σ₀ P ∨
    BC.SrcNFOf D Δ (Env.hctx Γ Ω) Lb σ₀ P

/-- Proof-only (round m21): **the WRAP leaf failure of `BC.KeepCkr.wrap` at a wrapped borrow of
    region `a`** (any region; `Env.CrossLbW` refines it for the walk's hidden, unprotected
    violator): a mutable-borrow type of the target whose region is not dead and below `a`. -/
def Env.CrossLbWE (a : Option Lifetime) : BC.LftCtx → BC.LftSet → BC.Ty → Prop :=
  fun Γ' _ n => ∃ (b : Option Lifetime) (p' c' : BC.Ty), n = .mutBorrow b p' c' ∧
    ¬ BC.LftDead Γ' b ∧ BC.LftLe Γ' b a

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m133A): **a pair of lifetimes tracked at the depth `k`** of the family
    `(L, Φ)` — the initial lifetime, or the current one, in `L k` and not in `Φ k` (the premise
    the kill-steps and the outer-view kill-steps read at a crossed borrow). -/
def Env.TrackedAt_m133A (L Φ : Nat → Finset Lifetime) (k : Nat) (α₀ : Lifetime)
    (α : Option Lifetime) : Prop :=
  (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k

/-- **What the kill carry consumes at a crossing step** (round m131A; content `c` rewritten into
    `c'` at the end of the path `P`): every mutable borrow crossed by `P` and satisfying `T` keeps,
    with its new current, every typing against its promise in a killed context of `Ξ`. -/
def Env.ActCrossKeptT_m131A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (T : Lifetime → Option Lifetime → Prop) (c c' : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    T α₀ α →
    ∀ b : Option Lifetime, HasType D Δ (Ξ.killOpt b) ∅ w τ_p → HasType D Δ (Ξ.killOpt b) ∅ w' τ_p

/-- "No crossed borrow is tracked" (the form of the former route) implies it. -/
theorem Env.ActCrossKeptT_m131A.of_untracked {Ξ : BC.LftCtx}
    {T : Lifetime → Option Lifetime → Prop} {c c' : Value} {P : PathElems}
    (h : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ T α₀ α) :
    Env.ActCrossKeptT_m131A D Δ Ξ T c c' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hP hr _ hT => absurd hT (h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr)

/-- A smaller class of borrows. -/
theorem Env.ActCrossKeptT_m131A.mono {Ξ : BC.LftCtx}
    {T T' : Lifetime → Option Lifetime → Prop} {c c' : Value} {P : PathElems}
    (h : Env.ActCrossKeptT_m131A D Δ Ξ T c c' P) (hT : ∀ a₀ a, T' a₀ a → T a₀ a) :
    Env.ActCrossKeptT_m131A D Δ Ξ T' c c' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' ht =>
    h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' (hT α₀ α ht)

/-- **The step clause** (round m131A; outer-frame guard, for `Env.ExitWrapStepAct` and
    `Env.ActNormStep`): every mutable borrow crossed by `P` keeps its typings in every killed
    context of `Ξ`, or is in the gap `G` (read at the crossed borrow's path, the path below it, its
    promise and its currents). -/
def Env.ActCrossKeepG_m131A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (G : PathElems → PathElems → BC.Ty → Value → Value → Prop) (c c' : Value) (P : PathElems) :
    Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    (∀ b : Option Lifetime, HasType D Δ (Ξ.killOpt b) ∅ w τ_p →
      HasType D Δ (Ξ.killOpt b) ∅ w' τ_p) ∨ G P₁ P₂ τ_p w w'

/-- No crossing: the clause holds. -/
theorem Env.ActCrossKeepG_m131A.of_noCross {Ξ : BC.LftCtx}
    {G : PathElems → PathElems → BC.Ty → Value → Value → Prop} {c c' : Value} {P : PathElems}
    (h : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.ActCrossKeepG_m131A D Δ Ξ G c c' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hP hr _ => absurd hr (h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP)

/-- **The gap of an activated WRAP** (round m133A): the wrapped node `n` is a mutable borrow of
    region `a`, and the crossed borrow (promise `σ`, old current `w`, the wrapped node at the path
    `P₂` below it) is in the gap of `Env.wrapCross_retype_or_recE`. -/
def Env.WrapGap_m133A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (n : Value) :
    PathElems → PathElems → BC.Ty → Value → Value → Prop :=
  fun _ P₂ σ w _ => ∃ (ℓ : LoanId) (α₀ : Lifetime) (a : Option Lifetime) (pM0 pM : BC.Ty)
    (v : Value), n = .mutBorrow ℓ α₀ a pM0 pM v ∧
    Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbWE a) w.toBC (PathElems.toBCS P₂) σ

/-- **The gap of an activated NORM** (round m133A): the normed borrow's view is `some a`, and the
    crossed borrow is in the gap of `Env.normCross_retype_or_rec`. -/
def Env.NormGap_m133A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (α : Option Lifetime) : PathElems → PathElems → BC.Ty → Value → Value → Prop :=
  fun _ P₂ σ w _ => ∃ a, α = some a ∧
    Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbN Γ Ω a) w.toBC (PathElems.toBCS P₂) σ

/-- Proof-only (round m133A): **the write of an outer-frame activated rewrite with its gap**, as
    the residue row `Env.P3DTransportOpen.crossGapTracked_m131A` reads it: a `⊥`-wrap of a node `n`
    at `P` of the content `c` with the WRAP gap of `n`, or a NORM of a mutable borrow at `P` (with
    its full form) with the NORM gap of its view. -/
def Env.ActCrossWrite_m133A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (c : Value) (P : PathElems) (c' : Value)
    (G : PathElems → PathElems → BC.Ty → Value → Value → Prop) : Prop :=
  (∃ (n : Value) (τ_b : BC.Ty), Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
    CompatType D n τ_b ∧ G = Env.WrapGap_m133A D Δ Γ Ω n) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Write c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∧ G = Env.NormGap_m133A D Δ Γ Ω α)

/-- **The statement of the one residue row** (round m131A; the constructor
    `Env.P3DTransportOpen.crossGapTracked_m131A`, read at the depth's trackedness `T` and at the
    step's gap `G`): a crossed borrow that is tracked and in the gap keeps its typings. -/
def Env.CrossGapTracked_m131A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (T : Lifetime → Option Lifetime → Prop)
    (G : PathElems → PathElems → BC.Ty → Value → Value → Prop) (c c' : Value) (P : PathElems) :
    Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    T α₀ α → G P₁ P₂ τ_p w w' →
    ∀ b : Option Lifetime, HasType D Δ (Ξ.killOpt b) ∅ w τ_p → HasType D Δ (Ξ.killOpt b) ∅ w' τ_p

/-- **The keep lemmas' contexts are the carry's** (round m131A): a typing kept in every killed
    context of `Γ^Ω` is kept in every killed context of `Γ.thaw^Ω`. -/
theorem Env.keep_thaw_m131A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {u₀ u : Value} {σ : BC.Ty}
    (h : ∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) :
    ∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ.thaw Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ.thaw Ω).killOpt c) ∅ u σ := by
  intro c ht
  have hthaw : BC.Ctx.Le Γ.thaw Γ := ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩
  have h₁ : BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ Ω) :=
    Env.hctx_le_mono hthaw hhw.not_live hhw.not_live
  have h₂ : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ.thaw Ω) := Env.hctx_le_thaw Γ Ω
  exact HasType.mono (h₂.kill c) (h c (HasType.mono (h₁.kill c) ht))

/-- **The consumer** (round m131A, in the carry's contexts): the step clause in `Γ^Ω` and the row in
    `Γ.thaw^Ω` give what the carry reads. -/
theorem Env.ActCrossKeepG_m131A.keptT_thaw {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {T : Lifetime → Option Lifetime → Prop}
    {G : PathElems → PathElems → BC.Ty → Value → Value → Prop} {c c' : Value} {P : PathElems}
    (h : Env.ActCrossKeepG_m131A D Δ (Env.hctx Γ Ω) G c c' P)
    (hrow : Env.CrossGapTracked_m131A D Δ (Env.hctx Γ.thaw Ω) T G c c' P) :
    Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ.thaw Ω) T c c' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hT b ht
  rcases h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' with hk | hg
  · exact Env.keep_thaw_m131A hhw hk b ht
  · exact hrow P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hT hg b ht

/-- **The crossed borrow's new current** (round m133A): a write at `P₁ ++ deref :: P₂` through the
    mutable borrow read at `P₁` leaves at `P₁` the same borrow with the written current. -/
theorem Read.write_cross_m133A {c c' x w w' : Value} {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hr : Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hw : Write c (P₁ ++ .deref :: P₂) x c')
    (hww : Write w P₂ x w') : Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₂⟩ := Write.split hw
  obtain rfl := Read.det hr₁ hr
  have hw₁' : Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.deref :: P₂) x
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := .derefMutBorrow rfl rfl rfl hww
  obtain rfl := Write.det hw₁ hw₁'
  exact Write.readback hw₂

/-! ### The kept form (round m150D, plan P4 of `reports/bc3-wD-m147.md` Checkpoint 3.2)

A step that keeps EVERY crossed borrow (`Env.ActCrossKeptT_m131A` at the trivial class) satisfies
the step clause at any gap, the statement of the residue row
`Env.P3DTransportOpen.crossGapTracked_m131A`, and gives the kept typings at the carry's context
`Γ.thaw^Ω` for any class of borrows. Ported from `Tests/M147DClimbScratch.lean` (kernel-checked
there, unchanged). -/

/-- (K) is the left disjunct of the step clause, at every gap. -/
theorem Env.ActCrossKeptT_m131A.keepG_m147D {Ξ : BC.LftCtx} {c c' : Value} {P : PathElems}
    (h : Env.ActCrossKeptT_m131A D Δ Ξ (fun _ _ => True) c c' P)
    (G : PathElems → PathElems → BC.Ty → Value → Value → Prop) :
    Env.ActCrossKeepG_m131A D Δ Ξ G c c' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' =>
    .inl (h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' trivial)

/-- For a step that keeps every crossed borrow in every killed context of `Ξ`, the statement of
    the residue row `Env.P3DTransportOpen.crossGapTracked_m131A` holds at `Ξ` (no row needed). -/
theorem Env.CrossGapTracked_m131A.of_kept_m147D {Ξ : BC.LftCtx} {c c' : Value} {P : PathElems}
    (h : Env.ActCrossKeptT_m131A D Δ Ξ (fun _ _ => True) c c' P)
    (T : Lifetime → Option Lifetime → Prop)
    (G : PathElems → PathElems → BC.Ty → Value → Value → Prop) :
    Env.CrossGapTracked_m131A D Δ Ξ T G c c' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' _ _ =>
    h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' trivial

/-- The kept typings at the carry's context `Γ.thaw^Ω`, at any class of borrows (what
    `Env.ExitWrapStepAct.killCarry_m133A` consumes). -/
theorem Env.ActCrossKeptT_m131A.thaw_m147D {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {c c' : Value} {P : PathElems}
    (h : Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P)
    (T : Lifetime → Option Lifetime → Prop) :
    Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ.thaw Ω) T c c' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' _ =>
    Env.keep_thaw_m131A hhw (h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' trivial)

end BorrowCheck.LLBCA

end
