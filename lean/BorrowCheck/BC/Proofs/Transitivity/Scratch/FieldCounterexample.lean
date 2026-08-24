/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldCounterexample —
  **a scratch experiment, not part of the construction.**

  This module machine-checks §5 of `reports/report-inve-design.md`: the claim
  that the ADT *field* descent has a `comp₁`-flat, `comp₂`-rising instance on a
  chain produced *directly* by `GenChain.Reachable.entry`, so that the `MLt`
  the recursive call needs is false.

  ⚠⚠ **NOT DELETABLE — this note used to say the module "is isolated so it can be deleted in
  one command", and that is FALSE.**  Nothing in `BorrowCheck.BC` proper imports it (that half
  is still true, so no `sorry` here reaches `Subtype.trans`), but **four `Scratch/` modules do**:
  `Scratch/FieldBlockWall.lean`, `Scratch/StampedFreshness.lean`,
  `Scratch/CompFeasibility.lean` and `Scratch/DecidableCoverageProbe.lean`, plus the
  `Scratch.lean` aggregator.  ⛔ Deleting this file breaks all of them.  Check
  `grep -rn "Scratch.FieldCounterexample" lean/` before touching it.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace FieldCE

/-! ## §5.1 — the declarations -/

/-- `T⟨X⁺⟩ = C₀(box X)`. -/
def Tdecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors := [⟨[.box (.var "X")]⟩]
  move := none
  forget := none
  «end» := [true]
  lifetimeConstraints := ∅

/-- The closed value `b` used as `S`'s only declared field type. -/
def bClosed : Value := .cons "T" 0 [] [.adt "S" [] [.lit .i32]] [.box (.adt "S" [] [.lit .i32])]

/-- `S⟨W⁺⟩ = C₀(b)` with `b` **closed**, so `b.substDecl S [] ρ = b`. -/
def Sdecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"W", .covariant⟩]
  constructors := [⟨[bClosed]⟩]
  move := none
  forget := none
  «end» := [false]
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨fun s => if s = "T" then some Tdecl else if s = "S" then some Sdecl else none⟩

theorem lookup_T : D.lookup "T" = Tdecl := rfl
theorem lookup_S : D.lookup "S" = Sdecl := rfl

/-! ## §5.2 — the values -/

/-- `L := S⟨i32⟩`. -/
def L : Value := .adt "S" [] [.lit .i32]
/-- `m := T⟨L⟩`. -/
def m : Value := .adt "T" [] [L]
/-- `b := T.C₀⟨L⟩ (box L)` — the closed declared field type of `S`. -/
def b : Value := .cons "T" 0 [] [L] [.box L]
/-- `A := S.C₀⟨i32⟩ (m)`. -/
def A : Value := .cons "S" 0 [] [.lit .i32] [m]
/-- `a := T⟨A⟩`. -/
def a : Value := .adt "T" [] [A]

theorem b_eq : b = bClosed := rfl

/-! The ambient contexts.  Every value is closed and lifetime-free, so the empty
    contexts do. -/
abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty

/-! ## The two substitution facts the assembly needs -/

theorem fieldTypes_T_L : (D.lookup "T").fieldTypes 0 [] [L] = [Value.box L] := by
  simp [DeclCtx.lookup, D, Tdecl, TypeDecl.fieldTypes, TypeDecl.ctor,
    Value.substDecl, TypeDecl.tyArg, L]

theorem fieldTypes_S_lit : (D.lookup "S").fieldTypes 0 [] [.lit .i32] = [b] := by
  simp [DeclCtx.lookup, D, Sdecl, TypeDecl.fieldTypes, TypeDecl.ctor,
    Value.substDecl, bClosed, b, L]

/-! ## §5.3 — the three derivations

The report builds the two ADT *headers* with `Subtype-Adt` and a `Subtype-Refl`
type-argument premise.  We use `Subtype-Refl` directly: it is the same
derivation up to a node-free wrapper (`SubtypeT.nodes_refl`,
`SubtypeTNodes.lean:288`), so no node count changes. -/

/-- `h₂`'s single field premise, `box L ≤ box L`, by **Subtype-Box**.

    The report used `Subtype-Refl` here.  We use `Subtype-Box` instead — it has
    the same (empty) node set, but it is **not** `Gen.isRefl?`
    (`Step/Normalise.lean:363–370`), so the child chain of the field descent
    keeps two elements under `normaliseFull`.  That closes the escape the report
    itself flagged in §9.2. -/
def h₂field : SubtypeT D Δ Γ (Value.box L) (Value.box L) :=
  .box rfl rfl (.refl rfl)

/-- `h₂ : m ≤ b`, by **Subtype-Adt-Struct**.  Its field premise is
    `box L ≤ box L`. -/
def h₂ : SubtypeT D Δ Γ m b :=
  .adtStruct (T := "T") (αs := []) (τs := [L]) (αs' := []) (τs' := [L])
    (υs := [.box L]) (τf := [.box L]) 0 rfl rfl rfl (.refl rfl) fieldTypes_T_L rfl
    (fun k hk => match k, hk with
      | 0, _ => h₂field
      | (_ + 1), hk => absurd hk (by simp))

/-- `q : A ≤ L`, by **Subtype-Cons-Adt**.  Its single field premise **is `h₂`** —
    this is the twin the whole refutation turns on. -/
def q : SubtypeT D Δ Γ A L :=
  .consAdt (T := "S") (n := 0) (αs := []) (τs := [.lit .i32]) (αs' := [])
    (τs' := [.lit .i32]) (υs := [m]) (τf := [b]) 0 rfl rfl (.refl rfl) (by decide)
    fieldTypes_S_lit rfl
    (fun k hk => match k, hk with
      | 0, _ => h₂
      | (_ + 1), hk => absurd hk (by simp))

/-- `h₁ : a ≤ m`, by **Subtype-Adt**, with `q` as its only type-argument
    premise. -/
def h₁ : SubtypeT D Δ Γ a m :=
  .adt (T := "T") (αs := []) (τs := [A]) (αs' := []) (τs' := [L]) rfl rfl rfl
    (fun i hi => by simp at hi) rfl
    (fun j hj => match j, hj with
      | 0, _ => .covariant q
      | (_ + 1), hj => absurd hj (by simp))

/-! ## §5.4 — the chain, and that it is reachable -/

/-- The entry chain `a ≤ m ≤ b`. -/
def c : GenChain D Δ Γ .covariant a b :=
  .cons (.base (.covariant h₁)) (.single (.base (.covariant h₂)))

/-- **The chain is reachable — by `Reachable.entry`, not by assumption.** -/
theorem c_reachable : c.Reachable :=
  GenChain.Reachable.entry (.covariant h₁) (.covariant h₂)

/-! ## The node computations

`DerivSkel.card` is `noncomputable` (`Classical.decEq`), so nothing here is
decided: the node *lists* are computed by `simp` from the `nodes` equations and
the cardinalities are then obtained from `List.dedup`. -/

/-- The skeleton of a `Subtype-Refl` step. -/
def skRefl (x y : Value) : DerivSkel := .sub .refl 0 x y []

/-- `u₂`, the `Subtype-Adt-Struct` node of `h₂`. -/
def u₂ : DerivSkel :=
  .sub .adtStruct 0 m b [skRefl m m, .sub .box 0 (.box L) (.box L) [skRefl L L]]
/-- `uq`, the `Subtype-Cons-Adt` node inside `h₁`. -/
def uq : DerivSkel := .sub .consAdt 0 A L [skRefl L L, u₂]

theorem skel_h₂ : h₂.skel = u₂ := rfl
theorem skel_q : q.skel = uq := rfl

theorem nodes_u₂ : u₂.nodes = [u₂] := by
  rw [u₂, DerivSkel.nodes_unfold .adtStruct rfl]
  simp [skRefl, DerivSkel.nodes, SubTag.isUnfold]

theorem nodes_uq : uq.nodes = [uq, u₂] := by
  conv_lhs => rw [uq]
  rw [DerivSkel.nodes_unfold .consAdt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, skRefl, DerivSkel.nodes_ordinary .refl rfl, List.map_nil,
    List.flatten_nil, List.nil_append, nodes_u₂]
  rfl

theorem nodes_h₂ : h₂.nodes = [u₂] := by
  rw [SubtypeT.nodes, skel_h₂, nodes_u₂]

theorem nodes_q : q.nodes = [uq, u₂] := by
  rw [SubtypeT.nodes, skel_q, nodes_uq]

/-- The skeleton of `h₁`: an ordinary `Subtype-Adt` node over the covariant
    wrapper of `uq`. -/
def uh₁ : DerivSkel := .sub .adt 0 a m [.subV .covariant .covariant A L [uq]]

theorem skel_h₁ : h₁.skel = uh₁ := rfl

theorem nodes_h₁ : h₁.nodes = [uq, u₂] := by
  rw [SubtypeT.nodes, skel_h₁]
  conv_lhs => rw [uh₁]
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, DerivSkel.nodes, nodes_uq]

/-- **`c` holds exactly two distinct nodes, with `u₂` twice.** -/
theorem nodes_c : c.nodes = [uq, u₂, u₂] := by
  show (Gen.nodes _) ++ (Gen.nodes _) = _
  show (SubtypeVT.covariant h₁).nodes ++ (SubtypeVT.covariant h₂).nodes = _
  rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant, nodes_h₁, nodes_h₂]
  rfl

theorem uq_ne_u₂ : uq ≠ u₂ := by
  intro h
  rw [uq, u₂] at h
  exact absurd (DerivSkel.sub.inj h).1 (by decide)

/-- **`comp₁` of the entry chain is `2`.** -/
theorem comp₁_c : c.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_c, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by simp [uq_ne_u₂])]
  rw [List.dedup_cons_of_mem (by simp)]
  rw [List.dedup_cons_of_notMem (by simp)]
  simp

/-! ## §9.1 — the well-formedness side conditions

The report flagged four risks it had not checked.  All four are discharged
here.  Nothing above this point needed any of them: the derivations and the
chain exist unconditionally.  They are needed for the *child*, which is a
`Gen.subst`, and for `composeFuel`'s own `hD`. -/

theorem mem_T : D.Mem "T" := by simp [DeclCtx.Mem, D]
theorem mem_S : D.Mem "S" := by simp [DeclCtx.Mem, D]

theorem consistent_T : Tdecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Tdecl, Value.allLifetimes, Value.typeVars, TypeDecl.boundLifetimes,
      TypeDecl.boundTypeVars, Value.noEmptyLifetime]

theorem consistent_S : Sdecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Sdecl, bClosed, Value.allLifetimes, Value.typeVars,
      TypeDecl.boundLifetimes, TypeDecl.boundTypeVars, Value.noEmptyLifetime]

theorem wfCtors_T : Tdecl.WellFormedCtors D := by
  intro C hC i hi
  simp only [Tdecl, List.mem_singleton] at hC
  subst hC
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  show (Value.box (.var "X")).WellFormed D Tdecl.boundTyVarCtx
  simp [TypeDecl.boundTyVarCtx, Tdecl, TypeDecl.boundTypeVars]

theorem wfVar_T : Tdecl.WfVarianceCond D := by
  intro C hC τ hτ
  simp only [Tdecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact .box rfl (.var (i := 0) (by simp [Tdecl]) rfl rfl (by rfl))

theorem wfEndable_T : WfEndable D Tdecl.tyVarCtx Tdecl.lftCtx Tdecl
    (.box (.var "X")) := by
  show WfEndable D Tdecl.tyVarCtx Tdecl.lftCtx Tdecl (Value.var "X")
  simp [WfEndable, TypeDecl.tyVarEndable, Tdecl]

theorem wfLft_T : Tdecl.WfLftConstraints D := by
  intro C hC τ hτ
  simp only [Tdecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact wfEndable_T

theorem wf_T : Tdecl.WellFormed D :=
  ⟨consistent_T, wfCtors_T, wfVar_T, by simp [TypeDecl.WfMoveable, Tdecl],
    ⟨by simp [Tdecl], by simp [Tdecl]⟩, wfLft_T⟩

/-! ### `S` -/

theorem wf_L : L.WellFormed D Sdecl.boundTyVarCtx := by
  rw [L, Value.WellFormed.adt_iff, lookup_S]
  exact ⟨⟨mem_S, rfl, rfl⟩, by simp⟩

theorem wfCtors_S : Sdecl.WellFormedCtors D := by
  intro C hC i hi
  simp only [Sdecl, List.mem_singleton] at hC
  subst hC
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  show bClosed.WellFormed D Sdecl.boundTyVarCtx
  rw [show bClosed = Value.cons "T" 0 [] [L] [.box L] from rfl,
    Value.WellFormed.cons_iff]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Value.WellFormed.adt_iff, lookup_T]
    exact ⟨⟨mem_T, rfl, rfl⟩, by
      intro τ hτ
      simp only [List.mem_singleton] at hτ
      subst hτ
      exact wf_L⟩
  · rw [lookup_T]; simp [Tdecl]
  · rw [fieldTypes_T_L]
  · intro k hk hk'
    simp only [List.length_cons, List.length_nil] at hk'
    have hk0 : k = 0 := by omega
    subst hk0
    rw [List.getElem_of_eq fieldTypes_T_L hk]
    exact .refl rfl
  · intro υ hυ
    simp only [List.mem_singleton] at hυ
    subst hυ
    rw [Value.WellFormed.box_iff]
    exact wf_L

theorem wfVar_S : Sdecl.WfVarianceCond D := by
  intro C hC τ hτ
  simp only [Sdecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  have hL : WfVariance D false .covariant Sdecl L :=
    .adt (U := "S") (αs := []) (τs := [.lit .i32]) rfl (by rw [lookup_S]; simp [Sdecl])
      (by intro i hi; simp at hi) (by rw [lookup_S]; simp [Sdecl])
      (fun j hj => by
        have : j = 0 := by simpa using hj
        subst this
        exact .lit rfl)
  exact .cons (U := "T") (n := 0) (αs := []) (τs := [L]) (υs := [.box L]) rfl
    (.adt (U := "T") (αs := []) (τs := [L]) rfl
      (by rw [lookup_T]; simp [Tdecl]) (by intro i hi; simp at hi)
      (by rw [lookup_T]; simp [Tdecl])
      (fun j hj => by
        have : j = 0 := by simpa using hj
        subst this
        exact hL))
    (fun k hk => by
      have : k = 0 := by simpa using hk
      subst this
      exact .box rfl hL)

theorem wfEndable_L : WfEndable D Sdecl.tyVarCtx Sdecl.lftCtx Sdecl L := by
  refine ⟨⟨mem_S, ?_⟩, ?_, ?_⟩
  · show WfEndablesSel D Sdecl.tyVarCtx Sdecl.lftCtx Sdecl [Value.lit .i32]
      (D.lookup "S").«end»
    rw [lookup_S]
    exact ⟨by simp [Sdecl], trivial⟩
  · intro cst hcst
    rw [lookup_S] at hcst
    simp [Sdecl] at hcst
  · intro C hC
    rw [lookup_S] at hC
    simp [Sdecl] at hC

theorem wfLft_S : Sdecl.WfLftConstraints D := by
  intro C hC τ hτ
  simp only [Sdecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  refine ⟨⟨⟨mem_T, ?_⟩, ?_, ?_⟩, ?_⟩
  · show WfEndablesSel D Sdecl.tyVarCtx Sdecl.lftCtx Sdecl [L]
      (D.lookup "T").«end»
    rw [lookup_T]
    exact ⟨fun _ => wfEndable_L, trivial⟩
  · intro cst hcst
    rw [lookup_T] at hcst
    simp [Tdecl] at hcst
  · intro C hC
    rw [lookup_T] at hC
    simp [Tdecl] at hC
  · exact ⟨wfEndable_L, trivial⟩

theorem wf_S : Sdecl.WellFormed D :=
  ⟨consistent_S, wfCtors_S, wfVar_S, by simp [TypeDecl.WfMoveable, Sdecl],
    ⟨by simp [Sdecl], by simp [Sdecl]⟩, wfLft_S⟩

/-- **§9.1 risk 4 is discharged: the declaration context is well formed.** -/
theorem wf_D : D.WellFormed := by
  intro T hT
  by_cases h1 : T = "T"
  · subst h1; rw [lookup_T]; exact wf_T
  · by_cases h2 : T = "S"
    · subst h2; rw [lookup_S]; exact wf_S
    · exact absurd hT (by simp [DeclCtx.Mem, D, h1, h2])

/-! ## The endpoint well-formedness `composeFuel` asks for -/

theorem wf_m : m.WellFormed D Δ := by
  rw [m, Value.WellFormed.adt_iff, lookup_T]
  refine ⟨⟨mem_T, rfl, rfl⟩, ?_⟩
  intro τ hτ
  simp only [List.mem_singleton] at hτ
  subst hτ
  rw [L, Value.WellFormed.adt_iff, lookup_S]
  exact ⟨⟨mem_S, rfl, rfl⟩, by simp⟩

theorem wf_L' : L.WellFormed D Δ := by
  rw [L, Value.WellFormed.adt_iff, lookup_S]
  exact ⟨⟨mem_S, rfl, rfl⟩, by simp⟩

/-- `b`, the right end of the chain, is well formed. -/
theorem wf_b : b.WellFormed D Δ := by
  rw [b, Value.WellFormed.cons_iff]
  refine ⟨wf_m, ⟨by rw [lookup_T]; simp [Tdecl], by rw [fieldTypes_T_L], ?_⟩, ?_⟩
  · intro k hk hk'
    simp only [List.length_cons, List.length_nil] at hk'
    have hk0 : k = 0 := by omega
    subst hk0
    rw [List.getElem_of_eq fieldTypes_T_L hk]
    exact .refl rfl
  · intro υ hυ
    simp only [List.mem_singleton] at hυ
    subst hυ
    rw [Value.WellFormed.box_iff]
    exact wf_L'

/-- `Compat D b m`, needed by `A`'s well-formedness. -/
theorem compat_b_m : Compat D b m :=
  .consAdt (T := "T") (n := 0) (αs := []) (τs := [L]) (αs' := []) (τs' := [L])
    (υs := [.box L]) (τf := [.box L]) rfl rfl (.refl rfl) (by decide)
    fieldTypes_T_L rfl
    (fun k hk => match k, hk with
      | 0, _ => .refl rfl
      | (_ + 1), hk => absurd hk (by simp))

theorem wf_A : A.WellFormed D Δ := by
  rw [A, Value.WellFormed.cons_iff]
  refine ⟨?_, ⟨by rw [lookup_S]; simp [Sdecl], by rw [fieldTypes_S_lit]; rfl, ?_⟩, ?_⟩
  · rw [Value.WellFormed.adt_iff, lookup_S]
    exact ⟨⟨mem_S, rfl, rfl⟩, by simp⟩
  · intro k hk hk'
    simp only [List.length_cons, List.length_nil] at hk'
    have hk0 : k = 0 := by omega
    subst hk0
    rw [List.getElem_of_eq fieldTypes_S_lit hk]
    exact compat_b_m
  · intro υ hυ
    simp only [List.mem_singleton] at hυ
    subst hυ
    exact wf_m

/-- `a`, the left end of the chain, is well formed. -/
theorem wf_a : a.WellFormed D Δ := by
  rw [a, Value.WellFormed.adt_iff, lookup_T]
  refine ⟨⟨mem_T, rfl, rfl⟩, ?_⟩
  intro τ hτ
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact wf_A

/-! ## §5.5 — the field descent, as `Gen.fieldBlock` would build it

`fieldBlock` is *not* wired into `Gen.asAdtField?` — that is the missing arm the
design calls for and the task forbids adding.  What is built here is exactly the
element `fieldBlock` produces from `h₁`'s own type-argument premises, applied
directly.  No new declaration is introduced and nothing existing is touched. -/

theorem substDecl_A : (Value.box (.var "X")).substDecl Tdecl [] [A] = .box A := by
  simp [Value.substDecl, TypeDecl.tyArg, Tdecl]

theorem substDecl_L : (Value.box (.var "X")).substDecl Tdecl [] [L] = .box L := by
  simp [Value.substDecl, TypeDecl.tyArg, Tdecl]

/-- `A ≤ˢ L`, the shared-subtyping premise a block carries. -/
theorem shsub_A_L : SharedSubtype D Δ Γ A L :=
  .consAdt (T := "S") (n := 0) (αs := []) (τs := [Value.lit .i32]) (αs' := [])
    (τs' := [Value.lit .i32]) (υs := [m]) (τf := [b]) rfl rfl (.refl rfl)
    (by decide) fieldTypes_S_lit rfl
    (fun k hk => match k, hk with
      | 0, _ =>
          .adtStruct (T := "T") (αs := []) (τs := [L]) (αs' := []) (τs' := [L])
            (υs := [.box L]) (τf := [.box L]) rfl rfl rfl (.refl rfl)
            fieldTypes_T_L rfl
            (fun k hk => match k, hk with
              | 0, _ => .refl rfl
              | (_ + 1), hk => absurd hk (by simp))
      | (_ + 1), hk => absurd hk (by simp))

theorem hα_T : ∀ l (hl : l < Tdecl.lifetimes.length),
    LftComp Γ (Tdecl.lifetimes[l]).variance
      (Tdecl.lftArg [] (Tdecl.lifetimes[l]).name)
      (Tdecl.lftArg [] (Tdecl.lifetimes[l]).name) := by
  intro l hl
  simp [Tdecl] at hl

theorem hτsh_T : ∀ j (hj : j < Tdecl.typeVars.length),
    SharedSubtypeV D Δ Γ (Tdecl.typeVars[j]).variance
      ((Tdecl.tyArg [A] (Tdecl.typeVars[j]).name).getD (.var (Tdecl.typeVars[j]).name))
      ((Tdecl.tyArg [L] (Tdecl.typeVars[j]).name).getD (.var (Tdecl.typeVars[j]).name)) :=
  fun j hj => match j, hj with
    | 0, _ => .covariant shsub_A_L
    | (_ + 1), hj => absurd hj (by simp [Tdecl])

theorem hok_T : SubstWfOk D Tdecl Δ [A] [L] where
  decls := wf_D
  len := rfl
  len' := rfl
  args := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact wf_A
  args' := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact wf_L'
  shape := by simp [A, L, Value.shape]

/-- The type-argument premise family of `h₁`, read by binder name: the single
    entry **is `q`**. -/
def ps_T : ∀ i, i < Tdecl.typeVars.length →
    SubtypeVT D Δ Γ (Tdecl.tyVarVariance i)
      ((Tdecl.tyArg [A] (Tdecl.tyVarName i)).getD (.var (Tdecl.tyVarName i)))
      ((Tdecl.tyArg [L] (Tdecl.tyVarName i)).getD (.var (Tdecl.tyVarName i))) :=
  fun i hi => match i, hi with
    | 0, _ => .covariant q
    | (_ + 1), hi => absurd hi (by simp [Tdecl])

/-- **The newborn block.**  `Gen.fieldBlock` at `n = 0`, `k = 0`, over the
    declared field type `box X`, carrying `h₁`'s premise family. -/
noncomputable def blk₀ :=
  Gen.fieldBlock (D := D) (Δ := Δ) (Γ := Γ) (T_d := Tdecl) (αs := []) (αs' := [])
    (τs := [A]) (τs' := [L]) wfVar_T wfCtors_T hα_T hτsh_T hok_T ps_T 0 0
    (by simp [Tdecl]) (by simp [Tdecl, TypeDecl.ctor])

/-- The same element with its endpoints displayed. -/
noncomputable def blk : Gen D Δ Γ .covariant (.box A) (.box L) :=
  (Gen.castParts substDecl_A substDecl_L blk₀.1).1

/-- **The child chain** the field descent would recurse into at `k = 0`:
    the newborn block, followed by `h₂`'s own field premise `box L ≤ box L`. -/
noncomputable def child : GenChain D Δ Γ .covariant (.box A) (.box L) :=
  .cons blk (.single (.base (.covariant h₂field)))

/-! ## §5.5 — the two measure facts -/

theorem nodes_blk : blk.nodes = [uq, u₂] := by
  rw [blk, Gen.castParts_nodes]
  show (SubtypeVT.covariant q).nodes ++ ([] : List DerivSkel) = [uq, u₂]
  rw [SubtypeVT.nodes_covariant, nodes_q]
  rfl

/-- **`comp₁` is flat across the field descent.**  Every node of `c` survives in
    the child, and the child holds nothing new. -/
theorem nodes_child : child.nodes = [uq, u₂] := by
  show blk.nodes ++ (Gen.nodes _) = _
  rw [nodes_blk]
  show [uq, u₂] ++ (SubtypeVT.covariant h₂field).nodes = _
  rw [SubtypeVT.nodes_covariant]
  rw [show h₂field.nodes = [] from by
    show DerivSkel.nodes _ = _
    rw [show h₂field.skel = DerivSkel.sub .box 0 (.box L) (.box L) [skRefl L L]
      from rfl, DerivSkel.nodes_ordinary .box rfl]
    simp [skRefl, DerivSkel.nodes, SubTag.isUnfold]]
  rfl

theorem comp₁_child : child.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_child, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by simp [uq_ne_u₂])]
  rw [List.dedup_cons_of_notMem (by simp)]
  simp

/-- **`comp₁` FLAT: `2 → 2`.** -/
theorem comp₁_flat : child.comp₁ = c.comp₁ := by
  rw [comp₁_child, comp₁_c]

/-- The entry chain carries no declared type. -/
theorem decl_c : c.decl = 0 := rfl

/-- The child carries the declared field type `box X`. -/
theorem decl_child : child.decl = sizeOf (Value.box (.var "X")) := by
  show blk.declSize + (GenChain.single _).decl = _
  rw [show (GenChain.single (Gen.base
      (SubtypeVT.covariant (D := D) (Δ := Δ) (Γ := Γ) h₂field))).decl = 0
    from rfl, Nat.add_zero, blk]
  exact (Gen.castParts substDecl_A substDecl_L blk₀.1).2.2.1

/-- **`comp₂` RISES: `0 → sizeOf (box X) > 0`.** -/
theorem decl_rises : c.decl < child.decl := by
  rw [decl_c, decl_child]
  simp only [Value.box.sizeOf_spec]
  omega

/-! ## §5.6 — the verdict

`composeFuel`'s field case would have to call `rec child … : MLt (child.comp₁,
child.decl, child.mass) (c.comp₁, c.decl, c.mass)` (`ComposeRec`,
`SubtypeTCompose.lean:139–143`).  It cannot. -/

/-- **THE COUNTEREXAMPLE.**  The `MLt` the ADT field descent needs is false on a
    chain `Reachable.entry` produces directly. -/
theorem MLt_fails :
    ¬ MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass) := by
  intro h
  rcases h with h | ⟨_, h | ⟨h, _⟩⟩
  · exact absurd h (by rw [comp₁_flat]; exact Nat.lt_irrefl _)
  · exact absurd h (Nat.not_lt.mpr (Nat.le_of_lt (by
      simpa only [decl_c] using decl_rises)))
  · exact absurd h (Nat.ne_of_gt (by simpa only [decl_c] using decl_rises))

/-- The same statement, packaged: a reachable chain, a field-descent child with
    a flat `comp₁` and a strictly larger `comp₂`. -/
theorem summary :
    c.Reachable ∧ a.WellFormed D Δ ∧ b.WellFormed D Δ ∧ D.WellFormed ∧
      c.comp₁ = 2 ∧ child.comp₁ = 2 ∧ c.decl = 0 ∧ 0 < child.decl ∧
      ¬ MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass) :=
  ⟨c_reachable, wf_a, wf_b, wf_D, comp₁_c, comp₁_child, decl_c,
    by simpa only [decl_c] using decl_rises, MLt_fails⟩

/-! ## The dispatch really has to make this call

Two checks that `composeFuel` does not escape the recursion, both machine
checked:

* `c` is already normal and refl-free, so `GenChain.normaliseFull` hands the
  dispatch `c` itself (`SubtypeTCompose.lean:520`) — the field case sees `c`;
* the **child** is refl-free too, so it is not answered by `normaliseFull`'s
  `.inl` branch either.  That closes the escape the report flagged in §9.2.

`composeFuel` demands the `MLt` *before* the recursive call — `ComposeRec`'s
last argument (`SubtypeTCompose.lean:142`) — so normalising the child later
cannot help in any case. -/

theorem c_normal : c.Normal := ⟨rfl, rfl⟩

theorem c_noRefl : c.NoRefl := ⟨rfl, rfl⟩

private theorem castParts_isRefl?_none {D' : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D' Δ' Γ' p x y) (h : g.isRefl? = none) :
    (Gen.castParts hx hy g).1.isRefl? = none := by
  subst hx; subst hy; exact h

theorem blk₀_isRefl : blk₀.1.isRefl? = none := rfl

theorem blk_isRefl : blk.isRefl? = none :=
  castParts_isRefl?_none _ _ _ blk₀_isRefl

theorem child_noRefl : child.NoRefl := ⟨blk_isRefl, rfl⟩

/-! ## No `sorry`

The whole experiment is `sorry`-free: the three declarations below print the
standard three axioms only.  In particular the counterexample does **not**
inherit `sorryAx` from `composeFuel`, which it never mentions. -/

/-! ## §6 — PHASE 2: the same chain and the same descent, **stamped**

Everything above is the negative control: every `SubtypeT.consAdt` /
`.adtStruct` in it carries the stamp `0`, which is what `Subtype.nonemptyT`
writes today, and the refutation `MLt_fails` stands unchanged.

What follows is **purely additive**.  It rebuilds the *same* derivations with
the range-disjoint stamping the entry performs — `h₁` from `0`, then `h₂` from
where `h₁` stopped — and re-runs the *same* field descent through the *same*
`Gen.fieldBlock`.  Nothing above is restated, weakened or deleted.

This is `Scratch/StampedFreshness.lean` §5 checked against the **real**
construction rather than against a mock. -/

/-- `h₂` carrying an arbitrary stamp. -/
def h₂' (t : Nat) : SubtypeT D Δ Γ m b :=
  .adtStruct (T := "T") (αs := []) (τs := [L]) (αs' := []) (τs' := [L])
    (υs := [.box L]) (τf := [.box L]) t rfl rfl rfl (.refl rfl) fieldTypes_T_L rfl
    (fun k hk => match k, hk with
      | 0, _ => h₂field
      | (_ + 1), hk => absurd hk (by simp))

/-- `q` carrying an arbitrary stamp, over a `h₂'` carrying another. -/
def q' (s t : Nat) : SubtypeT D Δ Γ A L :=
  .consAdt (T := "S") (n := 0) (αs := []) (τs := [.lit .i32]) (αs' := [])
    (τs' := [.lit .i32]) (υs := [m]) (τf := [b]) s rfl rfl (.refl rfl) (by decide)
    fieldTypes_S_lit rfl
    (fun k hk => match k, hk with
      | 0, _ => h₂' t
      | (_ + 1), hk => absurd hk (by simp))

/-- `h₁` over a stamped `q'`.  `Subtype-Adt` is not an unfolding rule and
    carries no stamp of its own. -/
def h₁' (s t : Nat) : SubtypeT D Δ Γ a m :=
  .adt (T := "T") (αs := []) (τs := [A]) (αs' := []) (τs' := [L]) rfl rfl rfl
    (fun i hi => by simp at hi) rfl
    (fun j hj => match j, hj with
      | 0, _ => .covariant (q' s t)
      | (_ + 1), hj => absurd hj (by simp))

/-- The stamped skeleton of `h₂'`. -/
def u₂' (t : Nat) : DerivSkel :=
  .sub .adtStruct t m b [skRefl m m, .sub .box 0 (.box L) (.box L) [skRefl L L]]

/-- The stamped skeleton of `q'`. -/
def uq' (s t : Nat) : DerivSkel := .sub .consAdt s A L [skRefl L L, u₂' t]

theorem u₂'_zero : u₂' 0 = u₂ := rfl
theorem uq'_zero : uq' 0 0 = uq := rfl

theorem skel_h₂' (t : Nat) : (h₂' t).skel = u₂' t := rfl
theorem skel_q' (s t : Nat) : (q' s t).skel = uq' s t := rfl

theorem nodes_u₂' (t : Nat) : (u₂' t).nodes = [u₂' t] := by
  rw [u₂', DerivSkel.nodes_unfold .adtStruct rfl]
  simp [skRefl, DerivSkel.nodes, SubTag.isUnfold]

theorem nodes_uq' (s t : Nat) : (uq' s t).nodes = [uq' s t, u₂' t] := by
  conv_lhs => rw [uq']
  rw [DerivSkel.nodes_unfold .consAdt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, skRefl, DerivSkel.nodes_ordinary .refl rfl, List.map_nil,
    List.flatten_nil, List.nil_append, nodes_u₂']
  rfl

theorem nodes_h₂' (t : Nat) : (h₂' t).nodes = [u₂' t] := by
  rw [SubtypeT.nodes, skel_h₂', nodes_u₂']

theorem nodes_q' (s t : Nat) : (q' s t).nodes = [uq' s t, u₂' t] := by
  rw [SubtypeT.nodes, skel_q', nodes_uq']

/-- The skeleton of `h₁'`. -/
def uh₁' (s t : Nat) : DerivSkel :=
  .sub .adt 0 a m [.subV .covariant .covariant A L [uq' s t]]

theorem skel_h₁' (s t : Nat) : (h₁' s t).skel = uh₁' s t := rfl

theorem nodes_h₁' (s t : Nat) : (h₁' s t).nodes = [uq' s t, u₂' t] := by
  rw [SubtypeT.nodes, skel_h₁']
  conv_lhs => rw [uh₁']
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, DerivSkel.nodes, nodes_uq']

/-! ### The stamps really do separate the two colliding occurrences -/

theorem u₂'_ne_u₂' {t t' : Nat} (h : t ≠ t') : u₂' t ≠ u₂' t' := by
  intro he
  rw [u₂', u₂'] at he
  exact h (DerivSkel.sub.inj he).2.1

theorem uq'_ne_u₂' (s t t' : Nat) : uq' s t ≠ u₂' t' := by
  intro he
  rw [uq', u₂'] at he
  exact absurd (DerivSkel.sub.inj he).1 (by decide)

/-! ### The entry chain, stamped range-disjointly

`h₁` holds **two** unfolding nodes, so it takes the block `[0, 2)`; `h₂` starts
where it stopped and takes `[2, 3)`.  The disjointness is *arithmetic*, not
arranged — this is `StampedFreshness.entry_fresh`. -/

/-- The entry chain of `c`, stamped. -/
def c' : GenChain D Δ Γ .covariant a b :=
  .cons (.base (.covariant (h₁' 0 1))) (.single (.base (.covariant (h₂' 2))))

theorem c'_reachable : c'.Reachable :=
  GenChain.Reachable.entry (.covariant (h₁' 0 1)) (.covariant (h₂' 2))

theorem nodes_c' : c'.nodes = [uq' 0 1, u₂' 1, u₂' 2] := by
  show (Gen.nodes _) ++ (Gen.nodes _) = _
  show (SubtypeVT.covariant (h₁' 0 1)).nodes
    ++ (SubtypeVT.covariant (h₂' 2)).nodes = _
  rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant, nodes_h₁', nodes_h₂']
  rfl

/-- **`comp₁` of the stamped entry chain is `3`** — against `2` unstamped
    (`comp₁_c`).  The two occurrences of `h₂`'s node are now distinct. -/
theorem comp₁_c' : c'.comp₁ = 3 := by
  rw [GenChain.comp₁, nodes_c', DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact not_or.mpr ⟨uq'_ne_u₂' 0 1 1, uq'_ne_u₂' 0 1 2⟩)]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact u₂'_ne_u₂' (by omega))]
  simp

/-! ### The field descent, on the stamped chain

The same `Gen.fieldBlock`, the same declared field type, the same premise
family — only the stamps differ. -/

/-- The stamped analogue of `ps_T`: `h₁'`'s type-argument premise family. -/
def ps_T' (s t : Nat) : ∀ i, i < Tdecl.typeVars.length →
    SubtypeVT D Δ Γ (Tdecl.tyVarVariance i)
      ((Tdecl.tyArg [A] (Tdecl.tyVarName i)).getD (.var (Tdecl.tyVarName i)))
      ((Tdecl.tyArg [L] (Tdecl.tyVarName i)).getD (.var (Tdecl.tyVarName i))) :=
  fun i hi => match i, hi with
    | 0, _ => .covariant (q' s t)
    | (_ + 1), hi => absurd hi (by simp [Tdecl])

noncomputable def blk₀' (s t : Nat) :=
  Gen.fieldBlock (D := D) (Δ := Δ) (Γ := Γ) (T_d := Tdecl) (αs := []) (αs' := [])
    (τs := [A]) (τs' := [L]) wfVar_T wfCtors_T hα_T hτsh_T hok_T (ps_T' s t) 0 0
    (by simp [Tdecl]) (by simp [Tdecl, TypeDecl.ctor])

noncomputable def blk' (s t : Nat) : Gen D Δ Γ .covariant (.box A) (.box L) :=
  (Gen.castParts substDecl_A substDecl_L (blk₀' s t).1).1

/-- **The stamped child chain** the field descent recurses into at `k = 0`. -/
noncomputable def child' : GenChain D Δ Γ .covariant (.box A) (.box L) :=
  .cons (blk' 0 1) (.single (.base (.covariant h₂field)))

theorem nodes_blk' (s t : Nat) : (blk' s t).nodes = [uq' s t, u₂' t] := by
  rw [blk', Gen.castParts_nodes]
  show (SubtypeVT.covariant (q' s t)).nodes ++ ([] : List DerivSkel) = _
  rw [SubtypeVT.nodes_covariant, nodes_q']
  rfl

theorem nodes_child' : child'.nodes = [uq' 0 1, u₂' 1] := by
  show (blk' 0 1).nodes ++ (Gen.nodes _) = _
  rw [nodes_blk']
  show [uq' 0 1, u₂' 1] ++ (SubtypeVT.covariant h₂field).nodes = _
  rw [SubtypeVT.nodes_covariant]
  rw [show h₂field.nodes = [] from by
    show DerivSkel.nodes _ = _
    rw [show h₂field.skel = DerivSkel.sub .box 0 (.box L) (.box L) [skRefl L L]
      from rfl, DerivSkel.nodes_ordinary .box rfl]
    simp [skRefl, DerivSkel.nodes, SubTag.isUnfold]]
  rfl

/-- **`comp₁` of the stamped child is `2`.**  The consumed header's stamp `2`
    occurs nowhere in it. -/
theorem comp₁_child' : child'.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_child', DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact uq'_ne_u₂' 0 1 1)]
  simp

/-- **`comp₁` STRICTLY DROPS: `3 → 2`** — against flat `2 → 2` unstamped
    (`comp₁_flat`). -/
theorem comp₁_drops : child'.comp₁ < c'.comp₁ := by
  rw [comp₁_child', comp₁_c']
  omega

/-- **THE COUNTEREXAMPLE IS BROKEN.**  On the very chain `MLt_fails` refutes,
    with the very same `Gen.fieldBlock` descent and the very same `comp₂` and
    `comp₃`, the stamped `comp₁` discharges `MLt` outright. -/
theorem stamped_MLt :
    MLt (child'.comp₁, child'.decl, child'.mass)
        (c'.comp₁, c'.decl, c'.mass) :=
  MLt.of_lt₁ comp₁_drops

/-- Side by side: the *same* construction, the *only* difference being the
    stamps the entry hands out. -/
theorem the_point :
    c.comp₁ = 2 ∧ child.comp₁ = 2 ∧
      ¬ MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass) ∧
      c'.comp₁ = 3 ∧ child'.comp₁ = 2 ∧
      MLt (child'.comp₁, child'.decl, child'.mass)
          (c'.comp₁, c'.decl, c'.mass) :=
  ⟨comp₁_c, comp₁_child, MLt_fails, comp₁_c', comp₁_child', stamped_MLt⟩

#print axioms the_point

/-! ### The stamping is the one the **entry** actually performs

`c'` above stamps by hand.  What follows checks that
`SubtypeT.stampAt` — the function `Subtype.trans_of_compose` applies to
`nonemptyT`'s output (`SubtypeTTrans.lean:79–86`) — produces *exactly* those
stamps on these very derivations, offsets and all. -/

theorem npromo_h₁ : h₁.npromo = 2 := rfl
theorem npromo_h₂ : h₂.npromo = 1 := rfl

/-- The entry hands `h₁` the block `[0, 2)`: `q` gets `0`, its field premise
    `h₂` gets `1`. -/
theorem skel_stamp_h₁ : (h₁.stampAt 0).skel = uh₁' 0 1 := rfl

/-- …and hands `h₂` the block `[2, 3)`, because `h₁.npromo = 2`. -/
theorem skel_stamp_h₂ : (h₂.stampAt h₁.npromo).skel = u₂' 2 := rfl

/-- **The entry chain exactly as `Subtype.trans_of_compose` builds it.** -/
noncomputable def cEntry : GenChain D Δ Γ .covariant a b :=
  .cons (.base (.covariant (h₁.stampAt 0)))
    (.single (.base (.covariant (h₂.stampAt h₁.npromo))))

theorem nodes_cEntry : cEntry.nodes = [uq' 0 1, u₂' 1, u₂' 2] := by
  show (Gen.nodes _) ++ (Gen.nodes _) = _
  show (SubtypeVT.covariant (h₁.stampAt 0)).nodes
    ++ (SubtypeVT.covariant (h₂.stampAt h₁.npromo)).nodes = _
  rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant,
    SubtypeT.nodes, SubtypeT.nodes, skel_stamp_h₁, skel_stamp_h₂]
  conv_lhs => rw [uh₁']
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, DerivSkel.nodes, nodes_uq', nodes_u₂']
  rfl

/-- **`comp₁ = 3` on the chain the entry really produces.**  Not stamped by
    hand: `SubtypeT.stampAt` computed these offsets. -/
theorem comp₁_cEntry : cEntry.comp₁ = 3 := by
  rw [GenChain.comp₁, nodes_cEntry, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact not_or.mpr ⟨uq'_ne_u₂' 0 1 1, uq'_ne_u₂' 0 1 2⟩)]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact u₂'_ne_u₂' (by omega))]
  simp

/-- The entry chain is the hand-stamped one, node for node. -/
theorem cEntry_nodes_eq_c' : cEntry.nodes = c'.nodes := by
  rw [nodes_cEntry, nodes_c']

#print axioms comp₁_cEntry


#print axioms summary
#print axioms MLt_fails
#print axioms child_noRefl

end FieldCE
end BorrowCheck.BC
