/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTGen — the symbolic arguments of the transitivity
  construction.

  `Subtype.trans` composes two derivations, and in exactly two of its cases —
  `Subtype-Adt ∘ Subtype-Adt-Struct` and `Subtype-Cons-Adt ∘ Subtype-Adt` — the
  argument of the recursive call is not a sub-derivation of either input: it is
  freshly produced by variance soundness (`Value.substDeclT`) from the ADT
  header's type-argument premises.  Its *height* is therefore not bounded by the
  heights of the inputs, and no arithmetic function of those two heights can be
  a decreasing measure: the two cases move `(m,n)` to `(m+K−1, n−1)` and to
  `(m−1, n+K−1)` respectively, and `Subtype-MutableBorrow` swaps the two sides
  on its promise premise, so composing them gives `(m+K−2, n+K−2)`.

  `Gen` keeps that argument **symbolic** instead: a `Gen` is either a real
  derivation (`base`) or an application of variance soundness to a declared type
  with its type-argument premises left explicit (`subst`).

  ## `Gen` does not nest

  When the construction meets `Subtype-Adt ∘ Subtype-Adt-Struct` *inside* a
  `subst` node, the new declared type is a field type of the inner declaration
  `U` instantiated at the outer node's own arguments.  That is again a declared
  type over `T_d`'s binders — `Value.substDecl` applied to `U_d`, whose
  well-formedness is `WfVariance.substDecl_wf_gen`
  (`BC/Proofs/VarianceTransport.lean`) and whose instantiation composes by
  `Value.substDecl_substDecl` (`BC/Proofs/SubstDecl.lean`).  So the
  type-argument premises of a `subst` node are always the *original* ADT
  premises, and `Gen` is a plain two-case sum rather than a tree.

  That matters for the measure: it keeps the premise family of a state a single
  list, which is what lets a premise be charged to the substitution block *or*
  to the chain, never to both.  See §17 of
  `reports/report-main-subtype-trans-height-bound.md`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance

namespace BorrowCheck.BC

/-- `sumUpTo n f`: the sum of `f i` over `i < n`. -/
def sumUpTo : (n : Nat) → ((i : Nat) → i < n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      f n (Nat.lt_succ_self n) + sumUpTo n fun i hi => f i (Nat.lt_succ_of_lt hi)

theorem sumUpTo_congr : ∀ {n : Nat} {f g : (i : Nat) → i < n → Nat},
    (∀ i (hi : i < n), f i hi = g i hi) → sumUpTo n f = sumUpTo n g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro f g h
      simp only [sumUpTo, h n (Nat.lt_succ_self n),
        ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi))
           (g := fun i hi => g i (Nat.lt_succ_of_lt hi))
           fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem sumUpTo_le : ∀ {n : Nat} {f g : (i : Nat) → i < n → Nat},
    (∀ i (hi : i < n), f i hi ≤ g i hi) → sumUpTo n f ≤ sumUpTo n g := by
  intro n
  induction n with
  | zero => intro _ _ _; exact Nat.le_refl _
  | succ n ih =>
      intro f g h
      simp only [sumUpTo]
      exact Nat.add_le_add (h n (Nat.lt_succ_self n))
        (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem le_sumUpTo : ∀ {n : Nat} (f : (i : Nat) → i < n → Nat) (i : Nat)
    (hi : i < n), f i hi ≤ sumUpTo n f := by
  intro n
  induction n with
  | zero => intro _ _ hi; omega
  | succ n ih =>
      intro f i hi
      simp only [sumUpTo]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · have := ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) i h
        omega
      · subst h; omega

/-! ## Symbolic derivations -/

/-! ## Instantiating a declaration's own derivation

`Forgettable-MutableBorrow` on a *declared* mutable borrow `&mut ρ σ_p σ_c`
demands `σ_c ≤ σ_p`, and transporting it to an instantiation demands
`σ_c[A] ≤ σ_p[A]`.  That derivation is the declaration's own, instantiated, and
it is the only one the construction needs that is a sub-derivation of nothing
the state holds — so it must never be *materialised*: it is carried as a third
kind of `Gen` and descended along its two declared types.  See §26 of
`reports/report-main-subtype-trans-height-bound.md`.

`SubstOk` mentions the ambient lifetime context, so it has to move with the
derivation under `Ctx.Le`. -/

theorem SubstOk.mono {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ Γ' : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (hΓ : Ctx.Le Γ Γ') :
    SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ' :=
  ⟨⟨fun hle => hΓ.lftLe (h.lft.1 hle), fun hd => hΓ.lftDead (h.lft.2 hd)⟩,
    fun a b hb => (h.var a b hb).mono hΓ⟩

/-- **Variance-indexed subtyping is preserved by instantiating a declaration's
    binders.**  The variance-indexed companion of `Subtype.substDecl`, obtained
    by casing on the variance; both sides are `Prop`, so the case analysis is
    unproblematic. -/
theorem SubtypeV.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed) {Γ_d : LftCtx} {p : Variance} {w₀ w₁ : Value}
    (h : SubtypeV D Δ_d Γ_d p w₀ w₁) (Γ : LftCtx)
    (hok : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ)
    (h₀ : w₀.ArityOk D) (h₁ : w₁.ArityOk D) :
    SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs) := by
  cases h with
  | covariant h => exact .covariant (Subtype.substDecl hD h Γ hok h₀ h₁)
  | contravariant h => exact .contravariant (Subtype.substDecl hD h Γ hok h₁ h₀)
  | invariant h h' =>
      exact .invariant (Subtype.substDecl hD h Γ hok h₀ h₁)
        (Subtype.substDecl hD h' Γ hok h₁ h₀)

/-- A `Gen D Δ Γ p a b` denotes a `SubtypeVT D Δ Γ p a b`, either literally
    (`base`), as an application of variance soundness to a declared type
    (`subst`), or as the declaration's own derivation between two declared types
    instantiated at one argument list (`declSub`).

    The type-argument premises are indexed by position with the total lookups
    `TypeDecl.tyVarName` / `TypeDecl.tyVarVariance`, bounded by the declared
    arity — the interface `Value.substDeclT` needs.  They are plain `SubtypeVT`
    derivations, not `Gen`s: see the module header. -/
inductive Gen (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Variance → Value → Value → Type where
  /-- A real derivation. -/
  | base {p : Variance} {a b : Value} :
      SubtypeVT D Δ Γ p a b → Gen D Δ Γ p a b
  /-- Variance soundness applied to the declared type `σ`. -/
  | subst {p : Variance} (T_d : TypeDecl) (σ : Value)
      (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
      (hv : WfVariance D false p T_d σ)
      (hwf : σ.WellFormed D T_d.boundTyVarCtx)
      (har : σ.ArityOk D)
      (hα : ∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name))
      (hτsh : ∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
      (hok : SubstWfOk D T_d Δ τs τs')
      (ps : ∀ i, i < T_d.typeVars.length →
        SubtypeVT D Δ Γ (T_d.tyVarVariance i)
          ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
          ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
      Gen D Δ Γ p (σ.substDecl T_d αs τs) (σ.substDecl T_d αs' τs')
  /-- The declaration's own derivation between two declared types, instantiated.

      Its justification is kept in `Prop`: the construction descends it along
      `σ_c` and `σ_p`, recovering the sub-justifications by inversion, exactly as
      `Value.substDeclT` descends a `WfVariance`.  Nothing ever needs the
      declaration derivation as data, which is what keeps this element out of
      the termination measure's first component. -/
  | declSub {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
      (αs : List (Option Lifetime)) (τs : List Value)
      (hD : D.WellFormed)
      (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
      (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
      (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
      (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
      (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
      Gen D Δ Γ p (σ_c.substDecl T_d αs τs) (σ_p.substDecl T_d αs τs)
  /-- **Reading an element at the reverse polarity.**

      A declared *field* type is only ever checked at `covariant`
      (`TypeDecl.WfVarianceCond`), so a substitution block over a field type can
      only ever be built at `covariant` — while the chain it belongs to may run
      at any polarity.  The content is the same either way: a `p`-indexed
      comparison of `x` and `y` *is* a `p.reverse`-indexed comparison of `y` and
      `x`.  `flip` is that reading, and it is what lets a block be born inside a
      contravariant chain.

      It does not make `Gen` nest in the sense that matters: `flip` carries no
      premise family of its own, so a family is still charged once. -/
  | flip {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Gen D Δ Γ p.reverse b a
  /-- **Two covariant elements make an invariant one.**  The other half of the
      same problem: an invariant chain cannot hold a block over a field type
      either, and the two directions have to be supplied separately.  The two
      elements charge the two *disjoint halves* of the shared premise family
      (`SubtypeVT.npromoAt_add_reverse`), which is exactly the sandwich the
      measure was designed for. -/
  | both {a b : Value} : Gen D Δ Γ .covariant a b → Gen D Δ Γ .covariant b a →
      Gen D Δ Γ .invariant a b

/-- The derivation a `Gen` denotes.  With `Gen` flat this is `Value.substDeclT`
    applied directly, with no recursion. -/
noncomputable def Gen.denote {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → SubtypeVT D Δ Γ p a b
  | .base h => h
  | .subst _ σ _ _ _ _ hv hwf har hα hτsh hok ps =>
      Value.substDeclT hα ps hτsh hok σ _ hv hwf har
  | .declSub _ _ _ _ _ _ hD hsub hok har_c har_p _ _ =>
      (SubtypeV.substDecl hD hsub _ hok har_c har_p).nonemptyT.some
  | .flip g => g.denote.reverseVariance
  | .both g g' => .invariant g.denote.out_cov g'.denote.out_cov

/-- Context weakening for `Gen`. -/
def Gen.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (hΓ : Ctx.Le Γ Γ') :
    Gen D Δ Γ p a b → Gen D Δ Γ' p a b
  | .base h => .base (h.mono hΓ)
  | .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      .subst T_d σ αs αs' τs τs' hv hwf har
        (fun l hl => LftComp.mono hΓ (hα l hl))
        (fun j hj => (hτsh j hj).mono hΓ) hok
        fun i hi => (ps i hi).mono hΓ
  | .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p =>
      .declSub T_d σ_c σ_p Γ_d αs τs hD hsub (hok.mono hΓ) har_c har_p hwf_c hwf_p
  | .flip g => .flip (g.mono hΓ)
  | .both g g' => .both (g.mono hΓ) (g'.mono hΓ)

/-! ## Symbolic forgettability

`Forgettable-Adt` says a folded ADT is forgettable when the type arguments its
forget clause selects are; `Forgettable-Cons` on a *constructor* value needs its
**fields** forgettable.  Transporting the first to the second — which is what
`Forgettable-Adt` composed with `Subtype-Cons-Adt` demands — goes through
`TypeDecl.fieldTypes_forgettable`, and the derivation it produces is again
unbounded in the inputs.

`FGen` keeps it symbolic, exactly as `Gen` does for subtyping: the declaration's
own forgettability derivation for the declared type `σ`, instantiated, with the
clause's type-argument premises left explicit as *data* — the measure has to read
them, because they are sub-derivations of the `Forgettable-Adt` node the block
came from and so contribute to its first component.  See §23 and §26 of
`reports/report-main-subtype-trans-height-bound.md`. -/

/-- A `FGen D Δ Γ ins v` denotes a `ForgettableT D Δ Γ ins v`, either literally
    (`base`) or as the declaration's own forgettability derivation for a declared
    type, instantiated (`subst`). -/
inductive FGen (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Bool → Value → Type where
  /-- A real derivation. -/
  | base {ins : Bool} {v : Value} : ForgettableT D Δ Γ ins v → FGen D Δ Γ ins v
  /-- The declaration's own forgettability derivation for `σ`, instantiated.

      `hf` is kept in `Prop` — the construction descends it along `σ` and
      recovers the sub-justifications by inversion — while the clause premises
      `qs` are data. -/
  | subst {ins : Bool} (T_d : TypeDecl) (σ : Value) (Γ_d : LftCtx)
      (αs : List (Option Lifetime)) (τs : List Value)
      (C : ForgetClause)
      (hD : D.WellFormed)
      (hC : T_d.forget = some C)
      (hf : Forgettable D T_d.tyVarCtx Γ_d ins σ)
      (hlft : LftSubstOk T_d αs Γ_d Γ)
      (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
        C.vars[i]? = some (some ins_i) →
        ForgettableT D Δ Γ ins_i
          ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
            (.var (T_d.typeVars[i]).name)))
      (har : σ.ArityOk D) :
      FGen D Δ Γ ins (σ.substDecl T_d αs τs)

/-- **Inverting a declaration's forget constraint.**  A `TyVarForget` at the
    declaration's own type-variable context comes from the forget clause at a
    definite, in-range position, and both the name and the level are determined
    by it. -/
theorem TypeDecl.tyVarForget_inv {T_d : TypeDecl} {C : ForgetClause}
    (hC : T_d.forget = some C) {a : String} {b : Bool}
    (h : TyVarForget T_d.tyVarCtx a b) :
    ∃ i, ∃ hi : i < T_d.typeVars.length,
      (T_d.typeVars[i]).name = a ∧ C.vars[i]? = some (some b) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_setOf_eq] at h
  rcases h with ⟨i, hi, C', hmove, hvi, heq⟩ | ⟨i, hi, C', inside, hforget, hvi, heq⟩
  · exact absurd heq (by simp)
  · injection heq with hname hcap
    injection hcap with hins
    subst hins
    rw [hC] at hforget
    injection hforget with hCC
    subst hCC
    exact ⟨i, hi, hname.symm, hvi⟩

/-- The derivation an `FGen` denotes. -/
noncomputable def FGen.denote {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} : FGen D Δ Γ ins v → ForgettableT D Δ Γ ins v
  | .base h => h
  | .subst _ _ _ _ _ _ hD hC hf hlft qs har =>
      (Forgettable.substDecl hD hf _
        ⟨hlft, fun a b hb => by
          obtain ⟨i, hi, hname, hvi⟩ := TypeDecl.tyVarForget_inv hC hb
          subst hname
          exact (qs i hi b hvi).toProp⟩ har).nonemptyT.some

/-- Context weakening for `FGen`. -/
def FGen.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {ins : Bool}
    {v : Value} (hΓ : Ctx.Le Γ Γ') : FGen D Δ Γ ins v → FGen D Δ Γ' ins v
  | .base h => .base (h.mono hΓ)
  | .subst T_d σ Γ_d αs τs C hD hC hf hlft qs har =>
      .subst T_d σ Γ_d αs τs C hD hC hf
        ⟨fun hle => hΓ.lftLe (hlft.1 hle), fun hd => hΓ.lftDead (hlft.2 hd)⟩
        (fun i hi b hb => (qs i hi b hb).mono hΓ) har

/-! ## Chains

`Subtype.trans` composes a *chain* of derivations, not a pair: rebuilding
`Forgettable-MutableBorrow` through `Subtype-MutableBorrow` needs
`trans (trans g_c hb.sub) g_p`, and feeding the result of one recursive call
into another is exactly what a measure cannot afford.  A chain composes
uniformly at any variance: at `.covariant` a `Gen … a b` reads `a ≤ b` and at
`.contravariant` it reads `b ≤ a`, and either way chaining `a b` with `b c`
gives `a c`. -/

/-- A composable chain of symbolic derivations. -/
inductive GenChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) :
    Value → Value → Type where
  | single {a b : Value} : Gen D Δ Γ p a b → GenChain D Δ Γ p a b
  | cons {a b c : Value} :
      Gen D Δ Γ p a b → GenChain D Δ Γ p b c → GenChain D Δ Γ p a c

/-- Context weakening for a chain. -/
def GenChain.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (hΓ : Ctx.Le Γ Γ') :
    GenChain D Δ Γ p a b → GenChain D Δ Γ' p a b
  | .single g => .single (g.mono hΓ)
  | .cons g c => .cons (g.mono hΓ) (c.mono hΓ)

/-! ### Element-constructor invariants

⚠ §72.  `Normalised` (`SubtypeTReachable.lean`) used to constrain only the
measure, `Normal`, `NoRefl`, roots, nodes and `FlipFree` — **nothing about
element constructors**.  That is exactly why `Reachable → DeclSubFree` (§71.4)
and `Reachable → AllBase` (main report §108.3) were *both* unprovable:
`GenChain.Reachable.normalise` quantifies over an **arbitrary** `Normalised`
witness, so the induction's normalisation case had nothing to go on.

Every normalisation pass does in fact know what it produces.  Each one either
**drops** an element, or **replaces** one by a `base` element (handing out a
premise over a type variable, a literal or `⊥`; pushing a `flip` into a `base`;
merging two covariant `base`s into an invariant one), or **rebuilds** a
`flip`/`both` around a recursively-normalised child.  No pass ever introduces a
`subst` or a `declSub`, and no pass ever introduces a `flip` or a `both` where
there was none.

So rather than pick one predicate, the passes carry the *generic* fact: for
**every** constructor-set `S`, the output uses only the constructors the input
used.  `Gen.DeclSubFree`-style and `AllBase`-style predicates are then
instantiations, not separate obligations. -/

/-- **Which element constructors a `Gen` may use.**  `Gen.base` is always
    allowed — every normalisation pass may produce one — so it has no field. -/
structure GenKinds : Type where
  /-- A `Gen.subst` block is allowed. -/
  subst : Prop
  /-- A `Gen.declSub` block is allowed. -/
  declSub : Prop
  /-- A `Gen.flip` wrapper is allowed. -/
  flip : Prop
  /-- A `Gen.both` pair is allowed. -/
  both : Prop

/-- **Everything but `declSub`** — the constructor set whose chain-level
    invariant is §71.4's `DeclSubFree`. -/
def GenKinds.noDeclSub : GenKinds := ⟨True, False, True, True⟩

/-- **Nothing but `base`** — the constructor set whose chain-level invariant is
    §108.3's `AllBase`. -/
def GenKinds.allBase : GenKinds := ⟨False, False, False, False⟩

/-- **No symbolic block at all**, but `flip`/`both` still allowed. -/
def GenKinds.noBlock : GenKinds := ⟨False, False, True, True⟩

/-- **An element uses only the constructors `S` allows.**  `flip` and `both`
    recurse; `subst`'s premise family is a family of `SubtypeVT`s, not of
    `Gen`s, so it does not. -/
def Gen.Uses {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {a b : Value} → Gen D Δ Γ p a b → GenKinds → Prop
  | _, _, _, .base _, _ => True
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, S => S.subst
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, S => S.declSub
  | _, _, _, .flip g, S => S.flip ∧ g.Uses S
  | _, _, _, .both g g', S => S.both ∧ g.Uses S ∧ g'.Uses S

/-- A `base` element satisfies every constructor-set invariant. -/
@[simp] theorem Gen.Uses.base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) (S : GenKinds) :
    (Gen.base h).Uses S := trivial

/-- Under a `flip`, the invariant passes to the wrapped element. -/
theorem Gen.Uses.of_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b} {S : GenKinds}
    (h : (Gen.flip g).Uses S) : g.Uses S := h.2

/-- …and back, given the `flip` permission the hypothesis already carried. -/
theorem Gen.Uses.flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {g g' : Gen D Δ Γ p a b} {S : GenKinds}
    (h : (Gen.flip g).Uses S) (h' : g'.Uses S) : (Gen.flip g').Uses S :=
  ⟨h.1, h'⟩

/-- Under a `both`, the invariant passes to each half. -/
theorem Gen.Uses.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {g : Gen D Δ Γ .covariant a b} {g' : Gen D Δ Γ .covariant b a}
    {S : GenKinds} (h : (Gen.both g g').Uses S) : g.Uses S ∧ g'.Uses S := h.2

/-- …and back, given the `both` permission the hypothesis already carried. -/
theorem Gen.Uses.both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {g w : Gen D Δ Γ .covariant a b}
    {g' w' : Gen D Δ Γ .covariant b a} {S : GenKinds}
    (h : (Gen.both g g').Uses S) (hw : w.Uses S) (hw' : w'.Uses S) :
    (Gen.both w w').Uses S := ⟨h.1, hw, hw'⟩

/-- **Every element of the chain uses only the constructors `S` allows.** -/
def GenChain.AllUses {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → GenKinds → Prop
  | _, _, .single g, S => g.Uses S
  | _, _, .cons g c, S => g.Uses S ∧ c.AllUses S

/-! ### Reading a chain backwards

A `p`-indexed comparison of `x` and `y` *is* a `p.reverse`-indexed comparison of
`y` and `x` — that is what `Gen.flip` says at the element level.  Lifting it to a
chain means reversing the element order as well, which is done with an
accumulator so that no `snoc` is needed (there is none, and a `GenChain` has no
empty case for one to recurse into).

This is what lets the *covariant* forget-back machinery serve a **contravariant**
chain: `c.reverse` runs from `b` to `a` at `covariant`, which is the shape
`forgetBack` and `GenChain.compat` are written for. -/

/-- Reversal with an accumulator: `reverseAux t acc` reverses `t` in front of
    `acc`, which already holds the reversal of everything to `t`'s left. -/
def GenChain.reverseAux {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {d : Value} : {m b : Value} → GenChain D Δ Γ p m b →
    GenChain D Δ Γ p.reverse m d → GenChain D Δ Γ p.reverse b d
  | _, _, .single g, acc => .cons g.flip acc
  | _, _, .cons g t, acc => GenChain.reverseAux t (.cons g.flip acc)

/-- **Concatenating two chains.**  `Subtype-MutableBorrow`'s splice composes the
    current half, the carried premise and the reversed promise half into one
    chain, which is what `ComposeRec` consumes. -/
def GenChain.append {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b d : Value} → GenChain D Δ Γ p a b → GenChain D Δ Γ p b d →
    GenChain D Δ Γ p a d
  | _, _, _, .single g, t => .cons g t
  | _, _, _, .cons g s, t => .cons g (GenChain.append s t)

/-- **A chain read backwards**, at the reverse polarity. -/
def GenChain.reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → GenChain D Δ Γ p.reverse b a
  | _, _, .single g => .single g.flip
  | _, _, .cons g t => GenChain.reverseAux t (.single g.flip)

/-- **The covariant half of an invariant chain.**  An invariant element carries
    both directions (`SubtypeVT.out_inv`), so each one projects to a covariant
    `base` element.  Together with `GenChain.reverse` this gives *both* halves of
    an invariant chain as covariant chains — `c.covHalf : a → b` and
    `c.reverse.covHalf : b → a` — which is what lets the covariant-only
    forget-back machinery serve an invariant chain.

    ⚠ The projection goes through `Gen.denote`, so a substitution block is
    *materialised* into a `base` element.  That is sound and total, and it costs
    nothing here because the consumers (`forgetBack`, `GenChain.compat`) make no
    recursive `composeFuel` call and so impose no measure obligation.  Do **not**
    use it on a chain that is about to be `rec`'d: `Gen.denote` is not measure
    preserving. -/
noncomputable def GenChain.covHalf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {a b : Value} → GenChain D Δ Γ .invariant a b →
    GenChain D Δ Γ .covariant a b
  | _, _, .single g => .single (.base (.covariant g.denote.out_inv.1))
  | _, _, .cons g t => .cons (.base (.covariant g.denote.out_inv.1)) t.covHalf

/-! ### Endpoint well-formedness travels along a chain

§62.7 recorded that two fallback rows — the `AdtBlockOk` side conditions of a
field block, and the borrow mirror of the loan middle-rule family — have the
*same* cause: **the chain views are threaded no endpoint well-formedness**,
although `composeFuel` holds `hwa` and `hwb`.  §62.9 item 2 briefed threading
`hwa`/`hwb` through `GenChain.asAdtField?`, changing its signature and hence
`GenChain.Reachable.adtField`.

**That is not necessary, and the reason is the reduction of this phase.**  A
`Gen` *denotes* a `SubtypeVT` (`Gen.denote`), a `SubtypeVT` is a `SubtypeV`
(`SubtypeVT.toProp`), and subtyping **preserves well-formedness** in both
directions (`SubtypeV.wellFormed_iff`, `BC/Proofs/SubstDecl.lean`).  So the
well-formedness of *every* value occurring anywhere in a chain is already a
consequence of the well-formedness of *one* endpoint plus `D.WellFormed` — both
of which `composeFuel` holds.  Nothing has to be threaded: the two lemmas below
recover it, and no signature, no `Reachable` constructor and no view changes.

⚠ `Gen.denote` is *not* measure preserving (see `GenChain.covHalf`), but these
are `Prop`-valued and impose no measure obligation, so using it is free here. -/

/-- **Well-formedness crosses a single symbolic element.**  Either endpoint's
    well-formedness gives the other's; `Gen.subst` and `Gen.declSub` are covered
    because they denote real derivations. -/
theorem Gen.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    a.WellFormed D Δ ↔ b.WellFormed D Δ :=
  SubtypeV.wellFormed_iff hD g.denote.toProp

/-- **…and hence along a whole chain**, by composing the element steps. -/
theorem GenChain.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (a.WellFormed D Δ ↔ b.WellFormed D Δ)
  | _, _, .single g => g.wellFormed_iff hD
  | _, _, .cons g t => (g.wellFormed_iff hD).trans (GenChain.wellFormed_iff hD t)

/-- **The head of a chain sees a well-formed right endpoint**, given the chain's
    left one.  This is the form the field and borrow views want: they scan a
    `.cons g t` and need well-formedness at the value *between* `g` and `t`. -/
theorem GenChain.wellFormed_mid {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (_t : GenChain D Δ Γ p m b) (hwa : a.WellFormed D Δ) :
    m.WellFormed D Δ :=
  (g.wellFormed_iff hD).mp hwa

end BorrowCheck.BC
