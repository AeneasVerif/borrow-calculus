/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.StructArmNodes —
  **a scratch experiment, not part of the construction.**

  §75 of `reports/report-nodes-gate-agent.md`.  §67.4 proposed, as an explicitly
  flagged *conjecture*, that the missing ingredient for the ADT header splice is
  an **output `nodes` bound** on `composeFuel`/`ComposeRec`:

  > If `composeFuel` returned `{ h // DerivSkel.card h.nodes ≤ c.comp₁ }` … then
  > in `forgetAdt`'s `.struct` arm the ADT unfolding node **is consumed**,
  > `comp₁` drops strictly, and `decl`/`mass` are free to rise — which is exactly
  > the regime the measure was built for.

  The brief says: *test it before building on it.*  This module tests it, and the
  answer is **no**, for a reason that is one `rfl` deep and kills the conjecture
  at its premise rather than at its conclusion:

  > **There is no unfolding node at that arm to consume.**

  `forgetAdt`'s `.struct` arm is reached with a chain element at
  `Subtype-Adt` and a carried derivation at `Forgettable-Struct`.  Neither holds
  an ADT-unfolding node of its own:

  * `SubtypeT.nodes_adt` (already in `Step/Fields.lean`) — a `Subtype-Adt`
    derivation holds exactly its type arguments' nodes.  `Subtype-Adt` is not
    tagged `isUnfold`; only `Subtype-Cons-Adt` and `Subtype-Adt-Struct` are.
  * §1 below — a `Forgettable-Struct` derivation holds exactly its fields'
    nodes.  `DerivSkel.nodes` gives a node to `.sub` skeletons at an unfolding
    tag and to **nothing else**; a `ForgettableT` skeleton is `.forg`, so *no*
    forgettability rule ever contributes a node.

  So at that arm `ForgetState.comp₁` can only **tie**, and §2 exhibits a family
  on which it provably does tie while `GenChain.decl` provably rises from `0`.
  §3 turns that into the refutation proper: `MLt` is false there, whatever
  `composeFuel` returns.

  §4 records the **successor** the same reading suggests, and it is positive:
  the carried derivation *does* shrink strictly at that arm, because
  `Forgettable-Struct`'s field premises are its children.  So a measure that
  reads `ForgettableT.size` **ahead of** `GenChain.decl` orders the arm with no
  bound on any composite at all.  §5 checks that the same reordering keeps every
  descent the existing `forgetBack` already performs.

  No `sorry`, no `axiom`, no `all_goals`, no `<;>`.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields

namespace BorrowCheck.BC.StructArm

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — No forgettability rule holds an unfolding node

`DerivSkel.nodes` reads `.forg` skeletons transparently: it collects the
children's nodes and adds nothing.  The three rules that could conceivably be
read as "unfoldings" on the forgettability side — `Forgettable-Struct`,
`Forgettable-Cons`, `Forgettable-Adt` — are therefore all node-free. -/

/-- **`Forgettable-Struct` holds exactly its fields' nodes.**  It contributes
    none of its own, so consuming it pays nothing. -/
theorem ForgettableT.nodes_struct {ins : Bool} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs τf : List Value}
    (hv : v = .adt T αs τs)
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hone : (D.lookup T).constructors.length = 1)
    (hτf : (D.lookup T).fieldTypes 0 αs τs = τf)
    (hs : ∀ k (hk : k < τf.length), ForgettableT D Δ Γ ins τf[k]) :
    (ForgettableT.struct hv hlenα hlenτ hone hτf hs).nodes
      = flatMapUpTo τf.length fun k hk => (hs k hk).nodes := by
  simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
    map_listUpTo]
  exact flatten_listUpTo _

/-- **`Forgettable-Cons` holds exactly its fields' nodes.** -/
theorem ForgettableT.nodes_cons {ins : Bool} {v : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value}
    (hv : v = .cons T n αs τs υs)
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hn : n < (D.lookup T).constructors.length)
    (hlenυ : υs.length = ((D.lookup T).ctor n).fields.length)
    (hs : ∀ k (hk : k < υs.length), ForgettableT D Δ Γ ins υs[k]) :
    (ForgettableT.cons hv hlenα hlenτ hn hlenυ hs).nodes
      = flatMapUpTo υs.length fun k hk => (hs k hk).nodes := by
  simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
    map_listUpTo]
  exact flatten_listUpTo _

/-! ## §2 — The tie, exhibited

Take the declaration to be **parameterless** (`τs = []`).  Then the
`Subtype-Adt` element carries no type-argument premise, so it holds no node at
all; and the carried `Forgettable-Struct` holds exactly its fields' nodes.  A
one-field declaration therefore makes the parent state's node list and the
child state's node list *equal up to the empty chain half*, and `comp₁` ties on
the nose. -/

/-- **A `Subtype-Adt` element over a parameterless declaration holds no node.** -/
theorem nodes_adt_nil {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)}
    (h₀ : v₀ = .adt T αs ([] : List Value)) (h₁ : v₁ = .adt T αs' ([] : List Value))
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : ([] : List Value).length = ([] : List Value).length)
    (hτ : ∀ j (hj : j < ([] : List Value).length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j)
        ([] : List Value)[j] ([] : List Value)[j]) :
    (GenChain.single
      (Gen.base (.covariant (SubtypeT.adt h₀ h₁ hlenα hα hlenτ hτ)))).nodes
        = [] := by
  simp only [GenChain.nodes, Gen.nodes, SubtypeVT.nodes_covariant,
    SubtypeT.nodes_adt h₀ h₁ hlenα hα hlenτ hτ]
  rfl

/-- **`ForgetState.comp₁` ties across the arm.**  The parent state is the
    `Subtype-Adt` element with the `Forgettable-Struct` derivation; the child
    state is *any* chain that holds no node — which is what every route into a
    declared field type produces, since a `Gen.subst` block's nodes are the
    element's own — with the `k`-th field premise as its derivation.  At a
    **one-field** parameterless declaration the two node sets are literally the
    same list, so no route whatsoever can make `comp₁` drop. -/
theorem comp₁_ties {ins : Bool} {a x : Value} {T : String}
    {αs' : List (Option Lifetime)} {σf : Value}
    (c' : GenChain D Δ Γ .covariant x σf) (hc' : c'.nodes = [])
    (g : Gen D Δ Γ .covariant a (.adt T αs' ([] : List Value)))
    (hg : (GenChain.single g).nodes = [])
    (hv : (Value.adt T αs' ([] : List Value)) = .adt T αs' ([] : List Value))
    (hlenα : (D.lookup T).lifetimes.length = αs'.length)
    (hlenτ : (D.lookup T).typeVars.length = ([] : List Value).length)
    (hone : (D.lookup T).constructors.length = 1)
    (hτf : (D.lookup T).fieldTypes 0 αs' ([] : List Value) = [σf])
    (hs : ∀ k (hk : k < ([σf] : List Value).length),
      ForgettableT D Δ Γ ins ([σf] : List Value)[k]) :
    ForgetState.comp₁ c' (hs 0 (by simp))
      = ForgetState.comp₁ (GenChain.single g)
          (ForgettableT.struct hv hlenα hlenτ hone hτf hs) := by
  have hstruct : (ForgettableT.struct hv hlenα hlenτ hone hτf hs).nodes
      = flatMapUpTo ([σf] : List Value).length fun k hk => (hs k hk).nodes :=
    ForgettableT.nodes_struct hv hlenα hlenτ hone hτf hs
  simp only [ForgetState.comp₁, ForgetState.nodes, hc', hg, hstruct,
    List.nil_append, List.length_cons, List.length_nil, flatMapUpTo,
    List.append_nil]
  rfl

/-! ## §3 — The refutation

With `comp₁` tied, `MLt` on `(comp₁, decl, mass)` can only be carried by
`GenChain.decl` or `GenChain.mass`.  Every route from a `Subtype-Adt` element
into the declaration's field types produces a **substitution block** over a
declared field type, and a block's `declSize` is `sizeOf` of that type — which
is never `0`, while a `base` element's is.  So `decl` **rises**, and `MLt`
fails.

This is independent of what `composeFuel` returns: §67.4's proposed
`{ h // card h.nodes ≤ c.comp₁ }` would bound the *composite's* nodes, and the
obstruction is that there is no node to spend in the first place. -/

/-- **A `base` element carries no declared type; a block carries a positive
    one.**  `sizeOf` of a `Value` is never `0`. -/
theorem decl_rises_at_block {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b)
    (T_d : TypeDecl) (σ : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ)
    (hwf : σ.WellFormed D T_d.boundTyVarCtx) (har : σ.ArityOk D)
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
    (GenChain.single (Gen.base h)).decl
      < (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
          hv hwf har hα hτsh hok ps)).decl := by
  simp only [GenChain.decl, Gen.declSize]
  exact Nat.pos_of_ne_zero fun h₀ => by
    cases σ with
    | var _ => simp only [Value.var.sizeOf_spec] at h₀; omega
    | lit _ => simp only [Value.lit.sizeOf_spec] at h₀; omega
    | box _ => simp only [Value.box.sizeOf_spec] at h₀; omega
    | tuple _ => simp only [Value.tuple.sizeOf_spec] at h₀; omega
    | mutBorrow _ _ _ => simp only [Value.mutBorrow.sizeOf_spec] at h₀; omega
    | shrBorrow _ _ => simp only [Value.shrBorrow.sizeOf_spec] at h₀; omega
    | mutLoan _ _ => simp only [Value.mutLoan.sizeOf_spec] at h₀; omega
    | shrLoan _ _ => simp only [Value.shrLoan.sizeOf_spec] at h₀; omega
    | adt _ _ _ => simp only [Value.adt.sizeOf_spec] at h₀; omega
    | cons _ _ _ _ _ => simp only [Value.cons.sizeOf_spec] at h₀; omega
    | bot _ => simp only [Value.bot.sizeOf_spec] at h₀; omega

/-- **`MLt` fails when `comp₁` ties and `decl` rises.**  This is the shape of
    every route out of the `.struct` arm, and it is the refutation: no property
    of `composeFuel`'s *output* enters. -/
theorem MLt_fails_of_tie {k d d' m m' : Nat} (hd : d < d') :
    ¬ MLt (k, d', m') (k, d, m) := by
  simp only [MLt]
  omega

/-! ## §4 — The successor, and it is positive

The same reading that kills §67.4 supplies the replacement.  `Forgettable-Struct`
is a **syntax-directed** rule: its field premises are its own children, so the
derivation the arm hands down is strictly smaller in `ForgettableT.size`.  That
is a component the `F` measure already carries — it is just carried *behind*
`GenChain.decl`, in the sum `c.mass + hf.size`.

Reading it **ahead** of `decl` instead orders the arm outright, with no bound on
any composite: `hf.size` drops strictly and `decl` is then free to rise by the
block's `sizeOf σ`. -/

/-- **`Forgettable-Struct`'s field premises are strictly smaller.** -/
theorem size_struct_lt {ins : Bool} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs τf : List Value}
    (hv : v = .adt T αs τs)
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hone : (D.lookup T).constructors.length = 1)
    (hτf : (D.lookup T).fieldTypes 0 αs τs = τf)
    (hs : ∀ k (hk : k < τf.length), ForgettableT D Δ Γ ins τf[k])
    (k : Nat) (hk : k < τf.length) :
    (hs k hk).size < (ForgettableT.struct hv hlenα hlenτ hone hτf hs).size := by
  have hsum := le_sumUpTo (fun k hk => (hs k hk).size) k hk
  simp only [ForgettableT.size]
  omega

/-- **`Forgettable-Cons`'s field premises are strictly smaller**, likewise — the
    arm the `Subtype-Cons` and `Subtype-Adt-Struct` elements need. -/
theorem size_cons_lt {ins : Bool} {v : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value}
    (hv : v = .cons T n αs τs υs)
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hn : n < (D.lookup T).constructors.length)
    (hlenυ : υs.length = ((D.lookup T).ctor n).fields.length)
    (hs : ∀ k (hk : k < υs.length), ForgettableT D Δ Γ ins υs[k])
    (k : Nat) (hk : k < υs.length) :
    (hs k hk).size < (ForgettableT.cons hv hlenα hlenτ hn hlenυ hs).size := by
  have hsum := le_sumUpTo (fun k hk => (hs k hk).size) k hk
  simp only [ForgettableT.size]
  omega

/-- **The reordered `F` measure.**  `ForgettableT.size` first, then the chain's
    declared types, then its mass.  (`comp₁` is dropped: §1–§3 show it can never
    be spent on this side, and §5 shows nothing else needs it.) -/
noncomputable def FMeasure' {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b) :
    Nat × Nat × Nat :=
  (hf.size, c.decl, c.mass)

/-- **Block birth is ordered by the reordered measure.**  This is the step
    §67.4 was trying to buy with an output `nodes` bound: the child chain is a
    substitution block over a declared field type, so its `decl` and `mass` are
    arbitrary, and the step goes through anyway. -/
theorem FMeasure'_blockBirth {ins : Bool} {a x y : Value}
    {c : GenChain D Δ Γ .covariant a x} {c' : GenChain D Δ Γ .covariant x y}
    {hf : ForgettableT D Δ Γ ins x} {hf' : ForgettableT D Δ Γ ins y}
    (hsz : hf'.size < hf.size) :
    MLt (FMeasure' c' hf') (FMeasure' c hf) := by
  simp only [FMeasure', MLt]
  omega

/-! ## §5 — The reordering keeps every descent `forgetBack` already performs

Ten of the eleven arms hand down a **child** of the carried derivation, so they
are covered by §4's `FMeasure'_blockBirth` verbatim: `MLt.forget_step_card`'s
last argument is exactly `hf'.size < hf.size`.

The exceptions are the two dead-loan peels, which hand the *same* derivation
down (`MLt.forget_step_card_le`, `hfs ≤ gs`) and pay with the chain's own
`Descends`.  Under the reordering they pay with the same `Descends`, one
component later — which `Descends` supplies, since it is already lexicographic
on `(decl, mass)`. -/

/-- **The dead-loan peels remain ordered.**  `hf` is unchanged, the chain
    descends and then renormalises; `Descends` and `MLe` are both lexicographic
    on `(decl, mass)`, so the composite is a strict drop there. -/
theorem FMeasure'_peel {m m' m'' : Nat × Nat × Nat} {s : Nat}
    (hd : Descends m m') (hn : MLe m' m'') :
    MLt (s, m.2.1, m.2.2) (s, m''.2.1, m''.2.2) := by
  obtain ⟨-, hd₂, hd₃, hd₄⟩ := hd
  obtain ⟨-, hn₂⟩ := hn
  show s < s ∨ (s = s ∧
    (m.2.1 < m''.2.1 ∨ (m.2.1 = m''.2.1 ∧ m.2.2 < m''.2.2)))
  omega

/-- **And every derivation-shrinking arm remains ordered**, whatever the chain
    does — which is the whole point of the reordering. -/
theorem FMeasure'_shrink {m m'' : Nat × Nat × Nat} {s s' : Nat} (hs : s' < s) :
    MLt (s', m.2.1, m.2.2) (s, m''.2.1, m''.2.2) := by
  simp only [MLt]
  omega

end BorrowCheck.BC.StructArm
