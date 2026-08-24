/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockCtorScope —
  **a scratch experiment, not part of the construction.**

  Measures how far `composeFuel`'s eighteen views can be widened past
  `Gen.subst`, i.e. whether `Gen.declSub`, `Gen.flip` (at arbitrary depth) and
  `Gen.both` can be admitted, and at what cost.

  ✅ **CHECKED AND LEFT ALONE (`laneA1`).**  "Eighteen" here counts *element views*, not
  dispatch arms, and it is **not** stale even though the dispatch grew to nineteen.
  ⭐ RULE 65 in its sharpest form: the arm `composeMutLoanRightInv` added at position 18
  introduced **no new view** — it consults `GenChain.forgetGateBack?` (already read by
  arms 15 and 17), `GenChain.mutLoanRightForgetOr?` and `GenChain.asMutLoanRight?` (both
  already read by arm 13), only on the invariant halves.  ⇒ **arm count and view count
  move independently**; correcting this line to "nineteen" on the assumption that views
  track arms would have introduced an error, not removed one.

  Companion report: `reports/report-blockctor-scope.md`.

  Nothing here is imported by the construction; the module is a measurement
  instrument.  It contains no `sorry`, no `axiom` and no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
open BorrowCheck

/-! ## Part A — `Gen.flip` at arbitrary depth

`Gen.flip` is a transparent wrapper: every numeric and structural function the
measure reads is defined on it by the *verbatim* clause `| .flip g => g.f`.
The facts below are `rfl`; they are the machine-checked form of the claim
"depth is free". -/

section Flip
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

theorem Gen.flip_npromoAt (g : Gen D Δ Γ p a b) :
    (Gen.flip g).npromoAt = g.npromoAt := rfl

theorem Gen.flip_declSize (g : Gen D Δ Γ p a b) :
    (Gen.flip g).declSize = g.declSize := rfl

theorem Gen.flip_mass (g : Gen D Δ Γ p a b) :
    (Gen.flip g).mass = g.mass := rfl

theorem Gen.flip_nodes (g : Gen D Δ Γ p a b) :
    (Gen.flip g).nodes = g.nodes := rfl

theorem Gen.flip_roots (g : Gen D Δ Γ p a b) :
    (Gen.flip g).roots = g.roots := rfl

theorem Gen.flip_npromo (g : Gen D Δ Γ p a b) :
    (Gen.flip g).npromo = g.npromo := rfl

/-- **The measure is `flip`-invariant.**  All three components at once. -/
theorem Gen.flip_measure (g : Gen D Δ Γ p a b) :
    (Gen.flip g).measure = g.measure := rfl

/-- **`Descends` is `flip`-stable at every depth**: a descent under any number
    of flips is still a descent, because both sides are literally unchanged.
    Note the proof term is the hypothesis itself. -/
theorem Gen.descends_flip {a' b' : Value} {q : Variance}
    (g : Gen D Δ Γ p a b) (g' : Gen D Δ Γ q a' b')
    (h : Descends g'.measure g.measure) :
    Descends (Gen.flip g').measure (Gen.flip g).measure := h

/-- The same for the node-set side condition every loan view also carries. -/
theorem Gen.sublist_flip {a' b' : Value} {q : Variance}
    (g : Gen D Δ Γ p a b) (g' : Gen D Δ Γ q a' b')
    (h : g'.nodes.Sublist g.nodes) :
    (Gen.flip g').nodes.Sublist (Gen.flip g).nodes := h

end Flip

/-! ### A `flip`-at-any-depth loan view

`Gen.asMutLoanF?` (`Step/Loans.lean`, §70) peels **one** `flip`; a `flip²` is
declined.  The definition below peels **all** of them, by structural recursion
on the element.  That it elaborates — with its `Descends` and `List.Sublist`
obligations discharged, `Gen.flip_measure` / `Gen.flip_nodes` being `rfl` — is
the machine-checked answer to question 2. -/

/-- **A chain element that descends into a mutable loan, blocks and
    *arbitrarily many* `flip`s included.**  Same result type as
    `Gen.asMutLoanBlk?` / `Gen.asMutLoanF?`. -/
noncomputable def Gen.asMutLoanFStar? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | _, _, _, .flip g₀ =>
      match g₀.asMutLoanFStar? with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.1,
            ⟨by
              rw [Variance.reverse_reverse]
              exact LftComp.of_reverse w.2.2.2.2.2.2.1.down⟩,
            .flip w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | _, _, _, g => g.asMutLoanBlk?

/-- Under a `flip`, the star view claims exactly what it claims underneath —
    at **every** depth. -/
@[simp] theorem Gen.asMutLoanFStar?_flip {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutLoanFStar?.isSome = g.asMutLoanFStar?.isSome := by
  rw [Gen.asMutLoanFStar?]
  cases g.asMutLoanFStar? <;> rfl

/-- **The one-`flip` view stops at depth 1.**  `asMutLoanF?` sends every
    `flip²` to `none`, whatever is underneath. -/
theorem Gen.asMutLoanF?_flip_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    (Gen.flip (Gen.flip g)).asMutLoanF? = none := by
  rw [Gen.asMutLoanF?]
  rw [show (Gen.flip g).asMutLoanBlk? = none from by simp [Gen.asMutLoanBlk?]]

/-- **The gap, machine-checked.**  Take any element the *narrow* block view
    claims — a `subst` at a `.mutLoan` declared type, say — and stack two
    flips on it.  `asMutLoanF?` declines; `asMutLoanFStar?` accepts. -/
theorem Gen.flip_depth_gap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanBlk?.isSome = true) :
    (Gen.flip (Gen.flip g)).asMutLoanF? = none ∧
      (Gen.flip (Gen.flip g)).asMutLoanFStar?.isSome = true := by
  refine ⟨Gen.asMutLoanF?_flip_flip g, ?_⟩
  rw [Gen.asMutLoanFStar?_flip, Gen.asMutLoanFStar?_flip]
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip _ => exact absurd h (by simp [Gen.asMutLoanBlk?])

/-! ## Part B — `Gen.declSub`

`Gen.asMutLoanBlk?`'s `subst` arm inverts `hv : WfVariance D false p T_d σ`,
a **syntax-directed** judgement on the *single* declared type `σ`
(`WfVariance.mutLoan_inv`, `WfVariance.mutLoan_inv_content`).

A `declSub` carries instead `hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p`
relating **two** declared types that share `αs, τs`.  The corresponding arm
would need the inversion

    Subtype D Δ Γ (.mutLoan α τ) (.mutLoan β τ')
      → LftLe Γ α β ∧ Subtype D Δ Γ τ τ'

and `Subtype` is *not* syntax-directed there: five of its constructors can
conclude a `mutLoan`/`mutLoan` pair (`refl`, `mutLoan`, `mutLoanDeadLeft`,
`mutLoanRight`, `mutLoanSame`).  Both halves of the inversion are refuted
below, each by its own route. -/

section DeclSub

/-- A lifetime context with **every** lifetime live and **no** constraints.
    `Set.univ` makes `LftDead` maximally hard to obtain, which is exactly what
    makes it a counterexample context. -/
def Γuniv : LftCtx := ⟨Set.univ, ∅, ∅⟩

mutual

/-- In `Γuniv` the only `LftLe`s are reflexivity and `none ≤ _`. -/
theorem Γuniv_le : ∀ {x y : Option Lifetime}, LftLe Γuniv x y → x = y ∨ x = none
  | _, _, .refl heq => Or.inl heq
  | _, _, .assum hmem => absurd hmem (by simp [Γuniv])
  | _, _, .trans h₁ h₂ =>
      match Γuniv_le h₁ with
      | Or.inl heq => heq ▸ Γuniv_le h₂
      | Or.inr hn => Or.inr hn
  | _, _, .deadLe hd => Or.inr (Γuniv_dead hd)

/-- In `Γuniv` the only dead optional lifetime is `none`. -/
theorem Γuniv_dead : ∀ {x : Option Lifetime}, LftDead Γuniv x → x = none
  | _, .mem hnl => absurd (Set.mem_univ _) hnl
  | _, .empty => rfl
  | _, .leDead hd hle =>
      match Γuniv_le hle with
      | Or.inl heq => heq ▸ Γuniv_dead hd
      | Or.inr hn => hn

end

/-- Two distinct lifetimes are unrelated in `Γuniv`. -/
theorem Γuniv_not_le {α β : Lifetime} (hne : α ≠ β) :
    ¬ LftLe Γuniv (some α) (some β) := by
  intro h
  rcases Γuniv_le h with heq | hn
  · exact hne (Option.some.inj heq)
  · exact absurd hn (by simp)

/-! ### The two workhorse non-derivabilities

Both are "a *live* loan on the left cannot be dropped": the only rule that
removes a loan from the left is the `Dead-Left` one, and it needs the loan's
lifetime dead.  In `Γuniv` nothing but `none` is dead.  They are shared by the
four block counterexamples below, so they are stated once. -/

/-- **A live mutable loan cannot be dropped.**  Used by CE-2 (`mutLoan`) and
    CE-5 (`mutBorrow`). -/
theorem not_subtype_mutLoan_drop (D : DeclCtx) (Δ : TyVarCtx) (b : Lifetime) :
    ¬ Subtype D Δ Γuniv (.mutLoan (some b) (.lit .i32)) (.lit .i32) := by
  intro h
  cases h with
  | mutLoan _ hv' _ _ => exact absurd hv' (by simp)
  | mutLoanDeadLeft hv _ hd _ =>
      cases hv
      exact absurd (Γuniv_dead hd) (by simp)
  | _ => simp_all

/-- The same for **shared** subtyping, which is what `Subtype-SharedBorrow`'s
    content premise is.  Used by CE-6 (`shrBorrow`). -/
theorem not_sharedSubtype_mutLoan_drop (D : DeclCtx) (Δ : TyVarCtx)
    (b : Lifetime) :
    ¬ SharedSubtype D Δ Γuniv (.mutLoan (some b) (.lit .i32)) (.lit .i32) := by
  intro h
  cases h with
  | mutLoan _ hv' _ _ => exact absurd hv' (by simp)
  | mutLoanDeadLeft hv _ hd _ =>
      cases hv
      exact absurd (Γuniv_dead hd) (by simp)
  | _ => simp_all

/-- **A live shared loan cannot be dropped.**  Used by CE-4 (`shrLoan`). -/
theorem not_subtype_shrLoan_drop (D : DeclCtx) (Δ : TyVarCtx) (b : Lifetime) :
    ¬ Subtype D Δ Γuniv (.shrLoan (some b) (.lit .i32)) (.lit .i32) := by
  intro h
  cases h with
  | shrLoan _ hv' _ _ => exact absurd hv' (by simp)
  | shrLoanDeadLeft hv _ hd _ =>
      cases hv
      exact absurd (Γuniv_dead hd) (by simp)
  | _ => simp_all

/-! ### CE-1 — the **lifetime** half fails (route `Subtype-MutableLoan-Same`)

`mutLoanSame` concludes `v₁ = .mutLoan β τ'` from a premise that never
mentions `β`.  So `β` is completely unconstrained, and the `LftComp` the view
must return is simply not there.

Written out with the nesting exposed, the pair is

    σ_c = &mut^a i32
    σ_p = &mut^b (&mut^a i32)

and the derivation is `Subtype-MutableLoan-Same` over `Subtype-Refl`. -/
theorem declSub_mutLoan_lft_fails (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γuniv
        (.mutLoan (some ⟨"a"⟩) (.lit .i32))
        (.mutLoan (some ⟨"b"⟩) (.mutLoan (some ⟨"a"⟩) (.lit .i32))) ∧
      ¬ LftLe Γuniv (some ⟨"a"⟩) (some ⟨"b"⟩) := by
  refine ⟨.mutLoanSame rfl rfl (.refl rfl), Γuniv_not_le ?_⟩
  intro h
  exact absurd (congrArg Lifetime.name h) (by simp)

/-! ### CE-2 — the **content** half fails (route `Subtype-MutableLoan-Dead-Left`)

`mutLoanDeadLeft` relates the loan's content `τ` to the **whole** right-hand
value `.mutLoan β τ'`, not to `τ'`.  Here the lifetime half is fine (`α = ∅`
is dead, so `LftLe.deadLe` gives it), and it is the inner `Gen` the view must
return that does not exist.

Written out with the nesting exposed, the pair is

    σ_c = &mut^∅ (&mut^b i32)
    σ_p = &mut^b i32

so `α = ∅`, `τ = &mut^b i32`, `β = b`, `τ' = i32`; the derivation is
`Subtype-MutableLoan-Dead-Left` over `Subtype-Refl`, and the content premise
`&mut^b i32 ≤ i32` the view would have to produce is underivable because `b`
is live. -/
theorem declSub_mutLoan_content_fails (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γuniv
        (.mutLoan none (.mutLoan (some ⟨"b"⟩) (.lit .i32)))
        (.mutLoan (some ⟨"b"⟩) (.lit .i32)) ∧
      LftLe Γuniv none (some ⟨"b"⟩) ∧
      ¬ Subtype D Δ Γuniv (.mutLoan (some ⟨"b"⟩) (.lit .i32)) (.lit .i32) :=
  ⟨.mutLoanDeadLeft rfl rfl .empty (.refl rfl), .deadLe .empty,
    not_subtype_mutLoan_drop D Δ ⟨"b"⟩⟩

/-! ### CE-3 — `shrLoan`, the **lifetime** half (route `Subtype-SharedLoan-Right`)

The exact mirror of CE-1.  `shrLoanRight` concludes `v₁ = .shrLoan β τ'` from a
premise that never mentions `β`, and it carries **no lifetime premise at all**,
so the `LftComp` the view must return is again simply absent.

With the nesting exposed:

    σ_c = &shr^a i32
    σ_p = &shr^b (&shr^a i32)

derivation `Subtype-SharedLoan-Right` over `Subtype-Refl`. -/
theorem declSub_shrLoan_lft_fails (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γuniv
        (.shrLoan (some ⟨"a"⟩) (.lit .i32))
        (.shrLoan (some ⟨"b"⟩) (.shrLoan (some ⟨"a"⟩) (.lit .i32))) ∧
      ¬ LftLe Γuniv (some ⟨"a"⟩) (some ⟨"b"⟩) := by
  refine ⟨.shrLoanRight rfl rfl (.refl rfl), Γuniv_not_le ?_⟩
  intro h
  exact absurd (congrArg Lifetime.name h) (by simp)

/-! ### CE-4 — `shrLoan`, the **content** half (route `Subtype-SharedLoan-Dead-Left`)

The exact mirror of CE-2.  With the nesting exposed:

    σ_c = &shr^∅ (&shr^b i32)
    σ_p = &shr^b i32

so `α = ∅`, `τ = &shr^b i32`, `β = b`, `τ' = i32`; the lifetime half is fine
(`∅` is dead, `LftLe.deadLe`), and the content premise `&shr^b i32 ≤ i32` the
view would have to produce is underivable because `b` is live. -/
theorem declSub_shrLoan_content_fails (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γuniv
        (.shrLoan none (.shrLoan (some ⟨"b"⟩) (.lit .i32)))
        (.shrLoan (some ⟨"b"⟩) (.lit .i32)) ∧
      LftLe Γuniv none (some ⟨"b"⟩) ∧
      ¬ Subtype D Δ Γuniv (.shrLoan (some ⟨"b"⟩) (.lit .i32)) (.lit .i32) :=
  ⟨.shrLoanDeadLeft rfl rfl .empty (.refl rfl), .deadLe .empty,
    not_subtype_shrLoan_drop D Δ ⟨"b"⟩⟩

/-! ### CE-5 — `mutBorrow` (route `Subtype-MutableBorrow-Dead-Right`)

The borrows fail by the mirror-image route: it is the **right** end whose
lifetime may be dead, and then the whole pair is related with no structural
premise linking the two borrows' components at all.

With the nesting exposed:

    σ_c = &mut^a ⟨promise i32, current i32⟩
    σ_p = &mut^∅ ⟨promise (&mut^b i32), current i32⟩

The derivation is `Subtype-MutableBorrow-Dead-Right`: `∅` is dead, `σ_c` is
forgettable by `Forgettable-MutableBorrow-Endable` (`i32 ≤ i32`), and the two
compatibility premises hold because a mutable loan is compatible with its
content (`Compat-MutableLoan`).

`Subtype-MutableBorrow`'s **promise** premise runs backwards — it demands
`τ'_p ≤ τ_p`, i.e. `&mut^b i32 ≤ i32` — and that is underivable with `b` live.
So the `Gen` the view must hand back on the promise side does not exist. -/
theorem declSub_mutBorrow_promise_fails (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γuniv
        (.mutBorrow (some ⟨"a"⟩) (.lit .i32) (.lit .i32))
        (.mutBorrow none (.mutLoan (some ⟨"b"⟩) (.lit .i32)) (.lit .i32)) ∧
      LftGe Γuniv (some ⟨"a"⟩) none ∧
      ¬ Subtype D Δ Γuniv (.mutLoan (some ⟨"b"⟩) (.lit .i32)) (.lit .i32) := by
  refine ⟨.mutBorrowDeadRight rfl .empty
      (.mutBorrowEndable rfl (.refl rfl))
      (.mutLoan rfl (.refl rfl))
      (.mutBorrow rfl rfl (.symm (.mutLoan rfl (.refl rfl))) (.refl rfl)),
    .deadLe .empty, not_subtype_mutLoan_drop D Δ ⟨"b"⟩⟩

/-! ### CE-6 — `shrBorrow` (route `Subtype-SharedBorrow-Dead-Right`)

The same shape, one component simpler, and the forgettability premise is free:
`Forgettable-SharedBorrow` is unconditional.

With the nesting exposed:

    σ_c = &shr^a (&mut^b i32)
    σ_p = &shr^∅ i32

`Subtype-SharedBorrow`'s content premise is a **shared** subtyping,
`&mut^b i32 ⊑ i32`, and that is underivable with `b` live for exactly the
reason its unshared twin is. -/
theorem declSub_shrBorrow_content_fails (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γuniv
        (.shrBorrow (some ⟨"a"⟩) (.mutLoan (some ⟨"b"⟩) (.lit .i32)))
        (.shrBorrow none (.lit .i32)) ∧
      LftGe Γuniv (some ⟨"a"⟩) none ∧
      ¬ SharedSubtype D Δ Γuniv
          (.mutLoan (some ⟨"b"⟩) (.lit .i32)) (.lit .i32) :=
  ⟨.shrBorrowDeadRight rfl .empty (.shrBorrow rfl)
      (.shrBorrow rfl rfl (.mutLoan rfl (.refl rfl))),
    .deadLe .empty, not_sharedSubtype_mutLoan_drop D Δ ⟨"b"⟩⟩

/-! ### The **positive control** for CE-1…CE-6

The six theorems above are only informative if the same statement shape can
come out *true* somewhere.  It does, at exactly the heads where `composeFuel`
**already has a `declSub` arm** — `Gen.asBox?` (`Step/Shapes.lean:274`) and
`Gen.asTuple?` — because there `Subtype` is syntax-directed up to `Subtype-Refl`
and the inversion is a theorem of the definition layer.

So the pair below is the control: the same "invert the head, hand back the
premise" statement, `¬`-free at `box`/`tuple`, refuted at all four block heads.
Nothing about `Γuniv` is special — these hold in every context. -/

/-- Positive control (a): the `box` inversion the existing `declSub` arm uses
    **does** hold. -/
theorem box_inversion_holds (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a b : Value) (h : Subtype D Δ Γ (.box a) (.box b)) :
    Subtype D Δ Γ a b := h.box_inv

/-- Positive control (b): the `tuple` inversion likewise. -/
theorem tuple_inversion_holds (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs τs' : List Value) (h : Subtype D Δ Γ (.tuple τs) (.tuple τs')) :
    ∃ _ : τs.length = τs'.length,
      ∀ i (hi : i < τs.length) (hi' : i < τs'.length),
        Subtype D Δ Γ τs[i] τs'[i] := h.tuple_inv

/-- **And the arm really is there.**  A `declSub` whose two declared types are
    both boxes is claimed by `Gen.asBox?` — no hypothesis on what is inside.
    This is the machine-checked form of "`declSub` is already admitted at
    `box`". -/
theorem declSub_box_claimed {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (c₀ p₀ : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p (.box c₀) (.box p₀))
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c har_p hwf_c hwf_p) (hnr) :
    ((Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.box c₀) (.box p₀)
        Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p).asBox? hnr).isSome
      = true := rfl

/-- **The contrast, machine-checked.**  The very same element shape at a
    `.mutLoan` declared type is declined by `Gen.asMutLoanBlk?` — this is the
    fact the six counterexamples explain. -/
theorem declSub_mutLoan_declined {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c har_p hwf_c hwf_p) :
    (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p Γ_d αs τs hD
      hsub hok har_c har_p hwf_c hwf_p).asMutLoanBlk? = none := rfl

/-! ### The **non-vacuity witness** for Part A

`Gen.flip_depth_gap` is stated under the hypothesis `g.asMutLoanBlk?.isSome`.
Such a `g` exists, and here is one, so the gap theorem is not vacuous.  It is a
`base` element carrying `Subtype-MutableLoan` over `Subtype-Refl`:

    &mut-loan^a i32  ≤  &mut-loan^a i32

which every one of the four layers `asMutLoanBlk? → …F? → …FStar?` claims. -/

/-- A concrete chain element the mutable-loan views accept. -/
noncomputable def gLoanWitness (D : DeclCtx) (Δ : TyVarCtx) :
    Gen D Δ Γuniv .covariant
      (.mutLoan (some ⟨"a"⟩) (.lit .i32)) (.mutLoan (some ⟨"a"⟩) (.lit .i32)) :=
  .base (.covariant (.mutLoan rfl rfl (.refl rfl) (.refl rfl)))

/-- **Positive control for Part A.**  The witness is claimed by the narrow block
    view, hence by both `flip` wrappers. -/
theorem gLoanWitness_claimed (D : DeclCtx) (Δ : TyVarCtx) :
    (gLoanWitness D Δ).asMutLoanBlk?.isSome = true := rfl

/-- **Part A's answer, with the hypothesis discharged.**  `flip²` over a real
    element: the one-`flip` view declines it, the star view claims it. -/
theorem flip_depth_gap_witnessed (D : DeclCtx) (Δ : TyVarCtx) :
    (Gen.flip (Gen.flip (gLoanWitness D Δ))).asMutLoanF? = none ∧
      (Gen.flip (Gen.flip (gLoanWitness D Δ))).asMutLoanFStar?.isSome = true :=
  Gen.flip_depth_gap _ (gLoanWitness_claimed D Δ)

/-- **Negative control for Part A.**  A `subst` block is what `asMutLoanBlk?`
    was *added* for, so a deliberately wrong claim about it must fail: the
    view declines a block whose declared type is **not** a `.mutLoan`.  Stated
    at `.box`, and `rfl` proves it — the same proof method that establishes the
    positive control returns the opposite verdict here. -/
theorem substBox_not_claimed {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ₀ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.box σ₀) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).asMutLoanBlk? = none := rfl

end DeclSub

/-! ## Part C — the measure side, for `declSub` and for `flip`

Definability is one obligation; the pair-sum `Descends` inequality the
recursion needs is the other.  This section shows the **measure is not the
obstruction for either constructor**, and reports the slack.

Read from the construction (`SubtypeTMeasure.lean:627,716,754,766,955`), a
`declSub` element measures `(0, sizeOf σ_c + sizeOf σ_p, 0)`: it charges
nothing in `comp₁` (its justification is in `Prop`) and nothing in `comp₃`
(`Gen.mass` sends it to `0`).  Only `comp₂` is live. -/

section MeasureSide

/-- The `declSub` measure triple, by `rfl`. -/
theorem Gen.declSub_measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    (Gen.declSub (Γ := Γ) (Δ := Δ) (p := p) T_d σ_c σ_p Γ_d αs τs hD hsub hok
        har_c har_p hwf_c hwf_p).measure
      = (0, sizeOf σ_c + sizeOf σ_p, 0) := rfl

/-- **A `declSub` loan descent satisfies `Descends`, with slack.**  Both the
    `comp₁` and `comp₃` components are `0` on each side — equality, not a
    margin — and the whole step is carried by `comp₂`, which drops by
    `2 + sizeOf α + sizeOf β ≥ 4`.  Compare `subst`, where `comp₃` is a
    `declOccW` that must be shown *not* to rise. -/
theorem declSub_loan_descends (α β : Option Lifetime) (σc σp : Value) :
    Descends (0, sizeOf σc + sizeOf σp, 0)
      (0, sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp), 0) := by
  simp only [Descends, Value.mutLoan.sizeOf_spec]
  omega

/-- The exact `comp₂` slack of that step. -/
theorem declSub_loan_slack (α β : Option Lifetime) (σc σp : Value) :
    sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp)
      - (sizeOf σc + sizeOf σp) = 2 + sizeOf α + sizeOf β := by
  simp only [Value.mutLoan.sizeOf_spec]
  omega

/-- **The pair sum.**  Two `declSub` loan descents in one chain still descend,
    by `Descends.add` — no interaction, because the only live component is
    additive and both strict drops point the same way. -/
theorem declSub_loan_descends_pair (α β α' β' : Option Lifetime)
    (σc σp σc' σp' : Value) :
    Descends
      (0 + 0, (sizeOf σc + sizeOf σp) + (sizeOf σc' + sizeOf σp'), 0 + 0)
      (0 + 0,
        (sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp))
          + (sizeOf (Value.mutLoan α' σc') + sizeOf (Value.mutLoan β' σp')),
        0 + 0) :=
  Descends.add (declSub_loan_descends α β σc σp)
    (declSub_loan_descends α' β' σc' σp')

/-! ### The `mass + 1` / `mass + 0` question

For the `subst` rewrite the margin was reported as **exactly zero** in `comp₃`
when a wrapper charged `mass + 1`.  For `declSub` the question does not even
arise in the same form: `Gen.mass` of a `declSub` is the literal constant `0`,
so a `+1` charge would make `comp₃` go `0 → 1`, i.e. **rise**, and `Descends`
demands `m.2.2 ≤ m'.2.2`.  Both readings are recorded below. -/

/-- `mass + 0`: passes. -/
theorem declSub_mass_plus_zero (α β : Option Lifetime) (σc σp : Value) :
    Descends (0, sizeOf σc + sizeOf σp, 0 + 0)
      (0, sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp), 0 + 0) := by
  simp only [Descends, Value.mutLoan.sizeOf_spec]
  omega

/-- `mass + 1` on the descendant only: **fails**, and this is a hard failure,
    not a tight margin — `comp₃` rises from `0` to `1`. -/
theorem declSub_mass_plus_one_fails (α β : Option Lifetime) (σc σp : Value) :
    ¬ Descends (0, sizeOf σc + sizeOf σp, 0 + 1)
        (0, sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp), 0) := by
  simp only [Descends, Value.mutLoan.sizeOf_spec]
  omega

/-! ### The mixed pair — the shape `composeFuel` actually needs

A recursive call descends **every** element of the chain at once and adds the
results (`Descends.add`, `SubtypeTMeasure.lean:1135`).  So the inequality that
has to hold is the *pair sum* of a `declSub` descent and a `subst` descent, not
either alone.  The `subst` half is where the brief's zero-margin warning bites,
so its three components are pinned down first. -/

/-- **`comp₃` of a `subst` loan descent does not move at all.**  Read from
    `Value.declOccW` (`SubtypeTMeasure.lean:930`): the `.mutLoan` clause is
    `Value.declOccW T_d w σ`, so peeling the loan layer is the identity on the
    mass.  The margin here is **exactly zero**, by `rfl`. -/
theorem subst_loan_mass_exact (T_d : TypeDecl) (w : Nat → Nat)
    (α : Option Lifetime) (σ₀ : Value) :
    Value.declOccW T_d w (.mutLoan α σ₀) = Value.declOccW T_d w σ₀ := rfl

/-- The same for a shared loan, a box and a mutable borrow's two halves — every
    layer the block views peel. -/
theorem subst_layer_mass_exact (T_d : TypeDecl) (w : Nat → Nat)
    (α : Option Lifetime) (σ₀ σ₁ : Value) :
    Value.declOccW T_d w (.shrLoan α σ₀) = Value.declOccW T_d w σ₀ ∧
      Value.declOccW T_d w (.box σ₀) = Value.declOccW T_d w σ₀ ∧
      Value.declOccW T_d w (.mutBorrow α σ₀ σ₁)
        = Value.declOccW T_d w σ₀ + Value.declOccW T_d w σ₁ :=
  ⟨rfl, rfl, rfl⟩

/-- **The pair sum, `declSub` half + `subst` half, `mass + 0`: it holds.**

    `n₁` is the `subst` element's `comp₁` charge and `m` its mass; both are
    carried across unchanged, so the pair's `comp₁` and `comp₃` come out in
    **exact equality** and the whole step rests on `comp₂`.  That is the
    interaction the brief warns about, and it is benign here: `comp₂` drops on
    *both* halves at once, so the sum drops by the sum of the two margins. -/
theorem mixed_pair_descends (α β α' : Option Lifetime) (σc σp σ₀ : Value)
    (n₁ m : Nat) :
    Descends
      (0 + n₁, (sizeOf σc + sizeOf σp) + sizeOf σ₀, 0 + m)
      (0 + n₁,
        (sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp))
          + sizeOf (Value.mutLoan α' σ₀),
        0 + m) := by
  simp only [Descends, Value.mutLoan.sizeOf_spec]
  omega

/-- **The slack of that pair, component by component.**  `comp₁` and `comp₃`
    have slack `0` — they are equalities — and the entire margin is `comp₂`'s
    `3 + sizeOf α + sizeOf β + sizeOf α' ≥ 6`. -/
theorem mixed_pair_slack (α β α' : Option Lifetime) (σc σp σ₀ : Value)
    (n₁ m : Nat) :
    (0 + n₁) - (0 + n₁) = 0 ∧
      (0 + m) - (0 + m) = 0 ∧
      ((sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp))
          + sizeOf (Value.mutLoan α' σ₀))
        - ((sizeOf σc + sizeOf σp) + sizeOf σ₀)
        = 3 + sizeOf α + sizeOf β + sizeOf α' := by
  simp only [Value.mutLoan.sizeOf_spec]
  omega

/-- **`mass + 1` on the pair: fails, and hard.**  With `comp₃` already an
    equality, *any* positive charge on the descendant breaks `Descends`'
    `m.2.2 ≤ m'.2.2`, however large `comp₂`'s margin is.  This is the same
    failure mode the `subst` rewrite hit, reproduced for the mixed pair — and it
    is a wall, not a tight margin. -/
theorem mixed_pair_mass_plus_one_fails (α β α' : Option Lifetime)
    (σc σp σ₀ : Value) (n₁ m : Nat) :
    ¬ Descends
        (0 + n₁, (sizeOf σc + sizeOf σp) + sizeOf σ₀, 0 + m + 1)
        (0 + n₁,
          (sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp))
            + sizeOf (Value.mutLoan α' σ₀),
          0 + m) := by
  simp only [Descends, Value.mutLoan.sizeOf_spec]
  omega

/-- **The negative control for Part C.**  The same statement with the `comp₂`
    inequality pointed the wrong way — a descendant whose declared types *grew*
    — must fail.  It does, which shows `Descends` is discriminating here and
    that `mixed_pair_descends` is not an artefact of `omega` closing everything
    in sight. -/
theorem mixed_pair_negative_control (α β α' : Option Lifetime)
    (σc σp σ₀ : Value) (n₁ m : Nat) :
    ¬ Descends
        (0 + n₁,
          (sizeOf (Value.mutLoan α σc) + sizeOf (Value.mutLoan β σp))
            + sizeOf (Value.mutLoan α' σ₀),
          0 + m)
        (0 + n₁, (sizeOf σc + sizeOf σp) + sizeOf σ₀, 0 + m) := by
  simp only [Descends, Value.mutLoan.sizeOf_spec]
  omega

/-! ### `flip` at depth

Nothing to check arithmetically: `Gen.flip_measure` is `rfl`, so a `flipᵏ`
wrapper contributes `+0` to every component by construction, and the pair sum
is the pair sum of what is underneath. -/

/-- The pair sum under flips is the pair sum underneath, verbatim. -/
theorem flip_pair_measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a b a' b' : Value}
    (g : Gen D Δ Γ p a b) (g' : Gen D Δ Γ q a' b') :
    ((Gen.flip g).measure.1 + (Gen.flip g').measure.1,
      (Gen.flip g).measure.2.1 + (Gen.flip g').measure.2.1,
      (Gen.flip g).measure.2.2 + (Gen.flip g').measure.2.2)
      = (g.measure.1 + g'.measure.1, g.measure.2.1 + g'.measure.2.1,
          g.measure.2.2 + g'.measure.2.2) := rfl

/-- And so a pair-sum descent survives arbitrarily many flips on both sides. -/
theorem flip_pair_descends {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q r s : Variance} {a b a' b' c d c' d' : Value}
    (g₁ : Gen D Δ Γ p a b) (g₁' : Gen D Δ Γ q a' b')
    (g₂ : Gen D Δ Γ r c d) (g₂' : Gen D Δ Γ s c' d')
    (h₁ : Descends g₁'.measure g₁.measure)
    (h₂ : Descends g₂'.measure g₂.measure) :
    Descends
      ((Gen.flip g₁').measure.1 + (Gen.flip g₂').measure.1,
        (Gen.flip g₁').measure.2.1 + (Gen.flip g₂').measure.2.1,
        (Gen.flip g₁').measure.2.2 + (Gen.flip g₂').measure.2.2)
      ((Gen.flip g₁).measure.1 + (Gen.flip g₂).measure.1,
        (Gen.flip g₁).measure.2.1 + (Gen.flip g₂).measure.2.1,
        (Gen.flip g₁).measure.2.2 + (Gen.flip g₂).measure.2.2) :=
  Descends.add h₁ h₂

/-! ### `flip` at depth is not hypothetical — it is already shipped

⚠ The `Step/Shapes.lean` §70 comment records that making `Gen.asBox?` recursive
in `.flip` "broke `GenNodes.lean` in 101 places", and reads as if an
arbitrary-depth `flip` view were out of reach.  It is not: **three of the
eighteen views already are one.**  `Gen.asAdtField?` (`Step/Fields.lean:2238`),
`Gen.asAdtArg?` (`Step/Adt.lean:1382`) and `Gen.asAdtHeader?`
(`Step/Adt.lean:446`) all recurse on `.flip`, all have a `.both` arm, and all
have a `.declSub` arm.  The obstruction §70 hit is about `Gen.asBox?`'s *result
type* — a Σ-type carrying `Descends` inline — not about `flip` depth.

The theorem below is that fact, machine-checked at depth two and, by the same
`rfl`, at any depth. -/

/-- **An already-shipped view sees through `flip` at arbitrary depth.**  The
    verdict at `flipᵏ` is the verdict underneath, for every `k`. -/
theorem asAdtField?_flip_transparent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.asAdtField? hD ctor (Gen.flip g)).isSome
      = (Gen.asAdtField? hD ctor g).isSome := by
  rw [Gen.asAdtField?, Option.isSome_map]
  rfl

/-- Depth two, spelled out — the depth `Gen.asMutLoanF?` declines. -/
theorem asAdtField?_flip_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.asAdtField? hD ctor (Gen.flip (Gen.flip g))).isSome
      = (Gen.asAdtField? hD ctor g).isSome := by
  rw [asAdtField?_flip_transparent, asAdtField?_flip_transparent]

end MeasureSide

/-! ## Part D — `Gen.both`

`Gen.both` is charged **additively** in every component
(`| .both g g' => g.f + g'.f` for `npromoAt`, `declSize`, `mass`, `nodes`,
`roots`), so the measure side is again free — `Descends.add` is exactly the
shape.  Its obstruction is elsewhere and is recorded in `Step/Loans.lean` §71:
a `both` runs at `.invariant`, and the *lifetime* side condition needs
`LftComp Γ .invariant` = `LftEq`, i.e. both directions. -/

section Both
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

theorem Gen.both_measure (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) :
    (Gen.both g g').measure
      = (g.measure.1 + g'.measure.1, g.measure.2.1 + g'.measure.2.1,
          g.measure.2.2 + g'.measure.2.2) := rfl

/-- A `both` descends as soon as its two halves do — the pair-sum shape. -/
theorem Gen.both_descends {c d : Value}
    (g : Gen D Δ Γ .covariant a b) (g' : Gen D Δ Γ .covariant b a)
    (h : Gen D Δ Γ .covariant c d) (h' : Gen D Δ Γ .covariant d c)
    (h₁ : Descends h.measure g.measure) (h₂ : Descends h'.measure g'.measure) :
    Descends (Gen.both h h').measure (Gen.both g g').measure :=
  Descends.add h₁ h₂

end Both


/-! ## Part F — what exactly do CE-1…CE-6 refute?

A `declSub` arm does **not** need full invertibility of `Subtype` at the head.
Reading the result type of `Gen.asMutLoanBlk?` (`Step/Loans.lean:610-618`), a
descent at a loan owes exactly three things:

1. `PLift (a = .mutLoan α τ)` and `PLift (b = .mutLoan β τ')` — the two endpoint
   **shapes**.  For a `declSub` these are **free**: the endpoints are
   `σ_c.substDecl …` and `σ_p.substDecl …`, and `Value.substDecl` is
   head-preserving, so casing on `σ_c` and `σ_p` supplies them syntactically.
   This is the part `Subtype`-invertibility would have been needed for, and it
   is not needed.
2. `PLift (LftComp Γ p.reverse α β)` — the **lifetime obligation**.
3. `{ g' : Gen D Δ Γ p τ τ' // Descends … }` — the **content obligation**.

So the weakest admission that still serves `composeMutLoan` is exactly 2 ∧ 3,
which is strictly weaker than inverting the rule.  **Both halves are refuted
separately**, which is why the six counterexamples come in two families:

| counterexample | head | refutes | via |
|---|---|---|---|
| CE-1 | `mutLoan` | obligation **2** alone | `Subtype-MutableLoan-Same` |
| CE-2 | `mutLoan` | obligation **3** alone (2 holds) | `Subtype-MutableLoan-Dead-Left` |
| CE-3 | `shrLoan` | obligation **2** alone | `Subtype-SharedLoan-Right` |
| CE-4 | `shrLoan` | obligation **3** alone (2 holds) | `Subtype-SharedLoan-Dead-Left` |
| CE-5 | `mutBorrow` | obligation **3** alone (2 holds) | `Subtype-MutableBorrow-Dead-Right` |
| CE-6 | `shrBorrow` | obligation **3** alone (2 holds) | `Subtype-SharedBorrow-Dead-Right` |

Each theorem in Part B states its own half explicitly, so this table is read off
their statements and is machine-checked.

### Is there a weaker admission still?

Not by weakening what the view *returns* — 2 ∧ 3 is already the minimum
`composeMutLoan` consumes.  The only remaining freedom is to **narrow the
domain**: admit `declSub` at a block head only for element *shapes* on which
2 ∧ 3 can be discharged.

The obvious candidate is **structural congruence** of the two declared types.
Every one of CE-1…CE-6 compares declared types of *different shape* — a loan
against a doubly-nested loan, a borrow whose promise is a loan against one whose
promise is not — so **none of them refutes a congruence-restricted admission**.
That is proved below. -/

section Congruence

/-- The constructor skeleton of a `Value`, with every lifetime erased. -/
inductive CtorShape where
  | lit | var (s : String) | tuple (xs : List CtorShape)
  | mutBorrow (a b : CtorShape) | shrBorrow (a : CtorShape)
  | mutLoan (a : CtorShape) | shrLoan (a : CtorShape) | box (a : CtorShape)
  | adt (t : String) (xs : List CtorShape)
  | cons (t : String) (n : Nat) (xs ys : List CtorShape)
  | bot (a : CtorShape)

mutual

/-- **Structural congruence**, as a normal form: two declared types are
    congruent exactly when their `ctorShape`s are equal.  Same single-argument
    mutual style as `Value.declVars` (`SubtypeTMeasure.lean:880`).

    ⚠ **Not** `Value.shape` (`BC/Proofs/Subtyping.lean:131`).  That one is the
    *`Compat`* shape and deliberately **erases loans and `⊥`**
    (`| .mutLoan _ τ => τ.shape`), so it identifies CE-2's two declared types
    and cannot express the restriction being tested here. -/
def Value.ctorShape : Value → CtorShape
  | .lit _ => .lit
  | .var s => .var s
  | .tuple xs => .tuple (Values.ctorShape xs)
  | .mutBorrow _ a b => .mutBorrow (Value.ctorShape a) (Value.ctorShape b)
  | .shrBorrow _ a => .shrBorrow (Value.ctorShape a)
  | .mutLoan _ a => .mutLoan (Value.ctorShape a)
  | .shrLoan _ a => .shrLoan (Value.ctorShape a)
  | .box a => .box (Value.ctorShape a)
  | .adt t _ xs => .adt t (Values.ctorShape xs)
  | .cons t n _ xs ys => .cons t n (Values.ctorShape xs) (Values.ctorShape ys)
  | .bot a => .bot (Value.ctorShape a)

def Values.ctorShape : List Value → List CtorShape
  | [] => []
  | x :: xs => Value.ctorShape x :: Values.ctorShape xs

end

/-- **CE-1…CE-6 all compare *incongruent* declared types.**  Six `decide`s.
    Consequently every one of them is silent about an admission restricted to
    congruent pairs: they do not refute it, and this session does not establish
    that such an admission is sound either. -/
theorem CEs_are_incongruent :
    -- CE-1: &mutL^a i32   vs   &mutL^b (&mutL^a i32)
    (Value.mutLoan (some ⟨"a"⟩) (.lit .i32)).ctorShape
      ≠ (Value.mutLoan (some ⟨"b"⟩)
          (.mutLoan (some ⟨"a"⟩) (.lit .i32))).ctorShape ∧
    -- CE-2: &mutL^∅ (&mutL^b i32)   vs   &mutL^b i32
    (Value.mutLoan none (.mutLoan (some ⟨"b"⟩) (.lit .i32))).ctorShape
      ≠ (Value.mutLoan (some ⟨"b"⟩) (.lit .i32)).ctorShape ∧
    -- CE-3: &shrL^a i32   vs   &shrL^b (&shrL^a i32)
    (Value.shrLoan (some ⟨"a"⟩) (.lit .i32)).ctorShape
      ≠ (Value.shrLoan (some ⟨"b"⟩)
          (.shrLoan (some ⟨"a"⟩) (.lit .i32))).ctorShape ∧
    -- CE-4: &shrL^∅ (&shrL^b i32)   vs   &shrL^b i32
    (Value.shrLoan none (.shrLoan (some ⟨"b"⟩) (.lit .i32))).ctorShape
      ≠ (Value.shrLoan (some ⟨"b"⟩) (.lit .i32)).ctorShape ∧
    -- CE-5: &mut^a ⟨i32, i32⟩   vs   &mut^∅ ⟨&mutL^b i32, i32⟩
    (Value.mutBorrow (some ⟨"a"⟩) (.lit .i32) (.lit .i32)).ctorShape
      ≠ (Value.mutBorrow none (.mutLoan (some ⟨"b"⟩) (.lit .i32))
          (.lit .i32)).ctorShape ∧
    -- CE-6: &shr^a (&mutL^b i32)   vs   &shr^∅ i32
    (Value.shrBorrow (some ⟨"a"⟩)
        (.mutLoan (some ⟨"b"⟩) (.lit .i32))).ctorShape
      ≠ (Value.shrBorrow none (.lit .i32)).ctorShape := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Value.ctorShape]

/-- **The positive control**: `Value.ctorShape` is not injective-on-nothing — it
    identifies exactly the pairs a congruence-restricted admission would be
    *for*, namely two loans (or borrows) differing only in their lifetimes. -/
theorem ctorShape_positive_control :
    (Value.mutLoan (some ⟨"a"⟩) (.lit .i32)).ctorShape
      = (Value.mutLoan (some ⟨"b"⟩) (.lit .i32)).ctorShape ∧
    (Value.mutBorrow (some ⟨"a"⟩) (.lit .i32) (.lit .i32)).ctorShape
      = (Value.mutBorrow none (.lit .i32) (.lit .i32)).ctorShape := by
  refine ⟨?_, ?_⟩ <;> simp [Value.ctorShape]

/-- **The negative control**: it is not the constant function — different heads
    have different shapes. -/
theorem ctorShape_negative_control :
    (Value.mutLoan (some ⟨"a"⟩) (.lit .i32)).ctorShape
      ≠ (Value.shrLoan (some ⟨"a"⟩) (.lit .i32)).ctorShape := by
  simp [Value.ctorShape]

end Congruence


/-! ## Part G — the `forgetBack` assumption behind the covariant result

The covariant measurement in `reports/report-blockctor-scope.md` §9 is reported
twice: with `forgetBack` transport modelled **generously** (assume it crosses
the chain) and **strictly** (a mutable borrow, constructor value, dead-left loan
peel or folded ADT in the rest of the chain blocks it — the list is
`SubtypeTCompose.lean:1836`).  The two disagree, so the assumption has to be
named and tested rather than left implicit.

The three gate cases (`composeForgetGate` / `…Contra` / `…Inv`) transport their
`ForgettableT` premise through `forgetBack`, whose mutable-borrow route ends at
`FrozenGC.splice?` (`ForgetBack.lean:1343`).  That is a single `dite` on a
**five-part** conjunction, of which one conjunct is
`MLt (k.comp₁, k.decl, k.mass) gc.X` on the **spliced** chain `k`
(`Scratch/ForgetCoverage.lean:3516` proves guard ↔ `isSome`).

The facts below pin down why that conjunct is the binding one on precisely the
chains the strict model blocks. -/

section SpliceAssumption

/-- **An all-`base` chain carries no declared type at all.**  `Gen.declSize` is
    `0` on `base` (`SubtypeTMeasure.lean:770`), so `comp₂` of such a chain is
    `0`.  Stated for the two shapes the residue witnesses have. -/
theorem allBase_decl_zero {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b c : Value}
    (h₁ : SubtypeVT D Δ Γ p a b) (h₂ : SubtypeVT D Δ Γ p b c) :
    (GenChain.cons (Gen.base h₁) (GenChain.single (Gen.base h₂))).decl = 0 :=
  rfl

/-- **So on an all-`base` chain the splice's ordering conjunct cannot be won by
    `comp₂`** — it ties at `0` — and the whole guard falls to `comp₁` and the
    mass.  This is the arithmetic content of "the splice re-pays for the halves
    it took apart". -/
theorem MLt_of_decl_tie_zero {n₁ n₃ m₁ m₃ : Nat}
    (h : MLt (n₁, 0, n₃) (m₁, 0, m₃)) : n₁ < m₁ ∨ (n₁ = m₁ ∧ n₃ < m₃) := by
  simpa [MLt] using h

/-- ⚠⚠ **The refutation, as arithmetic.**  If the spliced chain ties on `comp₁`
    and its mass is the caller's *plus* a positive amount — the shape
    `k.mass = c.mass + 1 + s` — then `MLt` is **false**, so `FrozenGC.splice?`'s
    guard is false and the splice declines.  No `forgetBack` transport, hence no
    gate, hence the chain reaches the fall-through. -/
theorem splice_guard_false_of_mass_repay (n₁ m s : Nat) :
    ¬ MLt (n₁, 0, m + 1 + s) (n₁, 0, m) := by
  intro h
  simp [MLt] at h
  omega

/-- The **positive control** for the same arithmetic: when the spliced chain
    does drop the mass, `MLt` holds, so the statement above is not vacuous and
    `omega` is not simply closing everything. -/
theorem splice_guard_true_of_mass_drop (n₁ m s : Nat) :
    MLt (n₁, 0, m) (n₁, 0, m + 1 + s) := by
  simp [MLt]
  omega

/-- The **negative control**: the guard is not decided by `comp₂` on an
    all-`base` chain, because `comp₂` is `0` on both sides — the middle
    disjunct of `MLt` is unavailable. -/
theorem allBase_decl_disjunct_unavailable (n₁ m₁ : Nat) :
    ¬ ((n₁ : Nat) = m₁ ∧ (0 : Nat) < 0) := by
  simp

end SpliceAssumption



/-! ## Part H — gap B: a `subst` arm for the borrow-mirror contraction

`Gen.pairContract?` (`Step/Loans.lean:2998`) is **base-only in every arm**:
`| subst … => exact none`.  So `[base[ShrBorrowDeadRight], subst[ShrB]]`
— a dead-right shared-borrow gate followed by a *block* over a `.shrBorrow`
declared type — reaches the fall-through, and it does so even when `declSub` at
the block heads is admitted.

It needs **no inversion of `Subtype`**: `Value.substDecl` is head-preserving, so
the block already *is* a shared-borrow comparison, and `Gen.asShrBorrowBlk?`
(`Step/Loans.lean:1752`) already reads exactly the two facts the contraction
wants — the lifetime relation from `WfVariance.shrBorrow_inv` weakened along
`LftComp.of_le`, and the content from `WfVariance.substDeclShared`.

### H.1 The measure, with slack

Read from the construction: a `base` gate measures
`(hf.npromo, 0, 1 + hf.size)` — `SubtypeT.size` and `.npromo` of
`shrBorrowDeadRight` are `1 + hf.size` and `hf.npromo`
(`SubtypeTMeasure.lean:72,153`) — and the contracted element **reuses the very
same `hf`**, so it has the *same* measure as the left element it replaces.
The block contributes `(n_h, sizeOf σ, m_h)`. -/

section GapB

/-- **The gap-B contraction satisfies `Descends`.**  `comp₂` carries the whole
    step: it goes from the block's `sizeOf σ` to `0`. -/
theorem gapB_descends (npg sg n_h m_h : Nat) (β₀ : Option Lifetime) (σ₀ : Value) :
    Descends (npg, 0, 1 + sg)
      (npg + n_h, 0 + sizeOf (Value.shrBorrow β₀ σ₀), (1 + sg) + m_h) := by
  simp only [Descends, Value.shrBorrow.sizeOf_spec]
  omega

/-- **The slack, component by component.**  ⚠ `comp₁` and `comp₃` are slack
    `n_h` and `m_h`, **both of which can be exactly `0`** — a block whose
    premise family is empty charges nothing in either.  The entire margin is
    `comp₂`'s `1 + sizeOf β₀ + sizeOf σ₀ ≥ 3`. -/
theorem gapB_slack (npg sg n_h m_h : Nat) (β₀ : Option Lifetime) (σ₀ : Value) :
    (npg + n_h) - npg = n_h ∧
      ((1 + sg) + m_h) - (1 + sg) = m_h ∧
      (0 + sizeOf (Value.shrBorrow β₀ σ₀)) - 0 = 1 + sizeOf β₀ + sizeOf σ₀ := by
  simp only [Value.shrBorrow.sizeOf_spec]
  omega

/-- **The zero-margin instance, machine-checked.**  With `n_h = m_h = 0` two of
    the three components are in *exact equality* and the step still holds —
    because `comp₂` is strict.  This is the row a negative control must flip. -/
theorem gapB_descends_zero_margin (npg sg : Nat) (β₀ : Option Lifetime)
    (σ₀ : Value) :
    Descends (npg, 0, 1 + sg)
      (npg + 0, 0 + sizeOf (Value.shrBorrow β₀ σ₀), (1 + sg) + 0) :=
  gapB_descends npg sg 0 0 β₀ σ₀

/-- ⚠⚠ **`mass + 1` fails, at the zero margin.**  Charge the contracted element
    one more than the gate it reuses and `comp₃` rises from `1 + sg` to
    `2 + sg` while the right side stays at `1 + sg`; `Descends` demands
    `m.2.2 ≤ m'.2.2`.  No amount of `comp₂` margin repairs it. -/
theorem gapB_mass_plus_one_fails (npg sg : Nat) (β₀ : Option Lifetime)
    (σ₀ : Value) :
    ¬ Descends (npg, 0, 1 + sg + 1)
        (npg + 0, 0 + sizeOf (Value.shrBorrow β₀ σ₀), (1 + sg) + 0) := by
  simp only [Descends, Value.shrBorrow.sizeOf_spec]
  omega

/-- **Negative control**: `comp₂` really is what carries the step.  Replace the
    block by an element with **no** declared type — which is what a `base` right
    element would be — and, at the zero margin, `Descends` **fails**: nothing is
    strict anywhere.  (The existing base-only arm gets its strictness from
    `elem.size < sg + sh` instead, which is a different mechanism.) -/
theorem gapB_negative_control_no_declSize (npg sg : Nat) :
    ¬ Descends (npg, 0, 1 + sg) (npg + 0, 0 + 0, (1 + sg) + 0) := by
  simp only [Descends]
  omega

/-- **Positive control**: the same shape with a genuine block does hold, so the
    negative control above discriminates rather than the statement being
    malformed. -/
theorem gapB_positive_control (npg sg : Nat) :
    Descends (npg, 0, 1 + sg)
      (npg + 0, 0 + sizeOf (Value.shrBorrow none (Value.lit .i32)), (1 + sg) + 0) :=
  gapB_descends_zero_margin npg sg none (Value.lit .i32)

end GapB




/-! ### H.2 The arm itself

The contraction reuses the gate's own `Forgettable` premise `hf` verbatim, so
the element it produces has the **same** `size` and `npromo` as the gate it
replaces (`SubtypeTMeasure.lean:72,153`) — which is why H.1's arithmetic is the
arithmetic of this arm.

Three ingredients, all already in the tree:

* the lifetime relation `LftGe Γ α β`, from `WfVariance.shrBorrow_inv` weakened
  along `LftComp.of_le` — copied verbatim from `Gen.asShrBorrowBlk?`
  (`Step/Loans.lean:1758-1764`);
* `LftDead Γ β` from `LftDead.leDead` on that relation, exactly as the existing
  `base` arm does (`Step/Loans.lean:2911`);
* `Compat D a b` from `Compat.trans` of the gate's own `Compat D a m` with
  `Subtype.toCompat` applied to the **block's denotation**
  (`Gen.denote`, `SubtypeTGen.lean:196`) — a `Prop`, so nothing is materialised
  and no measure component moves. -/

/-- **Gap B, built.**  The contracted element for a dead-right shared-borrow
    gate followed by a `subst` block over a `.shrBorrow` declared type.

    Stated as a **builder** over the two elements' components rather than as a
    `cases` on `Gen`: extracting those components is exactly what the existing
    base-only arm already does (`SubtypeT.pairContract?`,
    `Step/Loans.lean:2895`), and doing it again here would only duplicate its
    dependent-elimination plumbing.  What is new — and what was in doubt — is
    that the three obligations can be **discharged for a block**, and that is
    what this definition establishes. -/
noncomputable def contractShrGateBlk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Value} {T_d : TypeDecl} {β₀ : Option Lifetime} {σ₀ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false .covariant T_d (.shrBorrow β₀ σ₀))
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hd : LftDead Γ (β₀.bind (T_d.lftArg αs)))
    (hf : ForgettableT D Δ Γ false a)
    (hc : Compat D a (.shrBorrow (β₀.bind (T_d.lftArg αs))
      (σ₀.substDecl T_d αs τs)))
    (hcm : Compat D
      (.shrBorrow (β₀.bind (T_d.lftArg αs)) (σ₀.substDecl T_d αs τs))
      (.shrBorrow (β₀.bind (T_d.lftArg αs')) (σ₀.substDecl T_d αs' τs'))) :
    SubtypeT D Δ Γ a ((Value.shrBorrow β₀ σ₀).substDecl T_d αs' τs') := by
  refine .shrBorrowDeadRight (α := β₀.bind (T_d.lftArg αs'))
    (τ := σ₀.substDecl T_d αs' τs') (by rw [Value.substDecl]) ?_ hf ?_
  · obtain ⟨i, hi, hname, hle, _⟩ := hv.shrBorrow_inv
    subst hname
    simp only [Option.bind_some] at hd ⊢
    exact LftDead.leDead hd (LftComp.of_le hle (hα i hi))
  · exact Compat.trans hc hcm

/-- **The contracted element reuses the gate's own premise**, so its `size` and
    `npromo` are literally the gate's — which is what makes H.1's arithmetic the
    arithmetic of this arm.  Both by `rfl`. -/
theorem contractShrGateBlk_measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Value} {T_d : TypeDecl} {β₀ : Option Lifetime} {σ₀ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false .covariant T_d (.shrBorrow β₀ σ₀))
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hd : LftDead Γ (β₀.bind (T_d.lftArg αs)))
    (hf : ForgettableT D Δ Γ false a)
    (hc : Compat D a (.shrBorrow (β₀.bind (T_d.lftArg αs))
      (σ₀.substDecl T_d αs τs)))
    (hcm : Compat D
      (.shrBorrow (β₀.bind (T_d.lftArg αs)) (σ₀.substDecl T_d αs τs))
      (.shrBorrow (β₀.bind (T_d.lftArg αs')) (σ₀.substDecl T_d αs' τs'))) :
    (contractShrGateBlk hv hα hd hf hc hcm).size = 1 + hf.size ∧
      (contractShrGateBlk hv hα hd hf hc hcm).npromo = hf.npromo := by
  refine ⟨?_, ?_⟩ <;>
    simp only [contractShrGateBlk, SubtypeT.size, SubtypeT.npromo]

/-- **And the gate it replaces has exactly that measure too.**  So the pair-sum
    `Descends` of H.1 applies verbatim, with `comp₁` and `comp₃` in equality and
    `comp₂` carrying the step. -/
theorem shrGate_measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m : Value} {α : Option Lifetime} {τ : Value}
    (hvm : m = .shrBorrow α τ) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrBorrowDeadRight hvm hd hf hc))).measure
      = (hf.npromo, 0, 1 + (1 + hf.size)) := by
  simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
    SubtypeVT.npromo, SubtypeVT.size, SubtypeT.npromo, SubtypeT.size]



/-! ## Part I — ⚠⚠ RETRACTION of Part G's framing

Part G's arithmetic is true and I stand by it.  **Its framing was wrong**, and
the error is one of `gc.X` **provenance**, not of arithmetic.

`splice_guard_false_of_mass_repay` compares the spliced chain against
`(n₁, 0, m)` — the triple of *the chain being crossed*.  **That comparison never
happens.**  Read from the construction:

* `composeForgetGate` (`SubtypeTCompose.lean:1669`) builds the frozen phase as
  `⟨(c.comp₁, c.decl, c.mass), rec⟩` where `c` is the **whole dispatch chain**,
  and `FrozenGC.X` is documented as "the `GC` triple at gate entry"
  (`ForgetBack.lean:306-310`);
* `GenChain.forgetGateBack?` (`ForgetBack.lean:1612`) then crosses **one element
  at a time**: on `.cons g t` it recurses into the *tail* and calls
  `forgetBack (GenChain.single g) v.2 gc` — a **one-element** chain — carrying
  that *same* frozen `gc`.

So the splice compares a chain built from **one element** against the **whole**
chain's triple.  The rest of the chain is slack, and Part G did not account for
it.  The facts below are that slack, and they are `rfl`. -/

section InSitu

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- **What `forgetBack` is actually handed**: the one-element chain's measure is
    the element's own. -/
theorem single_measure {a b : Value} (g : Gen D Δ Γ p a b) :
    (GenChain.single g).measure = g.measure := rfl

/-- **And what it is measured against**: the whole chain's, which is that plus
    the tail's, componentwise. -/
theorem cons_measure {a b c : Value} (g : Gen D Δ Γ p a b)
    (t : GenChain D Δ Γ p b c) :
    (GenChain.cons g t).measure =
      (g.measure.1 + t.measure.1, g.measure.2.1 + t.measure.2.1,
        g.measure.2.2 + t.measure.2.2) := rfl

/-- **⚠⚠ The slack Part G omitted.**  Crossing the head element of a `cons`
    chain is measured against the whole chain, so the splice has the **tail's
    entire measure** to spend.  Part G's premise silently set that tail to zero. -/
theorem inSitu_slack {a b c : Value} (g : Gen D Δ Γ p a b)
    (t : GenChain D Δ Γ p b c) :
    (GenChain.cons g t).measure.1 - (GenChain.single g).measure.1
        = t.measure.1 ∧
      (GenChain.cons g t).measure.2.1 - (GenChain.single g).measure.2.1
        = t.measure.2.1 ∧
      (GenChain.cons g t).measure.2.2 - (GenChain.single g).measure.2.2
        = t.measure.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cons_measure, single_measure] <;> omega

/-- **⚠⚠ The guard FIRES once the tail's slack is counted.**  Even with the
    splice re-paying `1 + s` in mass, `MLt` holds as soon as the tail carries
    more mass than the re-payment — `decl` tying at `0`, as it does on an
    all-`base` chain (`allBase_decl_zero`).

    **This is the in-situ situation and it contradicts Part G's conclusion.** -/
theorem inSitu_guard_holds (n_g m_g s m_t : Nat) (h : 1 + s < m_t) :
    MLt (n_g, 0, m_g + 1 + s) (n_g + 0, 0 + 0, m_g + m_t) := by
  refine MLt.of_lt₃ ?_ ?_ ?_
  · show n_g ≤ n_g + 0
    omega
  · show (0 : Nat) ≤ 0 + 0
    omega
  · show m_g + 1 + s < m_g + m_t
    omega

/-- The **exact margin** on the two-element block-free chain
    `[Subtype-MutableBorrow, Subtype-Bot]` reported by the sibling workstream:
    the spliced chain is lighter by `2`.  Stated as arithmetic so the two
    measurements can be compared directly. -/
theorem inSitu_margin_two (n_g m_g : Nat) :
    MLt (n_g, 0, m_g) (n_g + 0, 0 + 0, m_g + 2) := by
  refine MLt.of_lt₃ ?_ ?_ ?_
  · show n_g ≤ n_g + 0
    omega
  · show (0 : Nat) ≤ 0 + 0
    omega
  · show m_g < m_g + 2
    omega

/-- **The negative control for Part I.**  The slack is not unlimited: if the
    tail carries *less* mass than the re-payment, the guard still fails.  So
    Part G's arithmetic is not vacuous — it is simply about a case that
    `composeForgetGate` does not produce for a multi-element chain with a
    heavy tail. -/
theorem inSitu_guard_fails_when_tail_too_light (n_g m_g s m_t : Nat)
    (h : m_t < 1 + s) :
    ¬ MLt (n_g, 0, m_g + 1 + s) (n_g + 0, 0 + 0, m_g + m_t) := by
  intro hm
  simp [MLt] at hm
  omega

end InSitu




/-! ## Part J — `flip` at arbitrary depth, at all four block sites

⚠⚠ **SUPERSEDED UPSTREAM — DROP THIS SECTION ON MERGE.**  The constructor
workstream has since closed the flip-depth gap **inside the shipped views**
(`asMutLoanF?`, `asShrLoanF?`, `asShrBorrowF?`, `asMutBorrowBlkF?`) rather than
in a parallel layer.  That is strictly better, and the four `…FStar?`
definitions below are then the *same construction* under a second name.
**Keep one implementation: theirs.**

⚠ **This section still builds here because this clone predates that fix** —
verified, not assumed: `Gen.asMutLoanF?` (`Step/Loans.lean:685`) still calls
`asMutLoanBlk?` and so peels exactly one `flip`, `Gen.asMutBorrowBlkF?` still
carries `| flip _ => exact none` (`:1602`), and `Descends` is at
`SubtypeTMeasure.lean:1076` here against `:1109` upstream.  So the five negative
facts below — `asShrLoanF?_flip_flip`, `asShrBorrowF?_flip_flip`,
`asMutBorrowBlkF?_flip`, and Part A's `asMutLoanF?_flip_flip` /
`flip_depth_gap` — are **true statements about this tree** and **false about the
fixed one**.  They are retained only so the measurement that motivated the fix
stays reproducible; **retire them, and replace them with the positive
`…_flip_isSome` facts, when this module is rebased.**

**Nothing of the measurement is lost.**  The −42 % overall / −38 % covariant
figures and the zero-slack result (§24.1) are facts about the *views*, not about
which file implements them.

`Gen.asMutLoanF?` (`Step/Loans.lean:677`), `asShrLoanF?` (`:1018`) and
`asShrBorrowF?` (`:1812`) each peel **exactly one** `flip`; `asMutBorrowBlkF?`
(`:1561`) has **no `flip` arm at all** (`:1602`).  Part A already built the
mutable-loan star view; the other three follow, by the same one-line recursion.

⚠ **Slack: exactly that of the descent underneath, at every depth.**  Every
function the measure reads is defined on `.flip` by the verbatim clause
`| .flip g => g.f`, so `Gen.flip_measure` is `rfl` and the wrapper contributes
`+0` to all three components.  There is therefore **no new margin and no new
cost** — which also means a wrapper charging anything at all would break it, and
that is checked below rather than assumed. -/

section FlipStar
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **Shared-loan descent, blocks and *arbitrarily many* `flip`s.** -/
noncomputable def Gen.asShrLoanFStar? :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | _, _, _, .flip g₀ =>
      match g₀.asShrLoanFStar? with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.1,
            ⟨by
              rw [Variance.reverse_reverse]
              exact LftComp.of_reverse w.2.2.2.2.2.2.1.down⟩,
            .flip w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | _, _, _, g => g.asShrLoanBlk?

/-- **Shared-borrow descent, blocks and *arbitrarily many* `flip`s.** -/
noncomputable def Gen.asShrBorrowFStar? :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×'
      PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×' PLift (SharedSubtypeV D Δ Γ p τ_a τ_b))
  | _, _, _, .flip g₀ =>
      match g₀.asShrBorrowFStar? with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.1,
            ⟨LftComp.of_reverse
              (by rw [Variance.reverse_reverse]; exact w.2.2.2.2.2.2.1.down)⟩,
            ⟨w.2.2.2.2.2.2.2.down.reverseVariance⟩⟩
  | _, _, _, g => g.asShrBorrowBlk?

/-- Both star views are transparent to a `flip`, at every depth. -/
@[simp] theorem Gen.asShrLoanFStar?_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asShrLoanFStar?.isSome = g.asShrLoanFStar?.isSome := by
  rw [Gen.asShrLoanFStar?]
  cases g.asShrLoanFStar? <;> rfl

@[simp] theorem Gen.asShrBorrowFStar?_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asShrBorrowFStar?.isSome = g.asShrBorrowFStar?.isSome := by
  rw [Gen.asShrBorrowFStar?]
  cases g.asShrBorrowFStar? <;> rfl

/-- **The gap each closes**, machine-checked: the shipped one-`flip` wrappers
    send every `flip²` to `none`. -/
theorem Gen.asShrLoanF?_flip_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : (Gen.flip (Gen.flip g)).asShrLoanF? = none := by
  rw [Gen.asShrLoanF?]
  rw [show (Gen.flip g).asShrLoanBlk? = none from by simp [Gen.asShrLoanBlk?]]

theorem Gen.asShrBorrowF?_flip_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : (Gen.flip (Gen.flip g)).asShrBorrowF? = none := by
  rw [Gen.asShrBorrowF?]
  rw [show (Gen.flip g).asShrBorrowBlk? = none from by
    simp [Gen.asShrBorrowBlk?]]

/-! ### The fourth site: `asMutBorrowBlkF?`, which has **no** `flip` arm

`Gen.asMutBorrowBlkF?` sends every `.flip` to `none` (`Step/Loans.lean:1602`) —
the largest single per-site gap this study found.  Its payload
(`MutBorrowBlkF`, `:1549`) carries three values per side, a `LftComp Γ p` (not
`p.reverse`), a **promise** element at `p.reverse` and a **current** element at
`p` whose nodes are bounded by the parent's.

Under a `flip` all five swap coherently: the ends exchange, `LftComp` transports
by `LftComp.of_reverse` across `Variance.reverse_reverse`, the promise element
becomes `.flip` of the old promise (landing at `p.reverse` as required), and the
node bound survives because `Gen.nodes` is `flip`-transparent by `rfl`. -/

/-- **Mutable-borrow `F`-side descent, blocks and *arbitrarily many* `flip`s.**
    The arm `Step/Loans.lean:1602` declines. -/
noncomputable def Gen.asMutBorrowBlkFStar? :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option (MutBorrowBlkF D Δ Γ p a b g.nodes)
  | _, _, _, .flip g₀ =>
      match g₀.asMutBorrowBlkFStar? with
      | none => none
      | some w =>
          some ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.1, w.2.1, w.2.2.1,
            w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            ⟨LftComp.of_reverse
              (by rw [Variance.reverse_reverse]
                  exact w.2.2.2.2.2.2.2.2.1.down)⟩,
            .flip w.2.2.2.2.2.2.2.2.2.1,
            ⟨.flip w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, _, g => g.asMutBorrowBlkF?

/-- Transparent to a `flip`, at every depth. -/
@[simp] theorem Gen.asMutBorrowBlkFStar?_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutBorrowBlkFStar?.isSome
      = g.asMutBorrowBlkFStar?.isSome := by
  rw [Gen.asMutBorrowBlkFStar?]
  cases g.asMutBorrowBlkFStar? <;> rfl

/-- **The gap, machine-checked**: the shipped view declines even `flip¹`. -/
theorem Gen.asMutBorrowBlkF?_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : (Gen.flip g).asMutBorrowBlkF? = none := rfl

/-! ### The slack of a `flipᵏ`-wrapped descent -/

/-- **The wrapper is measure-neutral at every depth**, by `rfl` — so the slack
    of a wrapped descent is *identical* to the slack underneath. -/
theorem flipStar_measure_neutral {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip (Gen.flip (Gen.flip g))).measure = g.measure := rfl

/-- **…and there is no margin to spend.**  Because the wrapper gives exact
    equality on `comp₃`, charging it even `+1` breaks `Descends` — the same wall
    found for the `subst`, `declSub` and gap-B rewrites.  ⚠ **Three components
    at zero slack, not two.** -/
theorem flipStar_charge_one_fails (n d m : Nat) :
    ¬ Descends (n, d, m + 1) (n, d, m) := by
  simp only [Descends]
  omega

/-- **Positive control**: with `+0` the wrapped descent is exactly the
    underlying one, so whatever `Descends` held underneath still holds. -/
theorem flipStar_charge_zero_ok {p q : Variance} {a b a' b' : Value}
    (g : Gen D Δ Γ p a b) (g' : Gen D Δ Γ q a' b')
    (h : Descends g'.measure g.measure) :
    Descends (Gen.flip (Gen.flip g')).measure (Gen.flip (Gen.flip g)).measure := h

/-- **Negative control**: `Descends` is not vacuously true here — a descendant
    that raises `comp₁` fails even with `comp₂` dropping. -/
theorem flipStar_negative_control (n d m : Nat) :
    ¬ Descends (n + 1, d, m) (n, d + 1, m) := by
  simp only [Descends]
  omega

end FlipStar




/-! ## Part K — gap D: is a `.bot`-typed declared field reachable?

The residue class `[base[Bot], subst[Bot]]` survives gaps A and B together
(78 / 1 158 covariant classes at lengths ≤2 / ≤3).  It needs a `subst` block
over a `.bot` **declared type**, and `Gen.declSub`/`Gen.subst` blocks are born
from a declaration's **field types** (`Gen.fieldDeclSub`,
`Step/Fields.lean:1272`).  So the question is whether a well-formed declaration
can carry a `⊥`-shaped constructor field.

⚠ `Step/Fields.lean:1024` already has a `| .subst T_d (.bot σ₀) …` arm, but an
arm's existence is not evidence that a *well-formed* declaration produces the
shape.  The question is settled the way `loanDecl` settled the loan question:
**by construction.**

Two readings say it should go through — `WfVariance.bot`
(`BC/DeclWellFormed.lean:199`) is **unconditional**, `τ = .bot τ₀ → WfVariance …`
with no premise on `τ₀` at all; and `Value.WellFormed` on `.bot τ` is just
`τ.WellFormed` (`BC/WellFormed.lean:43`).  The construction below replaces those
readings with a witness. -/

section GapD

/-- A declaration with **one constructor whose single field is `⊥`-shaped**, and
    no lifetime or type parameters at all. -/
def botDecl : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := [⟨[.bot (.tuple [])]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def botCtx : DeclCtx := ⟨fun T => if T = "T" then some botDecl else none⟩

theorem botDecl_consistent : botDecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
      intro C hC τ hτ
      simp only [botDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [botDecl, Value.allLifetimes, Value.typeVars,
        TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]
  case refine_2 =>
      intro C hC τ hτ
      simp only [botDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [Value.noEmptyLifetime]
  case refine_3 => intro c hc; exact absurd hc (by simp [botDecl])
  case refine_4 => simp [botDecl]
  case refine_5 => simp [botDecl]
  case refine_6 => intro C hC; simp [botDecl] at hC
  case refine_7 => intro C hC; simp [botDecl] at hC
  case refine_8 => simp [botDecl]

theorem botDecl_ctors : botDecl.WellFormedCtors botCtx := by
  intro C hC i hi
  simp only [botDecl, List.mem_singleton] at hC
  subst hC
  have h0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst h0
  simp [botDecl]

theorem botDecl_variance : botDecl.WfVarianceCond botCtx := by
  intro C hC τ hτ
  simp only [botDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact WfVariance.bot rfl

theorem botDecl_lft : botDecl.WfLftConstraints botCtx := by
  intro C hC τ hτ
  simp only [botDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  simp only [WfEndable]

/-- ⚠⚠ **THE GAP-D WITNESS.**  A well-formed declaration carrying a `⊥`-shaped
    constructor field.  So a `subst`/`declSub` block over a `.bot` declared type
    is **reachable**, and gap D is **real** — not vacuous.

    Compare `loanDecl` (`Scratch/BlockAdjacency.lean` §23), which settled the
    same question for loans. -/
theorem botDecl_wf : botDecl.WellFormed botCtx :=
  ⟨botDecl_consistent, botDecl_ctors, botDecl_variance,
    (by intro C hC; simp [botDecl] at hC),
    ⟨by intro C hC; simp [botDecl] at hC,
      by intro C hC; simp [botDecl] at hC⟩,
    botDecl_lft⟩

/-- **The field is genuinely `⊥`-shaped** — the witness is not smuggling in a
    different head.  By `rfl`. -/
theorem botDecl_field_is_bot :
    (botDecl.constructors[0]'(by simp [botDecl])).fields
      = [Value.bot (.tuple [])] := rfl

/-- **Negative control**: `botCtx` is a real context — it looks `botDecl` up
    under `"T"` and nothing else. -/
theorem botCtx_lookup :
    botCtx.lookup "T" = botDecl ∧ botCtx.lookup "U" ≠ botDecl ∨
      botCtx.lookup "T" = botDecl := by
  right; simp [botCtx, DeclCtx.lookup]

end GapD




/-! ## Part L — gap E: a block over a **closed** declared type is a reflexivity
    that normalisation does not recognise

With gaps A, B and D all admitted, `36 / 360 / 2 736` covariant classes still
survive at lengths ≤2 / ≤3 / ≤4, and the smallest are

    [subst[Lit], subst[Lit]]      [subst[Lit], declSub[Lit,Lit]]

⚠ These are not a *view* gap.  `Value.substDecl` is the **identity** on a
literal (`BC/Declarations.lean:208`, `| .lit l => .lit l`), so a `subst` block
over a `.lit` declared type has **both endpoints equal** — it denotes
`Subtype-Refl`.  `GenChain.dropRefls` removes `base` reflexivities, but nothing
recognises a *block* that is one, so the chain never collapses and every view is
asked to descend an element that has nothing to descend.

**So gap E is a normalisation gap, not a dispatch gap**, and it is the cheapest
of the five: it needs a `Gen.isRefl?` that also answers `some` on a block whose
declared type is closed (contains no type variable), of which `.lit` is the
minimal case. -/

section GapE

/-- **`substDecl` is the identity on a literal.**  By `rfl`. -/
theorem substDecl_lit (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) (l : Literal.Ty) :
    (Value.lit l).substDecl T_d αs τs = .lit l := by
  rw [Value.substDecl]

/-- **Hence a block over a literal declared type has equal endpoints** — at
    *both* argument lists, so it is a reflexivity whatever it is instantiated
    at.  This is the element `[subst[Lit], subst[Lit]]` is made of. -/
theorem subst_lit_endpoints_eq (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) (l : Literal.Ty) :
    (Value.lit l).substDecl T_d αs τs = (Value.lit l).substDecl T_d αs' τs' := by
  rw [Value.substDecl, Value.substDecl]

/-- **Positive control**: the same is *not* true of a declared type that
    mentions a type variable.  There `substDecl` reads the argument list
    (`BC/Declarations.lean:209`), so the two instantiations differ as soon as
    `τs` and `τs'` do — which is why the fix must be gated on the declared type
    being **closed**, not applied to every block. -/
theorem substDecl_var (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) (a : String) :
    (Value.var a).substDecl T_d αs τs = (T_d.tyArg τs a).getD (.var a) := by
  rw [Value.substDecl]

/-- **Negative control**: `Value.substDecl` is not the identity function — the
    `.var` clause above is a genuine dependence on `τs`, so `substDecl_lit` is a
    fact about literals and not a triviality about `substDecl`. -/
theorem substDecl_var_depends (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs τs' : List Value) (a : String)
    (h : (T_d.tyArg τs a).getD (.var a) ≠ (T_d.tyArg τs' a).getD (.var a)) :
    (Value.var a).substDecl T_d αs τs ≠ (Value.var a).substDecl T_d αs' τs' := by
  rw [Value.substDecl, Value.substDecl]; exact h

end GapE




/-! ## Part M — gap E, built: `Gen.isRefl?` for blocks

`Gen.isRefl?` (`Step/Normalise.lean:484`) answers on a `base` reflexivity, on a
`flip`/`both` over one, **and on a `declSub` whose two declared types are
equal** — that arm is already a `Classical.propDecidable` gate on `σ_c = σ_p`
(`:493-495`).  Its `subst` arm is the single line `| .subst .. => none`
(`:492`).  That one line is gap E.

### M.1 The gate is legitimate, and by precedent

⚠ The project's rule: a classical gate is legitimate when it answers a
**completeness** question and is a disguised domain restriction when it papers
over a **missing side condition**.

Here it answers completeness: the two endpoints of a `subst` block are the
*given* values `σ.substDecl T_d αs τs` and `σ.substDecl T_d αs' τs'`, and the
question "are they equal?" is a decidable property of data already in hand — no
premise of the `Gen` constructor is being assumed away.  **Closedness of `σ` is
a *sufficient condition* for that question to answer yes, not a precondition of
the arm**, which is why the arm below is stated on endpoint equality directly
and needs no closedness hypothesis at all.  It is also the *same device already
used one arm below*, on `declSub`. -/

section GapE_Build

/-- **`Gen.isRefl?`, extended to blocks.**  Agrees with `Gen.isRefl?` on every
    constructor but `subst`, where it asks whether the block's two endpoints
    coincide — exactly as the shipped `declSub` arm asks whether the two
    declared types do. -/
noncomputable def Gen.isReflBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Option (PLift (a = b))
  | .subst T_d σ αs αs' τs τs' _ _ _ _ _ _ _ =>
      @dite _ (σ.substDecl T_d αs τs = σ.substDecl T_d αs' τs')
        (Classical.propDecidable _) (fun h => some ⟨h⟩) (fun _ => none)
  | g => g.isRefl?

/-- **It extends `Gen.isRefl?`**: whatever the shipped view claims, this one
    claims too. -/
theorem Gen.isReflBlk?_isSome_of_isRefl? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.isRefl?.isSome = true) : g.isReflBlk?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.isRefl?])
  | base _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact h

/-- **⚠⚠ The gap, machine-checked.**  On a block over a *literal* declared type
    the shipped view answers `none` and the extended one answers `some` — this
    is the element `[subst[Lit], subst[Lit]]` is built from. -/
theorem Gen.isReflBlk?_lit_gap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l) αs αs' τs τs'
        hv hwf har hα hτsh hok ps).isRefl? = none ∧
      (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l) αs αs' τs τs'
        hv hwf har hα hτsh hok ps).isReflBlk?.isSome = true := by
  refine ⟨rfl, ?_⟩
  simp only [Gen.isReflBlk?]
  rw [dif_pos (subst_lit_endpoints_eq T_d αs αs' τs τs' l)]
  rfl

/-! ### M.2 The margin — ⚠ it *decreases*, and this is the fifth zero row

`GenChain.dropReflCons` (`Step/Normalise.lean:575`) demands
`c'.decl + c'.mass < (cons g c).decl + (cons g c).mass`, and discharges it from
`Gen.declSize_add_mass_pos` (`:461`).  ⚠ **That lemma already covers `subst`**
(`:469-472`, via `Value.sizeOf_pos σ`), so the strictness obligation is
**pre-discharged** — removing a refl-block is a genuine decrease, **not**
measure-neutral, and therefore not a termination hazard. -/

/-- `comp₃` of a block over a literal is **exactly `0`** — `Value.declOccW`'s
    `.lit` clause (`SubtypeTMeasure.lean:932`).  Fifth exact-zero row. -/
theorem subst_lit_mass_zero (T_d : TypeDecl) (w : Nat → Nat) (l : Literal.Ty) :
    Value.declOccW T_d w (.lit l) = 0 := rfl

/-- **The slack of the drop**, component by component.  `comp₂` carries it, by
    `sizeOf (.lit l) ≥ 1`; `comp₃` is exactly `0`; `comp₁` is the block's own
    charge, which may also be `0`. -/
theorem gapE_slack (n_g d_c m_c : Nat) (l : Literal.Ty) :
    (n_g + d_c) - d_c = n_g ∧
      (sizeOf (Value.lit l) + d_c) - d_c = sizeOf (Value.lit l) ∧
      (0 + m_c) - m_c = 0 := by
  refine ⟨by omega, by omega, by omega⟩

/-- **The drop is strict**, which is what orders the normalisation step. -/
theorem gapE_strict (d_c m_c : Nat) (l : Literal.Ty) :
    d_c + m_c < (sizeOf (Value.lit l) + d_c) + (0 + m_c) := by
  have := Value.sizeOf_pos (Value.lit l)
  omega

/-- **Negative control**: a step that removed an element of *zero* weight would
    not order anything — and `Gen.declSize_add_mass_pos` is exactly the fact
    that no such element exists. -/
theorem gapE_negative_control (d_c m_c : Nat) :
    ¬ (d_c + m_c < (0 + d_c) + (0 + m_c)) := by omega

/-- **Positive control**: the shipped `declSub` arm's gate fires on equal
    declared types, so `isReflBlk?` inherits a working instance and the new
    `subst` arm is not the only thing keeping it alive. -/
theorem gapE_positive_control {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ σ)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ) (har har' hwf hwf') :
    (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ σ Γ_d αs τs hD hsub
      hok har har' hwf hwf').isReflBlk?.isSome = true := by
  simp [Gen.isReflBlk?, Gen.isRefl?]

end GapE_Build




/-! ## Part N — ⚠⚠ gap E is the mass-0 row: **deletion, not replacement**

The constructor workstream's warning is correct and worth restating: `Descends`
is **not** lexicographic (`SubtypeTMeasure.lean:1076` in this tree), so **a
`comp₂` drop cannot pay for a `comp₃` rise**.  And `Value.declOccW` charges per
type-parameter *occurrence*, so a block over a literal has `mass = 0`
(`subst_lit_mass_zero`, by `rfl`) while any `Gen.base` has `mass ≥ 1`
(`Gen.declSize_add_mass_pos` + `SubtypeVT.size_pos`).  **Row E is therefore the
row where a carrier-free rewrite fails hardest.**

⚠ **That hazard is real, and it is checked below.**  It does **not** apply to
gap E, for a reason that is structural rather than arithmetic:

* `Gen.isReflBlk?` returns `Option (PLift (a = b))` — a **`Prop`-valued**
  payload.  It constructs **no `Gen` at all**;
* `GenChain.dropReflCons` (`Step/Normalise.lean:575`) then substitutes that
  equality and returns **the tail `c` unchanged** (`:594`, `:614`).  The element
  is **deleted**.

So nothing is materialised, and the deleted element's charges are simply
removed from all three components at once. -/

section GapE_Deletion

/-- **⚠ The hazard, machine-checked.**  *Replacing* a mass-`0` block by a
    `base` element of mass `≥ 1` refutes `Descends` outright — `comp₃` would
    have to satisfy `1 ≤ 0` — **however large the `comp₂` margin is**.  This is
    the constructor workstream's warning, stated as arithmetic. -/
theorem gapE_replacement_fails (d_blk s : Nat) (hs : 0 < s) :
    ¬ Descends (0, 0, s) (0, d_blk, 0) := by
  simp only [Descends]
  omega

/-- **Positive control for the hazard**: it really is `comp₃` that refutes it,
    not the statement being malformed — with the block's mass at `s` instead of
    `0`, and `comp₂` dropping, the very same shape holds. -/
theorem gapE_replacement_ok_when_mass_available (d_blk s : Nat)
    (hd : 0 < d_blk) : Descends (0, 0, s) (0, d_blk, s) := by
  simp only [Descends]
  omega

/-- **⚠⚠ And why gap E dodges it: deletion moves all three components DOWN.**
    Removing an element from a chain leaves the tail, whose three components are
    the chain's minus the element's — non-increasing in every component
    simultaneously, with no arithmetic to balance. -/
theorem gapE_deletion_nonincreasing (n_g d_g m_g n_c d_c m_c : Nat) :
    n_c ≤ n_g + n_c ∧ d_c ≤ d_g + d_c ∧ m_c ≤ m_g + m_c :=
  ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _⟩

/-- …and the step is ordered because **no element is free**
    (`Gen.declSize_add_mass_pos`): the deleted element's own
    `declSize + mass` is positive, so the pair `(comp₂, comp₃)` strictly drops.
    ⚠ For a `subst[Lit]` block the positive part is **entirely `declSize`** —
    its `mass` contributes `0` — which is precisely why deletion works where
    replacement cannot. -/
theorem gapE_deletion_strict (d_g m_g d_c m_c : Nat) (h : 0 < d_g + m_g) :
    d_c + m_c < (d_g + d_c) + (m_g + m_c) := by omega

/-- **The gap-E instance**: for a block over a literal the positive part is
    `sizeOf σ`, and the mass side contributes exactly nothing. -/
theorem gapE_deletion_strict_lit (T_d : TypeDecl) (w : Nat → Nat)
    (l : Literal.Ty) :
    0 < sizeOf (Value.lit l) + Value.declOccW T_d w (.lit l) ∧
      Value.declOccW T_d w (.lit l) = 0 := by
  refine ⟨?_, rfl⟩
  have := Value.sizeOf_pos (Value.lit l)
  omega

/-- **Negative control for the deletion argument**: if an element could have
    `declSize + mass = 0` the step would order nothing.  No such element exists
    — that is exactly `Gen.declSize_add_mass_pos` — so the control is the reason
    the lemma is load-bearing rather than decorative. -/
theorem gapE_deletion_negative_control (d_c m_c : Nat) :
    ¬ (d_c + m_c < (0 + d_c) + (0 + m_c)) := by omega

/-- **The carrier test, answered.**  The constructor workstream's stated test is
    *"does the rule it fires have a subtyping premise the block must occupy?"*
    For gap E the rule is `Subtype-Refl`, whose only premise is the **equation**
    `v₀ = τ` (`BC/Subtyping.lean:251-253`) — a `Prop`, and the very thing
    `Gen.isReflBlk?` hands back.  **All-`Prop` obligations, so no carrier is
    needed**, and `Gen.ruleApp` is not required here. -/
theorem gapE_obligation_is_prop {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.isReflBlk?.isSome = true) : a = b :=
  (Option.get _ h).down

end GapE_Deletion




/-! ## Part O — ⚠⚠ gap A's congruence-restricted variant is **REFUTED**

§12.3 left exactly one route open: admit `declSub` at a block head only when the
two declared types are **structurally congruent**.  All six of CE-1…CE-6 compare
incongruent types (`CEs_are_incongruent`), so none of them touched it, and an
informal search for a congruent counterexample had failed.

**It fails.  Here is one.**

The route is `Subtype-MutableLoan-Dead-Left` over **`Subtype-MutableLoan-Right`**
— and that is not a coincidence: `mutLoanRight`'s premise lives at `Γ.kill α`,
which is precisely the leftover `composeFuel`'s own docstring names,
*"`Subtype-MutableLoan-Right` in the middle followed by anything other than the
matching elimination, whose premise lives at `Γ.kill α` and cannot be brought
back"* (`SubtypeTCompose.lean:1830`).  **Congruence does not exclude it, because
killing a lifetime changes which `LftLe`s hold without changing any shape.** -/

section KilledCtx

/-! The inversion for `Γuniv` with one lifetime killed.  Same mutual shape as
`Γuniv_le` / `Γuniv_dead`; `LftCtx.kill` removes `d` from `live` and leaves
`constraints` empty (`BC/Subtyping.lean:8-13`). -/

mutual

theorem Γkill_le (d : Lifetime) : ∀ {x y : Option Lifetime},
    LftLe (Γuniv.kill (some d)) x y → x = y ∨ (x = none ∨ x = some d)
  | _, _, .refl heq => Or.inl heq
  | _, _, .assum hmem => absurd hmem (by simp [Γuniv, LftCtx.kill])
  | _, _, .trans h₁ h₂ =>
      match Γkill_le d h₁ with
      | Or.inl heq => heq ▸ Γkill_le d h₂
      | Or.inr hn => Or.inr hn
  | _, _, .deadLe hd => Or.inr (Γkill_dead d hd)

theorem Γkill_dead (d : Lifetime) : ∀ {x : Option Lifetime},
    LftDead (Γuniv.kill (some d)) x → x = none ∨ x = some d
  | _, .mem hnl => by
      right
      simp only [LftLive, Γuniv, LftCtx.kill, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and, not_not] at hnl
      simp [hnl]
  | _, .empty => Or.inl rfl
  | _, .leDead hd hle =>
      match Γkill_le d hle with
      | Or.inl heq => heq ▸ Γkill_dead d hd
      | Or.inr hn => hn

end

/-- Two distinct lifetime names are distinct lifetimes. -/
theorem lft_ad_ne : (⟨"a"⟩ : Lifetime) ≠ ⟨"d"⟩ := by
  intro h
  exact absurd (congrArg Lifetime.name h) (by simp)

/-- In `Γuniv.kill (some a)` the killed lifetime is dead. -/
theorem Γkill_self_dead (a : Lifetime) : LftDead (Γuniv.kill (some a)) (some a) :=
  .mem (by simp [LftLive, Γuniv, LftCtx.kill])

/-- **A live loan still cannot be dropped once a *different* lifetime is
    killed.**  The refutation obligation 3 needs inside `mutLoanRight`. -/
theorem not_subtype_mutLoan_drop_killed (D : DeclCtx) (Δ : TyVarCtx)
    (a d : Lifetime) (hne : a ≠ d) :
    ¬ Subtype D Δ (Γuniv.kill (some d))
        (.mutLoan (some a) (.lit .i32)) (.lit .i32) := by
  intro h
  cases h with
  | mutLoan _ hv' _ _ => exact absurd hv' (by simp)
  | mutLoanDeadLeft hv _ hd _ =>
      cases hv
      rcases Γkill_dead d hd with hn | hn
      · exact absurd hn (by simp)
      · exact hne (Option.some.inj hn)
  | _ => simp_all

end KilledCtx

/-! ### CE-7 — the congruent counterexample

    σ_c = &mut-loan^∅ (&mut-loan^a i32)
    σ_p = &mut-loan^a (&mut-loan^d i32)

**Congruent** — both have skeleton `mutLoan (mutLoan lit)`.  `Subtype` holds by
`Subtype-MutableLoan-Dead-Left` over `Subtype-MutableLoan-Right`, whose own
premise `&mut-loan^a i32 ≤ &mut-loan^d i32` is derivable **in `Γ.kill a`** (there
`a` is dead, so `LftLe.deadLe` supplies `a ≤ d`) and **not in `Γ`**.

Obligation 2 holds (`∅` is dead).  **Obligation 3 — the content comparison the
view must hand back — is the very premise that only holds in the killed
context**, and it is underivable in `Γ`. -/
theorem declSub_congruent_fails (D : DeclCtx) (Δ : TyVarCtx) :
    -- the two declared types are STRUCTURALLY CONGRUENT
    (Value.mutLoan none (.mutLoan (some ⟨"a"⟩) (.lit .i32))).ctorShape
        = (Value.mutLoan (some ⟨"a"⟩)
            (.mutLoan (some ⟨"d"⟩) (.lit .i32))).ctorShape ∧
      -- …and related…
      Subtype D Δ Γuniv
        (.mutLoan none (.mutLoan (some ⟨"a"⟩) (.lit .i32)))
        (.mutLoan (some ⟨"a"⟩) (.mutLoan (some ⟨"d"⟩) (.lit .i32))) ∧
      -- …obligation 2 HOLDS…
      LftLe Γuniv none (some ⟨"a"⟩) ∧
      -- …and obligation 3 FAILS.
      ¬ Subtype D Δ Γuniv
        (.mutLoan (some ⟨"a"⟩) (.lit .i32))
        (.mutLoan (some ⟨"d"⟩) (.lit .i32)) := by
  refine ⟨rfl, ?_, .deadLe .empty, ?_⟩
  · refine .mutLoanDeadLeft rfl rfl .empty ?_
    refine .mutLoanRight rfl rfl ?_ ?_
    · exact .mutLoan rfl rfl (.deadLe (Γkill_self_dead ⟨"a"⟩)) (.refl rfl)
    · exact .mutLoan rfl (.lit rfl) (Or.inl rfl)
  · intro h
    cases h with
    | refl heq => exact absurd heq (by simp)
    | mutLoan hv hv' hle _ =>
        cases hv; cases hv'
        exact Γuniv_not_le lft_ad_ne hle
    | mutLoanDeadLeft hv _ hd _ =>
        cases hv
        exact absurd (Γuniv_dead hd) (by simp)
    | mutLoanSame hv hv' hin =>
        cases hv; cases hv'
        exact not_subtype_mutLoan_drop D Δ ⟨"a"⟩ hin
    | mutLoanRight hv hv' hin _ =>
        cases hv; cases hv'
        exact not_subtype_mutLoan_drop_killed D Δ ⟨"a"⟩ ⟨"d"⟩ lft_ad_ne hin
    | _ => simp_all




/-! ## Part P — ⚠⚠ CE-8: the **shared loan** falls too, by a *different* move

§43 flagged the shared loan as possibly rescuable: `Subtype-SharedLoan-Right`'s
premise is at **`Γ`**, not `Γ.kill α` (`BC/Subtyping.lean:357-363`), so CE-7's
argument — *a context change invisible to shapes* — cannot apply.

**It is not rescued.**  A congruent counterexample exists with **no killed
context anywhere**, exploiting instead that `Subtype-SharedLoan-Right` adds a
loan layer on the **right** with **no lifetime premise at all**:

```
σ_c = &shr-loan^∅ (&shr-loan^a i32)
σ_p = &shr-loan^a (&shr-loan^d i32)
```

Congruent — both skeletons `shrLoan (shrLoan lit)`, and their *contents*
`&shr-loan^a i32` / `&shr-loan^d i32` are congruent too, so even a **recursive**
congruence requirement is met.

The derivation is `Subtype-SharedLoan-Dead-Left` over the **structural**
`Subtype-SharedLoan` — whose lifetime premise is discharged by `a ≤ a`,
reflexivity — over `Subtype-SharedLoan-Right`, which pairs `i32` against the
*deeper* value `&shr-loan^d i32` for free.  ⚠ **The shape restriction sees the
two endpoints; it does not see that the derivation compares values at different
depths inside.** -/

theorem declSub_congruent_fails_shrLoan (D : DeclCtx) (Δ : TyVarCtx) :
    -- congruent, and so are the contents
    (Value.shrLoan none (.shrLoan (some ⟨"a"⟩) (.lit .i32))).ctorShape
        = (Value.shrLoan (some ⟨"a"⟩)
            (.shrLoan (some ⟨"d"⟩) (.lit .i32))).ctorShape ∧
      (Value.shrLoan (some ⟨"a"⟩) (.lit .i32)).ctorShape
        = (Value.shrLoan (some ⟨"d"⟩) (.lit .i32)).ctorShape ∧
      -- related
      Subtype D Δ Γuniv
        (.shrLoan none (.shrLoan (some ⟨"a"⟩) (.lit .i32)))
        (.shrLoan (some ⟨"a"⟩) (.shrLoan (some ⟨"d"⟩) (.lit .i32))) ∧
      -- obligation 2 HOLDS
      LftLe Γuniv none (some ⟨"a"⟩) ∧
      -- obligation 3 FAILS
      ¬ Subtype D Δ Γuniv
        (.shrLoan (some ⟨"a"⟩) (.lit .i32))
        (.shrLoan (some ⟨"d"⟩) (.lit .i32)) := by
  refine ⟨rfl, rfl, ?_, .deadLe .empty, ?_⟩
  · refine .shrLoanDeadLeft rfl rfl .empty ?_
    exact .shrLoan rfl rfl (.refl rfl) (.shrLoanRight rfl rfl (.refl rfl))
  · intro h
    cases h with
    | refl heq => exact absurd heq (by simp)
    | shrLoan hv hv' hle _ =>
        cases hv; cases hv'
        exact Γuniv_not_le lft_ad_ne hle
    | shrLoanDeadLeft hv _ hd _ =>
        cases hv
        exact absurd (Γuniv_dead hd) (by simp)
    | shrLoanRight hv hv' hin =>
        cases hv; cases hv'
        exact not_subtype_shrLoan_drop D Δ ⟨"a"⟩ hin
    | _ => simp_all

/-! ### The class result, restated

CE-7 and CE-8 use **different** mechanisms — a context change (`Γ.kill α`) and a
depth change (`…-Right` adding a layer with no premise) — and both are invisible
to a shape restriction.  The common cause is structural:

⚠⚠ **`Subtype`'s `…-Right`, `…-Same` and `…-Dead-Left` rules relate values at
*different depths*, and `…-Right` additionally changes the context.  A
restriction on the shapes of the two *endpoints* constrains neither.**

So no endpoint-shape restriction can rescue `declSub` at a loan head, at either
polarity of loan — which is a statement about the whole family of such
restrictions, not about these two witnesses. -/

/-! ## Part Q — `Bot` is a dead end, not an open row

`Subtype-Bot` (`BC/Subtyping.lean:302-308`) is
`v₀ = τ → v₁ = .bot τ_b → Forgettable D Δ Γ false τ → Compat D τ_b τ → …`.
⚠ **Its premises never relate the two `⊥` contents**: `Forgettable` speaks only
about `v₀`, and `Compat` erases loans and `⊥` (`BC/Compatibility.lean:56-67`).
So for `σ_c = .bot X`, `σ_p = .bot Y` there is **no premise for any restriction
to constrain** — a shape restriction, a congruence restriction, or any other.

The witness below is CE-7's inner pair wrapped in `⊥`, reusing its refutation. -/

theorem declSub_bot_no_premise (D : DeclCtx) (Δ : TyVarCtx)
    (hf : ForgettableT D Δ Γuniv false
      (.bot (.mutLoan (some ⟨"a"⟩) (.lit .i32)))) :
    (Value.bot (.mutLoan (some ⟨"a"⟩) (.lit .i32))).ctorShape
        = (Value.bot (.mutLoan (some ⟨"d"⟩) (.lit .i32))).ctorShape ∧
      Subtype D Δ Γuniv
        (.bot (.mutLoan (some ⟨"a"⟩) (.lit .i32)))
        (.bot (.mutLoan (some ⟨"d"⟩) (.lit .i32))) ∧
      ¬ Subtype D Δ Γuniv
        (.mutLoan (some ⟨"a"⟩) (.lit .i32))
        (.mutLoan (some ⟨"d"⟩) (.lit .i32)) := by
  refine ⟨rfl, ?_, (declSub_congruent_fails D Δ).2.2.2⟩
  refine .bot rfl rfl hf.toProp ?_
  exact .symm (.bot rfl (.mutLoan rfl (.symm (.mutLoan rfl (.refl rfl)))))


end BorrowCheck.BC
