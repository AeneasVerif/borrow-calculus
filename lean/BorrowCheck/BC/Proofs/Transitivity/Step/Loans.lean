/-
  BorrowCheck.BC.Proofs.Transitivity.Step.Loans — shape invariance and loans.

  `Value.shape` is invariant along a chain, which is what makes the case
  analysis finite; loans and `⊥` are transparent to it, which is why they need
  the *total* right-end views collected here rather than a partial descent.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt

namespace BorrowCheck.BC

/-! ## Shape invariance: the backbone of the case analysis

`Subtype.toShape` says subtyping preserves `Value.shape`, so **every value along
a chain has the same shape**.  That is what makes `compose`'s case analysis
finite and, ultimately, exhaustive: the shape of the endpoints — which is
decidable and *given* — prunes the rules that can have produced any element.

At shape `.box s`, for instance, `Subtype-MutableBorrow`, `Subtype-Tuple`, the
four ADT rules and the two `…-Dead-Right` rules are all excluded outright, because
their conclusions have a different shape.  What survives is `Subtype-Refl`,
`Subtype-Box`, the two structural loan rules, the three loan-introduction rules
and the two loan-elimination rules, and `Subtype-Bot`.

Note that `Value.shape` is **transparent to loans and to `⊥`**
(`.mutLoan _ τ ↦ τ.shape`, `.bot τ ↦ τ.shape`) and identifies a constructor value
with its folded ADT.  So shape invariance does *not* rule out a loan appearing
strictly inside a chain of boxes — it confirms that it can, and tells us exactly
which extra rules every shape case has to absorb. -/

/-- Every element of a chain relates values of the same shape. -/
theorem Gen.shape_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) : a.shape = b.shape :=
  g.denote.toProp.toShape

/-- **A chain's two ends have the same shape**, and so does every value between
    them. -/
theorem GenChain.shape_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    a.shape = b.shape
  | _, _, .single g => g.shape_eq
  | _, _, .cons g c => g.shape_eq.trans c.shape_eq

/-- **What a value of box shape can be.**  Shape is transparent to loans and to
    `⊥`, so a value of shape `.box s` is a box, a loan, or a `⊥` — and nothing
    else.  This is the value-level half of the case analysis: together with
    `GenChain.shape_eq` it bounds, at every point of a chain, both what the
    intermediate values look like and which rules can have produced the elements.

    The other shapes have the same statement with the same proof; `.adt` is the
    one that also admits constructor values, since `Value.shape` identifies a
    constructor with its folded ADT. -/
theorem Value.shape_box_cases {v : Value} {s : Shape} (h : v.shape = .box s) :
    (∃ τ, v = .box τ) ∨ (∃ α τ, v = .mutLoan α τ) ∨ (∃ α τ, v = .shrLoan α τ) ∨
      (∃ τ, v = .bot τ) := by
  cases v with
  | box τ => exact Or.inl ⟨τ, rfl⟩
  | mutLoan α τ => exact Or.inr (Or.inl ⟨α, τ, rfl⟩)
  | shrLoan α τ => exact Or.inr (Or.inr (Or.inl ⟨α, τ, rfl⟩))
  | bot τ => exact Or.inr (Or.inr (Or.inr ⟨τ, rfl⟩))
  | _ => exact absurd h (by simp [Value.shape])

/-- **What a value of ADT shape can be.**  Folded, a constructor value, a loan,
    or a `⊥`. -/
theorem Value.shape_adt_cases {v : Value} {T : String} {ss : List Shape}
    (h : v.shape = .adt T ss) :
    (∃ αs τs, v = .adt T αs τs) ∨ (∃ n αs τs υs, v = .cons T n αs τs υs) ∨
      (∃ α τ, v = .mutLoan α τ) ∨ (∃ α τ, v = .shrLoan α τ) ∨ (∃ τ, v = .bot τ) := by
  cases v with
  | adt T' αs τs =>
      simp only [Value.shape, Shape.adt.injEq] at h
      exact Or.inl ⟨αs, τs, by rw [h.1]⟩
  | cons T' n αs τs υs =>
      simp only [Value.shape, Shape.adt.injEq] at h
      exact Or.inr (Or.inl ⟨n, αs, τs, υs, by rw [h.1]⟩)
  | mutLoan α τ => exact Or.inr (Or.inr (Or.inl ⟨α, τ, rfl⟩))
  | shrLoan α τ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, τ, rfl⟩)))
  | bot τ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ, rfl⟩)))
  | _ => exact absurd h (by simp [Value.shape])

/-! ## Peeling loans: the first *total* view

`Value.shape` is transparent to loans, so a loan can sit anywhere in any chain
and every shape case has to absorb the same set of rules.  Unlike the
shape-directed descents, which may answer `none`, the loan analysis has to be
**total**: it is what makes `compose`'s case analysis close.

`MutLoanRightView` is that analysis for an element whose right end is a mutable
loan.  Exactly six rules can conclude it — `Subtype-Refl`,
`Subtype-MutableLoan`, `Subtype-MutableLoan-Right`, `Subtype-MutableLoan-Same`
and the two `…-Dead-Left` rules, whose right end is unconstrained — and every
other rule is refuted by its own equality premise.

The two `…-Dead-Left` cases *keep* the loan on the right: they peel a layer off
the **left**, and their sub-derivation is strictly smaller, so recursion on them
terminates. -/

/-- **Every way an element can end in a mutable loan.**  Total. -/
inductive SubtypeT.MutLoanRightView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a : Value) (α : Option Lifetime) (τ' : Value) (n s : Nat) : Type where
  /-- `Subtype-Refl`. -/
  | refl (ha : a = .mutLoan α τ') : MutLoanRightView D Δ Γ a α τ' n s
  /-- `Subtype-MutableLoan`: a loan on both sides. -/
  | struct (β : Option Lifetime) (τ : Value) (ha : a = .mutLoan β τ)
      (hle : LftLe Γ β α) (h : SubtypeT D Δ Γ τ τ')
      (hn : h.npromo ≤ n) (hs : h.size < s) : MutLoanRightView D Δ Γ a α τ' n s
  /-- `Subtype-MutableLoan-Right`: the loan is introduced, and the comparison
      holds only once `α` is dead. -/
  | intro (h : SubtypeT D Δ (Γ.kill α) a τ') (hf : ForgettableT D Δ Γ true a)
      (hn : h.npromo + hf.npromo ≤ n) (hs : h.size + hf.size < s) :
      MutLoanRightView D Δ Γ a α τ' n s
  /-- `Subtype-MutableLoan-Same`: the loan is introduced at the same context. -/
  | same (h : SubtypeT D Δ Γ a τ') (hn : h.npromo ≤ n) (hs : h.size < s) :
      MutLoanRightView D Δ Γ a α τ' n s
  /-- `Subtype-MutableLoan-Dead-Left`: a *left* layer is peeled; the loan on the
      right survives. -/
  | deadLeft (β : Option Lifetime) (τ : Value) (ha : a = .mutLoan β τ)
      (hdead : LftDead Γ β) (h : SubtypeT D Δ Γ τ (.mutLoan α τ'))
      (hn : h.npromo ≤ n) (hs : h.size < s) : MutLoanRightView D Δ Γ a α τ' n s
  /-- `Subtype-SharedLoan-Dead-Left`, likewise. -/
  | shrDeadLeft (β : Option Lifetime) (τ : Value) (ha : a = .shrLoan β τ)
      (hdead : LftDead Γ β) (h : SubtypeT D Δ Γ τ (.mutLoan α τ'))
      (hn : h.npromo ≤ n) (hs : h.size < s) : MutLoanRightView D Δ Γ a α τ' n s

/-- **The analysis is total.**  No `Option`: every derivation ending in a mutable
    loan falls into one of the six cases. -/
def SubtypeT.mutLoanRightView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Value} {α : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.mutLoan α τ')) :
    SubtypeT.MutLoanRightView D Δ Γ a α τ' h.npromo h.size := by
  cases h with
  | refl heq => exact .refl heq
  | mutLoan hv hv' hle h₀ =>
      injection hv' with hα hτ
      subst hα; subst hτ
      exact .struct _ _ hv hle h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | mutLoanRight hv hv' h₀ hf =>
      injection hv' with hα hτ
      subst hα; subst hτ; subst hv
      exact .intro h₀ hf (Nat.le_refl _) (by simp only [SubtypeT.size]; omega)
  | mutLoanSame hv hv' h₀ =>
      injection hv' with hα hτ
      subst hα; subst hτ; subst hv
      exact .same h₀ (Nat.le_refl _) (by simp only [SubtypeT.size]; omega)
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .deadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .shrDeadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | _ => exfalso; simp_all

/-- **Every way an element can end in `⊥`.**  Total, and only four rules can:
    `Subtype-Refl`, `Subtype-Bot`, and the two `…-Dead-Left` rules, whose right
    end is unconstrained.

    `Subtype-Bot`'s premise is a `ForgettableT` — which is why a chain ending at
    `⊥` is answered by transporting forgettability backwards, and why
    `forgetBack` is not optional (§42.19). -/
inductive SubtypeT.BotRightView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a : Value) (τ_b : Value) (n s : Nat) : Type where
  | refl (ha : a = .bot τ_b) : BotRightView D Δ Γ a τ_b n s
  | bot (hf : ForgettableT D Δ Γ false a) (hc : Compat D τ_b a)
      (hn : hf.npromo ≤ n) (hs : hf.size < s) : BotRightView D Δ Γ a τ_b n s
  | deadLeft (β : Option Lifetime) (τ : Value) (ha : a = .mutLoan β τ)
      (hdead : LftDead Γ β) (h : SubtypeT D Δ Γ τ (.bot τ_b))
      (hn : h.npromo ≤ n) (hs : h.size < s) : BotRightView D Δ Γ a τ_b n s
  | shrDeadLeft (β : Option Lifetime) (τ : Value) (ha : a = .shrLoan β τ)
      (hdead : LftDead Γ β) (h : SubtypeT D Δ Γ τ (.bot τ_b))
      (hn : h.npromo ≤ n) (hs : h.size < s) : BotRightView D Δ Γ a τ_b n s

/-- The `⊥` analysis is total. -/
def SubtypeT.botRightView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a τ_b : Value} (h : SubtypeT D Δ Γ a (.bot τ_b)) :
    SubtypeT.BotRightView D Δ Γ a τ_b h.npromo h.size := by
  cases h with
  | refl heq => exact .refl heq
  | bot hv hv' hf hc =>
      injection hv' with hb
      subst hb; subst hv
      exact .bot hf hc (Nat.le_refl _) (by simp only [SubtypeT.size]; omega)
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .deadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .shrDeadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | _ => exfalso; simp_all

/-- A value that a loan layer can be peeled *against*: not itself a loan or a
    `⊥` (which the loan-introduction rules and `Subtype-Bot` would target), and
    not a borrow (which the two `…-Dead-Right` rules would target). -/
def Value.peelable : Value → Bool
  | .mutLoan _ _ => false
  | .shrLoan _ _ => false
  | .bot _ => false
  | .mutBorrow _ _ _ => false
  | .shrBorrow _ _ => false
  | _ => true

/-- **Peeling a mutable loan off the left is single-case.**  Against a peelable
    right end, `Subtype-MutableLoan-Dead-Left` is the *only* rule that can have
    produced the element: every loan-introduction rule needs a loan on the right,
    `Subtype-Bot` needs a `⊥`, the two `…-Dead-Right` rules need a borrow, and the
    structural rules need matching heads.

    This is what makes the peel decompose.  Loans come off the left
    deterministically; they only go *on* at the right, where
    `SubtypeT.MutLoanRightView` enumerates the six ways. -/
def SubtypeT.mutLoanLeftPeel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {β : Option Lifetime} {τ v₁ : Value} (hv : v₁.peelable = true)
    (h : SubtypeT D Δ Γ (.mutLoan β τ) v₁) :
    (_ : LftDead Γ β) ×' { h' : SubtypeT D Δ Γ τ v₁ //
      h'.npromo ≤ h.npromo ∧ h'.size < h.size } := by
  cases h with
  | refl heq => exact absurd hv (by rw [← heq]; simp [Value.peelable])
  | mutLoanDeadLeft hv₀ hv₁ hdead h₀ =>
      injection hv₀ with hβ hτ
      subst hβ; subst hτ; subst hv₁
      exact ⟨hdead, h₀, Nat.le_refl _, by simp only [SubtypeT.size]; omega⟩
  | _ => exfalso; simp_all [Value.peelable]

/-- The shared-loan mirror. -/
def SubtypeT.shrLoanLeftPeel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {β : Option Lifetime} {τ v₁ : Value} (hv : v₁.peelable = true)
    (h : SubtypeT D Δ Γ (.shrLoan β τ) v₁) :
    (_ : LftDead Γ β) ×' { h' : SubtypeT D Δ Γ τ v₁ //
      h'.npromo ≤ h.npromo ∧ h'.size < h.size } := by
  cases h with
  | refl heq => exact absurd hv (by rw [← heq]; simp [Value.peelable])
  | shrLoanDeadLeft hv₀ hv₁ hdead h₀ =>
      injection hv₀ with hβ hτ
      subst hβ; subst hτ; subst hv₁
      exact ⟨hdead, h₀, Nat.le_refl _, by simp only [SubtypeT.size]; omega⟩
  | _ => exfalso; simp_all [Value.peelable]

/-! ### The measure is invariant under context weakening

`Subtype-MutableLoan-Right` states its premise at `Γ.kill α`, and
`Forgettable-MutableBorrow` at `Γ.kill β`, so peeling either moves the rest of
the chain with `Gen.mono` / `GenChain.mono`.  The measure has to be unaffected,
or the recursion would not be ordered by it.  It is: weakening rebuilds a
derivation constructor for constructor, changing only the lifetime side
conditions, which no component of the measure reads. -/

theorem Gen.npromoAt_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).npromoAt = g.npromoAt := by
  induction g with
  | base h => simp only [Gen.mono, Gen.npromoAt, SubtypeVT.npromo_mono]
  | subst _ _ _ _ _ _ _ _ _ _ _ _ ps =>
      simp only [Gen.mono, Gen.npromoAt]
      exact sumUpTo_congr fun i hi => SubtypeVT.npromoAt_mono _ (ps i hi) hΓ
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ ih => simp only [Gen.mono, Gen.npromoAt, ih]
  | both _ _ ih ih' => simp only [Gen.mono, Gen.npromoAt, ih, ih']

theorem Gen.mass_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).mass = g.mass := by
  induction g with
  | base h => simp only [Gen.mono, Gen.mass, SubtypeVT.size_mono]
  | subst T_d σ _ _ _ _ _ _ _ _ _ _ ps =>
      have hw : (fun i => if hi : i < T_d.typeVars.length
                  then ((ps i hi).mono hΓ).size else 0)
              = (fun i => if hi : i < T_d.typeVars.length
                  then (ps i hi).size else 0) := by
        funext i
        by_cases hi : i < T_d.typeVars.length
        · simp only [dif_pos hi, SubtypeVT.size_mono]
        · simp only [dif_neg hi]
      simp only [Gen.mono, Gen.mass, hw]
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ ih => simp only [Gen.mono, Gen.mass, ih]
  | both _ _ ih ih' => simp only [Gen.mono, Gen.mass, ih, ih']

theorem GenChain.npromoAt_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (hΓ : Ctx.Le Γ Γ') → (c.mono hΓ).npromoAt = c.npromoAt
  | _, _, .single g, hΓ => by
      simp only [GenChain.mono, GenChain.npromoAt, g.npromoAt_mono hΓ]
  | _, _, .cons g c, hΓ => by
      simp only [GenChain.mono, GenChain.npromoAt, g.npromoAt_mono hΓ,
        c.npromoAt_mono hΓ]

theorem GenChain.decl_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (hΓ : Ctx.Le Γ Γ') → (c.mono hΓ).decl = c.decl
  | _, _, .single g, hΓ => by
      simp only [GenChain.mono, GenChain.decl, g.declSize_mono hΓ]
  | _, _, .cons g c, hΓ => by
      simp only [GenChain.mono, GenChain.decl, g.declSize_mono hΓ, c.decl_mono hΓ]

theorem GenChain.mass_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (hΓ : Ctx.Le Γ Γ') → (c.mono hΓ).mass = c.mass
  | _, _, .single g, hΓ => by
      simp only [GenChain.mono, GenChain.mass, g.mass_mono hΓ]
  | _, _, .cons g c, hΓ => by
      simp only [GenChain.mono, GenChain.mass, g.mass_mono hΓ, c.mass_mono hΓ]

/-- **Weakening the context does not move the measure.**  What lets a chain be
    transported to `Γ.kill α` when a loan is peeled. -/
theorem GenChain.measure_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (c.mono hΓ).measure = c.measure := by
  simp only [GenChain.measure, c.npromoAt_mono hΓ, c.decl_mono hΓ,
    c.mass_mono hΓ]

/-- **Every way an element can end in a shared loan.**  Total; five rules. -/
inductive SubtypeT.ShrLoanRightView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a : Value) (α : Option Lifetime) (τ' : Value) (n s : Nat) : Type where
  | refl (ha : a = .shrLoan α τ') : ShrLoanRightView D Δ Γ a α τ' n s
  | struct (β : Option Lifetime) (τ : Value) (ha : a = .shrLoan β τ)
      (hle : LftLe Γ β α) (h : SubtypeT D Δ Γ τ τ')
      (hn : h.npromo ≤ n) (hs : h.size < s) : ShrLoanRightView D Δ Γ a α τ' n s
  | intro (h : SubtypeT D Δ Γ a τ') (hn : h.npromo ≤ n) (hs : h.size < s) :
      ShrLoanRightView D Δ Γ a α τ' n s
  | deadLeft (β : Option Lifetime) (τ : Value) (ha : a = .mutLoan β τ)
      (hdead : LftDead Γ β) (h : SubtypeT D Δ Γ τ (.shrLoan α τ'))
      (hn : h.npromo ≤ n) (hs : h.size < s) : ShrLoanRightView D Δ Γ a α τ' n s
  | shrDeadLeft (β : Option Lifetime) (τ : Value) (ha : a = .shrLoan β τ)
      (hdead : LftDead Γ β) (h : SubtypeT D Δ Γ τ (.shrLoan α τ'))
      (hn : h.npromo ≤ n) (hs : h.size < s) : ShrLoanRightView D Δ Γ a α τ' n s

/-- The shared-loan analysis is total. -/
def SubtypeT.shrLoanRightView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Value} {α : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.shrLoan α τ')) :
    SubtypeT.ShrLoanRightView D Δ Γ a α τ' h.npromo h.size := by
  cases h with
  | refl heq => exact .refl heq
  | shrLoan hv hv' hle h₀ =>
      injection hv' with hα hτ
      subst hα; subst hτ
      exact .struct _ _ hv hle h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | shrLoanRight hv hv' h₀ =>
      injection hv' with hα hτ
      subst hα; subst hτ; subst hv
      exact .intro h₀ (Nat.le_refl _) (by simp only [SubtypeT.size]; omega)
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .deadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .shrDeadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | _ => exfalso; simp_all

/-- **Every way an element can end in a mutable borrow.**  Total; five rules.
    `Subtype-MutableBorrow-Dead-Right` is the reason borrows are not `peelable`:
    it accepts *any* left value, so a loan sitting in front of a borrow has two
    possible explanations, not one. -/
inductive SubtypeT.MutBorrowRightView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a : Value) (β : Option Lifetime) (τ'_p τ'_c : Value) (n s : Nat) : Type where
  | refl (ha : a = .mutBorrow β τ'_p τ'_c) :
      MutBorrowRightView D Δ Γ a β τ'_p τ'_c n s
  | struct (α : Option Lifetime) (τ_p τ_c : Value)
      (ha : a = .mutBorrow α τ_p τ_c) (hge : LftGe Γ α β)
      (hp : SubtypeT D Δ Γ τ'_p τ_p) (hc : SubtypeT D Δ Γ τ_c τ'_c)
      (hn : hp.npromo + hc.npromo ≤ n) (hs : hp.size + hc.size < s) :
      MutBorrowRightView D Δ Γ a β τ'_p τ'_c n s
  | deadRight (hdead : LftDead Γ β) (hf : ForgettableT D Δ Γ false a)
      (hpc : Compat D τ'_p τ'_c) (hc : Compat D a (.mutBorrow β τ'_p τ'_c))
      (hn : hf.npromo ≤ n) (hs : hf.size < s) :
      MutBorrowRightView D Δ Γ a β τ'_p τ'_c n s
  | deadLeft (γ : Option Lifetime) (τ : Value) (ha : a = .mutLoan γ τ)
      (hdead : LftDead Γ γ) (h : SubtypeT D Δ Γ τ (.mutBorrow β τ'_p τ'_c))
      (hn : h.npromo ≤ n) (hs : h.size < s) :
      MutBorrowRightView D Δ Γ a β τ'_p τ'_c n s
  | shrDeadLeft (γ : Option Lifetime) (τ : Value) (ha : a = .shrLoan γ τ)
      (hdead : LftDead Γ γ) (h : SubtypeT D Δ Γ τ (.mutBorrow β τ'_p τ'_c))
      (hn : h.npromo ≤ n) (hs : h.size < s) :
      MutBorrowRightView D Δ Γ a β τ'_p τ'_c n s

/-- The mutable-borrow analysis is total. -/
def SubtypeT.mutBorrowRightView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Value} {β : Option Lifetime} {τ'_p τ'_c : Value}
    (h : SubtypeT D Δ Γ a (.mutBorrow β τ'_p τ'_c)) :
    SubtypeT.MutBorrowRightView D Δ Γ a β τ'_p τ'_c h.npromo h.size := by
  cases h with
  | refl heq => exact .refl heq
  | mutBorrow hv hv' hge hp hc =>
      injection hv' with hβ hp' hc'
      subst hβ; subst hp'; subst hc'
      exact .struct _ _ _ hv hge hp hc (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | mutBorrowDeadRight hv' hdead hf hpc hc =>
      injection hv' with hβ hp' hc'
      subst hβ; subst hp'; subst hc'
      exact .deadRight hdead hf hpc hc (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .deadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .shrDeadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | _ => exfalso; simp_all

/-- **Every way an element can end in a shared borrow.**  Total; five rules.  The
    structural case's premise is a `SharedSubtype`, a different judgement — whose
    transitivity is proved standalone in `BC/Proofs/SharedTransitivity.lean`, so
    shared borrows need no recursive call into this construction. -/
inductive SubtypeT.ShrBorrowRightView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a : Value) (β : Option Lifetime) (τ' : Value) (n s : Nat) : Type where
  | refl (ha : a = .shrBorrow β τ') : ShrBorrowRightView D Δ Γ a β τ' n s
  | struct (α : Option Lifetime) (τ : Value) (ha : a = .shrBorrow α τ)
      (hge : LftGe Γ α β) (hs : SharedSubtype D Δ Γ τ τ') :
      ShrBorrowRightView D Δ Γ a β τ' n s
  | deadRight (hdead : LftDead Γ β) (hf : ForgettableT D Δ Γ false a)
      (hc : Compat D a (.shrBorrow β τ'))
      (hn : hf.npromo ≤ n) (hsz : hf.size < s) :
      ShrBorrowRightView D Δ Γ a β τ' n s
  | deadLeft (γ : Option Lifetime) (τ : Value) (ha : a = .mutLoan γ τ)
      (hdead : LftDead Γ γ) (h : SubtypeT D Δ Γ τ (.shrBorrow β τ'))
      (hn : h.npromo ≤ n) (hsz : h.size < s) :
      ShrBorrowRightView D Δ Γ a β τ' n s
  | shrDeadLeft (γ : Option Lifetime) (τ : Value) (ha : a = .shrLoan γ τ)
      (hdead : LftDead Γ γ) (h : SubtypeT D Δ Γ τ (.shrBorrow β τ'))
      (hn : h.npromo ≤ n) (hsz : h.size < s) :
      ShrBorrowRightView D Δ Γ a β τ' n s

/-- The shared-borrow analysis is total. -/
def SubtypeT.shrBorrowRightView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Value} {β : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.shrBorrow β τ')) :
    SubtypeT.ShrBorrowRightView D Δ Γ a β τ' h.npromo h.size := by
  cases h with
  | refl heq => exact .refl heq
  | shrBorrow hv hv' hge hss =>
      injection hv' with hβ hτ
      subst hβ; subst hτ
      exact .struct _ _ hv hge hss
  | shrBorrowDeadRight hv' hdead hf hc =>
      injection hv' with hβ hτ
      subst hβ; subst hτ
      exact .deadRight hdead hf hc (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .deadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      exact .shrDeadLeft _ _ hv hdead h₀ (Nat.le_refl _)
        (by simp only [SubtypeT.size]; omega)
  | _ => exfalso; simp_all

end BorrowCheck.BC
