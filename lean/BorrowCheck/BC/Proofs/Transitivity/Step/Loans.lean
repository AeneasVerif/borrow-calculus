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

/-! ## Structural descent of a mutable-loan chain

Unlike `Subtype-Box`, the rules relating two mutable loans are **not** a single
structural case: a loan can be introduced (`Subtype-MutableLoan-Right`,
`…-Same`), eliminated (`…-Dead-Left`) or reflexive as well as passed through
structurally.  So the structural descent is a *partial* view: it answers `some`
only when the element is the structural `Subtype-MutableLoan` at both ends, and
`none` on every other rule (which the unsnoc / right-end views handle instead).

That is exactly the `heads ⊆ {mutLoan}` branch of `children_GC`
(`reports/genchain_model.py`): when **every** element is a structural loan, the
whole chain descends into the loan contents, and the lifetime side conditions
compose by `LftComp.trans`.  It needs no forget-back, so it lands independently
of the `⊥` / introduction cases. -/

/-- **A single element that is a structural mutable loan at both ends.**  `some`
    only for `Subtype-MutableLoan`; the content comparison, the composed lifetime
    constraint at the running variance, the fact that the content is strictly
    smaller, and that it holds exactly the same ADT-unfolding nodes (a loan layer
    holds none of its own). -/
def SubtypeVT.descMutLoan? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { h' : SubtypeVT D Δ Γ p τ τ' //
        h'.npromo = h.npromo ∧ h'.size < h.size ∧ h'.nodes = h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutLoan hv hv' hle c =>
          exact some ⟨_, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hle⟩,
            ⟨.covariant c, rfl, by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutLoan hv hv' hle c =>
          exact some ⟨_, _, _, _, ⟨hv'⟩, ⟨hv⟩, ⟨hle⟩,
            ⟨.contravariant c, rfl, by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | mutLoan hv hv' hle c =>
          cases h₁ with
          | mutLoan hw hw' hle' c' =>
              rw [hv] at hw'; rw [hv'] at hw
              injection hw' with hαa hτa
              injection hw with hβb hτb
              subst hαa; subst hτa; subst hβb; subst hτb
              exact some ⟨_, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hle, hle'⟩,
                ⟨.invariant c c', by simp only [SubtypeVT.npromo, SubtypeT.npromo],
                  by simp only [SubtypeVT.size, SubtypeT.size]; omega,
                  by simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes, SubtypeT.skel,
                  DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons, List.map_nil,
                  List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
          | _ => exact none
      | _ => exact none

/-- **A chain element that descends into a mutable loan.**  `none` unless the
    element is a `base` structural `Subtype-MutableLoan`; `subst` / `declSub` are
    not loans, and `flip` / `both` are handled by falling through. -/
noncomputable def Gen.asMutLoan? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descMutLoan?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, .base w.2.2.2.2.2.2.2.1, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                Descends, w.2.2.2.2.2.2.2.2.1]
              exact ⟨Nat.le_refl _, Nat.le_refl _,
                Nat.le_of_lt w.2.2.2.2.2.2.2.2.2.1,
                Or.inr w.2.2.2.2.2.2.2.2.2.1⟩
            · simp only [Gen.nodes, w.2.2.2.2.2.2.2.2.2.2]
              exact List.Sublist.refl _⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ### §70 — a substitution block over a *loan* declared type

`Gen.asMutLoan?` answers `none` on every `subst` block, and that was residue row
**R2** (§68.4, §69.9): a block over a `.mutLoan` declared type was read by no
view at all, at either polarity (**R7** is the same shape under a `flip`).

But such a block **is** a mutable-loan comparison, and the reduction is the one
`Gen.asBox?` already performs for `.box`:

* `Value.substDecl` sends `.mutLoan α σ₀` to
  `.mutLoan (α.bind (T_d.lftArg αs)) (σ₀.substDecl T_d αs τs)`, so **both**
  endpoints are loans, with the *same* declared lifetime binder instantiated at
  the two argument lists;
* the content comparison is the very same block over `σ₀` — the premise family
  `ps` is untouched, so `comp₁` and `comp₃` do not move at all, while `comp₂`
  strictly drops because `σ₀` is a proper subterm of `.mutLoan α σ₀`.  That is a
  `Descends` in its second component, exactly as for a box;
* the lifetime side condition `LftComp Γ p.reverse` is `hα` at the binder the
  declared type names, weakened along `WfVariance-MutLoan`'s own inequality
  `p.reverse ≤ (T_d.lifetimes[i]).variance`.

⚠ The extended views are given **new names** (`…Blk?`) rather than being folded
into the existing ones.  `Gen.asMutLoan?` and its ten siblings are the subject of
recorded negative facts (`Scratch/Coverage.lean`'s `elevenViews_none_of_notBase`,
`flip_blind`, `both_blind`, `loanOrBorrowBlock_uncovered`), and those facts stay
literally true this way — exactly as §69 added a *fifteenth* view rather than
widening `descMutLoanRight?`.  Only the **chain** views are repointed. -/

/-- The lifetime side condition a `subst` block over a `.mutLoan` declared type
    satisfies: `hα` at the binder the declared loan names, weakened along
    `WfVariance-MutLoan`'s inequality.  Stated separately from the view because
    `WfVariance.mutLoan_inv` is an `∃` in `Prop` and the view produces data. -/
theorem WfVariance.mutLoan_substDecl_lftComp {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value} {Γ : LftCtx}
    {αs αs' : List (Option Lifetime)}
    (hv : WfVariance D false p T_d (.mutLoan α₀ σ₀))
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    LftComp Γ p.reverse (α₀.bind (T_d.lftArg αs))
      (α₀.bind (T_d.lftArg αs')) := by
  obtain ⟨i, hi, hname, hle, _⟩ := hv.mutLoan_inv
  subst hname
  exact LftComp.of_le hle (hα i hi)

/-- The content of a `.mutLoan` declared type is itself well-varianced. -/
theorem WfVariance.mutLoan_inv_content {D : DeclCtx} {shared : Bool}
    {p : Variance} {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value}
    (hv : WfVariance D shared p T_d (.mutLoan α₀ σ₀)) :
    WfVariance D shared p T_d σ₀ := by
  cases hv with
  | mutLoan _ heq _ _ h => injection heq with _ hg; exact hg ▸ h
  | _ => simp_all

/-- **A chain element that descends into a mutable loan, blocks included.**
    Agrees with `Gen.asMutLoan?` on every constructor but `subst`, where it
    additionally reads a block over a `.mutLoan` declared type — residue row R2's
    mutable half.  See the section header. -/
noncomputable def Gen.asMutLoanBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h => exact (Gen.base h).asMutLoan?
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutLoan α₀ σ₀ =>
          refine some ⟨α₀.bind (T_d.lftArg αs), σ₀.substDecl T_d αs τs,
            α₀.bind (T_d.lftArg αs'), σ₀.substDecl T_d αs' τs',
            ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
            ⟨WfVariance.mutLoan_substDecl_lftComp hv hα⟩,
            .subst T_d σ₀ αs αs' τs τs' hv.mutLoan_inv_content
              (Value.WellFormed.mutLoan_iff.mp hwf) har hα hτsh hok ps,
            ⟨?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
          · exact Nat.le_refl _
          · simp only [Gen.measure, Gen.declSize, Value.mutLoan.sizeOf_spec]
            omega
          · exact Nat.le_refl _
          · simp only [Gen.measure, Gen.declSize, Value.mutLoan.sizeOf_spec]
            omega
          · exact List.Sublist.refl _
      | lit _ => exact none
      | var _ => exact none
      | tuple _ => exact none
      | mutBorrow _ _ _ => exact none
      | shrBorrow _ _ => exact none
      | shrLoan _ _ => exact none
      | box _ => exact none
      | adt _ _ _ => exact none
      | cons _ _ _ _ _ => exact none
      | bot _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- `asMutLoanBlk?` extends `asMutLoan?`: whatever the narrow view claims, the
    wide one claims too.  A `cases` on the element, `rfl` in every branch. -/
theorem Gen.asMutLoanBlk?_isSome_of_asMutLoan? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoan?.isSome = true) : g.asMutLoanBlk?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.asMutLoan?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoan?])
  | flip _ => exact absurd h (by simp [Gen.asMutLoan?])
  | both _ _ => exact absurd h (by simp [Gen.asMutLoan?])

/-! ### §70 — the loan blocks **under a `flip`** (residue row R7)

§69.9 recorded **R7** as "`Gen.flip`/`Gen.both` over a `subst`/`declSub` at a
loan or borrow declared type = **R2 under a flip** — same mathematics".  With R2's
loan rows closed above, R7's loan rows are closed by the same one-`flip`-peeling
wrapper `Gen.asBoxF?` uses (`Step/Shapes.lean`, §70): **the flip of a loan
descent is a loan descent**, with the two ends swapped and the lifetime condition
transported by `LftComp.of_reverse` across `Variance.reverse_reverse`.

Non-recursive, so `Gen.asMutLoanBlk?` keeps its equation lemmas; `Gen.both` is
still not handled (§69.8's second obstruction). -/

/-- **A chain element that descends into a mutable loan, blocks *and* one `flip`
    included.** -/
noncomputable def Gen.asMutLoanF? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | .flip g₀ =>
      match g₀.asMutLoanBlk? with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.1,
            ⟨by
              rw [Variance.reverse_reverse]
              exact LftComp.of_reverse w.2.2.2.2.2.2.1.down⟩,
            .flip w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | g => g.asMutLoanBlk?

/-- `asMutLoanF?` claims whatever `asMutLoanBlk?` claims. -/
theorem Gen.asMutLoanF?_isSome_of_blk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanBlk?.isSome = true) : g.asMutLoanF?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip _ => exact absurd h (by simp [Gen.asMutLoanBlk?])

/-! ### §71 — the loan and borrow rows **under a `Gen.both`** (residue R7's last row)

§69.8, §70.6 and §70.9 all recorded the `both` row as open, on the ground that
`Gen.isRefl?` reads only the first half of a `both`.  For the **loan** views that
diagnosis does not even apply: `Gen.asMutLoan?` and its siblings take **no**
`isRefl?` hypothesis at all — `SubtypeVT.descMutLoan?`'s size drop is
unconditional.  So both halves descend strictly and the two `Descends` add
(`Descends.add`).

The only genuinely new ingredient is the lifetime side condition.  A `both` runs
at `.invariant`, and `LftComp Γ .invariant` **is** the conjunction of the two
`.contravariant` readings (`LftEq`, `Lifetime.lean:100`) — one from each half,
with the two lifetimes exchanged because the second half compares `b` with `a`. -/

/-- **Two opposite contravariant lifetime comparisons make an invariant one.**
    `LftComp Γ .invariant α β` unfolds to `LftEq Γ α β = LftLe Γ α β ∧ LftLe Γ β α`,
    and `LftComp Γ .contravariant` is `LftLe`. -/
theorem LftComp.invariant_of_contra {Γ : LftCtx} {α β α' β' : Option Lifetime}
    (h : LftComp Γ .contravariant α β) (h' : LftComp Γ .contravariant α' β')
    (e : α' = β) (e' : β' = α) : LftComp Γ .invariant α β := by
  subst e; subst e'; exact ⟨h, h'⟩

/-- **Two opposite covariant lifetime comparisons make an invariant one** — the
    borrow mirror of `LftComp.invariant_of_contra`, needed because a borrow's
    lifetime is compared at `p` and a loan's at `p.reverse` (§70.6). -/
theorem LftComp.invariant_of_cov {Γ : LftCtx} {α β α' β' : Option Lifetime}
    (h : LftComp Γ .covariant α β) (h' : LftComp Γ .covariant α' β')
    (e : α' = β) (e' : β' = α) : LftComp Γ .invariant α β := by
  subst e; subst e'; exact ⟨h', h⟩

/-- **A chain element that descends into a mutable loan, blocks, one `flip` *and*
    one `Gen.both` included.**  Non-recursive: each half is read by the
    unchanged `Gen.asMutLoanF?`. -/
noncomputable def Gen.asMutLoanB? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | .both g₀ g₁ =>
      match g₀.asMutLoanF?, g₁.asMutLoanF? with
      | some w, some v => by
          refine some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            w.2.2.2.2.1, w.2.2.2.2.2.1,
            ⟨?_⟩,
            .both w.2.2.2.2.2.2.2.1
              (Gen.castEnds (x' := w.2.2.2.1) (y' := w.2.1)
                (by
                  have h := (v.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
                  rw [Value.mutLoan.injEq] at h
                  exact h.2)
                (by
                  have h := (v.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.1.down
                  rw [Value.mutLoan.injEq] at h
                  exact h.2)
                v.2.2.2.2.2.2.2.1).1,
            ?_, ?_⟩
          · have h₁ : v.1 = w.2.2.1 := by
              have h := (v.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
              rw [Value.mutLoan.injEq] at h
              exact h.1
            have h₂ : v.2.2.1 = w.1 := by
              have h := (v.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.1.down
              rw [Value.mutLoan.injEq] at h
              exact h.1
            exact LftComp.invariant_of_contra w.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.1.down h₁ h₂
          · simp only [Gen.measure_both,
              (Gen.castEnds (x' := w.2.2.2.1) (y' := w.2.1) _ _
                v.2.2.2.2.2.2.2.1).2.1]
            exact Descends.add w.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.1
          · simp only [Gen.nodes,
              (Gen.castEnds (x' := w.2.2.2.1) (y' := w.2.1) _ _
                v.2.2.2.2.2.2.2.1).2.2.2.1]
            exact List.Sublist.append w.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2
      | _, _ => none
  | g => g.asMutLoanF?

/-- `asMutLoanB?` claims whatever `asMutLoanF?` claims. -/
theorem Gen.asMutLoanB?_isSome_of_F {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanF?.isSome = true) : g.asMutLoanB?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact absurd h (by simp [Gen.asMutLoanF?, Gen.asMutLoanBlk?])

/-- **Casting a chain's left endpoint**, keeping its measure and its nodes.
    Used to align the two halves of `GenChain.asMutLoan?`'s `cons` case at the
    value between them **without** `subst`ing inside the view: a `subst` there
    leaves an `Eq.rec` that blocks every positive coverage fact (§62.5's
    obstruction 2, and §63.6). -/
def GenChain.castLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y : Value} (hx : x = x') (c : GenChain D Δ Γ p x y) :
    { c' : GenChain D Δ Γ p x' y //
      c'.measure = c.measure ∧ c'.nodes = c.nodes } := by
  subst hx; exact ⟨c, rfl, rfl⟩

/-- **Descending a chain of structural mutable loans.**  `none` when any element
    is not a structural `Subtype-MutableLoan`; otherwise the content chain, the
    composed lifetime constraint, the `Descends` that orders the recursion, and
    that the content chain holds only nodes the parent held. -/
noncomputable def GenChain.asMutLoan? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .mutLoan α τ) ×' PLift (b = .mutLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { c' : GenChain D Δ Γ p τ τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asMutLoanB? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, .single w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | _, _, .cons g c =>
      match g.asMutLoanB?, c.asMutLoan? with
      | some w, some v => by
          have hmid : Value.mutLoan w.2.2.1 w.2.2.2.1
              = Value.mutLoan v.1 v.2.1 :=
            w.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.1.down
          have hβ : w.2.2.1 = v.1 := by injection hmid
          have hτ : w.2.2.2.1 = v.2.1 := by injection hmid
          exact some ⟨w.1, w.2.1, v.2.2.1, v.2.2.2.1, w.2.2.2.2.1,
            v.2.2.2.2.2.1,
            ⟨by
              have h₁ := w.2.2.2.2.2.2.1.down
              rw [hβ] at h₁
              exact LftComp.trans h₁ v.2.2.2.2.2.2.1.down⟩,
            .cons w.2.2.2.2.2.2.2.1
              (GenChain.castLeft hτ.symm v.2.2.2.2.2.2.2.1).1,
            by simp only [GenChain.measure_cons,
                 (GenChain.castLeft hτ.symm v.2.2.2.2.2.2.2.1).2.1]
               exact Descends.add w.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.1,
            by simp only [GenChain.nodes,
                 (GenChain.castLeft hτ.symm v.2.2.2.2.2.2.2.1).2.2]
               exact append_sublist_append w.2.2.2.2.2.2.2.2.2
                 v.2.2.2.2.2.2.2.2.2⟩
      | _, _ => none


/-! ## Structural descent of a shared-loan chain — the exact mirror of the
    mutable-loan case, over `Subtype-SharedLoan`. -/

def SubtypeVT.descShrLoan? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { h' : SubtypeVT D Δ Γ p τ τ' //
        h'.npromo = h.npromo ∧ h'.size < h.size ∧ h'.nodes = h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | shrLoan hv hv' hle c =>
          exact some ⟨_, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hle⟩,
            ⟨.covariant c, rfl, by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | shrLoan hv hv' hle c =>
          exact some ⟨_, _, _, _, ⟨hv'⟩, ⟨hv⟩, ⟨hle⟩,
            ⟨.contravariant c, rfl, by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | shrLoan hv hv' hle c =>
          cases h₁ with
          | shrLoan hw hw' hle' c' =>
              rw [hv] at hw'; rw [hv'] at hw
              injection hw' with hαa hτa
              injection hw with hβb hτb
              subst hαa; subst hτa; subst hβb; subst hτb
              exact some ⟨_, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hle, hle'⟩,
                ⟨.invariant c c', by simp only [SubtypeVT.npromo, SubtypeT.npromo],
                  by simp only [SubtypeVT.size, SubtypeT.size]; omega,
                  by simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes, SubtypeT.skel,
                  DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons, List.map_nil,
                  List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
          | _ => exact none
      | _ => exact none

/-- **A chain element that descends into a shared loan.**  `none` unless the
    element is a `base` structural `Subtype-MutableLoan`; `subst` / `declSub` are
    not loans, and `flip` / `both` are handled by falling through. -/
noncomputable def Gen.asShrLoan? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descShrLoan?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, .base w.2.2.2.2.2.2.2.1, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                Descends, w.2.2.2.2.2.2.2.2.1]
              exact ⟨Nat.le_refl _, Nat.le_refl _,
                Nat.le_of_lt w.2.2.2.2.2.2.2.2.2.1,
                Or.inr w.2.2.2.2.2.2.2.2.2.1⟩
            · simp only [Gen.nodes, w.2.2.2.2.2.2.2.2.2.2]
              exact List.Sublist.refl _⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ### The shared-loan block — the exact mirror of §70's mutable case

At `shared = false` a shared loan carries the same lifetime condition as a
mutable one (`WfVariance-SharedLoan-Regular`), and `WfVariance-SharedLoan-Shared`
cannot conclude at `shared = false` at all — so the inversion is total and the
branch is the mutable one verbatim. -/

/-- The lifetime side condition a `subst` block over a `.shrLoan` declared type
    satisfies. -/
theorem WfVariance.shrLoan_substDecl_lftComp {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value} {Γ : LftCtx}
    {αs αs' : List (Option Lifetime)}
    (hv : WfVariance D false p T_d (.shrLoan α₀ σ₀))
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    LftComp Γ p.reverse (α₀.bind (T_d.lftArg αs))
      (α₀.bind (T_d.lftArg αs')) := by
  obtain ⟨i, hi, hname, hle, _⟩ := hv.shrLoanRegular_inv
  subst hname
  exact LftComp.of_le hle (hα i hi)

/-- The content of a `.shrLoan` declared type is itself well-varianced, at
    `shared = false`. -/
theorem WfVariance.shrLoan_inv_content {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value}
    (hv : WfVariance D false p T_d (.shrLoan α₀ σ₀)) :
    WfVariance D false p T_d σ₀ := by
  cases hv with
  | shrLoanRegular _ heq _ _ h => injection heq with _ hg; exact hg ▸ h
  | _ => simp_all

/-- **A chain element that descends into a shared loan, blocks included.** -/
noncomputable def Gen.asShrLoanBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h => exact (Gen.base h).asShrLoan?
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | shrLoan α₀ σ₀ =>
          refine some ⟨α₀.bind (T_d.lftArg αs), σ₀.substDecl T_d αs τs,
            α₀.bind (T_d.lftArg αs'), σ₀.substDecl T_d αs' τs',
            ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
            ⟨WfVariance.shrLoan_substDecl_lftComp hv hα⟩,
            .subst T_d σ₀ αs αs' τs τs' hv.shrLoan_inv_content
              (Value.WellFormed.shrLoan_iff.mp hwf) har hα hτsh hok ps,
            ⟨?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
          · exact Nat.le_refl _
          · simp only [Gen.measure, Gen.declSize, Value.shrLoan.sizeOf_spec]
            omega
          · exact Nat.le_refl _
          · simp only [Gen.measure, Gen.declSize, Value.shrLoan.sizeOf_spec]
            omega
          · exact List.Sublist.refl _
      | lit _ => exact none
      | var _ => exact none
      | tuple _ => exact none
      | mutBorrow _ _ _ => exact none
      | shrBorrow _ _ => exact none
      | mutLoan _ _ => exact none
      | box _ => exact none
      | adt _ _ _ => exact none
      | cons _ _ _ _ _ => exact none
      | bot _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- `asShrLoanBlk?` extends `asShrLoan?`. -/
theorem Gen.asShrLoanBlk?_isSome_of_asShrLoan? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoan?.isSome = true) : g.asShrLoanBlk?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.asShrLoan?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoan?])
  | flip _ => exact absurd h (by simp [Gen.asShrLoan?])
  | both _ _ => exact absurd h (by simp [Gen.asShrLoan?])

/-- **A chain element that descends into a shared loan, blocks *and* one `flip`
    included.** -/
noncomputable def Gen.asShrLoanF? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | .flip g₀ =>
      match g₀.asShrLoanBlk? with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.1,
            ⟨by
              rw [Variance.reverse_reverse]
              exact LftComp.of_reverse w.2.2.2.2.2.2.1.down⟩,
            .flip w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | g => g.asShrLoanBlk?

/-- **A chain element that descends into a shared loan, blocks, one `flip` *and*
    one `Gen.both` included** (§71).  The mutable mirror is `Gen.asMutLoanB?`. -/
noncomputable def Gen.asShrLoanB? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { g' : Gen D Δ Γ p τ τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | .both g₀ g₁ =>
      match g₀.asShrLoanF?, g₁.asShrLoanF? with
      | some w, some v => by
          refine some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            w.2.2.2.2.1, w.2.2.2.2.2.1,
            ⟨?_⟩,
            .both w.2.2.2.2.2.2.2.1
              (Gen.castEnds (x' := w.2.2.2.1) (y' := w.2.1)
                (by
                  have h := (v.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
                  rw [Value.shrLoan.injEq] at h
                  exact h.2)
                (by
                  have h := (v.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.1.down
                  rw [Value.shrLoan.injEq] at h
                  exact h.2)
                v.2.2.2.2.2.2.2.1).1,
            ?_, ?_⟩
          · have h₁ : v.1 = w.2.2.1 := by
              have h := (v.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
              rw [Value.shrLoan.injEq] at h
              exact h.1
            have h₂ : v.2.2.1 = w.1 := by
              have h := (v.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.1.down
              rw [Value.shrLoan.injEq] at h
              exact h.1
            exact LftComp.invariant_of_contra w.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.1.down h₁ h₂
          · simp only [Gen.measure_both,
              (Gen.castEnds (x' := w.2.2.2.1) (y' := w.2.1) _ _
                v.2.2.2.2.2.2.2.1).2.1]
            exact Descends.add w.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.1
          · simp only [Gen.nodes,
              (Gen.castEnds (x' := w.2.2.2.1) (y' := w.2.1) _ _
                v.2.2.2.2.2.2.2.1).2.2.2.1]
            exact List.Sublist.append w.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2
      | _, _ => none
  | g => g.asShrLoanF?

/-- `asShrLoanB?` claims whatever `asShrLoanF?` claims. -/
theorem Gen.asShrLoanB?_isSome_of_F {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanF?.isSome = true) : g.asShrLoanB?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact absurd h (by simp [Gen.asShrLoanF?, Gen.asShrLoanBlk?])

/-- `asShrLoanF?` claims whatever `asShrLoanBlk?` claims. -/
theorem Gen.asShrLoanF?_isSome_of_blk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanBlk?.isSome = true) : g.asShrLoanF?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip _ => exact absurd h (by simp [Gen.asShrLoanBlk?])

/-- **Descending a chain of structural shared loans.**  `none` when any element
    is not a structural `Subtype-MutableLoan`; otherwise the content chain, the
    composed lifetime constraint, the `Descends` that orders the recursion, and
    that the content chain holds only nodes the parent held. -/
noncomputable def GenChain.asShrLoan? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×' (β : Option Lifetime) ×'
      (τ' : Value) ×' PLift (a = .shrLoan α τ) ×' PLift (b = .shrLoan β τ') ×'
      PLift (LftComp Γ p.reverse α β) ×'
      { c' : GenChain D Δ Γ p τ τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asShrLoanB? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, .single w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | _, _, .cons g c =>
      match g.asShrLoanB?, c.asShrLoan? with
      | some w, some v => by
          have hmid : Value.shrLoan w.2.2.1 w.2.2.2.1
              = Value.shrLoan v.1 v.2.1 :=
            w.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.1.down
          have hβ : w.2.2.1 = v.1 := by injection hmid
          have hτ : w.2.2.2.1 = v.2.1 := by injection hmid
          exact some ⟨w.1, w.2.1, v.2.2.1, v.2.2.2.1, w.2.2.2.2.1,
            v.2.2.2.2.2.1,
            ⟨by
              have h₁ := w.2.2.2.2.2.2.1.down
              rw [hβ] at h₁
              exact LftComp.trans h₁ v.2.2.2.2.2.2.1.down⟩,
            .cons w.2.2.2.2.2.2.2.1
              (GenChain.castLeft hτ.symm v.2.2.2.2.2.2.2.1).1,
            by simp only [GenChain.measure_cons,
                 (GenChain.castLeft hτ.symm v.2.2.2.2.2.2.2.1).2.1]
               exact Descends.add w.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.1,
            by simp only [GenChain.nodes,
                 (GenChain.castLeft hτ.symm v.2.2.2.2.2.2.2.1).2.2]
               exact append_sublist_append w.2.2.2.2.2.2.2.2.2
                 v.2.2.2.2.2.2.2.2.2⟩
      | _, _ => none


/-! ## Structural descent of a mutable-borrow chain — the sandwich

`Subtype-MutableBorrow` carries **two** sub-derivations: the promise side
`hp : SubtypeT τ'_p τ_p` (checked at the *reverse* polarity) and the current side
`hc : SubtypeT τ_c τ'_c` (forward).  Descending a whole chain of structural
borrows therefore produces **two** chains — the promise chain at `p.reverse` and
the current chain at `p` — and `SubtypeVT.mutBorrowV` reassembles them.

`comp₁` cannot double here: `SubtypeT.nodes_mutBorrow` proves the parent's nodes
are *exactly* `hp.nodes ++ hc.nodes`, so each side's nodes are a **subset** of the
parent's and each recursion is ordered on its own `Descends` against the *same*
parent measure.  Invariant borrows are answered `none` (rare; their node
bookkeeping is not needed for the common cases). -/

/-- **A single element that is a structural mutable borrow at both ends.**  `some`
    only for `Subtype-MutableBorrow` at `covariant` / `contravariant`; exposes the
    promise comparison at `p.reverse` and the current comparison at `p`, each
    strictly smaller than the element and holding only nodes it held. -/
def SubtypeVT.descMutBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { hp' : SubtypeVT D Δ Γ p.reverse τ_p τ'_p //
        hp'.npromo ≤ h.npromo ∧ hp'.size < h.size ∧
          hp'.nodes.Subperm h.nodes } ×'
      { hc' : SubtypeVT D Δ Γ p τ_c τ'_c //
        hc'.npromo ≤ h.npromo ∧ hc'.size < h.size ∧ hc'.nodes.Sublist h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutBorrow hv hv' hlft hp hc =>
          refine some ⟨_, _, _, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hlft⟩,
            ⟨SubtypeVT.contravariant hp, ?_, ?_, ?_⟩,
            ⟨SubtypeVT.covariant hc, ?_, ?_, ?_⟩⟩
          · simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega
          · simp only [SubtypeVT.size, SubtypeT.size]; omega
          · simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel,
              DerivSkel.nodes, DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
            exact (List.sublist_append_left _ _).subperm
          · simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega
          · simp only [SubtypeVT.size, SubtypeT.size]; omega
          · simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel,
              DerivSkel.nodes, DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
            exact List.sublist_append_right _ _
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutBorrow hv hv' hlft hp hc =>
          refine some ⟨_, _, _, _, _, _, ⟨hv'⟩, ⟨hv⟩, ⟨hlft⟩,
            ⟨SubtypeVT.covariant hp, ?_, ?_, ?_⟩,
            ⟨SubtypeVT.contravariant hc, ?_, ?_, ?_⟩⟩
          · simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega
          · simp only [SubtypeVT.size, SubtypeT.size]; omega
          · simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel,
              DerivSkel.nodes, DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
            exact (List.sublist_append_left _ _).subperm
          · simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega
          · simp only [SubtypeVT.size, SubtypeT.size]; omega
          · simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel,
              DerivSkel.nodes, DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
            exact List.sublist_append_right _ _
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | mutBorrow hv0 hv0' hge0 hp0 hc0 =>
          cases h₁ with
          | mutBorrow hv1 hv1' hge1 hp1 hc1 =>
              rw [hv0] at hv1'
              rw [hv0'] at hv1
              injection hv1' with hα hρp hρc
              injection hv1 with hβ hσp hσc
              subst hα; subst hρp; subst hρc; subst hβ; subst hσp; subst hσc
              refine some ⟨_, _, _, _, _, _, ⟨hv0⟩, ⟨hv0'⟩, ⟨hge1, hge0⟩,
                ⟨SubtypeVT.invariant hp1 hp0, ?_, ?_, ?_⟩,
                ⟨SubtypeVT.invariant hc0 hc1, ?_, ?_, ?_⟩⟩
              · simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega
              · simp only [SubtypeVT.size, SubtypeT.size]; omega
              · simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel, DerivSkel.nodes,
                  DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons, List.map_nil,
                  List.flatten_cons, List.flatten_nil, List.append_nil]
                exact ⟨hp0.skel.nodes ++ hp1.skel.nodes, List.perm_append_comm,
                  (List.sublist_append_left _ _).append
                    (List.sublist_append_left _ _)⟩
              · simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega
              · simp only [SubtypeVT.size, SubtypeT.size]; omega
              · simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel, DerivSkel.nodes,
                  DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons, List.map_nil,
                  List.flatten_cons, List.flatten_nil, List.append_nil]
                exact (List.sublist_append_right _ _).append
                  (List.sublist_append_right _ _)
          | _ => exact none
      | _ => exact none

/-- **A chain element that descends into a mutable borrow.**  `none` unless the
    element is a `base` structural `Subtype-MutableBorrow`; the promise element at
    `p.reverse` and the current element at `p`, each with its own `Descends` and
    `nodes` `Sublist`. -/
noncomputable def Gen.asMutBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure g.measure ∧ gp.nodes.Subperm g.nodes } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure g.measure ∧ gc.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descMutBorrow?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          ⟨.base w.2.2.2.2.2.2.2.2.2.1.1, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                Descends]
              exact ⟨w.2.2.2.2.2.2.2.2.2.1.2.1, Nat.le_refl _,
                Nat.le_of_lt w.2.2.2.2.2.2.2.2.2.1.2.2.1,
                Or.inr w.2.2.2.2.2.2.2.2.2.1.2.2.1⟩
            · simp only [Gen.nodes]
              exact w.2.2.2.2.2.2.2.2.2.1.2.2.2⟩,
          ⟨.base w.2.2.2.2.2.2.2.2.2.2.1, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                Descends]
              exact ⟨w.2.2.2.2.2.2.2.2.2.2.2.1, Nat.le_refl _,
                Nat.le_of_lt w.2.2.2.2.2.2.2.2.2.2.2.2.1,
                Or.inr w.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
            · simp only [Gen.nodes]
              exact w.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **A chain element that descends into a mutable borrow, seeing through one
    `Gen.flip`.**  The mutable-borrow member of the `…F?` family (§70).

    ⚠⚠ **This arm was MISSING**, and its absence — not any principle — is what
    made mutable borrows the one family that did not read through a `Gen.flip`.
    The sibling `Gen.asShrBorrowF?` (`:1829`) has had it all along, no note
    anywhere explained the asymmetry, and `Gen.asMutBorrowBlkF?`'s `F` is a
    **false friend**: it means *F-side* (forget phase), not *flip*.

    ⚠ The objection that `mutBorrow` is special — it carries **two `Gen`
    children at opposite variances**, where `asShrBorrowF?` transports only a
    `Prop` — is real but costs nothing here: matching `.flip g₀` unifies
    `p := q.reverse`, so the ambient `p.reverse` is already `q.reverse.reverse`
    and **`Gen.flip` alone lands both children.**  ⚠ In particular
    `Gen.castVariance` is **not** needed, and would have been **insufficient**:
    it reports `declSize`, `mass` and `roots` but neither `npromoAt` nor
    `nodes`, both of which this payload requires.

    Built and checked first in `Scratch/MutBorrowFlipProbe.lean`. -/
noncomputable def Gen.asMutBorrowF? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure g.measure ∧ gp.nodes.Subperm g.nodes } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure g.measure ∧ gc.nodes.Sublist g.nodes })
  | .flip g₀ =>
      match g₀.asMutBorrow? with
      | none => none
      | some w =>
          some ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1, w.2.1, w.2.2.1,
            w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            ⟨LftComp.of_reverse (by
              rw [Variance.reverse_reverse]
              exact w.2.2.2.2.2.2.2.2.1.down)⟩,
            ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.1.1, by
              simpa only [Gen.measure_flip] using w.2.2.2.2.2.2.2.2.2.1.2.1,
              by simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.2.1, by
              simpa only [Gen.measure_flip] using w.2.2.2.2.2.2.2.2.2.2.2.1,
              by simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | g => g.asMutBorrow?

/-- **A chain element that descends into a mutable borrow, seeing through one
    `Gen.both`** (§71).  ⚠ Unrelated to §70.3's *block* obstruction: that one is
    about a `subst` element, whose `comp₁` charge is polarity-split.  A `both`
    charges the **sum** of its two halves at every polarity
    (`Gen.npromoAt (.both g g') = g.npromoAt + g'.npromoAt`), so no split arises
    and both children descend.

    The promise child runs at `p.reverse`, and for a `both` that is `.invariant`
    again; the two halves supply it at `.contravariant`, so each is `Gen.flip`ped
    — and the two arrive in the *opposite* order, which is why the node clause
    needs `List.perm_append_comm` on top of `List.Subperm.append`. -/
noncomputable def Gen.asMutBorrowB? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure g.measure ∧ gp.nodes.Subperm g.nodes } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure g.measure ∧ gc.nodes.Sublist g.nodes })
  | .both g₀ g₁ =>
      match g₀.asMutBorrow?, g₁.asMutBorrow? with
      | some w, some v => by
          have hab := (v.2.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.2.2.1.down
          have hba := (v.2.2.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.2.1.down
          rw [Value.mutBorrow.injEq] at hab hba
          refine some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1,
            ⟨LftComp.invariant_of_cov w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down hab.1 hba.1⟩,
            ⟨.both
              (Gen.flip (Gen.castEnds (x' := w.2.2.2.2.1) (y' := w.2.1)
                hab.2.1 hba.2.1 v.2.2.2.2.2.2.2.2.2.1.1).1)
              (Gen.flip w.2.2.2.2.2.2.2.2.2.1.1),
              ?_, ?_⟩,
            ⟨.both w.2.2.2.2.2.2.2.2.2.2.1
              (Gen.castEnds (x' := w.2.2.2.2.2.1) (y' := w.2.2.1)
                hab.2.2 hba.2.2 v.2.2.2.2.2.2.2.2.2.2.1).1,
              ?_, ?_⟩⟩
          · have hc := (Gen.castEnds (x' := w.2.2.2.2.1) (y' := w.2.1) hab.2.1
              hba.2.1 v.2.2.2.2.2.2.2.2.2.1.1).2
            have h₁ := v.2.2.2.2.2.2.2.2.2.1.2.1
            have h₂ := w.2.2.2.2.2.2.2.2.2.1.2.1
            simp only [Descends, Gen.measure, Gen.npromoAt, Gen.declSize,
              Gen.mass, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] at h₁ h₂ ⊢
            omega
          · refine List.Subperm.trans ?_ (List.perm_append_comm).subperm
            simp only [Gen.nodes,
              (Gen.castEnds (x' := w.2.2.2.2.1) (y' := w.2.1) hab.2.1 hba.2.1
                v.2.2.2.2.2.2.2.2.2.1.1).2.2.2.1]
            exact List.Subperm.append v.2.2.2.2.2.2.2.2.2.1.2.2
              w.2.2.2.2.2.2.2.2.2.1.2.2
          · have hc := (Gen.castEnds (x' := w.2.2.2.2.2.1) (y' := w.2.2.1)
              hab.2.2 hba.2.2 v.2.2.2.2.2.2.2.2.2.2.1).2
            have h₁ := w.2.2.2.2.2.2.2.2.2.2.2.1
            have h₂ := v.2.2.2.2.2.2.2.2.2.2.2.1
            simp only [Descends, Gen.measure, Gen.npromoAt, Gen.declSize,
              Gen.mass, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] at h₁ h₂ ⊢
            omega
          · simp only [Gen.nodes,
              (Gen.castEnds (x' := w.2.2.2.2.2.1) (y' := w.2.2.1) hab.2.2 hba.2.2
                v.2.2.2.2.2.2.2.2.2.2.1).2.2.2.1]
            exact List.Sublist.append w.2.2.2.2.2.2.2.2.2.2.2.2
              v.2.2.2.2.2.2.2.2.2.2.2.2
      | _, _ => none
  | g => g.asMutBorrowF?

/-- `asMutBorrowB?` claims whatever `asMutBorrow?` claims. -/
theorem Gen.asMutBorrowB?_isSome_of_asMutBorrow? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrow?.isSome = true) : g.asMutBorrowB?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  -- ⚠ Was `exact h`, when `asMutBorrowB?` on a `flip` was literally
  -- `asMutBorrow?`.  It now routes through `Gen.asMutBorrowF?`, and the
  -- hypothesis is **vacuous** here: `Gen.asMutBorrow?` has no `flip` arm.
  | flip _ => exact absurd h (by simp [Gen.asMutBorrow?])
  | both _ _ => exact absurd h (by simp [Gen.asMutBorrow?])

/-! ### Gluing lemmas for `GenChain.asMutBorrow?`'s `cons` case

`GenChain.asMutBorrow?` used to `obtain` its two `Subtype`s — proofs and all —
and then `subst` the three middle-value equations.  Both are blocking: `And.rec`
into `Type` reduces only on a constructor scrutinee (§63), and the `subst` leaves
an `Eq.rec` (§62.5's obstruction 2).  The body below therefore **projects** and
**casts**, exactly as `GenChain.asMutLoan?` does.

Writing the four resulting `Descends` / node obligations inline overruns
`abstract nested proofs`' heartbeat budget (the payload has eleven components and
the borrow view carries *two* chains), so they are stated here, against the
parent `.cons g c` explicitly so that no projection of a metavariable ever has to
be unified. -/

/-- The measure obligation of `GenChain.asMutBorrow?`'s `cons` case, for either
    half. -/
theorem GenChain.cons_castLeft_descends {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a mid b x m m' y : Value} (g : Gen D Δ Γ p a mid)
    (c : GenChain D Δ Γ p mid b) (hm : m' = m) (gp : Gen D Δ Γ q x m)
    (cp : GenChain D Δ Γ q m' y) (hgd : Descends gp.measure g.measure)
    (hcd : Descends cp.measure c.measure) :
    Descends (GenChain.cons gp (GenChain.castLeft hm cp).1).measure
      (GenChain.cons g c).measure := by
  simp only [GenChain.measure_cons, (GenChain.castLeft hm cp).2.1]
  exact Descends.add hgd hcd

/-- The node obligation of `GenChain.asMutBorrow?`'s `cons` case, promise half. -/
theorem GenChain.cons_castLeft_subperm {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a mid b x m m' y : Value} (g : Gen D Δ Γ p a mid)
    (c : GenChain D Δ Γ p mid b) (hm : m' = m) (gp : Gen D Δ Γ q x m)
    (cp : GenChain D Δ Γ q m' y) (hgn : gp.nodes.Subperm g.nodes)
    (hcn : cp.nodes.Subperm c.nodes) :
    (GenChain.cons gp (GenChain.castLeft hm cp).1).nodes.Subperm
      (GenChain.cons g c).nodes := by
  simp only [GenChain.nodes, (GenChain.castLeft hm cp).2.2]
  exact append_subperm_append hgn hcn

/-- The node obligation of `GenChain.asMutBorrow?`'s `cons` case, current half. -/
theorem GenChain.cons_castLeft_sublist {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a mid b x m m' y : Value} (g : Gen D Δ Γ p a mid)
    (c : GenChain D Δ Γ p mid b) (hm : m' = m) (gp : Gen D Δ Γ q x m)
    (cp : GenChain D Δ Γ q m' y) (hgn : gp.nodes.Sublist g.nodes)
    (hcn : cp.nodes.Sublist c.nodes) :
    (GenChain.cons gp (GenChain.castLeft hm cp).1).nodes.Sublist
      (GenChain.cons g c).nodes := by
  simp only [GenChain.nodes, (GenChain.castLeft hm cp).2.2]
  exact append_sublist_append hgn hcn

/-- Three-way injectivity of `Value.mutBorrow`, as a single application — used
    inside `GenChain.asMutBorrow?`'s body, where three separate `injection`
    calls generate enough `noConfusion` machinery to overrun
    `abstract nested proofs`. -/
theorem Value.mutBorrow_inj3 {α β : Option Lifetime} {a b c d : Value}
    (h : Value.mutBorrow α a b = Value.mutBorrow β c d) :
    α = β ∧ a = c ∧ b = d := by
  injection h with h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- `LftComp.trans` across a middle-lifetime equality, without a `rw` in the
    view's body. -/
theorem LftComp.trans_of_eq {Γ : LftCtx} {p : Variance}
    {α β β' γ : Option Lifetime} (hβ : β = β') (h₁ : LftComp Γ p α β)
    (h₂ : LftComp Γ p β' γ) : LftComp Γ p α γ := by
  subst hβ; exact LftComp.trans h₁ h₂

set_option maxHeartbeats 2000000 in
/-- **Descending a chain of structural mutable borrows.**  `none` when any element
    is not a structural `Subtype-MutableBorrow`; otherwise the promise chain (at
    `p.reverse`) and the current chain (at `p`), the composed lifetime constraint,
    and — for *each* chain independently — the `Descends` against the parent and
    the `nodes` `Sublist`. -/
noncomputable def GenChain.asMutBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { pc : GenChain D Δ Γ p.reverse τ_p τ'_p //
        Descends pc.measure c.measure ∧ pc.nodes.Subperm c.nodes } ×'
      { cc : GenChain D Δ Γ p τ_c τ'_c //
        Descends cc.measure c.measure ∧ cc.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asMutBorrowB? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
            ⟨.single w.2.2.2.2.2.2.2.2.2.1.1,
              w.2.2.2.2.2.2.2.2.2.1.2.1, w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.single w.2.2.2.2.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match g.asMutBorrowB?, c.asMutBorrow? with
      | some w, some v => by
          have hm := Value.mutBorrow_inj3
            (w.2.2.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
            v.2.2.2.2.2.1, w.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down⟩,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.1.1
              (GenChain.castLeft hm.2.1.symm v.2.2.2.2.2.2.2.2.2.1.1).1,
              GenChain.cons_castLeft_descends g c hm.2.1.symm
                w.2.2.2.2.2.2.2.2.2.1.1 v.2.2.2.2.2.2.2.2.2.1.1
                w.2.2.2.2.2.2.2.2.2.1.2.1 v.2.2.2.2.2.2.2.2.2.1.2.1,
              GenChain.cons_castLeft_subperm g c hm.2.1.symm
                w.2.2.2.2.2.2.2.2.2.1.1 v.2.2.2.2.2.2.2.2.2.1.1
                w.2.2.2.2.2.2.2.2.2.1.2.2 v.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.2.symm v.2.2.2.2.2.2.2.2.2.2.1).1,
              GenChain.cons_castLeft_descends g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.2.1,
              GenChain.cons_castLeft_sublist g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      | _, _ => none


/-! ## §85 — the `F`-side mutable-borrow view, blocks included

`Gen.asMutBorrowB?` has arms for `base` and `both` and **no `subst` arm**: a
block over a `.mutBorrow` declared type is read by nothing.  §70.3 recorded that
as a *measure* obstruction — its promise child comes back at the **reversed**
polarity, `Descends`'s first component is `Gen.npromoAt`, and `SubtypeVT.npromoAt`
charges disjoint halves by polarity, so `Descends` asks `h.npromo ≤ 0`.

⚠⚠ **§70.3's diagnosis is STALE, and the paragraph that followed it here was
wrong.  It is retained above only because the *mechanism* it describes is real;
the *conclusion* drawn from it is not.**

The premise of the old argument was that `composeMutBorrow` reads the `Descends`'
first component.  **It does not.**  Read the bridge's signature
(`MLt.of_card_le_of_descends_normalised`, `SubtypeTCompose.lean:111`):

```
(hc1 : c₁ ≤ n₁) (hd : Descends (x, dd, dm) (y, nd, nm))
  (hn : MLe (y, nd, nm) (z, gd, gm)) : MLt (c₁, dd, dm) (n₁, gd, gm)
```

`x`, `y` and `z` — the first components of the `Descends` and the `MLe` — occur
**only in the hypotheses and nowhere in the conclusion**.  The conclusion's first
components are `c₁` and `n₁`, and they come from `hc1`, the **node-card** bound.
`SubtypeTMeasure.lean:995-1006` records the same fact from the other side: the
recursion key is `GenChain.comp₁ = DerivSkel.card c.nodes`, `npromoAt` is "the
*older* polarity-split sum", and the bridge "**discards the first component** of
the `Descends`/`MLe` it is handed", so `measure` "is only ever read on its last
two components, where `npromoAt` is harmless".

**So the `npromoAt` clause is dead weight for this consumer, and the measure does
not obstruct a `subst` arm at all.**  Two independent probes confirm it, each
with a control that is satisfiable exactly where the full `Descends` *fails*
(first component rising), and each leaving `MLt`, the ordering and every
`decreasing_by` goal untouched:

* `Scratch/MeasureFirstComp.lean` + `Scratch/MutBorrowBlkMeasure.lean` — the
  bridge re-proved with **no** relation between the first components, and a
  promise child carrying only `comp₂`/`comp₃` plus `nodes.Subperm`.
* `Scratch/ConsumerReroute.lean` — `Gen.mutBorrowPromiseNP`, the same arm via a
  `Descends`-minus-`npromo` obligation, with `termination_unchanged`.

Both keep the **full** `Descends` for the *current* child, where the polarity is
unreversed and `npromoAt` is an equality, and weaken **only** the *promise*
child.  ⚠ Note what does **not** work: weakening `Descends`' first component
globally, since `Descends.toMLt`, `.trans_MLe`, `.weakens` and `.add` all read
the first conjunct.

What remains true of the two consumers is only that they order differently:

* `composeMutBorrow` (`SubtypeTCompose.lean:1377`) goes through
  `MLt.of_card_le_of_descends_normalised`, whose card bound comes from the nodes.
* `forgetMutBorrow` (`ForgetBack.lean:1260`) goes through `MLt.forget_step_card`,
  whose `_hd`/`_hn` are unused outright — it carries a **fourth** measure
  component (the `ForgettableT` derivation's `size`) that lives outside the chain.

So the `F` side needs the promise child **bare** and the current child with a
**node bound**, and nothing else.  That is what the views below promise.  ⚠ But
that is a statement about what the `F` side *needs*, **not** evidence that
`Gen.asMutBorrowB?` could not carry a `subst` arm: the measure permits one. -/

/-- The content of a `.mutBorrow` declared type is well-varianced at the **same**
    polarity.  The non-`∃` companion of `WfVariance.mutBorrow_inv`, in
    `WfVariance.mutLoan_inv_content`'s style — needed because `Gen.subst` is
    *data* and `mutBorrow_inv` is an `∃` in `Prop`. -/
theorem WfVariance.mutBorrow_inv_content {D : DeclCtx} {shared : Bool}
    {p : Variance} {T_d : TypeDecl} {α₀ : Option Lifetime} {σp σc : Value}
    (hv : WfVariance D shared p T_d (.mutBorrow α₀ σp σc)) :
    WfVariance D shared p T_d σc := by
  cases hv with
  | mutBorrow _ heq _ _ _ h =>
      injection heq with _ _ hc
      exact hc ▸ h
  | _ => simp_all

/-- The lifetime side condition a substituted `.mutBorrow` declared type
    satisfies.  `WfVariance.mutLoan_substDecl_lftComp`'s mirror, at `p` rather
    than `p.reverse` because `WfVariance-MutableBorrow` reads `p ≤ variance`. -/
theorem WfVariance.mutBorrow_substDecl_lftComp {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {α₀ : Option Lifetime} {σp σc : Value} {Γ : LftCtx}
    {αs αs' : List (Option Lifetime)}
    (hv : WfVariance D false p T_d (.mutBorrow α₀ σp σc))
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    LftComp Γ p (α₀.bind (T_d.lftArg αs)) (α₀.bind (T_d.lftArg αs')) := by
  obtain ⟨i, hi, hname, hle, _⟩ := hv.mutBorrow_inv
  subst hname
  exact LftComp.of_le hle (hα i hi)

/-- **The `F`-side mutable-borrow payload at an element** — the promise child
    bare, the current child with a node bound, and nothing else. -/
abbrev MutBorrowBlkF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (ns : List DerivSkel) : Type :=
  (α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
    (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
    PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
    PLift (LftComp Γ p α β) ×'
    Gen D Δ Γ p.reverse τ_p τ'_p ×'
    { gc : Gen D Δ Γ p τ_c τ'_c // gc.nodes.Sublist ns }

/-- **A chain element that descends into a mutable borrow, blocks included.**
    Agrees with `Gen.asMutBorrowB?` on `base` and `both` up to forgetting the
    obligations the `F` side does not read; the `subst` arm is §70.3's row. -/
noncomputable def Gen.asMutBorrowBlkF? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (MutBorrowBlkF D Δ Γ p a b g.nodes) := by
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          refine some ⟨β₀.bind (T_d.lftArg αs), σp.substDecl T_d αs τs,
            σc.substDecl T_d αs τs, β₀.bind (T_d.lftArg αs'),
            σp.substDecl T_d αs' τs', σc.substDecl T_d αs' τs',
            ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
            ⟨hv.mutBorrow_substDecl_lftComp hα⟩,
            .subst T_d σp αs αs' τs τs' hv.mutBorrow_inv_promise
              (Value.WellFormed.mutBorrow_iff.mp hwf).2.1 har.1 hα hτsh hok ps,
            ⟨.subst T_d σc αs αs' τs τs' hv.mutBorrow_inv_content
              (Value.WellFormed.mutBorrow_iff.mp hwf).2.2 har.2 hα hτsh hok ps,
              ?_⟩⟩
          exact List.Sublist.refl _
      | lit _ => exact none
      | var _ => exact none
      | tuple _ => exact none
      | mutLoan _ _ => exact none
      | shrBorrow _ _ => exact none
      | shrLoan _ _ => exact none
      | box _ => exact none
      | adt _ _ _ => exact none
      | cons _ _ _ _ _ => exact none
      | bot _ => exact none
  | base h =>
      exact ((Gen.base h).asMutBorrowB?).map fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          w.2.2.2.2.2.2.2.2.2.1.1,
          ⟨w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | both g₀ g₁ =>
      exact ((Gen.both g₀ g₁).asMutBorrowB?).map fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          w.2.2.2.2.2.2.2.2.2.1.1,
          ⟨w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none

/-- **A mutable-borrow block reader that also sees through one `Gen.flip`** —
    the mutable counterpart of `Gen.asShrBorrowF?` (:1921).

    ⚠⚠ **This composition was MISSING, and its absence is silent.**  The mutable
    side has the two capabilities the shared side composes, but **split across two
    views that are never joined**:

    * `Gen.asMutBorrowF?` reads through one `flip`, but its `flip` arm recurses
      into `Gen.asMutBorrow?` — which has **no `subst` arm** — so it does not read
      blocks;
    * `Gen.asMutBorrowBlkF?` reads blocks, but is **flip-blind**
      (`| flip _ => exact none`).

    ⇒ **no shipped view reads a `Gen.flip` of a mutable-borrow block.**  The
    shared side does: `Gen.asShrBorrowF?`'s `flip` arm recurses into
    `Gen.asShrBorrowBlk?`, the **block-reading** view.  ⭐ The substitution below
    is therefore made at **both** occurrences — the `flip` arm **and** the
    fallthrough; substituting only at the fallthrough reproduces the defect.

    ⚠ Why this matters and why the failure is silent: `Gen.contractShrBlk?`
    (`Step/BlockCancel.lean`) records that it reads its block side with
    `asShrBorrowF?` precisely *"so a `flip (subst …)` shared-borrow block … is
    **contracted rather than stranded**"*.  A mutable contraction row built on
    `Gen.asMutBorrowBlkF?` compiles, looks correct, and strands every flipped
    mutable block.

    ⚠ The objection that a mutable borrow carries **two `Gen` children at opposite
    variances** (where a shared borrow transports only a `Prop`) costs nothing
    here, for the reason `Gen.asMutBorrowF?` records: matching `.flip g₀` unifies
    `p := q.reverse`, so the ambient `p.reverse` is already `q.reverse.reverse`
    and **`Gen.flip` alone lands both children** — `Gen.castVariance` is not
    needed.  The node bound transports free: `Gen.nodes (.flip g₀) = g₀.nodes`.

    ⭐ **Additive**: never weaker than `Gen.asMutBorrowBlkF?`
    (`Gen.asMutBorrowBlkFF?_isSome_of_asMutBorrowBlkF?`), so substituting it at a
    call site can only add firings.  Built and checked first in
    `Scratch/DeclPosMutBorrowArm.lean` (`laneDecl`, PREREQUISITE M). -/
noncomputable def Gen.asMutBorrowBlkFF? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option (MutBorrowBlkF D Δ Γ p a b g.nodes)
  | _, _, .flip g₀ =>
      match g₀.asMutBorrowBlkF? with
      | none => none
      | some w =>
          some ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1, w.2.1, w.2.2.1,
            w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            ⟨LftComp.of_reverse (by
              rw [Variance.reverse_reverse]
              exact w.2.2.2.2.2.2.2.2.1.down)⟩,
            Gen.flip w.2.2.2.2.2.2.2.2.2.1,
            ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.2.1, by
              simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, g => g.asMutBorrowBlkF?

/-- ⭐ **`Gen.asMutBorrowBlkFF?` is never weaker than `Gen.asMutBorrowBlkF?`** —
    the additivity licence.  Substituting it at a call site can only *add*
    firings, so no existing positive result can decay. -/
theorem Gen.asMutBorrowBlkFF?_isSome_of_asMutBorrowBlkF? {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutBorrowBlkF?.isSome = true) :
    (Gen.asMutBorrowBlkFF? g).isSome = true := by
  cases g with
  | flip g₀ => simp only [Gen.asMutBorrowBlkF?] at h; exact absurd h (by simp)
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h

/-- **The `F`-side mutable-borrow payload at a chain.** -/
abbrev MutBorrowChainBlkF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (ns : List DerivSkel) : Type :=
  (α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
    (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
    PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
    PLift (LftComp Γ p α β) ×'
    GenChain D Δ Γ p.reverse τ_p τ'_p ×'
    { cc : GenChain D Δ Γ p τ_c τ'_c // cc.nodes.Sublist ns }

set_option maxHeartbeats 4000000 in
/-- **A chain of mutable-borrow comparisons, blocks included**, promising only
    what `forgetMutBorrow` reads.  `cons` composes exactly as
    `GenChain.asMutBorrow?` does — minus the two `Descends` compositions, which
    is the whole saving. -/
noncomputable def GenChain.asMutBorrowBlkF? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlkF D Δ Γ p a b c.nodes)
  | _, _, .single g =>
      (Gen.asMutBorrowBlkF? g).map fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          .single w.2.2.2.2.2.2.2.2.2.1,
          ⟨.single w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match Gen.asMutBorrowBlkF? g, GenChain.asMutBorrowBlkF? c with
      | some w, some v => by
          have hm := Value.mutBorrow_inj3
            (w.2.2.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
            v.2.2.2.2.2.1, w.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down⟩,
            .cons w.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.1.symm v.2.2.2.2.2.2.2.2.2.1).1,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.2.symm v.2.2.2.2.2.2.2.2.2.2.1).1,
              GenChain.cons_castLeft_sublist g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      | _, _ => none

/-! ## Structural descent of a shared-borrow chain — the `SharedSubtype` fold

`Subtype-SharedBorrow`'s premise is a **`SharedSubtype`**, whose transitivity is
proved standalone (`BC/Proofs/SharedTransitivity.lean`), so a shared-borrow chain
needs **no** recursion into `compose`.  Its content holds no ADT-unfolding node
(`SubtypeT.nodes_shrBorrow = []`), so the measure never moves — the whole task is
to **fold `SharedSubtype.trans` across the chain**.  That fold needs
`D.WellFormed` and the well-formedness of every *intermediate* value, so the
chain view carries a **closure** `D.WellFormed → τ_a.WellFormed → SharedSubtypeV`
that threads the intermediate well-formedness by `SharedSubtypeV.wellFormed_iff`
at each step, deferring the two facts to the one call site that has them. -/

/-- Compose two variance-indexed shared subtypings, given `D` well-formed and the
    left value well-formed (which is all `SharedSubtype.trans` needs; the
    intermediate and right values' well-formedness follow by
    `SharedSubtypeV.wellFormed_iff`). -/
theorem SharedSubtypeV.transV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ₀ τ₁ τ₂ : Value} (hD : D.WellFormed)
    (hw : τ₀.WellFormed D Δ) (h₀ : SharedSubtypeV D Δ Γ p τ₀ τ₁)
    (h₁ : SharedSubtypeV D Δ Γ p τ₁ τ₂) : SharedSubtypeV D Δ Γ p τ₀ τ₂ := by
  cases h₀ with
  | covariant s₀ =>
      cases h₁ with
      | covariant s₁ => exact .covariant (SharedSubtype.trans hD hw s₀ s₁)
  | contravariant s₀ =>
      cases h₁ with
      | contravariant s₁ =>
          have hw₂ : τ₂.WellFormed D Δ :=
            (s₁.wellFormed_iff hD).mpr ((s₀.wellFormed_iff hD).mpr hw)
          exact .contravariant (SharedSubtype.trans hD hw₂ s₁ s₀)
  | invariant s₀ s₀' =>
      cases h₁ with
      | invariant s₁ s₁' =>
          have hw₂ : τ₂.WellFormed D Δ :=
            (s₁.wellFormed_iff hD).mp ((s₀.wellFormed_iff hD).mp hw)
          exact .invariant (SharedSubtype.trans hD hw s₀ s₁)
            (SharedSubtype.trans hD hw₂ s₁' s₀')

/-- **A single element that is a structural shared borrow at both ends.**  `some`
    only for `Subtype-SharedBorrow`; the content `SharedSubtypeV` and the composed
    lifetime constraint at the running variance.  No measure fact: a shared borrow
    holds no node and its premise recurses in `SharedSubtype.trans`, not here. -/
def SubtypeVT.descShrBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×' PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×' PLift (SharedSubtypeV D Δ Γ p τ_a τ_b)) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | shrBorrow hv hv' hge hss =>
          exact some ⟨_, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hge⟩, ⟨.covariant hss⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | shrBorrow hv hv' hge hss =>
          exact some ⟨_, _, _, _, ⟨hv'⟩, ⟨hv⟩, ⟨hge⟩, ⟨.contravariant hss⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | shrBorrow hv hv' hge hss =>
          cases h₁ with
          | shrBorrow hw hw' hge' hss' =>
              rw [hv] at hw'; rw [hv'] at hw
              injection hw' with hαa hτa
              injection hw with hβb hτb
              subst hαa; subst hτa; subst hβb; subst hτb
              exact some ⟨_, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨hge', hge⟩,
                ⟨.invariant hss hss'⟩⟩
          | _ => exact none
      | _ => exact none

/-- **A chain element that descends into a shared borrow.**  `none` unless the
    element is a `base` structural `Subtype-SharedBorrow`. -/
noncomputable def Gen.asShrBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×' PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×' PLift (SharedSubtypeV D Δ Γ p τ_a τ_b)) := by
  cases g with
  | base h => exact h.descShrBorrow?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ### The shared-borrow block — free, because the view carries no measure

`Gen.asShrBorrow?` is the one structural element view with **no** `Descends`
obligation: a shared borrow's content recurses in `SharedSubtype.trans`, not in
`compose`.  So the block branch needs nothing but the two facts
`Value.substDeclT`'s own `.shrBorrow` case already assembles — the lifetime
condition from `WfVariance-SharedBorrow`, and `WfVariance.substDeclShared` for
the content.

⚠ **The *mutable*-borrow block was recorded here as NOT closed.**  ⚠⚠ **That note
is superseded by §85, ~250 lines below in this file**, and is kept only as the
record of the obstruction's shape.  What §70.3 established is real and unchanged:
`Gen.asMutBorrow?` hands back a promise element at `p.reverse`, and a block's
`GenChain.npromoAt` charge is *polarity-split* — `Gen.npromoAt (.subst … ps) =
sumUpTo (ps i).npromoAt p`, and `SubtypeVT.npromoAt_add_reverse` says the two
polarities charge **disjoint halves** of each premise — so the promise child's
charge is not bounded by the parent's and `Descends`'s first component fails.
(⚠ `npromoAt`, not `GenChain.comp₁`: since the `DerivSkel.card` migration those
are different functions, and the obstruction is about the former.)

⚠⚠ **But the consequence once drawn from it does NOT follow, and §85 now records
why.**  `Descends`'s first component failing is only an obstruction to a consumer
that *reads* it, and **the compose-side bridge does not**:
`MLt.of_card_le_of_descends_normalised` (`SubtypeTCompose.lean:111`) binds the
first components of its `Descends`/`MLe` as `x`, `y`, `z` and **mentions none of
them in its conclusion** — the conclusion's first components come from the
separate node-card bound `hc1`.  `SubtypeTMeasure.lean:995-1006` says the same
thing from the other side.  **So the measure permits a `subst` arm here; see §85
and `Scratch/{MeasureFirstComp,MutBorrowBlkMeasure,ConsumerReroute}.lean`.**

⚠ **But that binds only a consumer that *reads* the `Descends`.**  §85 shows
there is one such consumer (`composeMutBorrow`) and one that is not
(`forgetMutBorrow`, which orders through `MLt.forget_step_card` and leaves
`_hd`/`_hn` unused), and builds `Gen.asMutBorrowBlkF?` — which **does** carry the
`subst` arm — by dropping the obligation the `F` side never reads.  So the
obstruction is the *measure* rather than the view, as recorded; what does not
follow, and what this note used to imply, is that no view can be built.
See §70 and §85 of `reports/report-nodes-gate-agent.md`. -/

/-- **A chain element that descends into a shared borrow, blocks included.** -/
noncomputable def Gen.asShrBorrowBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×' PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×' PLift (SharedSubtypeV D Δ Γ p τ_a τ_b)) := by
  cases g with
  | base h => exact h.descShrBorrow?
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | shrBorrow α₀ σ₀ =>
          refine some ⟨α₀.bind (T_d.lftArg αs), σ₀.substDecl T_d αs τs,
            α₀.bind (T_d.lftArg αs'), σ₀.substDecl T_d αs' τs',
            ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩, ⟨?_⟩, ⟨?_⟩⟩
          · obtain ⟨i, hi, hα', hle, _⟩ := hv.shrBorrow_inv
            subst hα'
            simpa only [Option.bind_some] using LftComp.of_le hle (hα i hi)
          · obtain ⟨_, _, _, _, hsh⟩ := hv.shrBorrow_inv
            exact hsh.substDeclShared hok.shape hα hτsh hok
              (Value.WellFormed.shrBorrow_iff.mp hwf) har
      | lit _ => exact none
      | var _ => exact none
      | tuple _ => exact none
      | mutBorrow _ _ _ => exact none
      | mutLoan _ _ => exact none
      | shrLoan _ _ => exact none
      | box _ => exact none
      | adt _ _ _ => exact none
      | cons _ _ _ _ _ => exact none
      | bot _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- `asShrBorrowBlk?` extends `asShrBorrow?`. -/
theorem Gen.asShrBorrowBlk?_isSome_of_asShrBorrow? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrow?.isSome = true) : g.asShrBorrowBlk?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrBorrow?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrBorrow?])
  | flip _ => exact absurd h (by simp [Gen.asShrBorrow?])
  | both _ _ => exact absurd h (by simp [Gen.asShrBorrow?])

/-- Reversing the variance of a shared comparison swaps its two sides — the
    `SharedSubtypeV` mirror of `SubtypeVT.reverseVariance`. -/
theorem SharedSubtypeV.reverseVariance {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p.reverse τ' τ := by
  cases h with
  | covariant h => exact .contravariant h
  | contravariant h => exact .covariant h
  | invariant h h' => exact .invariant h' h

/-- **A chain element that descends into a shared borrow, blocks *and* one `flip`
    included.**  ⚠ Note the lifetime of a borrow is compared at `p`, not at
    `p.reverse`, so the transport is `LftComp.of_reverse` applied the other way
    round from the loan case. -/
noncomputable def Gen.asShrBorrowF? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×' PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×' PLift (SharedSubtypeV D Δ Γ p τ_a τ_b))
  | .flip g₀ =>
      match g₀.asShrBorrowBlk? with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.1,
            ⟨LftComp.of_reverse
              (by rw [Variance.reverse_reverse]; exact w.2.2.2.2.2.2.1.down)⟩,
            ⟨w.2.2.2.2.2.2.2.down.reverseVariance⟩⟩
  | g => g.asShrBorrowBlk?

/-- **Two opposite covariant shared comparisons make an invariant one.** -/
theorem SharedSubtypeV.invariant_of_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' σ σ' : Value} (h : SharedSubtypeV D Δ Γ .covariant τ τ')
    (h' : SharedSubtypeV D Δ Γ .covariant σ σ') (e : σ = τ') (e' : σ' = τ) :
    SharedSubtypeV D Δ Γ .invariant τ τ' := by
  subst e; subst e'
  cases h with
  | covariant hh => cases h' with | covariant hh' => exact .invariant hh hh'

/-- **A chain element that descends into a shared borrow, blocks, one `flip`
    *and* one `Gen.both` included** (§71).  The cheapest of the five: the view
    carries no measure obligation at all, so only the lifetime and the shared
    comparison have to be assembled from the two halves. -/
noncomputable def Gen.asShrBorrowB? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×' PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×' PLift (SharedSubtypeV D Δ Γ p τ_a τ_b))
  | .both g₀ g₁ =>
      match g₀.asShrBorrowF?, g₁.asShrBorrowF? with
      | some w, some v => by
          have h₁ : v.1 = w.2.2.1 := by
            have h := (v.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
            rw [Value.shrBorrow.injEq] at h
            exact h.1
          have h₂ : v.2.2.1 = w.1 := by
            have h := (v.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.1.down
            rw [Value.shrBorrow.injEq] at h
            exact h.1
          have h₃ : v.2.1 = w.2.2.2.1 := by
            have h := (v.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
            rw [Value.shrBorrow.injEq] at h
            exact h.2
          have h₄ : v.2.2.2.1 = w.2.1 := by
            have h := (v.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.1.down
            rw [Value.shrBorrow.injEq] at h
            exact h.2
          exact some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            w.2.2.2.2.1, w.2.2.2.2.2.1,
            ⟨LftComp.invariant_of_cov w.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.1.down h₁ h₂⟩,
            ⟨SharedSubtypeV.invariant_of_cov w.2.2.2.2.2.2.2.down
              v.2.2.2.2.2.2.2.down h₃ h₄⟩⟩
      | _, _ => none
  | g => g.asShrBorrowF?

/-- `asShrBorrowB?` claims whatever `asShrBorrowF?` claims. -/
theorem Gen.asShrBorrowB?_isSome_of_F {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrowF?.isSome = true) : g.asShrBorrowB?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ =>
      exact absurd h (by simp [Gen.asShrBorrowF?, Gen.asShrBorrowBlk?])

/-- `asShrBorrowF?` claims whatever `asShrBorrowBlk?` claims. -/
theorem Gen.asShrBorrowF?_isSome_of_blk {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrowBlk?.isSome = true) : g.asShrBorrowF?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip _ => exact absurd h (by simp [Gen.asShrBorrowBlk?])

/-- Two-way injectivity of `Value.shrBorrow`, as a single application — the
    `shrBorrow` analogue of `Value.mutBorrow_inj3`. -/
theorem Value.shrBorrow_inj2 {α β : Option Lifetime} {a b : Value}
    (h : Value.shrBorrow α a = Value.shrBorrow β b) : α = β ∧ a = b := by
  injection h with h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Moving a shared subtyping along an equation of its left value, without a
    `subst` in the view's body. -/
theorem SharedSubtypeV.castLeftV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y : Value} (h : x = x')
    (s : SharedSubtypeV D Δ Γ p x' y) : SharedSubtypeV D Δ Γ p x y := by
  subst h; exact s

/-- …and the same for well-formedness. -/
theorem Value.wellFormed_of_eq {D : DeclCtx} {Δ : TyVarCtx} {x x' : Value}
    (h : x = x') (hw : x.WellFormed D Δ) : x'.WellFormed D Δ := by
  subst h; exact hw

/-- **Descending a chain of structural shared borrows.**  `none` when any element
    is not a structural `Subtype-SharedBorrow`; otherwise the endpoint shapes, the
    composed lifetime, and a **closure** that, given `D` and the left value
    well-formed, folds `SharedSubtype.trans` across the chain to the endpoint
    `SharedSubtypeV`.  No measure fact — the shared-borrow content never recurses
    into `compose`. -/
noncomputable def GenChain.asShrBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_a : Value) ×' (β : Option Lifetime) ×'
      (τ_b : Value) ×' PLift (a = .shrBorrow α τ_a) ×' PLift (b = .shrBorrow β τ_b) ×'
      PLift (LftComp Γ p α β) ×'
      (D.WellFormed → τ_a.WellFormed D Δ → SharedSubtypeV D Δ Γ p τ_a τ_b))
  | _, _, .single g =>
      match g.asShrBorrowB? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, fun _ _ => w.2.2.2.2.2.2.2.down⟩
  | _, _, .cons g c =>
      match g.asShrBorrowB?, c.asShrBorrow? with
      | some w, some v => by
          have hm := Value.shrBorrow_inj2
            (w.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, v.2.2.1, v.2.2.2.1, w.2.2.2.2.1,
            v.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.1.down⟩,
            fun hD hw =>
              SharedSubtypeV.transV hD hw w.2.2.2.2.2.2.2.down
                (SharedSubtypeV.castLeftV hm.2
                  (v.2.2.2.2.2.2.2 hD (Value.wellFormed_of_eq hm.2
                    ((w.2.2.2.2.2.2.2.down.wellFormed_iff hD).mp hw))))⟩
      | _, _ => none


/-! ## The last-element loan-introduction cases — `Subtype-MutableLoan-Same`
    and `Subtype-SharedLoan-Right`

    Unlike the structural descents above (which peel a loan off *every* element),
    these reach the chain's **last** element only — the one that *introduces* a
    loan on the right — and rebuild the front of the chain unchanged.  They are
    written as a `cons`-recursion (`.single` handles the last element, `.cons g t`
    recurses into `t` and cons `g` back on) so **no `snoc` is needed**: the
    front elements are naturally re-prepended as the recursion unwinds.

    Covariant only.  The loan is introduced on the right, so a covariant chain
    reads the last element as a plain `Subtype-…-Same`/`-Right`; at
    `contravariant`/`invariant` the last element reclassifies to an elimination
    (a different rule, sometimes forget-back-gated), which these views answer
    with `none`. -/

/-- Extending a chain's front by `cons g` preserves a `Descends` on the tail. -/
theorem Descends.consChain {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b b' : Value} (g : Gen D Δ Γ p a m)
    {c' : GenChain D Δ Γ p m b'} {t : GenChain D Δ Γ p m b}
    (h : Descends c'.measure t.measure) :
    Descends (GenChain.cons g c').measure (GenChain.cons g t).measure := by
  simp only [GenChain.measure_cons]
  simp only [Descends, GenChain.measure] at h ⊢
  omega

/-- **The chain ends in a mutable loan on the right, at any variance.**  The
    reconstruction is a **builder closure** `{x} → SubtypeVT p x τ' →
    SubtypeVT p x b` that absorbs the variance-specific reading: at `covariant`
    the last element is a `Subtype-MutableLoan-Same` introduction; at
    `contravariant` it reads as a `Subtype-MutableLoan-Dead-Left` *elimination*
    of the reversed derivation; at `invariant` it needs both.  All three are
    pure-`GC` (no `ForgettableT`).  `none` when the last element is not one of
    these (e.g. `Subtype-MutableLoan-Right`, which is forget-back-gated). -/
def SubtypeVT.descMutLoanSame? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { h' : SubtypeVT D Δ Γ p a τ' //
        h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes = h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutLoanSame hv hv' hin =>
          subst hv
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds rfl hv'.symm
              (.covariant (.mutLoanSame rfl rfl hh.out_cov))).1,
            ⟨hv'⟩,
            ⟨.covariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutLoanDeadLeft hv hv' hdead hin =>
          subst hv'
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds rfl hv.symm
              (.contravariant (.mutLoanDeadLeft rfl rfl hdead hh.out_contra))).1,
            ⟨hv⟩,
            ⟨.contravariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | mutLoanSame hv0 hv0' hin0 =>
          cases h₁ with
          | mutLoanDeadLeft hv1 hv1' hdead hin1 =>
              subst hv0
              subst hv1'
              rw [hv0'] at hv1
              injection hv1 with hαβ hττ
              subst hαβ; subst hττ
              exact some ⟨_, _,
                fun {x} hh => (SubtypeVT.castEnds rfl hv0'.symm
                  (.invariant (.mutLoanSame rfl rfl hh.out_inv.1)
                    (.mutLoanDeadLeft rfl rfl hdead hh.out_inv.2))).1,
                ⟨hv0'⟩,
                ⟨.invariant hin0 hin1,
                  by simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega,
                  by simp only [SubtypeVT.size, SubtypeT.size]; omega,
                  by simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes, SubtypeT.skel,
                    DerivSkel.nodes_ordinary .mutLoanSame rfl,
                    DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons,
                    List.map_nil, List.flatten_cons, List.flatten_nil,
                    List.append_nil]⟩⟩
          | _ => exact none
      | _ => exact none

/-- **The chain ends in a shared loan on the right, at any variance.**  Mirror of
    `descMutLoanSame?` over `Subtype-SharedLoan-Right` / `-Dead-Left`.  Shared
    loans have **no** forget-back-gated introduction, so all three variances are
    pure-`GC`. -/
def SubtypeVT.descShrLoanRight? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { h' : SubtypeVT D Δ Γ p a τ' //
        h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes = h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | shrLoanRight hv hv' hin =>
          subst hv
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds rfl hv'.symm
              (.covariant (.shrLoanRight rfl rfl hh.out_cov))).1,
            ⟨hv'⟩,
            ⟨.covariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | shrLoanDeadLeft hv hv' hdead hin =>
          subst hv'
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds rfl hv.symm
              (.contravariant (.shrLoanDeadLeft rfl rfl hdead hh.out_contra))).1,
            ⟨hv⟩,
            ⟨.contravariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | shrLoanRight hv0 hv0' hin0 =>
          cases h₁ with
          | shrLoanDeadLeft hv1 hv1' hdead hin1 =>
              subst hv0
              subst hv1'
              rw [hv0'] at hv1
              injection hv1 with hαβ hττ
              subst hαβ; subst hττ
              exact some ⟨_, _,
                fun {x} hh => (SubtypeVT.castEnds rfl hv0'.symm
                  (.invariant (.shrLoanRight rfl rfl hh.out_inv.1)
                    (.shrLoanDeadLeft rfl rfl hdead hh.out_inv.2))).1,
                ⟨hv0'⟩,
                ⟨.invariant hin0 hin1,
                  by simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega,
                  by simp only [SubtypeVT.size, SubtypeT.size]; omega,
                  by simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes, SubtypeT.skel,
                    DerivSkel.nodes_ordinary .shrLoanRight rfl,
                    DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons,
                    List.map_nil, List.flatten_cons, List.flatten_nil,
                    List.append_nil]⟩⟩
          | _ => exact none
      | _ => exact none

/-- The last element of a chain, viewed as a mutable-loan introduction. -/
noncomputable def Gen.asMutLoanSameLast? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { g' : Gen D Δ Γ p a τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descMutLoanSame?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .base w.2.2.2.2.1, by
          refine ⟨?_, ?_⟩
          · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
              Descends]
            exact ⟨w.2.2.2.2.2.1, Nat.le_refl _,
              Nat.le_of_lt w.2.2.2.2.2.2.1, Or.inr w.2.2.2.2.2.2.1⟩
          · simp only [Gen.nodes, w.2.2.2.2.2.2.2]
            exact List.Sublist.refl _⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- The last element of a chain, viewed as a shared-loan introduction. -/
noncomputable def Gen.asShrLoanRightLast? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { g' : Gen D Δ Γ p a τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descShrLoanRight?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .base w.2.2.2.2.1, by
          refine ⟨?_, ?_⟩
          · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
              Descends]
            exact ⟨w.2.2.2.2.2.1, Nat.le_refl _,
              Nat.le_of_lt w.2.2.2.2.2.2.1, Or.inr w.2.2.2.2.2.2.1⟩
          · simp only [Gen.nodes, w.2.2.2.2.2.2.2]
            exact List.Sublist.refl _⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The end-read certificate on a covariant `[intro, block]` pair** (§64-style, term-mode).
    The child chain `cons g_prem (single content)` is a syntactic term, so it is `rfl`-projectable and
    `Reachable.mutLoanSame` covers it once this is folded into `asMutLoanSame?`. -/
noncomputable def GenChain.endReadCert2 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α_g : Option Lifetime} {τg : Value}
    (g : Gen D Δ Γ .covariant a m) (g_prem : Gen D Δ Γ .covariant a τg)
    (hgm : m = .mutLoan α_g τg)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    {α_b β : Option Lifetime} {τ τ' : Value}
    (blk : Gen D Δ Γ .covariant m b) (content : Gen D Δ Γ .covariant τ τ')
    (hbm : m = .mutLoan α_b τ) (hbb : b = .mutLoan β τ')
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes) :
    ((α : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan α τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  have hτ : τ = τg := by rw [hgm] at hbm; injection hbm with _ h; exact h.symm
  ⟨β, τ',
    fun {x} hh => (SubtypeVT.castEnds rfl hbb.symm
      (.covariant (.mutLoanSame rfl rfl hh.out_cov))).1,
    ⟨hbb⟩,
    ⟨GenChain.cons g_prem (GenChain.single (hτ ▸ content)),
      by simp only [GenChain.measure_cons, GenChain.measure_single]
         exact Descends.add hg_desc (by cases hτ; exact hb_desc),
      by simp only [GenChain.nodes]
         exact append_sublist_append hg_nodes (by cases hτ; exact hb_nodes)⟩⟩

/-! ### §L1 — the end-read arm at **contravariant** and **invariant** (laneLoan)

⭐⭐ `GenChain.endReadArm?` was covariant-only, and the reason was **one missing
premise**, not a missing view: the re-attachment closure must rebuild the loan at
the pair's far end, and

* at `covariant` that is `Subtype-MutableLoan-Same`, an **introduction**, whose
  only premise is the child — **free**;
* at `contravariant`/`invariant` it is `Subtype-MutableLoan-Dead-Left`, an
  **elimination**, which additionally needs `LftDead Γ α` — and a `subst` block
  over a declared `.mutLoan α₀ σ₀` supplies **no `LftDead` at all**.

⭐⭐⭐ **But the pair supplies it.** The loan *element* carries `LftDead` for the
shared midpoint's binder; the *block* carries `LftComp Γ p.reverse` between its
two binders; and `LftDead.leDead` transports deadness along a `LftLe`.  At
`contravariant` `LftComp Γ .covariant α β` **is** `LftLe Γ β α`, and at
`invariant` `LftComp Γ .invariant` is `LftEq`, which gives both directions.  The
two conjuncts land the right way round in both cases.

⚠ The `LftDead` is **hidden inside** `descMutLoanSame?`'s builder closure, so the
two `…DeadBinderR?` views below expose exactly that one premise and nothing else.
They are **new declarations, not widenings**, following this file's own `…Blk?`
convention: the shipped views are the subject of recorded negative facts and
those facts stay literally true this way. -/

/-- The **right** endpoint is a mutable loan whose binder is known dead.
    Contravariant reads `Subtype-MutableLoan-Dead-Left` on the reversed
    derivation; invariant reads it in the backward half.  ⛔ `none` at covariant,
    where a right loan is a `-Same` introduction and carries no `LftDead` —
    which is exactly why the covariant arm needs none. -/
def SubtypeVT.mutLoanDeadBinderR? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .mutLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases h with
  | covariant _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none
  | invariant _ h₁ =>
      cases h₁ with
      | mutLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none

/-- Shared mirror of `SubtypeVT.mutLoanDeadBinderR?`. -/
def SubtypeVT.shrLoanDeadBinderR? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .shrLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases h with
  | covariant _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | shrLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none
  | invariant _ h₁ =>
      cases h₁ with
      | shrLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none

/-- Element-level lift of `SubtypeVT.mutLoanDeadBinderR?`.  `base` only: a
    `subst` block is precisely the thing with no `LftDead` to report, which is
    the whole point of the arm below. -/
noncomputable def Gen.mutLoanDeadBinderR? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .mutLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases g with
  | base h => exact SubtypeVT.mutLoanDeadBinderR? h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- Element-level lift of `SubtypeVT.shrLoanDeadBinderR?`. -/
noncomputable def Gen.shrLoanDeadBinderR? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .shrLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases g with
  | base h => exact SubtypeVT.shrLoanDeadBinderR? h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- ⭐⭐ **The deadness view fires wherever the end-read loan view does**, at every
    polarity but `covariant`.  ⚠ This is what keeps the con/inv arms exactly as
    wide as the shipped covariant one: the extra scrutinee is **implied**, not an
    extra gate.  ⭐ And the single exception is precisely the polarity where the
    re-attachment is an introduction and no deadness is needed — the same
    intro/elim duality, read twice. -/
theorem Gen.mutLoanDeadBinderR?_isSome_of_last {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p ≠ .covariant) (h : g.asMutLoanSameLast?.isSome = true) :
    (Gen.mutLoanDeadBinderR? g).isSome = true := by
  cases g with
  | base h₀ =>
      cases h₀ with
      | covariant _ => exact absurd rfl hp
      | contravariant h₁ =>
          cases h₁ with
          | mutLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asMutLoanSameLast?,
              SubtypeVT.descMutLoanSame?])
      | invariant h₀ h₁ =>
          cases h₁ with
          | mutLoanDeadLeft _ _ _ _ => rfl
          | _ =>
              cases h₀ with
              | mutLoanSame _ _ _ =>
                  exact absurd h (by simp [Gen.asMutLoanSameLast?,
                    SubtypeVT.descMutLoanSame?])
              | _ => exact absurd h (by simp [Gen.asMutLoanSameLast?,
                  SubtypeVT.descMutLoanSame?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanSameLast?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanSameLast?])
  | flip _ => exact absurd h (by simp [Gen.asMutLoanSameLast?])
  | both _ _ => exact absurd h (by simp [Gen.asMutLoanSameLast?])

/-- Shared mirror of `Gen.mutLoanDeadBinderR?_isSome_of_last`. -/
theorem Gen.shrLoanDeadBinderR?_isSome_of_last {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p ≠ .covariant) (h : g.asShrLoanRightLast?.isSome = true) :
    (Gen.shrLoanDeadBinderR? g).isSome = true := by
  cases g with
  | base h₀ =>
      cases h₀ with
      | covariant _ => exact absurd rfl hp
      | contravariant h₁ =>
          cases h₁ with
          | shrLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asShrLoanRightLast?,
              SubtypeVT.descShrLoanRight?])
      | invariant h₀ h₁ =>
          cases h₁ with
          | shrLoanDeadLeft _ _ _ _ => rfl
          | _ =>
              cases h₀ with
              | shrLoanRight _ _ _ =>
                  exact absurd h (by simp [Gen.asShrLoanRightLast?,
                    SubtypeVT.descShrLoanRight?])
              | _ => exact absurd h (by simp [Gen.asShrLoanRightLast?,
                  SubtypeVT.descShrLoanRight?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoanRightLast?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoanRightLast?])
  | flip _ => exact absurd h (by simp [Gen.asShrLoanRightLast?])
  | both _ _ => exact absurd h (by simp [Gen.asShrLoanRightLast?])

/-- **The end-read certificate, polarity- and loan-constructor-generic.**
    `GenChain.endReadCert2` hard-codes `covariant` **in its type**, so it cannot
    be reused at the other two polarities; this is the same term with the
    polarity and the re-attachment closure `mk` abstracted out.  `mk` is the only
    polarity-dependent part and it is exactly where the `LftDead` obligation
    lives. -/
noncomputable def GenChain.endReadCert2G {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} {L : Option Lifetime → Value → Value}
    {β : Option Lifetime} {τ_c τ_b τg : Value}
    (g : Gen D Δ Γ p a m) (g_prem : Gen D Δ Γ p a τg)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    (blk : Gen D Δ Γ p m b) (content : Gen D Δ Γ p τ_c τ_b)
    (hτ : τ_c = τg) (hbb : b = L β τ_b)
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes)
    (mk : {x : Value} → SubtypeVT D Δ Γ p x τ_b → SubtypeVT D Δ Γ p x b) :
    ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = L α τ) ×'
      { c' : GenChain D Δ Γ p a τ //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  ⟨β, τ_b, mk, ⟨hbb⟩,
    ⟨GenChain.cons g_prem (GenChain.single (hτ ▸ content)),
      by simp only [GenChain.measure_cons, GenChain.measure_single]
         exact Descends.add hg_desc (by cases hτ; exact hb_desc),
      by simp only [GenChain.nodes]
         exact append_sublist_append hg_nodes (by cases hτ; exact hb_nodes)⟩⟩

/-- **The trailing-block end-read arm, contravariant, mutable** (laneLoan L1).
    The `LftDead` the block cannot supply is transported forward from the element
    across the block's own `LftComp`:
    `LftComp Γ .contravariant.reverse α β` is `LftGe Γ α β`, i.e. `β ≤ α`. -/
noncomputable def GenChain.endReadArmCon? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (blk : Gen D Δ Γ .contravariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .contravariant x τ' →
        SubtypeVT D Δ Γ .contravariant x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ .contravariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asMutLoanSameLast?, Gen.mutLoanDeadBinderR? g, blk.asMutLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.1
      have hle : LftLe Γ w.2.2.1 w.1 := w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) hle
      some (GenChain.endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.contravariant (.mutLoanDeadLeft rfl rfl hdead hh.out_contra))).1))
  | _, _, _ => none

/-- **The trailing-block end-read arm, invariant, mutable** (laneLoan L1).
    `LftComp Γ .invariant.reverse` is `LftEq`, so the transport is available in
    either direction; the re-attachment is an introduction forwards and an
    elimination backwards, and only the second wants the `LftDead`. -/
noncomputable def GenChain.endReadArmInv? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (g : Gen D Δ Γ .invariant a m)
    (blk : Gen D Δ Γ .invariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .invariant x τ' →
        SubtypeVT D Δ Γ .invariant x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ .invariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asMutLoanSameLast?, Gen.mutLoanDeadBinderR? g, blk.asMutLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.1
      have heq : LftLe Γ w.1 w.2.2.1 ∧ LftLe Γ w.2.2.1 w.1 :=
        w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) heq.2
      some (GenChain.endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.invariant (.mutLoanSame rfl rfl hh.out_inv.1)
            (.mutLoanDeadLeft rfl rfl hdead hh.out_inv.2))).1))
  | _, _, _ => none

/-- **The trailing-block end-read arm, contravariant, shared** (laneLoan L1). -/
noncomputable def GenChain.shrEndReadArmCon? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (blk : Gen D Δ Γ .contravariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .contravariant x τ' →
        SubtypeVT D Δ Γ .contravariant x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { c' : GenChain D Δ Γ .contravariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asShrLoanRightLast?, Gen.shrLoanDeadBinderR? g, blk.asShrLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.1
      have hle : LftLe Γ w.2.2.1 w.1 := w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) hle
      some (GenChain.endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.contravariant (.shrLoanDeadLeft rfl rfl hdead hh.out_contra))).1))
  | _, _, _ => none

/-- **The trailing-block end-read arm, invariant, shared** (laneLoan L1). -/
noncomputable def GenChain.shrEndReadArmInv? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (g : Gen D Δ Γ .invariant a m)
    (blk : Gen D Δ Γ .invariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .invariant x τ' →
        SubtypeVT D Δ Γ .invariant x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { c' : GenChain D Δ Γ .invariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asShrLoanRightLast?, Gen.shrLoanDeadBinderR? g, blk.asShrLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.1
      have heq : LftLe Γ w.1 w.2.2.1 ∧ LftLe Γ w.2.2.1 w.1 :=
        w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) heq.2
      some (GenChain.endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.invariant (.shrLoanRight rfl rfl hh.out_inv.1)
            (.shrLoanDeadLeft rfl rfl hdead hh.out_inv.2))).1))
  | _, _, _ => none

/-- **The trailing-block end-read arm.**  Reads a `Subtype-MutableLoan-Same`
    introduction that sits **one step behind a trailing mutable-loan block**: on
    the two-element run `[g, blk]` with `g` an introduction and `blk` a block over
    a `.mutLoan` declared type, the loan is read off the *block's* right end and
    the content chain is `cons g_prem (single content)`.

    ⭐⭐ **All three variances** (laneLoan L1).  ⛔ This docstring previously read
    *"`Subtype-MutableLoan-Same` is a covariant rule, and at the other two
    variances `Gen.asMutLoanSameLast?` is `none` anyway, so declining there loses
    nothing."*  **That reason was false**: `Gen.asMutLoanSameLast?` is
    `{p : Variance}`-generic and `SubtypeVT.descMutLoanSame?` has full
    `contravariant` and `invariant` arms, reading `Subtype-MutableLoan-Dead-Left`
    there.  ⭐ What actually blocked the other two variances was a **missing
    premise**: the re-attachment is an *elimination* at `contravariant`/`invariant`
    and so needs `LftDead Γ α`, which a block does not carry.  `endReadArmCon?` /
    `endReadArmInv?` recover it from the *element* and transport it across the
    block's own `LftComp` (see §L1).

    ⚠ The return type is **literally** `GenChain.asMutLoanSame?`'s payload
    instantiated at the chain `GenChain.cons g (GenChain.single blk)`; that is what
    makes folding this into that view type-preserving, so
    `GenChain.Reachable.mutLoanSame` and `composeMutLoanSame` need no edit at all. -/
noncomputable def GenChain.endReadArm? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ p a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match p, g, blk with
  | .covariant, g, blk =>
      match g.asMutLoanSameLast?, blk.asMutLoanBlk? with
      | some wg, some wb =>
          some (GenChain.endReadCert2 g wg.2.2.2.2.1 wg.2.2.2.1.down
            wg.2.2.2.2.2.1 wg.2.2.2.2.2.2
            blk wb.2.2.2.2.2.2.2.1 wb.2.2.2.2.1.down wb.2.2.2.2.2.1.down
            wb.2.2.2.2.2.2.2.2.1 wb.2.2.2.2.2.2.2.2.2)
      | _, _ => none
  -- ⭐⭐ laneLoan L1: the two polarities this arm used to decline outright.
  | .contravariant, g, blk => GenChain.endReadArmCon? g blk
  | .invariant, g, blk => GenChain.endReadArmInv? g blk

/-- **The whole chain ends in a mutable-loan introduction.**  Reaches the last
    element via a `cons`-recursion, keeping the front unchanged; returns the
    content chain `a → τ'`, the covariance witness, `b = mutLoan α τ'`, and the
    measure/nodes bounds that order the recursion.

    ⚠ The `cons` case has a **second alternative** (the §64 move, mirroring
    `GenChain.asMutLoanRight?`): when the tail is not itself an introduction but is
    a single mutable-loan *block* and the head *is* the introduction, the loan is
    read off the block's right end by `GenChain.endReadArm?`.  This is the
    `Hendread` serve — the stranded-intro fall-through shape `[…, intro, block]`.
    The view's **type is unchanged**, so `GenChain.Reachable.mutLoanSame` and
    `composeMutLoanSame` need no edit: the new child is reachable by the very same
    constructor, read out of the very same view. -/
noncomputable def GenChain.asMutLoanSame? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ p a τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asMutLoanSameLast? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | _, _, .cons g t =>
      match t.asMutLoanSame? with
      | none =>
          match t with
          | .single blk => GenChain.endReadArm? g blk
          | .cons _ _ => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .cons g w.2.2.2.2.1,
            Descends.consChain g w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append (List.Sublist.refl _)
                 w.2.2.2.2.2.2⟩

/-! ### Reduction lemmas for the folded end-read arm

The `cons`-`none` alternative above promoted the chain's **second-to-last** element from irrelevant to
a scrutinee: before the fold, `asMutLoanSame? c = none` depended on the LAST element alone, so a site
could carry a wholly symbolic front and still be `rfl`.  It cannot any more — `GenChain.endReadArm?`
whnf's `p`, then `g.asMutLoanSameLast?`, then `blk.asMutLoanBlk?`, in that order.

⚠ **Updated by laneRepair after the laneLoan §L1 landing.**  This note used to list a third
reduction lemma, `endReadArm?_eq_none_of_ne_cov`, on the strength of the arm being covariant-only.
§L1 gave the arm real `contravariant` and `invariant` cases, so that lemma became **false** and was
deleted; see the obituary below it.  What survives is that the two *view* lemmas are now
**polarity-uniform**: `endReadArmCon?` / `endReadArmInv?` scrutinise the same head and block views as
the covariant case, so `_of_head` and `_of_blk` each decide all three polarities on their own.

The lemmas below are the intended way to state and repair a `= none` fact about a two-element
run.  Prefer them to re-deriving the reduction at each site: they are stable under further changes to
the arm, and they separate the two dispositions cleanly —

* `endReadArm?_eq_none_of_head` / `_of_blk` — the claim is **still true**, only the
  reduction is stuck; discharge it from what the site knows about the head or the block.
  ⛔ **Variance alone is no longer a reason to decline** — that is exactly what §L1 removed;
* `asMutLoanSame?_cons_single_isSome_of_arm` + `endReadArm?_isSome` — the claim is **now false**,
  because the run really is `[introduction, trailing mutable-loan block]` and the view fires on it.
-/

/-- The end-read arm declines when the head is not a mutable-loan introduction.
    ⭐ **Survived the §L1 landing unnarrowed.**  The con/inv arms read the *same* head view as
    the covariant one — `g.asMutLoanSameLast?` is their first scrutinee too — so this hypothesis
    still decides all three polarities.  Only the reduction changed: the two non-covariant
    branches used to be `rfl` and now have to name `endReadArmCon?` / `endReadArmInv?`. -/
theorem GenChain.endReadArm?_eq_none_of_head {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (h : g.asMutLoanSameLast? = none) : GenChain.endReadArm? g blk = none := by
  cases p with
  | covariant => simp only [GenChain.endReadArm?, h]
  | contravariant => simp only [GenChain.endReadArm?, GenChain.endReadArmCon?, h]
  | invariant => simp only [GenChain.endReadArm?, GenChain.endReadArmInv?, h]

/-- The end-read arm declines when the trailing element is not a mutable-loan block.
    ⭐ This is the reason `LoanGap.cG` survives the fold and `LoanGap.cH` does not: `cG`'s trailing
    element is a `Subtype-MutableLoan-Dead-Left` *elimination*, whose `asMutLoanBlk?` is `none`. -/
theorem GenChain.endReadArm?_eq_none_of_blk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (h : blk.asMutLoanBlk? = none) : GenChain.endReadArm? g blk = none := by
  cases p with
  | covariant =>
      simp only [GenChain.endReadArm?, h]
      cases g.asMutLoanSameLast? with
      | none => rfl
      | some wg => rfl
  | contravariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmCon?, h]
      cases g.asMutLoanSameLast? <;> cases Gen.mutLoanDeadBinderR? g <;> rfl
  | invariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmInv?, h]
      cases g.asMutLoanSameLast? <;> cases Gen.mutLoanDeadBinderR? g <;> rfl

/-! ⚰️ **OBITUARY — `GenChain.endReadArm?_eq_none_of_ne_cov` (retired by laneRepair).**

It read, verbatim:

```lean
/-- The end-read arm is covariant-only, exactly as `Gen.mutLoanRightShift?` is. -/
theorem GenChain.endReadArm?_eq_none_of_ne_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (h : p ≠ .covariant) : GenChain.endReadArm? g blk = none := by
  cases p with
  | covariant => exact absurd rfl h
  | contravariant => rfl
  | invariant => rfl
```

⛔ **It was true until the laneLoan §L1 landing, and is now FALSE** — not narrowed, contradicted.
`GenChain.endReadArm?` no longer declines outright at `.contravariant` / `.invariant`; it
dispatches to `GenChain.endReadArmCon?` / `GenChain.endReadArmInv?`, which return `some` on any
run whose head is a mutable-loan introduction and whose trailing element is a mutable-loan block.

⭐ **There is no narrowing rescue, which is why this is a deletion and not an added hypothesis.**
The con/inv arms carry one extra scrutinee, `Gen.mutLoanDeadBinderR? g`, but
`Gen.mutLoanDeadBinderR?_isSome_of_last` proves it fires *whenever* `Gen.asMutLoanSameLast?`
does at `p ≠ .covariant` — the arms are **exactly as wide** as the covariant one.  So the only
hypotheses that could restore `= none` are the two that force a head/block scrutinee to `none`,
and those lemmas already exist above under their honest names.

⭐ **Replaced by**: `GenChain.endReadArm?_eq_none_of_head` and
`GenChain.endReadArm?_eq_none_of_blk`, both of which now discharge *all three* polarities from
the head view resp. the block view alone.  A site that used to reach for `_of_ne_cov` must now
say *which* view declines; if neither does, the arm genuinely fires and the site's `= none`
claim is itself false.

⚠ It had **no consumers** anywhere in the tree at the time of retirement (`grep -rn` over every
`.lean` under `lean/`, including every `#print axioms` audit block — channel 3 clean). -/

/-- **The two-element `= none` law.**  Both premises are now needed: the trailing element must not be
    an introduction (as before the fold) *and* the end-read arm must decline (new). -/
theorem GenChain.asMutLoanSame?_cons_single_eq_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (blk : Gen D Δ Γ p m b) (hlast : blk.asMutLoanSameLast? = none)
    (harm : GenChain.endReadArm? g blk = none) :
    (GenChain.cons g (GenChain.single blk)).asMutLoanSame? = none := by
  simp only [GenChain.asMutLoanSame?, hlast, harm]

/-- **Peeling a front element is unconditional.**  The end-read arm only ever fires on the chain's
    last two elements, so a `= none` fact about a length-`≥ 2` tail lifts to the whole chain. -/
theorem GenChain.asMutLoanSame?_cons_cons_eq_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m m' b : Value} (g : Gen D Δ Γ p a m)
    (g' : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (ht : (GenChain.cons g' t).asMutLoanSame? = none) :
    (GenChain.cons g (GenChain.cons g' t)).asMutLoanSame? = none := by
  conv_lhs => rw [GenChain.asMutLoanSame?]
  rw [ht]

/-- **The end-read arm fires** on a covariant `[introduction, mutable-loan block]` run. -/
theorem GenChain.endReadArm?_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (g : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true) (hb : blk.asMutLoanBlk?.isSome = true) :
    (GenChain.endReadArm? g blk).isSome = true := by
  simp only [GenChain.endReadArm?]
  cases hgv : g.asMutLoanSameLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some wg =>
      cases hbv : blk.asMutLoanBlk? with
      | none => rw [hbv] at hb; exact absurd hb (by simp)
      | some wb => simp

/-- **The view fires whenever the arm does.**  Used to restate the `= none` facts that the fold made
    false: a chain whose last two elements are an introduction and a trailing mutable-loan block is
    now covered, whatever the trailing element's own introduction view says. -/
theorem GenChain.asMutLoanSame?_cons_single_isSome_of_arm {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (blk : Gen D Δ Γ p m b) (harm : (GenChain.endReadArm? g blk).isSome = true) :
    ((GenChain.cons g (GenChain.single blk)).asMutLoanSame?).isSome = true := by
  simp only [GenChain.asMutLoanSame?]
  split
  · exact harm
  · rfl

/-- **Firing is inherited by every front extension.**  The `cons` arm keeps the tail's answer
    whenever the tail has one, so a chain that fires anywhere in its suffix fires. -/
theorem GenChain.asMutLoanSame?_cons_isSome_of_tail {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (ht : (t.asMutLoanSame?).isSome = true) :
    ((GenChain.cons g t).asMutLoanSame?).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  simp only [GenChain.asMutLoanSame?, hw, Option.isSome_some]

/-- **The end-read certificate on a covariant `[intro, shared-loan block]` pair** — the exact
    mirror of `GenChain.endReadCert2` over `Subtype-SharedLoan-Right`.

    ⚠ It cannot reuse `endReadCert2`: that one's return type pins `b = .mutLoan α τ''`, so the
    shared payload is a genuinely different type and the certificate must be mirrored, not shared. -/
noncomputable def GenChain.shrEndReadCert2 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α_g : Option Lifetime} {τg : Value}
    (g : Gen D Δ Γ .covariant a m) (g_prem : Gen D Δ Γ .covariant a τg)
    (hgm : m = .shrLoan α_g τg)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    {α_b β : Option Lifetime} {τ τ' : Value}
    (blk : Gen D Δ Γ .covariant m b) (content : Gen D Δ Γ .covariant τ τ')
    (hbm : m = .shrLoan α_b τ) (hbb : b = .shrLoan β τ')
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes) :
    ((α : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .shrLoan α τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  have hτ : τ = τg := by rw [hgm] at hbm; injection hbm with _ h; exact h.symm
  ⟨β, τ',
    fun {x} hh => (SubtypeVT.castEnds rfl hbb.symm
      (.covariant (.shrLoanRight rfl rfl hh.out_cov))).1,
    ⟨hbb⟩,
    ⟨GenChain.cons g_prem (GenChain.single (hτ ▸ content)),
      by simp only [GenChain.measure_cons, GenChain.measure_single]
         exact Descends.add hg_desc (by cases hτ; exact hb_desc),
      by simp only [GenChain.nodes]
         exact append_sublist_append hg_nodes (by cases hτ; exact hb_nodes)⟩⟩

/-- **The trailing-block end-read arm, shared half.**  Mirror of `GenChain.endReadArm?` over
    `Subtype-SharedLoan-Right` and `Gen.asShrLoanBlk?`.

    ⚠ The return type is **literally** `GenChain.asShrLoanRight?`'s payload instantiated at
    `GenChain.cons g (GenChain.single blk)`, so folding it into that view is type-preserving and
    `GenChain.Reachable.shrLoanRight`, `composeShrLoanRight` and `ViewFires` disjunct 10 need no
    edit — the same argument that made R1 safe on the mutable half. -/
noncomputable def GenChain.shrEndReadArm? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { c' : GenChain D Δ Γ p a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match p, g, blk with
  | .covariant, g, blk =>
      match g.asShrLoanRightLast?, blk.asShrLoanBlk? with
      | some wg, some wb =>
          some (GenChain.shrEndReadCert2 g wg.2.2.2.2.1 wg.2.2.2.1.down
            wg.2.2.2.2.2.1 wg.2.2.2.2.2.2
            blk wb.2.2.2.2.2.2.2.1 wb.2.2.2.2.1.down wb.2.2.2.2.2.1.down
            wb.2.2.2.2.2.2.2.2.1 wb.2.2.2.2.2.2.2.2.2)
      | _, _ => none
  -- ⭐⭐ laneLoan L1: the two polarities this arm used to decline outright.
  | .contravariant, g, blk => GenChain.shrEndReadArmCon? g blk
  | .invariant, g, blk => GenChain.shrEndReadArmInv? g blk

/-- **The whole chain ends in a shared-loan introduction.**  Mirror of
    `asMutLoanSame?` over `Subtype-SharedLoan-Right`.

    ⚠ The `cons` case carries the **same second alternative** as `asMutLoanSame?` (R1): when the
    tail is not itself an introduction but is a single shared-loan *block* and the head *is* the
    introduction, the loan is read off the block's right end by `GenChain.shrEndReadArm?`. -/
noncomputable def GenChain.asShrLoanRight? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ' → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { c' : GenChain D Δ Γ p a τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asShrLoanRightLast? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | _, _, .cons g t =>
      match t.asShrLoanRight? with
      | none =>
          match t with
          | .single blk => GenChain.shrEndReadArm? g blk
          | .cons _ _ => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .cons g w.2.2.2.2.1,
            Descends.consChain g w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append (List.Sublist.refl _)
                 w.2.2.2.2.2.2⟩

/-! ### Reduction lemmas for the folded shared end-read arm

⭐ **Landed WITH the arm.**  When R1 folded the mutable half these did not exist and every downstream
site re-derived the reduction across three rounds (report §92–§99); here the repair is a one-liner
from the start.

The §92.1 law transfers verbatim with `.mutLoan → .shrLoan`: the fold promotes the chain's
**second-to-last** element from irrelevant to a scrutinee, so
`(cons g (single blk)).asShrLoanRight? = none` now requires `blk.asShrLoanRightLast? = none` **and**
`¬(g.asShrLoanRightLast?.isSome ∧ blk.asShrLoanBlk?.isSome)`.

⚠ **Updated by laneRepair.**  That second conjunct used to carry a `p = .covariant` guard.  The
laneLoan §L1 landing dropped it: `shrEndReadArmCon?` / `shrEndReadArmInv?` serve the other two
polarities on exactly the same firing set (`Gen.shrLoanDeadBinderR?_isSome_of_last`), so variance no
longer narrows the arm and `shrEndReadArm?_eq_none_of_ne_cov` was deleted as false. -/

/-- The shared end-read arm declines when the head is not a shared-loan introduction.
    ⭐ **Survived the §L1 landing unnarrowed**, for the reason given on the mutable twin: the
    con/inv arms read the same head view, `g.asShrLoanRightLast?`, as their first scrutinee. -/
theorem GenChain.shrEndReadArm?_eq_none_of_head {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (h : g.asShrLoanRightLast? = none) : GenChain.shrEndReadArm? g blk = none := by
  cases p with
  | covariant => simp only [GenChain.shrEndReadArm?, h]
  | contravariant => simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmCon?, h]
  | invariant => simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmInv?, h]

/-- The shared end-read arm declines when the trailing element is not a shared-loan block. -/
theorem GenChain.shrEndReadArm?_eq_none_of_blk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (h : blk.asShrLoanBlk? = none) : GenChain.shrEndReadArm? g blk = none := by
  cases p with
  | covariant =>
      simp only [GenChain.shrEndReadArm?, h]
      cases g.asShrLoanRightLast? with
      | none => rfl
      | some wg => rfl
  | contravariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmCon?, h]
      cases g.asShrLoanRightLast? <;> cases Gen.shrLoanDeadBinderR? g <;> rfl
  | invariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmInv?, h]
      cases g.asShrLoanRightLast? <;> cases Gen.shrLoanDeadBinderR? g <;> rfl

/-! ⚰️ **OBITUARY — `GenChain.shrEndReadArm?_eq_none_of_ne_cov` (retired by laneRepair).**

It read, verbatim:

```lean
/-- The shared end-read arm is covariant-only, exactly as its mutable twin is. -/
theorem GenChain.shrEndReadArm?_eq_none_of_ne_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (h : p ≠ .covariant) : GenChain.shrEndReadArm? g blk = none := by
  cases p with
  | covariant => exact absurd rfl h
  | contravariant => rfl
  | invariant => rfl
```

⛔ **True until the laneLoan §L1 landing, now FALSE.**  Its own docstring pinned it to the
mutable twin — *"exactly as its mutable twin is"* — and the twin stopped being covariant-only
in the same landing.  `GenChain.shrEndReadArm?` dispatches `.contravariant` / `.invariant` to
`GenChain.shrEndReadArmCon?` / `shrEndReadArmInv?`, which return `some` on any
`[shared-loan introduction, trailing shared-loan block]` run.
`Gen.shrLoanDeadBinderR?_isSome_of_last` shows the extra scrutinee is implied, not a gate, so
the arms are exactly as wide as the covariant one and no added hypothesis rescues the claim.

⭐ **Replaced by**: `GenChain.shrEndReadArm?_eq_none_of_head` and
`GenChain.shrEndReadArm?_eq_none_of_blk`, which discharge all three polarities.

⚠ **No consumers** at the time of retirement, in proof code or in any `#print axioms` audit
block (channel-3 grep clean). -/

/-- **The shared end-read arm fires** on a covariant `[introduction, shared-loan block]` run.
    ⚠ Kept because it is the load-bearing fact for the reachability question: it says the arm *would*
    serve the shape, which is only worth anything if the shape is reachable. -/
theorem GenChain.shrEndReadArm?_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (g : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true) (hb : blk.asShrLoanBlk?.isSome = true) :
    (GenChain.shrEndReadArm? g blk).isSome = true := by
  simp only [GenChain.shrEndReadArm?]
  cases hgv : g.asShrLoanRightLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some wg =>
      cases hbv : blk.asShrLoanBlk? with
      | none => rw [hbv] at hb; exact absurd hb (by simp)
      | some wb => simp

/-- **The two-element `= none` law**, shared half. -/
theorem GenChain.asShrLoanRight?_cons_single_eq_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (blk : Gen D Δ Γ p m b) (hlast : blk.asShrLoanRightLast? = none)
    (harm : GenChain.shrEndReadArm? g blk = none) :
    (GenChain.cons g (GenChain.single blk)).asShrLoanRight? = none := by
  simp only [GenChain.asShrLoanRight?, hlast, harm]

/-- **Peeling a front element is unconditional**, shared half. -/
theorem GenChain.asShrLoanRight?_cons_cons_eq_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m m' b : Value} (g : Gen D Δ Γ p a m)
    (g' : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (ht : (GenChain.cons g' t).asShrLoanRight? = none) :
    (GenChain.cons g (GenChain.cons g' t)).asShrLoanRight? = none := by
  conv_lhs => rw [GenChain.asShrLoanRight?]
  rw [ht]

/-- **The shared view fires whenever the shared arm does.**  Used to restate the `= none` facts the
    fold makes false — the mirror of `asMutLoanSame?_cons_single_isSome_of_arm`. -/
theorem GenChain.asShrLoanRight?_cons_single_isSome_of_arm {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (blk : Gen D Δ Γ p m b) (harm : (GenChain.shrEndReadArm? g blk).isSome = true) :
    ((GenChain.cons g (GenChain.single blk)).asShrLoanRight?).isSome = true := by
  simp only [GenChain.asShrLoanRight?]
  split
  · exact harm
  · rfl

/-- **Firing is inherited by every front extension**, shared half. -/
theorem GenChain.asShrLoanRight?_cons_isSome_of_tail {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (ht : (t.asShrLoanRight?).isSome = true) :
    ((GenChain.cons g t).asShrLoanRight?).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  simp only [GenChain.asShrLoanRight?, hw, Option.isSome_some]


/-! ## The first-element loan-elimination cases — `Subtype-MutableLoan-Dead-Left`
    and `Subtype-SharedLoan-Dead-Left`

    These peel a *dead* loan off the chain's **left** end.  The affected element
    is the **first**, reached by a direct head-match (`.single g` / `.cons g rest`)
    — no recursion, no `snoc`, no `unsnoc`.  Covariant only; at other variances
    a left-loan reclassifies (§27.3(2)). -/

/-- Extending a chain's tail by a common `rest` preserves a head `Descends`. -/
theorem Descends.consHead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a a' m b : Value} {g' : Gen D Δ Γ p a' m} {g : Gen D Δ Γ p a m}
    (rest : GenChain D Δ Γ p m b) (h : Descends g'.measure g.measure) :
    Descends (GenChain.cons g' rest).measure (GenChain.cons g rest).measure := by
  simp only [GenChain.measure_cons]
  simp only [Descends, Gen.measure] at h ⊢
  omega

/-- **The chain begins with a mutable loan on the left, at any variance.**  The
    builder closure `{x} → SubtypeVT p τ x → SubtypeVT p a x` re-attaches the
    loan: at `covariant` the first element is a `Subtype-MutableLoan-Dead-Left`
    elimination; at `contravariant` it reads as a `Subtype-MutableLoan-Same`
    introduction of the reversed derivation; at `invariant` both.  ⚠ The
    contravariant/invariant reading could instead be a `Subtype-MutableLoan-Right`
    (forget-back-gated) — those return `none` and fall to the `sorry`. -/
def SubtypeVT.descMutLoanDeadLeft? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ) ×'
      { h' : SubtypeVT D Δ Γ p τ b //
        h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes = h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutLoanDeadLeft hv hv' hdead hin =>
          subst hv'
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds hv.symm rfl
              (.covariant (.mutLoanDeadLeft rfl rfl hdead hh.out_cov))).1,
            ⟨hv⟩,
            ⟨.covariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutLoanSame hv hv' hin =>
          subst hv
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds hv'.symm rfl
              (.contravariant (.mutLoanSame rfl rfl hh.out_contra))).1,
            ⟨hv'⟩,
            ⟨.contravariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | mutLoanDeadLeft hv0 hv0' hdead hin0 =>
          cases h₁ with
          | mutLoanSame hv1 hv1' hin1 =>
              subst hv0'
              subst hv1
              rw [hv0] at hv1'
              injection hv1' with hαβ hττ
              subst hαβ; subst hττ
              exact some ⟨_, _,
                fun {x} hh => (SubtypeVT.castEnds hv0.symm rfl
                  (.invariant (.mutLoanDeadLeft rfl rfl hdead hh.out_inv.1)
                    (.mutLoanSame rfl rfl hh.out_inv.2))).1,
                ⟨hv0⟩,
                ⟨.invariant hin0 hin1,
                  by simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega,
                  by simp only [SubtypeVT.size, SubtypeT.size]; omega,
                  by simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes, SubtypeT.skel,
                    DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl,
                    DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons,
                    List.map_nil, List.flatten_cons, List.flatten_nil,
                    List.append_nil]⟩⟩
          | _ => exact none
      | _ => exact none

/-- **The chain begins with a shared loan on the left, at any variance.**  Mirror
    of `descMutLoanDeadLeft?`; shared loans have no forget-back-gated
    introduction, so all three variances are pure-`GC`. -/
def SubtypeVT.descShrLoanDeadLeft? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .shrLoan α τ) ×'
      { h' : SubtypeVT D Δ Γ p τ b //
        h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes = h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | shrLoanDeadLeft hv hv' hdead hin =>
          subst hv'
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds hv.symm rfl
              (.covariant (.shrLoanDeadLeft rfl rfl hdead hh.out_cov))).1,
            ⟨hv⟩,
            ⟨.covariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | shrLoanRight hv hv' hin =>
          subst hv
          exact some ⟨_, _,
            fun {x} hh => (SubtypeVT.castEnds hv'.symm rfl
              (.contravariant (.shrLoanRight rfl rfl hh.out_contra))).1,
            ⟨hv'⟩,
            ⟨.contravariant hin,
              Nat.le_of_eq (by simp only [SubtypeVT.npromo, SubtypeT.npromo]),
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_contravariant, SubtypeT.nodes, SubtypeT.skel,
                DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil]⟩⟩
      | _ => exact none
  | invariant h₀ h₁ =>
      cases h₀ with
      | shrLoanDeadLeft hv0 hv0' hdead hin0 =>
          cases h₁ with
          | shrLoanRight hv1 hv1' hin1 =>
              subst hv0'
              subst hv1
              rw [hv0] at hv1'
              injection hv1' with hαβ hττ
              subst hαβ; subst hττ
              exact some ⟨_, _,
                fun {x} hh => (SubtypeVT.castEnds hv0.symm rfl
                  (.invariant (.shrLoanDeadLeft rfl rfl hdead hh.out_inv.1)
                    (.shrLoanRight rfl rfl hh.out_inv.2))).1,
                ⟨hv0⟩,
                ⟨.invariant hin0 hin1,
                  by simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega,
                  by simp only [SubtypeVT.size, SubtypeT.size]; omega,
                  by simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes, SubtypeT.skel,
                    DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl,
                    DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons,
                    List.map_nil, List.flatten_cons, List.flatten_nil,
                    List.append_nil]⟩⟩
          | _ => exact none
      | _ => exact none

/-- The first element of a chain, viewed as a mutable dead-loan elimination. -/
noncomputable def Gen.asMutLoanDeadLeftFirst? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ) ×'
      { g' : Gen D Δ Γ p τ b //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descMutLoanDeadLeft?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .base w.2.2.2.2.1, by
          refine ⟨?_, ?_⟩
          · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
              Descends]
            exact ⟨w.2.2.2.2.2.1, Nat.le_refl _,
              Nat.le_of_lt w.2.2.2.2.2.2.1, Or.inr w.2.2.2.2.2.2.1⟩
          · simp only [Gen.nodes, w.2.2.2.2.2.2.2]
            exact List.Sublist.refl _⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- The first element of a chain, viewed as a shared dead-loan elimination. -/
noncomputable def Gen.asShrLoanDeadLeftFirst? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .shrLoan α τ) ×'
      { g' : Gen D Δ Γ p τ b //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descShrLoanDeadLeft?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .base w.2.2.2.2.1, by
          refine ⟨?_, ?_⟩
          · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
              Descends]
            exact ⟨w.2.2.2.2.2.1, Nat.le_refl _,
              Nat.le_of_lt w.2.2.2.2.2.2.1, Or.inr w.2.2.2.2.2.2.1⟩
          · simp only [Gen.nodes, w.2.2.2.2.2.2.2]
            exact List.Sublist.refl _⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The whole chain begins with a dead mutable-loan elimination.**  Head-match
    on the first element; the content chain `τ → b` keeps the rest of the chain
    unchanged. -/
noncomputable def GenChain.asMutLoanDeadLeft? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ) ×'
      { c' : GenChain D Δ Γ p τ b //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes }) :=
  match c with
  | .single g =>
      match g.asMutLoanDeadLeftFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | .cons g rest =>
      match g.asMutLoanDeadLeftFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .cons w.2.2.2.2.1 rest,
            Descends.consHead rest w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append w.2.2.2.2.2.2
                 (List.Sublist.refl _)⟩

/-- **The whole chain begins with a dead shared-loan elimination.**  Mirror of
    `asMutLoanDeadLeft?`. -/
noncomputable def GenChain.asShrLoanDeadLeft? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .shrLoan α τ) ×'
      { c' : GenChain D Δ Γ p τ b //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes }) :=
  match c with
  | .single g =>
      match g.asShrLoanDeadLeftFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | .cons g rest =>
      match g.asShrLoanDeadLeftFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .cons w.2.2.2.2.1 rest,
            Descends.consHead rest w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append w.2.2.2.2.2.2
                 (List.Sublist.refl _)⟩


/-! ## The loan-cancellation case — a loan born and killed in the MIDDLE

Every view above reads an **end** of the chain: `asMutLoanSame?` / `asShrLoanRight?`
walk to the *last* element and ask it to introduce a loan on the chain's right
endpoint; `asMutLoanDeadLeft?` / `asShrLoanDeadLeft?` head-match the *first*
element and ask it to eliminate one off the chain's left endpoint;
`asMutLoan?` / `asShrLoan?` ask **every** element to be a loan-to-loan
comparison.

That leaves a shape none of them sees, and it is not exotic — it is the compose
entry.  `Scratch/LoanGap.lean` exhibits it machine-checked: the chain
`i32 ≤ &mut^∅ i32 ≤ i32`, whose first element is `Subtype-MutableLoan-Same` and
whose second is `Subtype-MutableLoan-Dead-Left`.  The loan is introduced in the
middle and eliminated in the middle; **neither endpoint is a loan**, so no
end-reading view applies, and before §61.4 the chain fell through to
`composeFuel`'s fallback.

The cancellation is exact and needs no new measure theory.  The introducing
element `g : a → m` carries a premise `a → τ` and the eliminating element
`h : m → b` carries a premise `τ → b` — the *same* `τ`, because both name `m` as
`.mutLoan α τ` and `Value.mutLoan` is injective.  Replacing the pair by the two
premises keeps the endpoints, strictly shrinks **both** elements' mass, and can
only shrink the node list.  So the descent is a `Descends` on the nose. -/

/-- **Casting an element's left endpoint**, keeping its measure and its nodes.
    The `Gen` twin of `GenChain.castLeft`; it is what lets `Gen.cancelMut?` align
    the two premises at the shared content value **without** `subst`ing, and so
    keeps `some` at the head of its answer (§63.6). -/
def Gen.castLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y : Value} (hx : x = x') (g : Gen D Δ Γ p x y) :
    { g' : Gen D Δ Γ p x' y //
      g'.measure = g.measure ∧ g'.nodes = g.nodes } := by
  subst hx; exact ⟨g, rfl, rfl⟩

/-- **A cancelling adjacent pair, cancelled.**  `left`/`right` are the two
    elements' premises around the shared content value `τ`, with the bounds the
    descent needs stated against the two originals' measures and node lists. -/
structure CancelPair (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (mg mh : Nat × Nat × Nat) (ng nh : List DerivSkel) : Type where
  /-- the content value the two elements share -/
  τ : Value
  /-- the introducing element's premise -/
  left : Gen D Δ Γ p a τ
  /-- the eliminating element's premise -/
  right : Gen D Δ Γ p τ b
  hleft : Descends left.measure mg
  hright : Descends right.measure mh
  nleft : left.nodes.Sublist ng
  nright : right.nodes.Sublist nh

/-- **A mutable loan introduced by `g` and eliminated by `h`.**  Both element
    views are the ones the end-reading cases already use, so all three variances
    are served exactly as they are there. -/
noncomputable def Gen.cancelMut? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (CancelPair D Δ Γ p a b g.measure h.measure g.nodes h.nodes) := by
  exact match g.asMutLoanSameLast?, h.asMutLoanDeadLeftFirst? with
    | some wg, some wh => by
        have hmid : Value.mutLoan wg.1 wg.2.1 = Value.mutLoan wh.1 wh.2.1 :=
          wg.2.2.2.1.down.symm.trans wh.2.2.2.1.down
        have hτ : wg.2.1 = wh.2.1 := by injection hmid
        exact some ⟨wg.2.1, wg.2.2.2.2.1,
          (Gen.castLeft hτ.symm wh.2.2.2.2.1).1, wg.2.2.2.2.2.1,
          by rw [(Gen.castLeft hτ.symm wh.2.2.2.2.1).2.1]
             exact wh.2.2.2.2.2.1,
          wg.2.2.2.2.2.2,
          by rw [(Gen.castLeft hτ.symm wh.2.2.2.2.1).2.2]
             exact wh.2.2.2.2.2.2⟩
    | _, _ => none

/-- **A shared loan introduced by `g` and eliminated by `h`.**  Mirror of
    `Gen.cancelMut?`. -/
noncomputable def Gen.cancelShr? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (CancelPair D Δ Γ p a b g.measure h.measure g.nodes h.nodes) := by
  exact match g.asShrLoanRightLast?, h.asShrLoanDeadLeftFirst? with
    | some wg, some wh => by
        have hmid : Value.shrLoan wg.1 wg.2.1 = Value.shrLoan wh.1 wh.2.1 :=
          wg.2.2.2.1.down.symm.trans wh.2.2.2.1.down
        have hτ : wg.2.1 = wh.2.1 := by injection hmid
        exact some ⟨wg.2.1, wg.2.2.2.2.1,
          (Gen.castLeft hτ.symm wh.2.2.2.2.1).1, wg.2.2.2.2.2.1,
          by rw [(Gen.castLeft hτ.symm wh.2.2.2.2.1).2.1]
             exact wh.2.2.2.2.2.1,
          wg.2.2.2.2.2.2,
          by rw [(Gen.castLeft hτ.symm wh.2.2.2.2.1).2.2]
             exact wh.2.2.2.2.2.2⟩
    | _, _ => none

/-- Either kind of loan. -/
noncomputable def Gen.cancel? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (CancelPair D Δ Γ p a b g.measure h.measure g.nodes h.nodes) :=
  match g.cancelMut? h with
  | some r => some r
  | none => g.cancelShr? h

/-! ## The segment-scanning local rewrite — the middle-rule family, not one member

`Gen.cancel?` above sees exactly **one** middle shape: a loan introduced by an
element and eliminated by the next.  §61.5 records a second, equally elementary
one — `a ≤ &mut^α τ ≤ &mut^β τ''`, an introduction followed by a loan-to-loan
*comparison* — and there are more of the same kind, because an introduction and
an elimination may be separated by any **run** of comparisons.  Enumerating one
middle-pair view per rule pair does not scale (§61.3).

The uniform statement is a **local rewrite**: an adjacent pair of derivations
`hg : a ≤ m`, `hh : m ≤ b` is replaced by *another* pair `a ≤ τ`, `τ ≤ b` — same
endpoints, no more ADT-unfolding nodes, strictly smaller total size.  Three
rewrites over the mutable-loan rules, and their three shared mirrors, suffice:

| `hg` | `hh` | becomes |
|---|---|---|
| `Subtype-MutableLoan-Same` | `Subtype-MutableLoan-Dead-Left` | the two premises — the §61.4 cancellation |
| `Subtype-MutableLoan-Same` | `Subtype-MutableLoan` | the premise, then the introduction moved one place **right** |
| `Subtype-MutableLoan` | `Subtype-MutableLoan-Dead-Left` | the elimination moved one place **left**, then the premise |
| `Subtype-MutableLoan-Right` | `Subtype-MutableLoan-Dead-Left` | the two premises, the gated one transported back to `Γ` |

Rows 2 and 3 are *commuting conversions*.  Iterated by the chain-level scan they
walk an introduction rightwards, or an elimination leftwards, through a run of
comparisons: the introduction ends at the chain's last element, where
`asMutLoanSame?` fires; the elimination ends at its first, where
`asMutLoanDeadLeft?` fires; and row 1 fires when the two meet.  So scanning for
*any* rewritable adjacent pair closes the family rather than one member of it.

Row 3 rebuilds `Subtype-MutableLoan-Dead-Left` at the comparison's **outer**
lifetime, which needs the inner one dead: that is `LftDead.leDead` applied to the
comparison's own `LftLe`.

Row 4 is the one **forget-back-gated** rule the scan absorbs without calling
`forgetBack` at all: `Subtype-MutableLoan-Right` states its premise at `Γ.kill α`
and carries a `ForgettableT` it needs only to *create* the loan.  When the very
next element kills that loan, `LftDead Γ α` holds, `Ctx.Le.kill_dead` says
`Γ.kill α ≤ Γ`, and `SubtypeT.mono` brings the premise back to `Γ` — with its
size, its `npromo` and its nodes all unchanged (`size_mono` / `npromo_mono` /
`nodes_mono`).  The forgettability premise is simply discarded, which is why the
element's node list only *contains* the new one rather than equalling it — and
why the bounds are stated as `Sublist` rather than `=`. -/

/-- **A locally rewritten adjacent pair of `SubtypeT` derivations.**  Same
    endpoints as the pair it replaces, no more unfolding nodes, strictly smaller
    total size, and each side holds exactly the nodes of the side it replaces. -/
structure SubtypeT.PairRewrite (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a b : Value) (ng nh sg sh : Nat) (dg dh : List DerivSkel) : Type where
  /-- the new middle value -/
  τ : Value
  /-- the replacement for the first element -/
  left : SubtypeT D Δ Γ a τ
  /-- the replacement for the second element -/
  right : SubtypeT D Δ Γ τ b
  hnpromo : left.npromo + right.npromo ≤ ng + nh
  hsize : left.size + right.size < sg + sh
  nleft : left.nodes.Sublist dg
  nright : right.nodes.Sublist dh

/-- **The six local rewrites**, as one view on an adjacent pair.  `none` when the
    pair is not one of them — in particular when neither element is a loan rule,
    which is the overwhelming majority. -/
def SubtypeT.pairRewrite? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairRewrite D Δ Γ a b hg.npromo hh.npromo hg.size hh.size
      hg.nodes hh.nodes) := by
  cases hg with
  | mutLoanSame hv hv' hin =>
      cases hh with
      | mutLoanDeadLeft hw hw' hd hin' =>
          subst hv; subst hw'
          rw [hv'] at hw
          injection hw with _ hτ
          subst hτ
          exact some ⟨_, hin, hin',
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.Sublist.refl _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | mutLoan hw hw' hle hin' =>
          subst hv
          rw [hv'] at hw
          injection hw with _ hτ
          subst hτ
          exact some ⟨_, hin, .mutLoanSame rfl hw' hin',
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.Sublist.refl _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanSame rfl,
              DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | mutLoan hv hv' hle hin =>
      cases hh with
      | mutLoanDeadLeft hw hw' hd hin' =>
          subst hw'
          rw [hv'] at hw
          injection hw with hα hτ
          subst hτ; subst hα
          exact some ⟨_, .mutLoanDeadLeft hv rfl (LftDead.leDead hd hle) hin,
            hin',
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl,
              DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.Sublist.refl _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | mutLoanRight hv hv' hin hf =>
      cases hh with
      | mutLoanDeadLeft hw hw' hd hin' =>
          subst hv; subst hw'
          rw [hv'] at hw
          injection hw with hα hτ
          subst hτ; subst hα
          exact some ⟨_, hin.mono (Ctx.Le.kill_dead hd), hin',
            by simp only [SubtypeT.npromo, SubtypeT.npromo_mono]; omega,
            by simp only [SubtypeT.size, SubtypeT.size_mono]; omega,
            by rw [SubtypeT.nodes_mono]; simp only [SubtypeT.nodes,
              SubtypeT.skel, DerivSkel.nodes_ordinary .mutLoanRight rfl,
              List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.sublist_append_left _ _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | shrLoanRight hv hv' hin =>
      cases hh with
      | shrLoanDeadLeft hw hw' hd hin' =>
          subst hv; subst hw'
          rw [hv'] at hw
          injection hw with _ hτ
          subst hτ
          exact some ⟨_, hin, hin',
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.Sublist.refl _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | shrLoan hw hw' hle hin' =>
          subst hv
          rw [hv'] at hw
          injection hw with _ hτ
          subst hτ
          exact some ⟨_, hin, .shrLoanRight rfl hw' hin',
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.Sublist.refl _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrLoanRight rfl,
              DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | shrLoan hv hv' hle hin =>
      cases hh with
      | shrLoanDeadLeft hw hw' hd hin' =>
          subst hw'
          rw [hv'] at hw
          injection hw with hα hτ
          subst hτ; subst hα
          exact some ⟨_, .shrLoanDeadLeft hv rfl (LftDead.leDead hd hle) hin,
            hin',
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl,
              DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.Sublist.refl _,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | _ => exact none

/-- **A locally rewritten adjacent pair at a variance.**  The `SubtypeT`-level
    structure, lifted. -/
structure SubtypeVT.PairRewrite (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (ng nh sg sh : Nat)
    (dg dh : List DerivSkel) : Type where
  /-- the new middle value -/
  τ : Value
  /-- the replacement for the first element -/
  left : SubtypeVT D Δ Γ p a τ
  /-- the replacement for the second element -/
  right : SubtypeVT D Δ Γ p τ b
  hnpromo : left.npromo + right.npromo ≤ ng + nh
  hsize : left.size + right.size < sg + sh
  nleft : left.nodes.Sublist dg
  nright : right.nodes.Sublist dh

/-- **The local rewrite at a variance.**  Covariant reads the pair forwards;
    **contravariant reads the same rewrite with the two elements swapped**,
    because `SubtypeVT p a m` at `contravariant` *is* `SubtypeT m a` — that is the
    reduction which spares six more rules; invariant needs both halves to rewrite
    at the *same* middle value, which is a classical guard. -/
noncomputable def SubtypeVT.pairRewrite? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (hg : SubtypeVT D Δ Γ p a m)
    (hh : SubtypeVT D Δ Γ p m b) :
    Option (SubtypeVT.PairRewrite D Δ Γ p a b hg.npromo hh.npromo hg.size
      hh.size hg.nodes hh.nodes) := by
  cases hg with
  | covariant g₀ =>
      cases hh with
      | covariant h₀ =>
          exact (g₀.pairRewrite? h₀).map (fun r =>
            ⟨r.τ, .covariant r.left, .covariant r.right,
              by simp only [SubtypeVT.npromo]; exact r.hnpromo,
              by simp only [SubtypeVT.size]; have := r.hsize; omega,
              by simp only [SubtypeVT.nodes_covariant]; exact r.nleft,
              by simp only [SubtypeVT.nodes_covariant]; exact r.nright⟩)
  | contravariant g₀ =>
      cases hh with
      | contravariant h₀ =>
          exact (h₀.pairRewrite? g₀).map (fun r =>
            ⟨r.τ, .contravariant r.right, .contravariant r.left,
              by simp only [SubtypeVT.npromo]; have := r.hnpromo; omega,
              by simp only [SubtypeVT.size]; have := r.hsize; omega,
              by simp only [SubtypeVT.nodes_contravariant]; exact r.nright,
              by simp only [SubtypeVT.nodes_contravariant]; exact r.nleft⟩)
  | invariant g₀ g₁ =>
      cases hh with
      | invariant h₀ h₁ =>
          exact (g₀.pairRewrite? h₀).bind (fun rf =>
            (h₁.pairRewrite? g₁).bind (fun rb => by
              obtain ⟨τf, lf, rgt, hnf, hsf, nlf, nrf⟩ := rf
              obtain ⟨τb, lb, rbk, hnb, hsb, nlb, nrb⟩ := rb
              haveI : Decidable (τb = τf) := Classical.propDecidable _
              refine dite (τb = τf) (fun hτ => ?_) (fun _ => none)
              subst hτ
              refine some ⟨τb, .invariant lf rbk, .invariant rgt lb, ?_, ?_,
                ?_, ?_⟩
              · simp only [SubtypeVT.npromo]; omega
              · simp only [SubtypeVT.size]; omega
              · rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant]
                exact append_sublist_append nlf nrb
              · rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant]
                exact append_sublist_append nrf nlb))

/-! ## The borrow mirror — a **contraction**, not a rewrite

§62.7 identified the mirror of the loan middle-rule family and said its rewrite
"exists", blocked only on endpoint well-formedness.  Half of that is right.

**It is not a `PairRewrite`.**  Take `hg : a ≤ m` by
`Subtype-SharedBorrow-Dead-Right` and `hh : m ≤ b` by `Subtype-SharedBorrow`.
The composite is again a `Subtype-SharedBorrow-Dead-Right`, on the *same*
forgettability premise, so its `size` is exactly `hg.size`; and
`Subtype-SharedBorrow` has `size = 1`.  Any replacement **pair** must pad with a
second element, and the cheapest padding — `Subtype-Refl` — also costs `1`.  So
`left.size + right.size < hg.size + hh.size` is **unachievable**: the total is
equal, never smaller.  This is why the shape was not closed by adding a row to
`SubtypeT.pairRewrite?`, and it is a *structural* reason, not a missing premise.

**It is a contraction.**  The pair collapses to a *single* element, and the
chain therefore gets one element shorter.  That drops the chain's `mass` by the
`1` the eliminated congruence contributed, which is exactly the strictness
`Descends` wants — so the chain-level scan takes a contraction wherever it takes
a rewrite, and `GenChain.asLoanCancel?`'s **result type is unchanged**.
`composeLoanCancel`, `GenChain.Reachable.loanCancel` and the two
`asLoanCancel?_isSome_of_cancel_*` lemmas keep their exact statements.

**The well-formedness is now free.**  Rebuilding the dead-right gate at the
congruence's outer lifetime needs `LftDead Γ β`, which `LftDead.leDead` supplies
from the inner deadness and the congruence's own `LftGe` — exactly as row 3 of
§62.2 does for loans.  What it also needs is the two `Compat` side conditions,
and those are where §62.7's diagnosis was right:

* `Compat D a b` is `Compat.trans` of the gate's own `Compat D a m` with
  `Subtype.toCompat hD hh.toProp hwm` — and `hwm : m.WellFormed D Δ` is
  `Gen.wellFormed_iff`'s job;
* `Compat D τ'_p τ'_c`, the mutable case's borrow compatibility at the **new**
  borrow, is not composed at all: it is read straight off `b.WellFormed D Δ`,
  because `Value.WellFormed` of a mutable borrow *is* that compatibility.

Neither is threaded.  `SubtypeT.pairContract?` takes `hD` and the left endpoint's
well-formedness as ordinary arguments, and `Gen.pairContract?` supplies them
under a **classical guard** — the same device `Gen.adtBlockFields?` already uses
for `AdtBlockOk` and `composeField` for its descent disjunction.  So no view
signature, no `Reachable` constructor and no `Scratch/` module changes.

⭐ **All three variances.**  ⛔ §63.4 recorded that `invariant` must answer
`none` because *"the two halves' node bounds would have to interleave in a fixed
order, and one of the four combinations does not"*.  **That reason was false.**
`SubtypeT.PairContract.nelem` bounds the contracted element by `dg`, the **left**
element's node list, so the two halves give `e₀ ⊑ g₀.nodes` and `e₁ ⊑ h₁.nodes`
— which sit in `(g₀ ++ g₁) ++ (h₀ ++ h₁)` in exactly the order `List.Sublist`
allows.  No `Subperm` migration is needed anywhere.

⭐⭐ What actually blocked `invariant` was a **missing row**: at invariant the
polarity swap presents the pair's gate on the **left** in one direction and on
the **right** in the other, and only the gate-left orientation had a row.  The
`(comparison, gate)` row below supplies the other one — freely, because a
shared-borrow congruence's left index *is* a `.shrBorrow`, and
`ForgettableT.shrBorrow` has no premises.  With both rows present, both
directions contract and the invariant branch is honest. -/

/-- **A contracted adjacent pair of `SubtypeT` derivations.**  One element with
    the pair's endpoints, no more unfolding nodes, strictly smaller total size,
    and holding only the nodes of the **first** element it replaces — which is
    the one carrying the forgettability premise. -/
structure SubtypeT.PairContract (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a b : Value) (ng nh sg sh : Nat) (dg _dh : List DerivSkel) : Type where
  /-- the single element replacing the pair -/
  elem : SubtypeT D Δ Γ a b
  hnpromo : elem.npromo ≤ ng + nh
  hsize : elem.size < sg + sh
  nelem : elem.nodes.Sublist dg

/-- **The two borrow-mirror contractions.**  A dead-right borrow gate followed
    by the matching borrow congruence, collapsed to one gate at the congruence's
    outer lifetime.  `none` on every other pair. -/
noncomputable def SubtypeT.pairContract? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hh : SubtypeT D Δ Γ m b) :
    Option (SubtypeT.PairContract D Δ Γ a b hg.npromo hh.npromo hg.size hh.size
      hg.nodes hh.nodes) := by
  have hwm : m.WellFormed D Δ := (Subtype.wellFormed_iff hD hg.toProp).mp hwa
  have hcm : Compat D m b := Subtype.toCompat hD hh.toProp hwm
  have hwb : b.WellFormed D Δ := (Subtype.wellFormed_iff hD hh.toProp).mp hwm
  have hca : Compat D a m := Subtype.toCompat hD hg.toProp hwa
  cases hg with
  | shrBorrowDeadRight hv hd hf hc =>
      cases hh with
      | shrBorrow hw hw' hle hss =>
          subst hv
          injection hw with hα hτ
          subst hα; subst hτ
          exact some ⟨.shrBorrowDeadRight hw' (LftDead.leDead hd hle) hf
              (hw' ▸ Compat.trans hc hcm),
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | mutBorrowDeadRight hv hd hf hpc hc =>
      cases hh with
      | mutBorrow hw hw' hle hp hcc =>
          subst hv
          injection hw with hα hτp hτc
          subst hα; subst hτp; subst hτc
          exact some ⟨.mutBorrowDeadRight hw' (LftDead.leDead hd hle) hf
              ((Value.WellFormed.mutBorrow_iff.mp (hw' ▸ hwb)).1)
              (hw' ▸ Compat.trans hc hcm),
            by simp only [SubtypeT.npromo]; omega,
            by simp only [SubtypeT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel,
              DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]; exact List.Sublist.refl _⟩
      | _ => exact none
  | shrBorrow hv hv' hle hss =>
      -- ⭐ **The `(comparison, gate)` row**, shared kind: a shared-borrow
      -- congruence followed by a dead-right shared-borrow gate.  The gate is
      -- rebuilt at the pair's own endpoints, and its `ForgettableT` premise is
      -- **not transported** — `a` is literally `.shrBorrow α τ`, the
      -- congruence's own left index, and `ForgettableT.shrBorrow` has **no
      -- premises**.  `LftDead` and the right-hand shape are the gate's own,
      -- verbatim; `Compat` composes.  Size drops because a `shrBorrow`
      -- congruence costs `1` while the gate costs `1 + hf.size` with
      -- `0 < hf.size`.
      cases hh with
      | shrBorrowDeadRight hw hd hf hc =>
          have hfp : 0 < hf.size := by
            cases hf <;> simp only [ForgettableT.size] <;> omega
          exact some ⟨.shrBorrowDeadRight hw hd (ForgettableT.shrBorrow hv)
              (Compat.trans hca hc),
            by simp only [SubtypeT.npromo, ForgettableT.npromo]; omega,
            by simp only [SubtypeT.size, ForgettableT.size]; omega,
            by simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.skel,
                 DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl,
                 DerivSkel.nodes_ordinary .shrBorrow rfl, DerivSkel.nodes,
                 List.map_cons, List.map_nil, List.flatten_cons,
                 List.flatten_nil, List.append_nil]
               exact List.Sublist.refl _⟩
      | _ => exact none
  | _ => exact none

/-- **A contracted adjacent pair at a variance.** -/
structure SubtypeVT.PairContract (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (ng nh sg sh : Nat)
    (dg dh : List DerivSkel) : Type where
  /-- the single element replacing the pair -/
  elem : SubtypeVT D Δ Γ p a b
  hnpromo : elem.npromo ≤ ng + nh
  hsize : elem.size < sg + sh
  nelem : elem.nodes.Sublist (dg ++ dh)

/-- **The contraction at a variance.**  Covariant reads the pair forwards;
    contravariant reads it **swapped**, exactly as `SubtypeVT.pairRewrite?` does,
    and takes its well-formedness at the *other* endpoint — which
    `Subtype.wellFormed_iff` recovers from the one it is given.  ⭐ `invariant`
    reads it **both ways** and requires **both** to contract, packaging
    `.invariant e₀ e₁` from two genuine derivations; one direction alone would be
    unsound. -/
noncomputable def SubtypeVT.pairContract? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hg : SubtypeVT D Δ Γ p a m)
    (hh : SubtypeVT D Δ Γ p m b) :
    Option (SubtypeVT.PairContract D Δ Γ p a b hg.npromo hh.npromo hg.size
      hh.size hg.nodes hh.nodes) := by
  cases hg with
  | covariant g₀ =>
      cases hh with
      | covariant h₀ =>
          exact (SubtypeT.pairContract? hD hwa g₀ h₀).map (fun r =>
            ⟨.covariant r.elem,
              by simp only [SubtypeVT.npromo]; exact r.hnpromo,
              by simp only [SubtypeVT.size]; have := r.hsize; omega,
              by simp only [SubtypeVT.nodes_covariant]
                 exact r.nelem.trans (List.sublist_append_left _ _)⟩)
  | contravariant g₀ =>
      cases hh with
      | contravariant h₀ =>
          have hwm : m.WellFormed D Δ :=
            (Subtype.wellFormed_iff hD g₀.toProp).mpr hwa
          have hwb : b.WellFormed D Δ :=
            (Subtype.wellFormed_iff hD h₀.toProp).mpr hwm
          exact (SubtypeT.pairContract? hD hwb h₀ g₀).map (fun r =>
            ⟨.contravariant r.elem,
              by simp only [SubtypeVT.npromo]; have := r.hnpromo; omega,
              by simp only [SubtypeVT.size]; have := r.hsize; omega,
              by simp only [SubtypeVT.nodes_contravariant]
                 exact r.nelem.trans (List.sublist_append_right _ _)⟩)
  | invariant g₀ g₁ =>
      cases hh with
      | invariant h₀ h₁ =>
          -- ⭐⭐ **Both directions, both genuine contractions.**  The forward
          -- pair `g₀ ; h₀` and the backward pair `h₁ ; g₁` (read **swapped**,
          -- as `contravariant` does) must *each* contract; one direction alone
          -- could not honestly be packaged as `.invariant`.  `nelem` bounds by
          -- `dg`, the **left** element's nodes, so the halves give
          -- `e₀ ⊑ g₀.nodes` and `e₁ ⊑ h₁.nodes`, which sit in
          -- `(g₀ ++ g₁) ++ (h₀ ++ h₁)` in exactly that order — a `Sublist`.
          exact match SubtypeT.pairContract? hD hwa g₀ h₀,
              SubtypeT.pairContract? hD
                ((Subtype.wellFormed_iff hD h₀.toProp).mp
                  ((Subtype.wellFormed_iff hD g₀.toProp).mp hwa)) h₁ g₁ with
            | some r₀, some r₁ =>
                some ⟨.invariant r₀.elem r₁.elem,
                  by
                    have e₀ := r₀.hnpromo
                    have e₁ := r₁.hnpromo
                    simp only [SubtypeVT.npromo] at *
                    omega,
                  by
                    have e₀ := r₀.hsize
                    have e₁ := r₁.hsize
                    simp only [SubtypeVT.size] at *
                    omega,
                  by
                    rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant,
                      SubtypeVT.nodes_invariant, ← List.append_assoc]
                    exact append_sublist_append
                      (r₀.nelem.trans
                        ((g₀.nodes.sublist_append_left g₁.nodes).trans
                          ((g₀.nodes ++ g₁.nodes).sublist_append_left h₀.nodes)))
                      r₁.nelem⟩
            | _, _ => none

/-- **A contracted adjacent pair of chain elements.**  One element where there
    were two; the chain therefore gets shorter, which is where the strict drop
    comes from. -/
structure PairContract (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (mg mh : Nat × Nat × Nat) (ng nh : List DerivSkel) : Type where
  /-- the single element replacing the pair -/
  elem : Gen D Δ Γ p a b
  hdesc : Descends elem.measure
    (mg.1 + mh.1, mg.2.1 + mh.2.1, mg.2.2 + mh.2.2)
  nelem : elem.nodes.Sublist (ng ++ nh)

/-- **The contraction at the element level.**  Only a pair of `base` elements can
    contract.  The two well-formedness facts the borrow mirror needs are
    supplied by a **classical guard** rather than by a new argument: they are
    `Prop`s, so the guard is decidable classically and no caller changes. -/
noncomputable def Gen.pairContract? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (PairContract D Δ Γ p a b g.measure h.measure g.nodes h.nodes) := by
  refine @dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)
    (fun hw => ?_) (fun _ => none)
  cases g with
  | base hg =>
      cases h with
      | base hh =>
          exact (SubtypeVT.pairContract? hw.1 hw.2 hg hh).map (fun r =>
            ⟨.base r.elem,
              by simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                   Descends]
                 have h₁ := r.hnpromo
                 have h₂ := r.hsize
                 omega,
              by simp only [Gen.nodes]; exact r.nelem⟩)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
      | flip _ => exact none
      | both _ _ => exact none
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **A locally rewritten adjacent pair of chain elements.**  Unlike `CancelPair`
    it bounds the pair's **sum**, not each side separately: a commuting
    conversion leaves one side's mass exactly where it was and pays on the
    other. -/
structure PairStep (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (mg mh : Nat × Nat × Nat) (ng nh : List DerivSkel) : Type where
  /-- the new middle value -/
  τ : Value
  /-- the replacement for the first element -/
  left : Gen D Δ Γ p a τ
  /-- the replacement for the second element -/
  right : Gen D Δ Γ p τ b
  hdesc : Descends
    (left.measure.1 + right.measure.1, left.measure.2.1 + right.measure.2.1,
      left.measure.2.2 + right.measure.2.2)
    (mg.1 + mh.1, mg.2.1 + mh.2.1, mg.2.2 + mh.2.2)
  nleft : left.nodes.Sublist ng
  nright : right.nodes.Sublist nh

/-- A cancellation is a local rewrite: its two per-side `Descends` add. -/
def CancelPair.toPairStep {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {mg mh : Nat × Nat × Nat}
    {ng nh : List DerivSkel} (r : CancelPair D Δ Γ p a b mg mh ng nh) :
    PairStep D Δ Γ p a b mg mh ng nh :=
  ⟨r.τ, r.left, r.right, Descends.add r.hleft r.hright, r.nleft, r.nright⟩

/-- **The local rewrite at the element level.**  Only a pair of `base` elements
    can rewrite: `subst` / `declSub` carry a declared type rather than a rule,
    and `flip` / `both` are handled by falling through. -/
noncomputable def Gen.pairRewriteStep? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (PairStep D Δ Γ p a b g.measure h.measure g.nodes h.nodes) := by
  cases g with
  | base hg =>
      cases h with
      | base hh =>
          exact (hg.pairRewrite? hh).map (fun r =>
            ⟨r.τ, .base r.left, .base r.right,
              by simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                   Descends]
                 have h₁ := r.hnpromo
                 have h₂ := r.hsize
                 omega,
              by simp only [Gen.nodes]; exact r.nleft,
              by simp only [Gen.nodes]; exact r.nright⟩)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
      | flip _ => exact none
      | both _ _ => exact none
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **Every local rewrite of an adjacent pair**: the cancellation first, then the
    two commuting conversions.  This is what the chain-level scan looks for. -/
noncomputable def Gen.pairStep? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (PairStep D Δ Γ p a b g.measure h.measure g.nodes h.nodes) :=
  match g.cancel? h with
  | some r => some r.toPairStep
  | none => g.pairRewriteStep? h

/-- **A cancellation is a local rewrite**, at the answer level: `Gen.pairStep?`
    tries `Gen.cancel?` first, so it fires wherever the cancellation does. -/
theorem Gen.pairStep?_isSome_of_cancel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.cancel? h).isSome = true) : (g.pairStep? h).isSome = true := by
  simp only [Gen.pairStep?]
  cases hc : g.cancel? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
  | some r => rfl

/-- **The chain holds a locally rewritable adjacent pair.**  Scans left to right
    for the first one and replaces it, keeping the rest of the chain unchanged;
    `none` when no adjacent pair rewrites.

    A `cons`-recursion, like `asMutLoanSame?`, so the front is re-prepended as
    the recursion unwinds and no `snoc` is needed.  A one-element chain has no
    adjacent pair, hence `none`. -/
noncomputable def GenChain.asLoanCancel? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option { c' : GenChain D Δ Γ p a b //
      Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes }
  | _, _, .single _ => none
  | _, _, .cons g (.single h) =>
      match g.pairStep? h with
      | none =>
          match g.pairContract? h with
          | none => none
          | some r =>
              some ⟨.single r.elem, by
                simp only [GenChain.measure_cons, GenChain.measure_single]
                exact r.hdesc, by
                simp only [GenChain.nodes]
                exact r.nelem⟩
      | some r =>
          some ⟨.cons r.left (.single r.right), by
            simp only [GenChain.measure_cons, GenChain.measure_single]
            exact r.hdesc, by
            simp only [GenChain.nodes]
            exact append_sublist_append r.nleft r.nright⟩
  | _, _, .cons g (.cons h t) =>
      match g.pairStep? h with
      | some r =>
          some ⟨.cons r.left (.cons r.right t), by
            simp only [GenChain.measure_cons]
            have h₁ := r.hdesc
            simp only [Descends, Gen.measure] at h₁ ⊢
            omega, by
            simp only [GenChain.nodes]
            exact append_sublist_append r.nleft
              (append_sublist_append r.nright (List.Sublist.refl _))⟩
      | none =>
          match g.pairContract? h with
          | some r =>
              some ⟨.cons r.elem t, by
                simp only [GenChain.measure_cons]
                have h₁ := r.hdesc
                simp only [Descends, Gen.measure] at h₁ ⊢
                omega, by
                simp only [GenChain.nodes, ← List.append_assoc]
                exact append_sublist_append r.nelem (List.Sublist.refl _)⟩
          | none =>
          match GenChain.asLoanCancel? (GenChain.cons h t) with
          | none => none
          | some v =>
              some ⟨.cons g v.1, Descends.consChain g v.2.1, by
                simp only [GenChain.nodes]
                exact append_sublist_append (List.Sublist.refl _) v.2.2⟩

/-- **The chain view fires whenever the chain's first two elements cancel.**
    Stated because the *element* views (`Gen.asMutLoanSameLast?` and friends) do
    not reduce on a `some` answer — their `some` branch destructures a subtype
    whose property is a conjunction — so coverage has to be read off the chain
    level, exactly as `GenChain.asAdtField?_isSome_of_allFieldable` reads the
    field view's. -/
theorem GenChain.asLoanCancel?_isSome_of_cancel_single {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.cancel? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.single h))).isSome
      = true := by
  have hp := Gen.pairStep?_isSome_of_cancel g h hgh
  simp only [GenChain.asLoanCancel?]
  cases hc : g.pairStep? h with
  | none => rw [hc] at hp; exact absurd hp (by simp)
  | some r => rfl

/-- The same on a longer chain. -/
theorem GenChain.asLoanCancel?_isSome_of_cancel_cons {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m m' b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (hgh : (g.cancel? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.cons h t))).isSome
      = true := by
  have hp := Gen.pairStep?_isSome_of_cancel g h hgh
  simp only [GenChain.asLoanCancel?]
  cases hc : g.pairStep? h with
  | none => rw [hc] at hp; exact absurd hp (by simp)
  | some r => rfl

/-- **A cancelling pair really is one**: if the introducing element's view and
    the eliminating element's view both answer `some`, so does `Gen.cancel?`. -/
theorem Gen.cancel?_isSome_of_mut {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hg : (g.cancelMut? h).isSome = true) : (g.cancel? h).isSome = true := by
  simp only [Gen.cancel?]
  cases hc : g.cancelMut? h with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some r => rfl

/-! ### Coverage of the local rewrite

Positive facts about the derivation-level view are **not** `rfl` on an arbitrary
pair — §61.7(4) — but they are on a pair given by constructor with `rfl`
endpoint equations, which is how every concrete probe presents one.  These four
lemmas chain such a fact up to the chain-level scan. -/

/-- An introduction followed by a comparison rewrites (commuting conversion). -/
theorem SubtypeT.pairRewrite?_isSome_introLoan {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a τ τ' : Value} {α β : Option Lifetime}
    (hin : SubtypeT D Δ Γ a τ) (hle : LftLe Γ α β)
    (hin' : SubtypeT D Δ Γ τ τ') :
    ((SubtypeT.mutLoanSame (v₀ := a) (v₁ := .mutLoan α τ) rfl rfl
        hin).pairRewrite?
      (SubtypeT.mutLoan (v₀ := .mutLoan α τ) (v₁ := .mutLoan β τ') rfl rfl hle
        hin')).isSome = true := rfl

/-- A comparison followed by an elimination rewrites (commuting conversion). -/
theorem SubtypeT.pairRewrite?_isSome_loanElim {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' b : Value} {α β : Option Lifetime}
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ') (hd : LftDead Γ β)
    (hin' : SubtypeT D Δ Γ τ' b) :
    ((SubtypeT.mutLoan (v₀ := .mutLoan α τ) (v₁ := .mutLoan β τ') rfl rfl hle
        hin).pairRewrite?
      (SubtypeT.mutLoanDeadLeft (v₀ := .mutLoan β τ') (v₁ := b) rfl rfl hd
        hin')).isSome = true := rfl

/-- The covariant lift preserves a `some` answer. -/
theorem SubtypeVT.pairRewrite?_isSome_covariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b) (hr : (g₀.pairRewrite? h₀).isSome = true) :
    ((SubtypeVT.covariant g₀).pairRewrite?
      (SubtypeVT.covariant h₀)).isSome = true := by
  obtain ⟨r, hc⟩ := Option.isSome_iff_exists.mp hr
  simp only [SubtypeVT.pairRewrite?, hc, Option.map_some]
  rfl

/-- A `base` pair whose derivations rewrite is a local step. -/
theorem Gen.pairRewriteStep?_isSome_base {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (hg : SubtypeVT D Δ Γ p a m)
    (hh : SubtypeVT D Δ Γ p m b) (hr : (hg.pairRewrite? hh).isSome = true) :
    ((Gen.base hg).pairRewriteStep? (Gen.base hh)).isSome = true := by
  obtain ⟨r, hc⟩ := Option.isSome_iff_exists.mp hr
  simp only [Gen.pairRewriteStep?, hc, Option.map_some]
  rfl

/-- …and a local step is what `Gen.pairStep?` reports when no cancellation
    applies. -/
theorem Gen.pairStep?_isSome_of_rewrite {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hr : (g.pairRewriteStep? h).isSome = true) :
    (g.pairStep? h).isSome = true := by
  simp only [Gen.pairStep?]
  cases hc : g.cancel? h with
  | none => exact hr
  | some r => rfl

/-- **The chain-level scan fires** whenever the chain's first two elements
    admit a local rewrite. -/
theorem GenChain.asLoanCancel?_isSome_of_pairStep_single {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.pairStep? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.single h))).isSome
      = true := by
  simp only [GenChain.asLoanCancel?]
  cases hc : g.pairStep? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
  | some r => rfl

/-- The same on a longer chain. -/
theorem GenChain.asLoanCancel?_isSome_of_pairStep_cons {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m m' b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (hgh : (g.pairStep? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.cons h t))).isSome
      = true := by
  simp only [GenChain.asLoanCancel?]
  cases hc : g.pairStep? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
  | some r => rfl

/-! ### Coverage of the borrow-mirror contraction

The same five-step chain as for the rewrite, from a rule-level fact up to the
chain scan.  The two rule-level facts are `rfl` — the contraction is written
with `Option.map` and never `cases hh :` on a sub-view's answer, so §62.5's
obstruction 1 does not arise; and the endpoint equations it `subst`s are `rfl`
at a constructor-given pair, so obstruction 2 does not either. -/

/-- **A dead-right shared-borrow gate followed by the shared-borrow congruence
    contracts.** -/
theorem SubtypeT.pairContract?_isSome_shrBorrowMirror {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a τ τ' : Value} {α β : Option Lifetime}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    (SubtypeT.pairContract? hD hwa
      (SubtypeT.shrBorrowDeadRight (v₀ := a) (v₁ := .shrBorrow α τ) rfl hd hf hc)
      (SubtypeT.shrBorrow (v₀ := .shrBorrow α τ) (v₁ := .shrBorrow β τ') rfl rfl
        hle hss)).isSome = true := rfl

/-- **…and so does the mutable one.** -/
theorem SubtypeT.pairContract?_isSome_mutBorrowMirror {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a τ_p τ_c τ'_p τ'_c : Value}
    {α β : Option Lifetime}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hpc : Compat D τ_p τ_c)
    (hc : Compat D a (.mutBorrow α τ_p τ_c)) (hle : LftGe Γ α β)
    (hp : SubtypeT D Δ Γ τ'_p τ_p) (hcc : SubtypeT D Δ Γ τ_c τ'_c) :
    (SubtypeT.pairContract? hD hwa
      (SubtypeT.mutBorrowDeadRight (v₀ := a) (v₁ := .mutBorrow α τ_p τ_c) rfl hd
        hf hpc hc)
      (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c)
        (v₁ := .mutBorrow β τ'_p τ'_c) rfl rfl hle hp hcc)).isSome = true := rfl

/-- The covariant lift preserves a `some` answer. -/
theorem SubtypeVT.pairContract?_isSome_covariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (h₀ : SubtypeT D Δ Γ m b)
    (hr : (SubtypeT.pairContract? hD hwa g₀ h₀).isSome = true) :
    (SubtypeVT.pairContract? hD hwa (SubtypeVT.covariant g₀)
      (SubtypeVT.covariant h₀)).isSome = true := by
  obtain ⟨r, hc⟩ := Option.isSome_iff_exists.mp hr
  simp only [SubtypeVT.pairContract?, hc, Option.map_some]
  rfl

/-- A `base` pair whose derivations contract is a contraction at the element
    level; the classical guard is discharged by the two hypotheses. -/
theorem Gen.pairContract?_isSome_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeVT D Δ Γ p a m) (hh : SubtypeVT D Δ Γ p m b)
    (hr : (SubtypeVT.pairContract? hD hwa hg hh).isSome = true) :
    ((Gen.base hg).pairContract? (Gen.base hh)).isSome = true := by
  obtain ⟨r, hc⟩ := Option.isSome_iff_exists.mp hr
  simp only [Gen.pairContract?,
    dif_pos (show D.WellFormed ∧ a.WellFormed D Δ from ⟨hD, hwa⟩), hc,
    Option.map_some]
  rfl

/-- **The chain-level scan fires on a contraction too**, at the end of a
    two-element chain. -/
theorem GenChain.asLoanCancel?_isSome_of_pairContract_single {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.single h))).isSome
      = true := by
  simp only [GenChain.asLoanCancel?]
  cases hs : g.pairStep? h with
  | some r => rfl
  | none =>
      cases hcn : g.pairContract? h with
      | none => rw [hcn] at hgh; exact absurd hgh (by simp)
      | some r => rfl

/-- The same on a longer chain. -/
theorem GenChain.asLoanCancel?_isSome_of_pairContract_cons {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m m' b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (hgh : (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.cons h t))).isSome
      = true := by
  simp only [GenChain.asLoanCancel?]
  cases hs : g.pairStep? h with
  | some r => rfl
  | none =>
      cases hcn : g.pairContract? h with
      | none => rw [hcn] at hgh; exact absurd hgh (by simp)
      | some r => rfl

/-! ## §62 — dispatch completeness, for one fragment

Three residue lists in a row were built by enumerating known shapes and turned
out incomplete (§84.4, §88.2, §60.7).  The only way to stop that is a
**completeness theorem**: that on a chain of a given shape *some* view fires.
This section proves one, for the fragment the last two phases were about — a
covariant chain every element of which is a `base` at one of the three mutable
loan rules.

It is the first coverage statement in the development that is a theorem about
*all* chains of a shape rather than a probe on one. -/

/-- A derivation by one of the three structural mutable-loan rules. -/
def SubtypeT.IsMutLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .mutLoan _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | _ => False

/-- …at `covariant`. -/
def SubtypeVT.IsMutLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : SubtypeVT D Δ Γ p a b → Prop
  | .covariant h => h.IsMutLoanRule
  | _ => False

/-- …as a chain element. -/
def Gen.IsMutLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => h.IsMutLoanRule
  | _ => False

/-- **On the rule fragment the wide and narrow comparison views agree.**  §70
    repointed `GenChain.asMutLoan?` at `Gen.asMutLoanBlk?`, which additionally
    reads a `subst` block over a `.mutLoan` declared type; `Gen.IsMutLoanRule` is
    `False` on every non-`base` element, so on the fragment the extension is
    empty and the head extractions convert back. -/
theorem Gen.asMutLoan?_isSome_of_blk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hr : g.IsMutLoanRule)
    (h : g.asMutLoanB?.isSome = true) : g.asMutLoan?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr id
  | flip _ => exact absurd hr id
  | both _ _ => exact absurd hr id

/-- **The fragment**: every element is one of the three rules. -/
def GenChain.AllMutLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.IsMutLoanRule
  | _, _, .cons g c => g.IsMutLoanRule ∧ c.AllMutLoanRule

/-! ### The element facts, and exactly which of them reduce

§61.7(4) records that a *positive* fact about an element view is not `rfl`.  That
is true, but the reason is sharper than "the `some` branch destructures a
subtype": a `Subtype`'s property is a **`Prop`**, so proof irrelevance carries it
past `Option.isSome` without ever being unfolded.  Two things actually block the
reduction, and only two:

1. a `cases hh : v with` on the sub-view's answer, which compiles to an
   `Option.rec` at a **dependent** motive `fun t => v = t → …`;
2. a `subst` of an endpoint equation inside the sub-view, which leaves an
   `Eq.rec` at a variable that is not `rfl` in general.

Obstruction 1 is removable by writing the view with `Option.map` / `Option.bind`,
which is what the five element views below now do — and with it,
`Gen.asMutLoan?`'s positive fact **is** `rfl`, the first in the development.
`Gen.asMutLoanSameLast?` and `Gen.asMutLoanDeadLeftFirst?` still fail, because
`SubtypeVT.descMutLoanSame?` and `descMutLoanDeadLeft?` hit obstruction 2 — they
`subst` `hv`.  Removing that means restating those two views over
`SubtypeVT.castEnds` instead, and is the concrete prerequisite for a
dispatch-completeness proof of this fragment (§62.6 of
`reports/report-nodes-gate-agent.md`).

The negative facts are all `rfl` and always were. -/

theorem Gen.asMutLoan?_isSome_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .mutLoan α τ) (hv' : b = .mutLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.asMutLoan? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoan hv hv' hle hin)))).isSome = true := rfl

theorem Gen.asMutLoan?_none_mutLoanSame {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = τ) (hv' : b = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asMutLoan? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanSame hv hv' hin))) = none := rfl

theorem Gen.asMutLoan?_none_mutLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = .mutLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asMutLoan? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanDeadLeft hv hv' hd hin))) = none := rfl

theorem Gen.asMutLoanDeadLeftFirst?_none_mutLoan {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .mutLoan α τ) (hv' : b = .mutLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asMutLoanDeadLeftFirst? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoan hv hv' hle hin))) = none := rfl

theorem Gen.asMutLoanDeadLeftFirst?_none_mutLoanSame {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = τ) (hv' : b = .mutLoan α τ')
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asMutLoanDeadLeftFirst? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanSame hv hv' hin))) = none := rfl

/-! ### §62.6 item 1 — the two missing positive element facts

§62.5 diagnosed these as blocked by "obstruction 2": `SubtypeVT.descMutLoanSame?`
and `descMutLoanDeadLeft?` `subst` an endpoint equation, leaving an `Eq.rec` at a
variable, and §62.6 item 1 briefed restating both views over
`SubtypeVT.castEnds`.

**No restatement is needed.**  The obstruction is real — the two statements below
are *not* `rfl` — but it is removed by `subst`ing the **same** equations in the
lemma before appealing to `rfl`.  `subst` rewrites the goal so that the equation
proof appearing inside the view's own `Eq.rec` becomes literally `rfl`, and the
`Eq.rec` then reduces.  Two tactic tokens in place of a restatement of two core
views; no use site anywhere changes. -/

/-- **A `Subtype-MutableLoan-Same` element IS a mutable-loan introduction.**
    ⚠ Not `rfl`: see the section note. -/
theorem Gen.asMutLoanSameLast?_isSome_mutLoanSame {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = τ) (hv' : b = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.asMutLoanSameLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanSame hv hv' hin)))).isSome = true := by
  subst hv; subst hv'; rfl

/-- **A `Subtype-MutableLoan-Dead-Left` element IS a dead-loan elimination.** -/
theorem Gen.asMutLoanDeadLeftFirst?_isSome_mutLoanDeadLeft {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = .mutLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.asMutLoanDeadLeftFirst? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanDeadLeft hv hv' hd hin)))).isSome = true := by
  subst hv; subst hv'; rfl

/-! ### §62.6 item 2/3 — the chain lifts and the head extractions

§62.6 listed four chain-lift lemmas and two extraction lemmas as "the same
three-line shape as the two `asLoanCancel?_isSome_of_pairStep_*` lemmas already
in the tree".  Three of the six were **not** that shape, and the reason is worth
recording because it revives §61.7(4)'s diagnosis that §62.5 discarded:

> `GenChain.asMutLoanSame?`, `asMutLoanDeadLeft?` and `asMutLoan?` each opened
> their sub-view's answer with `obtain ⟨…, hdesc, hnodes⟩ := w`, which
> destructures the carried `Subtype`'s **property** — an `And`.  The elaborated
> body is then `And.rec … ⋯`, and `⋯` is opaque even when `w` is a literal.  So
> **`And.rec` *is* a real obstruction** — §61.7(4) was right about it and §62.5
> was wrong to discard it; what §62.5 got right is that it is not the *only* one
> and not the one blocking `Gen.asMutLoan?`.

The fix is body-only, and it is the chain-level twin of §62.3's `Option.map`
rewrite: **project, do not destructure**.  All three views now build their answer
from `w.1`, `w.2.1`, … so that `some` is the head of the term unconditionally.
`GenChain.asMutLoan?`'s `cons` case additionally replaced its `injection` +
`subst` of the middle equation by `GenChain.castLeft`, for the same reason.
Signatures, result types and every use site are unchanged. -/

/-- A one-element chain sees its element's comparison view. -/
theorem GenChain.asMutLoan?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutLoan?.isSome = true) :
    (GenChain.asMutLoan? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hc : g.asMutLoanB? with
  | none =>
      exact absurd (Gen.asMutLoanB?_isSome_of_F g (Gen.asMutLoanF?_isSome_of_blk g
          (Gen.asMutLoanBlk?_isSome_of_asMutLoan? g hg))) (by simp [hc])
  | some w => rfl

/-- …and a longer one composes the two halves. -/
theorem GenChain.asMutLoan?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b) (hg : g.asMutLoan?.isSome = true)
    (hc0 : c.asMutLoan?.isSome = true) :
    (GenChain.asMutLoan? (GenChain.cons g c)).isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hw : g.asMutLoanB? with
  | none =>
      exact absurd (Gen.asMutLoanB?_isSome_of_F g (Gen.asMutLoanF?_isSome_of_blk g
          (Gen.asMutLoanBlk?_isSome_of_asMutLoan? g hg))) (by simp [hw])
  | some w =>
      cases hv : c.asMutLoan? with
      | none => rw [hv] at hc0; exact absurd hc0 (by simp)
      | some v => rfl

/-- **The head extraction for the comparison view**: a chain of comparisons
    starts with one. -/
theorem GenChain.asMutLoan?_head {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b)
    (h : (GenChain.asMutLoan? (GenChain.cons g c)).isSome = true) :
    g.asMutLoanB?.isSome = true := by
  by_contra hg
  have hg' : g.asMutLoanB? = none := by
    cases hw : g.asMutLoanB? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asMutLoan? (GenChain.cons g c) = none by
    simp only [GenChain.asMutLoan?, hg']] at h
  exact absurd h (by simp)

/-- The same for a one-element chain. -/
theorem GenChain.asMutLoan?_head_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : (GenChain.asMutLoan? (GenChain.single g)).isSome = true) :
    g.asMutLoanB?.isSome = true := by
  by_contra hg
  have hg' : g.asMutLoanB? = none := by
    cases hw : g.asMutLoanB? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asMutLoan? (GenChain.single g) = none by
    simp only [GenChain.asMutLoan?, hg']] at h
  exact absurd h (by simp)

/-- A one-element chain ending in an introduction is one. -/
theorem GenChain.asMutLoanSame?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutLoanSameLast?.isSome = true) :
    (GenChain.asMutLoanSame? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoanSame?]
  cases hc : g.asMutLoanSameLast? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The introduction view lifts over `cons` unconditionally** — it reads the
    *last* element and re-prepends the front. -/
theorem GenChain.asMutLoanSame?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (ht : t.asMutLoanSame?.isSome = true) :
    (GenChain.asMutLoanSame? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoanSame?]
  cases hc : t.asMutLoanSame? with
  | none => rw [hc] at ht; exact absurd ht (by simp)
  | some w => rfl

/-- A one-element chain starting with an elimination is one. -/
theorem GenChain.asMutLoanDeadLeft?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.asMutLoanDeadLeft? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoanDeadLeft?]
  cases hc : g.asMutLoanDeadLeftFirst? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The elimination view is a head match**, so it lifts from the head alone. -/
theorem GenChain.asMutLoanDeadLeft?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.asMutLoanDeadLeft? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoanDeadLeft?]
  cases hc : g.asMutLoanDeadLeftFirst? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The head extraction for the elimination view.** -/
theorem GenChain.asMutLoanDeadLeft?_head {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b)
    (h : (GenChain.asMutLoanDeadLeft? (GenChain.cons g t)).isSome = true) :
    g.asMutLoanDeadLeftFirst?.isSome = true := by
  by_contra hg
  have hg' : g.asMutLoanDeadLeftFirst? = none := by
    cases hw : g.asMutLoanDeadLeftFirst? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asMutLoanDeadLeft? (GenChain.cons g t) = none by
    simp only [GenChain.asMutLoanDeadLeft?, hg']] at h
  exact absurd h (by simp)

/-- The same for a one-element chain. -/
theorem GenChain.asMutLoanDeadLeft?_head_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : (GenChain.asMutLoanDeadLeft? (GenChain.single g)).isSome = true) :
    g.asMutLoanDeadLeftFirst?.isSome = true := by
  by_contra hg
  have hg' : g.asMutLoanDeadLeftFirst? = none := by
    cases hw : g.asMutLoanDeadLeftFirst? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asMutLoanDeadLeft? (GenChain.single g) = none by
    simp only [GenChain.asMutLoanDeadLeft?, hg']] at h
  exact absurd h (by simp)

/-- **The segment scan lifts over `cons`**: whatever pair it found in the tail is
    still there, and the scan reaches it by recursing. -/
theorem GenChain.asLoanCancel?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m) :
    {b : Value} → (t : GenChain D Δ Γ p m b) →
    t.asLoanCancel?.isSome = true →
    (GenChain.asLoanCancel? (GenChain.cons g t)).isSome = true
  | _, .single h, ht => by
      simp only [GenChain.asLoanCancel?] at ht
      exact absurd ht (by simp)
  | _, .cons h t', ht => by
      simp only [GenChain.asLoanCancel?]
      cases hs : g.pairStep? h with
      | some r => rfl
      | none =>
          cases hcn : g.pairContract? h with
          | some r => rfl
          | none =>
              cases hr : GenChain.asLoanCancel? (GenChain.cons h t') with
              | none => rw [hr] at ht; exact absurd ht (by simp)
              | some v => rfl

/-! ### The three rewrite rows, at arbitrary endpoint equations

`SubtypeT.pairRewrite?_isSome_introLoan` / `…_loanElim` are stated on pairs given
by constructor with `rfl` endpoint equations, which is how a *probe* presents
one.  A completeness induction does not: `cases` on the rule hands back general
equations.  The three lemmas below are the general form, and they are proved by
the §63.5 device — `subst` the equations, identify the middle by `injection`,
and replace the residual proof of `x = x` by `rfl` (definitional proof
irrelevance) so that the view's own `Eq.rec` reduces. -/

/-- Row 1 of §62.2 — the cancellation — at arbitrary endpoint equations. -/
theorem Gen.pairStep?_isSome_row1 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α α₂ : Option Lifetime} {τ τ' τ₂ τ₃ : Value}
    (hv : a = τ) (hv' : m = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .mutLoan α₂ τ₂) (hw' : b = τ₃) (hd : LftDead Γ α₂)
    (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanSame hv hv' hin))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.mutLoanDeadLeft hw hw' hd hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-- Row 2 — an introduction followed by a comparison. -/
theorem Gen.pairStep?_isSome_row2 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α α₂ β : Option Lifetime} {τ τ' τ₂ τ₃ : Value}
    (hv : a = τ) (hv' : m = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .mutLoan α₂ τ₂) (hw' : b = .mutLoan β τ₃)
    (hle : LftLe Γ α₂ β) (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanSame hv hv' hin))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.mutLoan hw hw' hle hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-- Row 3 — a comparison followed by an elimination. -/
theorem Gen.pairStep?_isSome_row3 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α α₂ β : Option Lifetime} {τ τ' τ₂ τ₃ : Value}
    (hv : a = .mutLoan α τ) (hv' : m = .mutLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .mutLoan α₂ τ₂) (hw' : b = τ₃) (hd : LftDead Γ α₂)
    (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoan hv hv' hle hin))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.mutLoanDeadLeft hw hw' hd hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-- The introduction view declines a comparison. -/
theorem Gen.asMutLoanSameLast?_none_mutLoan {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .mutLoan α τ) (hv' : b = .mutLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asMutLoanSameLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoan hv hv' hle hin))) = none := rfl

/-- …and an elimination. -/
theorem Gen.asMutLoanSameLast?_none_mutLoanDeadLeft {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = .mutLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asMutLoanSameLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanDeadLeft hv hv' hd hin))) = none := rfl

/-! ### The pair classification on the fragment

⚠ Both lemmas are stated at **general `p`** although they are only ever true at
`covariant`: `Gen.IsMutLoanRule` already forces the variance, and casing a `Gen`
at a *fixed* `.covariant` fails — `Gen.flip`'s index is `p.reverse`, and
`Variance.covariant =?= ?p.reverse` is not solvable by dependent elimination.
The variance is fixed *after* both elements have been opened, not before. -/

/-- **An elimination on the right makes the pair rewrite**, provided the left
    element is not itself an elimination.  Rows 1 and 3 of §62.2. -/
theorem Gen.pairStep?_isSome_of_elimRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.IsMutLoanRule)
    (hgnd : g.asMutLoanDeadLeftFirst? = none) (hh : h.IsMutLoanRule)
    (hhd : h.asMutLoanDeadLeftFirst?.isSome = true) :
    (g.pairStep? h).isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases h with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | flip _ => exact False.elim hh
      | both _ _ => exact False.elim hh
      | base hh₀ =>
          cases hg₀ with
          | contravariant _ => exact False.elim hg
          | invariant _ _ => exact False.elim hg
          | covariant g₁ =>
              cases hh₀ with
              | covariant h₁ =>
                  cases g₁ with
                  | mutLoan hv hv' hle hin =>
                      cases h₁ with
                      | mutLoanDeadLeft hw hw' hd hin' =>
                          exact Gen.pairStep?_isSome_row3 hv hv' hle hin hw hw'
                            hd hin'
                      | mutLoan hw hw' hle' hin' =>
                          rw [Gen.asMutLoanDeadLeftFirst?_none_mutLoan hw hw'
                            hle' hin'] at hhd
                          exact absurd hhd (by simp)
                      | mutLoanSame hw hw' hin' =>
                          rw [Gen.asMutLoanDeadLeftFirst?_none_mutLoanSame hw
                            hw' hin'] at hhd
                          exact absurd hhd (by simp)
                      | _ => exact False.elim hh
                  | mutLoanSame hv hv' hin =>
                      cases h₁ with
                      | mutLoanDeadLeft hw hw' hd hin' =>
                          exact Gen.pairStep?_isSome_row1 hv hv' hin hw hw' hd
                            hin'
                      | mutLoan hw hw' hle' hin' =>
                          rw [Gen.asMutLoanDeadLeftFirst?_none_mutLoan hw hw'
                            hle' hin'] at hhd
                          exact absurd hhd (by simp)
                      | mutLoanSame hw hw' hin' =>
                          rw [Gen.asMutLoanDeadLeftFirst?_none_mutLoanSame hw
                            hw' hin'] at hhd
                          exact absurd hhd (by simp)
                      | _ => exact False.elim hh
                  | mutLoanDeadLeft hv hv' hd hin =>
                      have hs := Gen.asMutLoanDeadLeftFirst?_isSome_mutLoanDeadLeft
                        hv hv' hd hin
                      rw [hgnd] at hs
                      exact absurd hs (by simp)
                  | _ => exact False.elim hg

/-- **An introduction on the left and a comparison on the right make the pair
    rewrite.**  Row 2 of §62.2. -/
theorem Gen.pairStep?_isSome_of_introLeft {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.IsMutLoanRule)
    (hgs : g.asMutLoanSameLast?.isSome = true) (hh : h.IsMutLoanRule)
    (hhc : h.asMutLoan?.isSome = true) :
    (g.pairStep? h).isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases h with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | flip _ => exact False.elim hh
      | both _ _ => exact False.elim hh
      | base hh₀ =>
          cases hg₀ with
          | contravariant _ => exact False.elim hg
          | invariant _ _ => exact False.elim hg
          | covariant g₁ =>
              cases hh₀ with
              | covariant h₁ =>
                  cases g₁ with
                  | mutLoanSame hv hv' hin =>
                      cases h₁ with
                      | mutLoan hw hw' hle' hin' =>
                          exact Gen.pairStep?_isSome_row2 hv hv' hin hw hw' hle'
                            hin'
                      | mutLoanSame hw hw' hin' =>
                          rw [Gen.asMutLoan?_none_mutLoanSame hw hw' hin'] at hhc
                          exact absurd hhc (by simp)
                      | mutLoanDeadLeft hw hw' hd hin' =>
                          rw [Gen.asMutLoan?_none_mutLoanDeadLeft hw hw' hd
                            hin'] at hhc
                          exact absurd hhc (by simp)
                      | _ => exact False.elim hh
                  | mutLoan hv hv' hle hin =>
                      rw [Gen.asMutLoanSameLast?_none_mutLoan hv hv' hle hin]
                        at hgs
                      exact absurd hgs (by simp)
                  | mutLoanDeadLeft hv hv' hd hin =>
                      rw [Gen.asMutLoanSameLast?_none_mutLoanDeadLeft hv hv' hd
                        hin] at hgs
                      exact absurd hgs (by simp)
                  | _ => exact False.elim hg

/-! ### The trichotomy, and the coverage theorem

An element of the fragment is a comparison, an introduction **or** an
elimination, and each of the three excludes the other two — the six `…_none_…`
facts, all `rfl`.  That exclusivity is what lets the pair classification of
§63.7 be applied: it needs to know not only what the right element *is* but what
the left element is **not**. -/

/-- **The element trichotomy on the fragment.** -/
theorem Gen.mutLoanRule_view {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hg : g.IsMutLoanRule) :
    (g.asMutLoan?.isSome = true ∧ g.asMutLoanSameLast? = none ∧
        g.asMutLoanDeadLeftFirst? = none) ∨
      (g.asMutLoanSameLast?.isSome = true ∧ g.asMutLoan? = none ∧
        g.asMutLoanDeadLeftFirst? = none) ∨
      (g.asMutLoanDeadLeftFirst?.isSome = true ∧ g.asMutLoan? = none ∧
        g.asMutLoanSameLast? = none) := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases hg₀ with
      | contravariant _ => exact False.elim hg
      | invariant _ _ => exact False.elim hg
      | covariant g₁ =>
          cases g₁ with
          | mutLoan hv hv' hle hin =>
              exact Or.inl ⟨Gen.asMutLoan?_isSome_mutLoan hv hv' hle hin,
                Gen.asMutLoanSameLast?_none_mutLoan hv hv' hle hin,
                Gen.asMutLoanDeadLeftFirst?_none_mutLoan hv hv' hle hin⟩
          | mutLoanSame hv hv' hin =>
              exact Or.inr (Or.inl
                ⟨Gen.asMutLoanSameLast?_isSome_mutLoanSame hv hv' hin,
                  Gen.asMutLoan?_none_mutLoanSame hv hv' hin,
                  Gen.asMutLoanDeadLeftFirst?_none_mutLoanSame hv hv' hin⟩)
          | mutLoanDeadLeft hv hv' hd hin =>
              exact Or.inr (Or.inr
                ⟨Gen.asMutLoanDeadLeftFirst?_isSome_mutLoanDeadLeft hv hv' hd
                    hin,
                  Gen.asMutLoan?_none_mutLoanDeadLeft hv hv' hd hin,
                  Gen.asMutLoanSameLast?_none_mutLoanDeadLeft hv hv' hd hin⟩)
          | _ => exact False.elim hg

/-- **Dispatch completeness on the mutable-loan fragment.**  The first coverage
    theorem in this development: a statement about *all* chains of a shape, not
    a probe on one.

    On a chain every element of which is a `base` at a covariant
    `Subtype-MutableLoan`, `-MutableLoan-Same` or `-MutableLoan-Dead-Left`, one
    of `composeMutLoan`, `composeMutLoanSame`, `composeMutLoanDeadLeft`,
    `composeLoanCancel` **fires** — `composeFuel`'s fallback is unreachable on
    the fragment.  No `Reachable`, no `Fresh`, no `Normal` and no `NoRefl`
    hypothesis: `Subtype-Refl` is simply not in the fragment. -/
theorem GenChain.mutLoanFragment_covered {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllMutLoanRule →
    c.asMutLoan?.isSome = true ∨ c.asMutLoanSame?.isSome = true ∨
      c.asMutLoanDeadLeft?.isSome = true ∨ c.asLoanCancel?.isSome = true
  | _, _, .single g, hall => by
      have hg : g.IsMutLoanRule := hall
      rcases Gen.mutLoanRule_view g hg with ⟨hc, _, _⟩ | ⟨hs, _, _⟩ | ⟨hd, _, _⟩
      · exact Or.inl (GenChain.asMutLoan?_isSome_single g hc)
      · exact Or.inr (Or.inl (GenChain.asMutLoanSame?_isSome_single g hs))
      · exact Or.inr (Or.inr (Or.inl
          (GenChain.asMutLoanDeadLeft?_isSome_single g hd)))
  | _, _, .cons g t, hall => by
      have hall' : g.IsMutLoanRule ∧ t.AllMutLoanRule := hall
      have ih := GenChain.mutLoanFragment_covered t hall'.2
      rcases Gen.mutLoanRule_view g hall'.1 with
        ⟨hc, _, hgnd⟩ | ⟨hs, _, hgnd⟩ | ⟨hd, _, _⟩
      -- the head is a comparison
      · rcases ih with ih | ih | ih | ih
        · exact Or.inl (GenChain.asMutLoan?_isSome_cons g t hc ih)
        · exact Or.inr (Or.inl (GenChain.asMutLoanSame?_isSome_cons g t ih))
        · -- the tail starts with an elimination: row 3 fires on the pair
          cases t with
          | single h =>
              have hh : h.IsMutLoanRule := hall'.2
              have hhd := GenChain.asMutLoanDeadLeft?_head_single h ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                  (Gen.pairStep?_isSome_of_elimRight g h hall'.1 hgnd hh hhd))))
          | cons h t' =>
              have hh : h.IsMutLoanRule := hall'.2.1
              have hhd := GenChain.asMutLoanDeadLeft?_head h t' ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                  (Gen.pairStep?_isSome_of_elimRight g h hall'.1 hgnd hh hhd))))
        · exact Or.inr (Or.inr (Or.inr
            (GenChain.asLoanCancel?_isSome_cons g t ih)))
      -- the head is an introduction
      · rcases ih with ih | ih | ih | ih
        · -- the tail starts with a comparison: row 2 fires on the pair
          cases t with
          | single h =>
              have hh : h.IsMutLoanRule := hall'.2
              have hhc := Gen.asMutLoan?_isSome_of_blk h hh
                (GenChain.asMutLoan?_head_single h ih)
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                  (Gen.pairStep?_isSome_of_introLeft g h hall'.1 hs hh hhc))))
          | cons h t' =>
              have hh : h.IsMutLoanRule := hall'.2.1
              have hhc := Gen.asMutLoan?_isSome_of_blk h hh
                (GenChain.asMutLoan?_head h t' ih)
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                  (Gen.pairStep?_isSome_of_introLeft g h hall'.1 hs hh hhc))))
        · exact Or.inr (Or.inl (GenChain.asMutLoanSame?_isSome_cons g t ih))
        · -- the tail starts with an elimination: row 1 fires on the pair
          cases t with
          | single h =>
              have hh : h.IsMutLoanRule := hall'.2
              have hhd := GenChain.asMutLoanDeadLeft?_head_single h ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                  (Gen.pairStep?_isSome_of_elimRight g h hall'.1 hgnd hh hhd))))
          | cons h t' =>
              have hh : h.IsMutLoanRule := hall'.2.1
              have hhd := GenChain.asMutLoanDeadLeft?_head h t' ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                  (Gen.pairStep?_isSome_of_elimRight g h hall'.1 hgnd hh hhd))))
        · exact Or.inr (Or.inr (Or.inr
            (GenChain.asLoanCancel?_isSome_cons g t ih)))
      -- the head is an elimination
      · exact Or.inr (Or.inr (Or.inl
          (GenChain.asMutLoanDeadLeft?_isSome_cons g t hd)))

/-! ### The borrow mirror, end to end

The five links of §63.3's coverage chain, composed.  These are the general
analogue of `Scratch/LoanGap.lean`'s `the_second_gap`: not a probe on a concrete
declaration context, but a statement about **every** chain of the shape. -/

/-- **A dead-right shared-borrow gate followed by the shared-borrow congruence
    is seen by the segment scan.** -/
theorem GenChain.asLoanCancel?_isSome_shrBorrowMirror {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a τ τ' : Value} {α β : Option Lifetime}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    (GenChain.asLoanCancel? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.cons (Gen.base (.covariant
          (SubtypeT.shrBorrowDeadRight (v₀ := a) (v₁ := .shrBorrow α τ) rfl hd
            hf hc)))
        (.single (Gen.base (.covariant
          (SubtypeT.shrBorrow (v₀ := .shrBorrow α τ) (v₁ := .shrBorrow β τ')
            rfl rfl hle hss)))))).isSome = true :=
  GenChain.asLoanCancel?_isSome_of_pairContract_single _ _
    (Gen.pairContract?_isSome_base hD hwa _ _
      (SubtypeVT.pairContract?_isSome_covariant hD hwa _ _
        (SubtypeT.pairContract?_isSome_shrBorrowMirror hD hwa hd hf hc hle
          hss)))

/-- **…and so is the mutable one.** -/
theorem GenChain.asLoanCancel?_isSome_mutBorrowMirror {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a τ_p τ_c τ'_p τ'_c : Value}
    {α β : Option Lifetime}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hpc : Compat D τ_p τ_c)
    (hc : Compat D a (.mutBorrow α τ_p τ_c)) (hle : LftGe Γ α β)
    (hp : SubtypeT D Δ Γ τ'_p τ_p) (hcc : SubtypeT D Δ Γ τ_c τ'_c) :
    (GenChain.asLoanCancel? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.cons (Gen.base (.covariant
          (SubtypeT.mutBorrowDeadRight (v₀ := a) (v₁ := .mutBorrow α τ_p τ_c)
            rfl hd hf hpc hc)))
        (.single (Gen.base (.covariant
          (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c)
            (v₁ := .mutBorrow β τ'_p τ'_c) rfl rfl hle hp hcc)))))).isSome
      = true :=
  GenChain.asLoanCancel?_isSome_of_pairContract_single _ _
    (Gen.pairContract?_isSome_base hD hwa _ _
      (SubtypeVT.pairContract?_isSome_covariant hD hwa _ _
        (SubtypeT.pairContract?_isSome_mutBorrowMirror hD hwa hd hf hpc hc hle
          hp hcc)))

/-! ## §64 — The SHARED-loan mirror of the coverage theorem

§63.10.3(1): the mutable-loan fragment argument, transported to
`Subtype-SharedLoan`, `-SharedLoan-Right` and `-SharedLoan-Dead-Left`.  No new
idea is involved — the shared side of `SubtypeT.pairRewrite?` already carries the
same three rows, and `Gen.cancelShr?` already mirrors `Gen.cancelMut?`.  What was
missing is the **element facts**: `Gen.asShrLoan?`, `asShrLoanRightLast?` and
`asShrLoanDeadLeftFirst?` had no positive *or* negative fact in the tree.

⚠ Four shared-side view **bodies** had to be repaired first, by §63.6's
"project, don't destructure" rule: `Gen.asShrLoan?` opened its sub-view with
`cases hh : … with` (obstruction 1) and `obtain` (`And.rec`), and the `cons`
cases of `GenChain.asShrLoan?`, `asShrLoanRight?` and `asShrLoanDeadLeft?` did
the same.  Their **types are unchanged**; only the bodies are, and they are now
byte-parallel to the mutable ones.

The shared side is in one respect *simpler* than the mutable one: shared loans
have **no** forget-back-gated introduction — there is no `Subtype-SharedLoan-Right`
analogue of `Subtype-MutableLoan-Right` — so the fragment below is the whole
shared-loan rule set bar `Subtype-Refl` and `Subtype-Bot`. -/

/-- A derivation by one of the three structural shared-loan rules. -/
def SubtypeT.IsShrLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .shrLoan _ _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

/-- …at `covariant`. -/
def SubtypeVT.IsShrLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : SubtypeVT D Δ Γ p a b → Prop
  | .covariant h => h.IsShrLoanRule
  | _ => False

/-- …as a chain element. -/
def Gen.IsShrLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => h.IsShrLoanRule
  | _ => False

/-- The shared mirror of `Gen.asMutLoan?_isSome_of_blk`. -/
theorem Gen.asShrLoan?_isSome_of_blk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hr : g.IsShrLoanRule)
    (h : g.asShrLoanB?.isSome = true) : g.asShrLoan?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr id
  | flip _ => exact absurd hr id
  | both _ _ => exact absurd hr id

/-- **The shared fragment**: every element is one of the three rules. -/
def GenChain.AllShrLoanRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.IsShrLoanRule
  | _, _, .cons g c => g.IsShrLoanRule ∧ c.AllShrLoanRule

/-! ### The nine element facts

Seven are `rfl` — the same reduction §63.6 unlocked for the mutable side, now
available on the shared side because the four view bodies were repaired above.
The two positive facts about views that `subst` an endpoint equation
(`descShrLoanRight?`, `descShrLoanDeadLeft?`) need §62.6's two tactic tokens
instead of a restatement. -/

theorem Gen.asShrLoan?_isSome_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .shrLoan α τ) (hv' : b = .shrLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.asShrLoan? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoan hv hv' hle hin)))).isSome = true := rfl

theorem Gen.asShrLoan?_none_shrLoanRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = τ) (hv' : b = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asShrLoan? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoanRight hv hv' hin))) = none := rfl

theorem Gen.asShrLoan?_none_shrLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = .shrLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asShrLoan? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoanDeadLeft hv hv' hd hin))) = none := rfl

theorem Gen.asShrLoanDeadLeftFirst?_none_shrLoan {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .shrLoan α τ) (hv' : b = .shrLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asShrLoanDeadLeftFirst? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoan hv hv' hle hin))) = none := rfl

theorem Gen.asShrLoanDeadLeftFirst?_none_shrLoanRight {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = τ) (hv' : b = .shrLoan α τ')
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asShrLoanDeadLeftFirst? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoanRight hv hv' hin))) = none := rfl

theorem Gen.asShrLoanRightLast?_none_shrLoan {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .shrLoan α τ) (hv' : b = .shrLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asShrLoanRightLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoan hv hv' hle hin))) = none := rfl

theorem Gen.asShrLoanRightLast?_none_shrLoanDeadLeft {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = .shrLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.asShrLoanRightLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoanDeadLeft hv hv' hd hin))) = none := rfl

/-- **A `Subtype-SharedLoan-Right` element IS a shared-loan introduction.**
    ⚠ Not `rfl`: `descShrLoanRight?` `subst`s `hv`. -/
theorem Gen.asShrLoanRightLast?_isSome_shrLoanRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = τ) (hv' : b = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.asShrLoanRightLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoanRight hv hv' hin)))).isSome = true := by
  subst hv; subst hv'; rfl

/-- **A `Subtype-SharedLoan-Dead-Left` element IS a dead-loan elimination.** -/
theorem Gen.asShrLoanDeadLeftFirst?_isSome_shrLoanDeadLeft {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = .shrLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.asShrLoanDeadLeftFirst? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrLoanDeadLeft hv hv' hd hin)))).isSome = true := by
  subst hv; subst hv'; rfl

/-! ### The chain lifts and the head extractions, shared side -/

theorem GenChain.asShrLoan?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asShrLoan?.isSome = true) :
    (GenChain.asShrLoan? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asShrLoan?]
  cases hc : g.asShrLoanB? with
  | none =>
      exact absurd (Gen.asShrLoanB?_isSome_of_F g (Gen.asShrLoanF?_isSome_of_blk g
          (Gen.asShrLoanBlk?_isSome_of_asShrLoan? g hg))) (by simp [hc])
  | some w => rfl

theorem GenChain.asShrLoan?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b) (hg : g.asShrLoan?.isSome = true)
    (hc0 : c.asShrLoan?.isSome = true) :
    (GenChain.asShrLoan? (GenChain.cons g c)).isSome = true := by
  simp only [GenChain.asShrLoan?]
  cases hw : g.asShrLoanB? with
  | none =>
      exact absurd (Gen.asShrLoanB?_isSome_of_F g (Gen.asShrLoanF?_isSome_of_blk g
          (Gen.asShrLoanBlk?_isSome_of_asShrLoan? g hg))) (by simp [hw])
  | some w =>
      cases hv : c.asShrLoan? with
      | none => rw [hv] at hc0; exact absurd hc0 (by simp)
      | some v => rfl

/-- **The head extraction for the structural shared-loan view.** -/
theorem GenChain.asShrLoan?_head {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b)
    (h : (GenChain.asShrLoan? (GenChain.cons g c)).isSome = true) :
    g.asShrLoanB?.isSome = true := by
  by_contra hg
  have hg' : g.asShrLoanB? = none := by
    cases hw : g.asShrLoanB? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asShrLoan? (GenChain.cons g c) = none by
    simp only [GenChain.asShrLoan?, hg']] at h
  exact absurd h (by simp)

/-- The same for a one-element chain. -/
theorem GenChain.asShrLoan?_head_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : (GenChain.asShrLoan? (GenChain.single g)).isSome = true) :
    g.asShrLoanB?.isSome = true := by
  by_contra hg
  have hg' : g.asShrLoanB? = none := by
    cases hw : g.asShrLoanB? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asShrLoan? (GenChain.single g) = none by
    simp only [GenChain.asShrLoan?, hg']] at h
  exact absurd h (by simp)

theorem GenChain.asShrLoanRight?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asShrLoanRightLast?.isSome = true) :
    (GenChain.asShrLoanRight? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asShrLoanRight?]
  cases hc : g.asShrLoanRightLast? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The introduction view lifts over `cons` unconditionally** — it reads the
    *last* element and re-prepends the front. -/
theorem GenChain.asShrLoanRight?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (ht : t.asShrLoanRight?.isSome = true) :
    (GenChain.asShrLoanRight? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asShrLoanRight?]
  cases hc : t.asShrLoanRight? with
  | none => rw [hc] at ht; exact absurd ht (by simp)
  | some w => rfl

theorem GenChain.asShrLoanDeadLeft?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.asShrLoanDeadLeft? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asShrLoanDeadLeft?]
  cases hc : g.asShrLoanDeadLeftFirst? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The elimination view is a head match**, so it lifts from the head alone. -/
theorem GenChain.asShrLoanDeadLeft?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.asShrLoanDeadLeft? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asShrLoanDeadLeft?]
  cases hc : g.asShrLoanDeadLeftFirst? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The head extraction for the shared elimination view.** -/
theorem GenChain.asShrLoanDeadLeft?_head {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b)
    (h : (GenChain.asShrLoanDeadLeft? (GenChain.cons g t)).isSome = true) :
    g.asShrLoanDeadLeftFirst?.isSome = true := by
  by_contra hg
  have hg' : g.asShrLoanDeadLeftFirst? = none := by
    cases hw : g.asShrLoanDeadLeftFirst? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asShrLoanDeadLeft? (GenChain.cons g t) = none by
    simp only [GenChain.asShrLoanDeadLeft?, hg']] at h
  exact absurd h (by simp)

/-- The same for a one-element chain. -/
theorem GenChain.asShrLoanDeadLeft?_head_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : (GenChain.asShrLoanDeadLeft? (GenChain.single g)).isSome = true) :
    g.asShrLoanDeadLeftFirst?.isSome = true := by
  by_contra hg
  have hg' : g.asShrLoanDeadLeftFirst? = none := by
    cases hw : g.asShrLoanDeadLeftFirst? with
    | none => rfl
    | some w => rw [hw] at hg; exact absurd rfl hg
  rw [show GenChain.asShrLoanDeadLeft? (GenChain.single g) = none by
    simp only [GenChain.asShrLoanDeadLeft?, hg']] at h
  exact absurd h (by simp)

/-! ### The three shared rewrite rows, at arbitrary endpoint equations -/

/-- Shared row 1 — the cancellation. -/
theorem Gen.pairStep?_isSome_shrRow1 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α α₂ : Option Lifetime} {τ τ' τ₂ τ₃ : Value}
    (hv : a = τ) (hv' : m = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .shrLoan α₂ τ₂) (hw' : b = τ₃) (hd : LftDead Γ α₂)
    (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrLoanRight hv hv' hin))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.shrLoanDeadLeft hw hw' hd hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-- Shared row 2 — an introduction followed by a comparison. -/
theorem Gen.pairStep?_isSome_shrRow2 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α α₂ β : Option Lifetime} {τ τ' τ₂ τ₃ : Value}
    (hv : a = τ) (hv' : m = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .shrLoan α₂ τ₂) (hw' : b = .shrLoan β τ₃)
    (hle : LftLe Γ α₂ β) (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrLoanRight hv hv' hin))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.shrLoan hw hw' hle hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-- Shared row 3 — a comparison followed by an elimination. -/
theorem Gen.pairStep?_isSome_shrRow3 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α α₂ β : Option Lifetime} {τ τ' τ₂ τ₃ : Value}
    (hv : a = .shrLoan α τ) (hv' : m = .shrLoan β τ') (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .shrLoan α₂ τ₂) (hw' : b = τ₃) (hd : LftDead Γ α₂)
    (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrLoan hv hv' hle hin))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.shrLoanDeadLeft hw hw' hd hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-! ### The pair classification on the shared fragment

⚠ Stated at **general `p`** for the reason §63.7 gives: `Gen.IsShrLoanRule`
already forces the variance, and casing a `Gen` at a *fixed* `.covariant` fails
because `Gen.flip`'s index is `p.reverse`. -/

/-- **An elimination on the right makes the pair rewrite**, provided the left
    element is not itself an elimination.  Shared rows 1 and 3. -/
theorem Gen.pairStep?_isSome_of_shrElimRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.IsShrLoanRule)
    (hgnd : g.asShrLoanDeadLeftFirst? = none) (hh : h.IsShrLoanRule)
    (hhd : h.asShrLoanDeadLeftFirst?.isSome = true) :
    (g.pairStep? h).isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases h with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | flip _ => exact False.elim hh
      | both _ _ => exact False.elim hh
      | base hh₀ =>
          cases hg₀ with
          | contravariant _ => exact False.elim hg
          | invariant _ _ => exact False.elim hg
          | covariant g₁ =>
              cases hh₀ with
              | covariant h₁ =>
                  cases g₁ with
                  | shrLoan hv hv' hle hin =>
                      cases h₁ with
                      | shrLoanDeadLeft hw hw' hd hin' =>
                          exact Gen.pairStep?_isSome_shrRow3 hv hv' hle hin hw
                            hw' hd hin'
                      | shrLoan hw hw' hle' hin' =>
                          rw [Gen.asShrLoanDeadLeftFirst?_none_shrLoan hw hw'
                            hle' hin'] at hhd
                          exact absurd hhd (by simp)
                      | shrLoanRight hw hw' hin' =>
                          rw [Gen.asShrLoanDeadLeftFirst?_none_shrLoanRight hw
                            hw' hin'] at hhd
                          exact absurd hhd (by simp)
                      | _ => exact False.elim hh
                  | shrLoanRight hv hv' hin =>
                      cases h₁ with
                      | shrLoanDeadLeft hw hw' hd hin' =>
                          exact Gen.pairStep?_isSome_shrRow1 hv hv' hin hw hw'
                            hd hin'
                      | shrLoan hw hw' hle' hin' =>
                          rw [Gen.asShrLoanDeadLeftFirst?_none_shrLoan hw hw'
                            hle' hin'] at hhd
                          exact absurd hhd (by simp)
                      | shrLoanRight hw hw' hin' =>
                          rw [Gen.asShrLoanDeadLeftFirst?_none_shrLoanRight hw
                            hw' hin'] at hhd
                          exact absurd hhd (by simp)
                      | _ => exact False.elim hh
                  | shrLoanDeadLeft hv hv' hd hin =>
                      have hs :=
                        Gen.asShrLoanDeadLeftFirst?_isSome_shrLoanDeadLeft hv
                          hv' hd hin
                      rw [hgnd] at hs
                      exact absurd hs (by simp)
                  | _ => exact False.elim hg

/-- **An introduction on the left and a comparison on the right make the pair
    rewrite.**  Shared row 2. -/
theorem Gen.pairStep?_isSome_of_shrIntroLeft {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.IsShrLoanRule)
    (hgs : g.asShrLoanRightLast?.isSome = true) (hh : h.IsShrLoanRule)
    (hhc : h.asShrLoan?.isSome = true) :
    (g.pairStep? h).isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases h with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hh
      | flip _ => exact False.elim hh
      | both _ _ => exact False.elim hh
      | base hh₀ =>
          cases hg₀ with
          | contravariant _ => exact False.elim hg
          | invariant _ _ => exact False.elim hg
          | covariant g₁ =>
              cases hh₀ with
              | covariant h₁ =>
                  cases g₁ with
                  | shrLoanRight hv hv' hin =>
                      cases h₁ with
                      | shrLoan hw hw' hle' hin' =>
                          exact Gen.pairStep?_isSome_shrRow2 hv hv' hin hw hw'
                            hle' hin'
                      | shrLoanRight hw hw' hin' =>
                          rw [Gen.asShrLoan?_none_shrLoanRight hw hw' hin']
                            at hhc
                          exact absurd hhc (by simp)
                      | shrLoanDeadLeft hw hw' hd hin' =>
                          rw [Gen.asShrLoan?_none_shrLoanDeadLeft hw hw' hd
                            hin'] at hhc
                          exact absurd hhc (by simp)
                      | _ => exact False.elim hh
                  | shrLoan hv hv' hle hin =>
                      rw [Gen.asShrLoanRightLast?_none_shrLoan hv hv' hle hin]
                        at hgs
                      exact absurd hgs (by simp)
                  | shrLoanDeadLeft hv hv' hd hin =>
                      rw [Gen.asShrLoanRightLast?_none_shrLoanDeadLeft hv hv' hd
                        hin] at hgs
                      exact absurd hgs (by simp)
                  | _ => exact False.elim hg

/-- **The element trichotomy on the shared fragment.** -/
theorem Gen.shrLoanRule_view {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hg : g.IsShrLoanRule) :
    (g.asShrLoan?.isSome = true ∧ g.asShrLoanRightLast? = none ∧
        g.asShrLoanDeadLeftFirst? = none) ∨
      (g.asShrLoanRightLast?.isSome = true ∧ g.asShrLoan? = none ∧
        g.asShrLoanDeadLeftFirst? = none) ∨
      (g.asShrLoanDeadLeftFirst?.isSome = true ∧ g.asShrLoan? = none ∧
        g.asShrLoanRightLast? = none) := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases hg₀ with
      | contravariant _ => exact False.elim hg
      | invariant _ _ => exact False.elim hg
      | covariant g₁ =>
          cases g₁ with
          | shrLoan hv hv' hle hin =>
              exact Or.inl ⟨Gen.asShrLoan?_isSome_shrLoan hv hv' hle hin,
                Gen.asShrLoanRightLast?_none_shrLoan hv hv' hle hin,
                Gen.asShrLoanDeadLeftFirst?_none_shrLoan hv hv' hle hin⟩
          | shrLoanRight hv hv' hin =>
              exact Or.inr (Or.inl
                ⟨Gen.asShrLoanRightLast?_isSome_shrLoanRight hv hv' hin,
                  Gen.asShrLoan?_none_shrLoanRight hv hv' hin,
                  Gen.asShrLoanDeadLeftFirst?_none_shrLoanRight hv hv' hin⟩)
          | shrLoanDeadLeft hv hv' hd hin =>
              exact Or.inr (Or.inr
                ⟨Gen.asShrLoanDeadLeftFirst?_isSome_shrLoanDeadLeft hv hv' hd
                    hin,
                  Gen.asShrLoan?_none_shrLoanDeadLeft hv hv' hd hin,
                  Gen.asShrLoanRightLast?_none_shrLoanDeadLeft hv hv' hd hin⟩)
          | _ => exact False.elim hg

/-- **Dispatch completeness on the shared-loan fragment.**  The mirror of
    `GenChain.mutLoanFragment_covered`.

    On a chain every element of which is a `base` at a covariant
    `Subtype-SharedLoan`, `-SharedLoan-Right` or `-SharedLoan-Dead-Left`, one of
    `composeShrLoan`, `composeShrLoanRight`, `composeShrLoanDeadLeft`,
    `composeLoanCancel` **fires** — `composeFuel`'s fallback is unreachable on
    the shared fragment too.  No `Reachable`, no `Fresh`, no `Normal` and no
    `NoRefl` hypothesis. -/
theorem GenChain.shrLoanFragment_covered {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllShrLoanRule →
    c.asShrLoan?.isSome = true ∨ c.asShrLoanRight?.isSome = true ∨
      c.asShrLoanDeadLeft?.isSome = true ∨ c.asLoanCancel?.isSome = true
  | _, _, .single g, hall => by
      have hg : g.IsShrLoanRule := hall
      rcases Gen.shrLoanRule_view g hg with ⟨hc, _, _⟩ | ⟨hs, _, _⟩ | ⟨hd, _, _⟩
      · exact Or.inl (GenChain.asShrLoan?_isSome_single g hc)
      · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_single g hs))
      · exact Or.inr (Or.inr (Or.inl
          (GenChain.asShrLoanDeadLeft?_isSome_single g hd)))
  | _, _, .cons g t, hall => by
      have hall' : g.IsShrLoanRule ∧ t.AllShrLoanRule := hall
      have ih := GenChain.shrLoanFragment_covered t hall'.2
      rcases Gen.shrLoanRule_view g hall'.1 with
        ⟨hc, _, hgnd⟩ | ⟨hs, _, hgnd⟩ | ⟨hd, _, _⟩
      -- the head is a comparison
      · rcases ih with ih | ih | ih | ih
        · exact Or.inl (GenChain.asShrLoan?_isSome_cons g t hc ih)
        · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_cons g t ih))
        · -- the tail starts with an elimination: shared row 3 fires
          cases t with
          | single h =>
              have hh : h.IsShrLoanRule := hall'.2
              have hhd := GenChain.asShrLoanDeadLeft?_head_single h ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                  (Gen.pairStep?_isSome_of_shrElimRight g h hall'.1 hgnd hh
                    hhd))))
          | cons h t' =>
              have hh : h.IsShrLoanRule := hall'.2.1
              have hhd := GenChain.asShrLoanDeadLeft?_head h t' ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                  (Gen.pairStep?_isSome_of_shrElimRight g h hall'.1 hgnd hh
                    hhd))))
        · exact Or.inr (Or.inr (Or.inr
            (GenChain.asLoanCancel?_isSome_cons g t ih)))
      -- the head is an introduction
      · rcases ih with ih | ih | ih | ih
        · -- the tail starts with a comparison: shared row 2 fires
          cases t with
          | single h =>
              have hh : h.IsShrLoanRule := hall'.2
              have hhc := Gen.asShrLoan?_isSome_of_blk h hh
                (GenChain.asShrLoan?_head_single h ih)
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                  (Gen.pairStep?_isSome_of_shrIntroLeft g h hall'.1 hs hh
                    hhc))))
          | cons h t' =>
              have hh : h.IsShrLoanRule := hall'.2.1
              have hhc := Gen.asShrLoan?_isSome_of_blk h hh
                (GenChain.asShrLoan?_head h t' ih)
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                  (Gen.pairStep?_isSome_of_shrIntroLeft g h hall'.1 hs hh
                    hhc))))
        · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_cons g t ih))
        · -- the tail starts with an elimination: shared row 1 fires
          cases t with
          | single h =>
              have hh : h.IsShrLoanRule := hall'.2
              have hhd := GenChain.asShrLoanDeadLeft?_head_single h ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                  (Gen.pairStep?_isSome_of_shrElimRight g h hall'.1 hgnd hh
                    hhd))))
          | cons h t' =>
              have hh : h.IsShrLoanRule := hall'.2.1
              have hhd := GenChain.asShrLoanDeadLeft?_head h t' ih
              exact Or.inr (Or.inr (Or.inr
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                  (Gen.pairStep?_isSome_of_shrElimRight g h hall'.1 hgnd hh
                    hhd))))
        · exact Or.inr (Or.inr (Or.inr
            (GenChain.asLoanCancel?_isSome_cons g t ih)))
      -- the head is an elimination
      · exact Or.inr (Or.inr (Or.inl
          (GenChain.asShrLoanDeadLeft?_isSome_cons g t hd)))

/-! ## §64 — Row 2, part one: what may FOLLOW a `Subtype-Bot`

§63.10.3(2) listed `Subtype-Bot` at a loan shape as *unanalysed*, with the note
"no view reads it".  ⚠ **That note is wrong and is retracted here**:
`Subtype-Bot` is the *first* case of `SubtypeVT.asForgetGate?`
(`ForgetBack.lean`), so a chain whose **last** element is `Subtype-Bot` is read
by `composeForgetGate`.  What was genuinely unanalysed is a `Subtype-Bot`
element that is **not** last.

This section settles that by enumeration.  `Subtype-Bot` concludes at
`v₁ = ⊥τ_b`, so a following element has `⊥τ_b` as its **left** endpoint, and
only seven of the nineteen `SubtypeT` rules admit a `⊥` there: every congruence
rule (`-MutableBorrow`, `-SharedBorrow`, `-MutableLoan`, `-SharedLoan`, `-Box`,
`-Tuple`, `-Adt`, `-Cons`, …) and both `…-Dead-Left` rules pin their left
endpoint to a *specific* constructor, and `⊥` is none of them.

The seven survivors split cleanly in two:

* `Subtype-Refl` — removed by `NoRefl`;
* `Subtype-Bot`, `-MutableBorrow-Dead-Right`, `-SharedBorrow-Dead-Right` — the
  three `asForgetGate?` rules;
* `Subtype-MutableLoan-Right`, `-MutableLoan-Same`, `-SharedLoan-Right` — the
  three loan **introductions**.

Both groups are read at the chain's *last* element by views that re-prepend the
whole front unchanged.  So a `Subtype-Bot` anywhere in a `NoRefl` chain forces
the last element into one of six rules, all of which have a view — which is why
row 2 does **not** contribute an obstruction of its own (§64 of
`reports/report-nodes-gate-agent.md`). -/

/-- **A rule that may follow `Subtype-Bot`**: one of the seven whose left
    endpoint is not pinned to a constructor. -/
def SubtypeT.BotSucc {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

/-- **The enumeration.**  A derivation whose left endpoint is `⊥τ_b` applies one
    of those seven rules; the other twelve pin the left endpoint to a
    constructor that `⊥` is not. -/
theorem SubtypeT.botSucc_of_bot_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b τ_b : Value} (h : SubtypeT D Δ Γ a b) (ha : a = .bot τ_b) :
    h.BotSucc := by
  cases h with
  | refl _ => exact True.intro
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | mutBorrow hv _ _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | shrBorrow hv _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | mutLoan hv _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | shrLoan hv _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | box hv _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | tuple hv _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | mutLoanDeadLeft hv _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | shrLoanDeadLeft hv _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | adt hv _ _ _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | cons hv _ _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | consAdt _ hv _ _ _ _ _ _ => exact absurd (ha.symm.trans hv) (by simp)
  | adtStruct _ hv _ _ _ _ _ _ => exact absurd (ha.symm.trans hv) (by simp)

/-- …at `covariant`. -/
def SubtypeVT.BotSucc {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : SubtypeVT D Δ Γ p a b → Prop
  | .covariant h => h.BotSucc
  | _ => False

/-- …as a chain element. -/
def Gen.BotSucc {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => h.BotSucc
  | _ => False

end BorrowCheck.BC
