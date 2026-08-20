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
      cases hh : h.descMutLoan? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ, β, τ', ha, hb, hlft, hc, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ, β, τ', ha, hb, hlft, .base hc, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends,
                hnp]
              exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simp only [Gen.nodes]
              exact hnd ▸ List.Sublist.refl _⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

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
      match g.asMutLoan? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, .single w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | _, _, .cons g c => by
      exact match g.asMutLoan?, c.asMutLoan? with
        | some w, some v => by
            obtain ⟨αg, τg, βg, τm, hag, hbg, hlg, gc, hgd, hgn⟩ := w
            obtain ⟨αc, τm', βc, τc', hac, hbc, hlc, cc, hcd, hcn⟩ := v
            have hmid := hbg.down.symm.trans hac.down
            injection hmid with hβ hτ
            subst hτ; subst hβ
            refine some ⟨αg, τg, βc, τc', hag, hbc,
              ⟨LftComp.trans hlg.down hlc.down⟩, .cons gc cc, ?_, ?_⟩
            · simp only [GenChain.measure_cons]
              exact Descends.add hgd hcd
            · simp only [GenChain.nodes]
              exact append_sublist_append hgn hcn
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
      cases hh : h.descShrLoan? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ, β, τ', ha, hb, hlft, hc, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ, β, τ', ha, hb, hlft, .base hc, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends,
                hnp]
              exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simp only [Gen.nodes]
              exact hnd ▸ List.Sublist.refl _⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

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
      match g.asShrLoan? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, .single w.2.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2⟩
  | _, _, .cons g c => by
      exact match g.asShrLoan?, c.asShrLoan? with
        | some w, some v => by
            obtain ⟨αg, τg, βg, τm, hag, hbg, hlg, gc, hgd, hgn⟩ := w
            obtain ⟨αc, τm', βc, τc', hac, hbc, hlc, cc, hcd, hcn⟩ := v
            have hmid := hbg.down.symm.trans hac.down
            injection hmid with hβ hτ
            subst hτ; subst hβ
            refine some ⟨αg, τg, βc, τc', hag, hbc,
              ⟨LftComp.trans hlg.down hlc.down⟩, .cons gc cc, ?_, ?_⟩
            · simp only [GenChain.measure_cons]
              exact Descends.add hgd hcd
            · simp only [GenChain.nodes]
              exact append_sublist_append hgn hcn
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
      cases hh : h.descMutBorrow? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ_p, τ_c, β, τ'_p, τ'_c, ha, hb, hlft,
            ⟨hpv, hpnp, hpsz, hpnd⟩, ⟨hcv, hcnp, hcsz, hcnd⟩⟩ := w
          exact some ⟨α, τ_p, τ_c, β, τ'_p, τ'_c, ha, hb, hlft,
            ⟨.base hpv, by
              refine ⟨?_, ?_⟩
              · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
                exact ⟨hpnp, Nat.le_refl _, Nat.le_of_lt hpsz, Or.inr hpsz⟩
              · simp only [Gen.nodes]; exact hpnd⟩,
            ⟨.base hcv, by
              refine ⟨?_, ?_⟩
              · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
                exact ⟨hcnp, Nat.le_refl _, Nat.le_of_lt hcsz, Or.inr hcsz⟩
              · simp only [Gen.nodes]; exact hcnd⟩⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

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
  | _, _, .single g => by
      exact match g.asMutBorrow? with
        | none => none
        | some w => by
            obtain ⟨α, τpg, τcg, β, τpb, τcb, ha, hb, hlft,
              ⟨gp, gpd, gpn⟩, ⟨gc, gcd, gcn⟩⟩ := w
            exact some ⟨α, τpg, τcg, β, τpb, τcb, ha, hb, hlft,
              ⟨.single gp, gpd, gpn⟩, ⟨.single gc, gcd, gcn⟩⟩
  | _, _, .cons g c => by
      exact match g.asMutBorrow?, c.asMutBorrow? with
        | some w, some v => by
            obtain ⟨αg, τpg, τcg, βg, τpm, τcm, hag, hbg, hlg,
              ⟨gp, gpd, gpn⟩, ⟨gc, gcd, gcn⟩⟩ := w
            obtain ⟨αc, τpm', τcm', βc, τpc', τcc', hac, hbc, hlc,
              ⟨cp, cpd, cpn⟩, ⟨cc, ccd, ccn⟩⟩ := v
            have hmid := hbg.down.symm.trans hac.down
            injection hmid with hβ hτp hτc
            subst hτp; subst hτc; subst hβ
            refine some ⟨αg, τpg, τcg, βc, τpc', τcc', hag, hbc,
              ⟨LftComp.trans hlg.down hlc.down⟩,
              ⟨.cons gp cp, ?_, ?_⟩, ⟨.cons gc cc, ?_, ?_⟩⟩
            · simp only [GenChain.measure_cons]; exact Descends.add gpd cpd
            · simp only [GenChain.nodes]; exact append_subperm_append gpn cpn
            · simp only [GenChain.measure_cons]; exact Descends.add gcd ccd
            · simp only [GenChain.nodes]; exact append_sublist_append gcn ccn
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
  | _, _, .single g => by
      exact match g.asShrBorrow? with
        | none => none
        | some w => by
            obtain ⟨α, τa, β, τb, ha, hb, hlft, hss⟩ := w
            exact some ⟨α, τa, β, τb, ha, hb, hlft, fun _ _ => hss.down⟩
  | _, _, .cons g c => by
      exact match g.asShrBorrow?, c.asShrBorrow? with
        | some w, some v => by
            obtain ⟨αg, τag, βg, τm, hag, hbg, hlg, hssg⟩ := w
            obtain ⟨αc, τm', βc, τb, hac, hbc, hlc, fc⟩ := v
            have hmid := hbg.down.symm.trans hac.down
            injection hmid with hβ hτ
            subst hτ; subst hβ
            exact some ⟨αg, τag, βc, τb, hag, hbc,
              ⟨LftComp.trans hlg.down hlc.down⟩,
              fun hD hw =>
                SharedSubtypeV.transV hD hw hssg.down
                  (fc hD ((hssg.down.wellFormed_iff hD).mp hw))⟩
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
      cases hh : h.descMutLoanSame? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ', build, hb, hin, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ', build, hb, .base hin, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
              exact ⟨hnp, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simp only [Gen.nodes]; exact hnd ▸ List.Sublist.refl _⟩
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
      cases hh : h.descShrLoanRight? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ', build, hb, hin, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ', build, hb, .base hin, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
              exact ⟨hnp, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simp only [Gen.nodes]; exact hnd ▸ List.Sublist.refl _⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The whole chain ends in a mutable-loan introduction.**  Reaches the last
    element via a `cons`-recursion, keeping the front unchanged; returns the
    content chain `a → τ'`, the covariance witness, `b = mutLoan α τ'`, and the
    measure/nodes bounds that order the recursion. -/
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
      | none => none
      | some w => by
          obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := w
          exact some ⟨α, τ', build, hb, .cons g c',
            Descends.consChain g hdesc,
            by simp only [GenChain.nodes]
               exact append_sublist_append (List.Sublist.refl _) hnodes⟩

/-- **The whole chain ends in a shared-loan introduction.**  Mirror of
    `asMutLoanSame?` over `Subtype-SharedLoan-Right`. -/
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
      | none => none
      | some w => by
          obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := w
          exact some ⟨α, τ', build, hb, .cons g c',
            Descends.consChain g hdesc,
            by simp only [GenChain.nodes]
               exact append_sublist_append (List.Sublist.refl _) hnodes⟩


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
      cases hh : h.descMutLoanDeadLeft? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ, build, ha, hin, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ, build, ha, .base hin, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
              exact ⟨hnp, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simp only [Gen.nodes]; exact hnd ▸ List.Sublist.refl _⟩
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
      cases hh : h.descShrLoanDeadLeft? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ, build, ha, hin, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ, build, ha, .base hin, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
              exact ⟨hnp, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simp only [Gen.nodes]; exact hnd ▸ List.Sublist.refl _⟩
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
      | some w => by
          obtain ⟨α, τ, build, ha, g', hdesc, hnodes⟩ := w
          exact some ⟨α, τ, build, ha, .cons g' rest,
            Descends.consHead rest hdesc,
            by simp only [GenChain.nodes]
               exact append_sublist_append hnodes (List.Sublist.refl _)⟩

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
      | some w => by
          obtain ⟨α, τ, build, ha, g', hdesc, hnodes⟩ := w
          exact some ⟨α, τ, build, ha, .cons g' rest,
            Descends.consHead rest hdesc,
            by simp only [GenChain.nodes]
               exact append_sublist_append hnodes (List.Sublist.refl _)⟩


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
        obtain ⟨α, τ', _, hb, g', hgd, hgn⟩ := wg
        obtain ⟨β, τ, _, ha, h', hhd, hhn⟩ := wh
        have hmid := hb.down.symm.trans ha.down
        injection hmid with hαβ hττ
        subst hττ
        exact some ⟨τ', g', h', hgd, hhd, hgn, hhn⟩
    | _, _ => none

/-- **A shared loan introduced by `g` and eliminated by `h`.**  Mirror of
    `Gen.cancelMut?`. -/
noncomputable def Gen.cancelShr? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (CancelPair D Δ Γ p a b g.measure h.measure g.nodes h.nodes) := by
  exact match g.asShrLoanRightLast?, h.asShrLoanDeadLeftFirst? with
    | some wg, some wh => by
        obtain ⟨α, τ', _, hb, g', hgd, hgn⟩ := wg
        obtain ⟨β, τ, _, ha, h', hhd, hhn⟩ := wh
        have hmid := hb.down.symm.trans ha.down
        injection hmid with hαβ hττ
        subst hττ
        exact some ⟨τ', g', h', hgd, hhd, hgn, hhn⟩
    | _, _ => none

/-- Either kind of loan. -/
noncomputable def Gen.cancel? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (CancelPair D Δ Γ p a b g.measure h.measure g.nodes h.nodes) :=
  match g.cancelMut? h with
  | some r => some r
  | none => g.cancelShr? h

/-- **The chain holds a cancelling adjacent pair.**  Scans left to right for the
    first one and replaces it by the two premises, keeping the rest of the chain
    unchanged; `none` when no adjacent pair cancels.

    A `cons`-recursion, like `asMutLoanSame?`, so the front is re-prepended as
    the recursion unwinds and no `snoc` is needed.  A one-element chain has no
    adjacent pair, hence `none`. -/
noncomputable def GenChain.asLoanCancel? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option { c' : GenChain D Δ Γ p a b //
      Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes }
  | _, _, .single _ => none
  | _, _, .cons g (.single h) =>
      match g.cancel? h with
      | none => none
      | some r =>
          some ⟨.cons r.left (.single r.right), by
            simp only [GenChain.measure_cons, GenChain.measure_single]
            exact Descends.add r.hleft r.hright, by
            simp only [GenChain.nodes]
            exact append_sublist_append r.nleft r.nright⟩
  | _, _, .cons g (.cons h t) =>
      match g.cancel? h with
      | some r =>
          some ⟨.cons r.left (.cons r.right t), by
            simp only [GenChain.measure_cons]
            have h₁ := r.hleft
            have h₂ := r.hright
            simp only [Descends, Gen.measure] at h₁ h₂ ⊢
            omega, by
            simp only [GenChain.nodes]
            exact append_sublist_append r.nleft
              (append_sublist_append r.nright (List.Sublist.refl _))⟩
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
  simp only [GenChain.asLoanCancel?]
  cases hc : g.cancel? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
  | some r => rfl

/-- The same on a longer chain. -/
theorem GenChain.asLoanCancel?_isSome_of_cancel_cons {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m m' b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (hgh : (g.cancel? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.cons h t))).isSome
      = true := by
  simp only [GenChain.asLoanCancel?]
  cases hc : g.cancel? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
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

end BorrowCheck.BC
