/-
  BorrowCheck.BC.Proofs.Transitivity.ForgetBack — transporting forgettability
  backwards along a chain.

  Four subtyping rules carry a **forgettability** premise rather than a subtyping
  one — `Subtype-Bot`, `Subtype-MutableLoan-Right`, and the two `…-Dead-Right`
  rules — so composing a chain that ends in one of them needs a `ForgettableT`
  at the chain's *left* end, given one at its right end.  That transport is
  `forgetBack`, specified by `children_F` in `reports/genchain_model.py` and
  ordered by the `F` case of `measure_pol`,

      ForgetState.measure c hf = (c.npromoAt + hf.npromo, c.decl, c.mass + hf.size)

  which is `GenChain.measure`'s shape with the carried derivation's own charge
  added to the first and third components.  Written in fuel form, exactly as
  `composeFuel` is.

  **It is `Option`-valued.**  Only the shapes below are handled; anything else
  answers `none`, and the compose case that asked falls back to its own `none`.
  That keeps every increment total — no `sorry` is introduced by a shape that is
  not yet covered — and each shape added strictly shrinks `composeFuel`'s
  fallback.  Handled here: the three shapes that are forgettable outright
  (`⊥`, a literal, a shared borrow), reflexivity, boxes, tuples, and structural
  mutable/shared loans.  Mutable **borrows** are not: `Forgettable-MutableBorrow`
  carries a subtyping derivation between the borrow's promise and current, so it
  needs the `F → GC` half of the mutual recursion (§25.4).  Folded ADTs are not:
  they need the third, `FG` function, which is entangled with the field
  machinery.
-/
import BorrowCheck.BC.Proofs.SubstDecl
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

namespace BorrowCheck.BC

/-! ## Ordering the forget-back recursion

The same fuel discipline `composeFuel` uses, on the `F` state's measure.  The
first component is `npromoAt` *plus* the carried derivation's `npromo`, and the
third is the chain's mass plus the derivation's size; the second is the chain's
alone (a `ForgettableT` carries no declared type). -/

/-- **The decrease a forget-back recursive call has to exhibit.**  The mirror of
    `fuelLt` (`BC.Proofs.SubtypeTCompose`), stated here because this module
    precedes it. -/
theorem forgetFuelLt {d₁ d₂ d₃ c₁ c₂ c₃ n₁ n₂ n₃ : Nat}
    (h : MLt (d₁, d₂, d₃) (c₁, c₂, c₃))
    (h₁ : c₁ ≤ n₁) (h₂ : c₂ ≤ n₂) (h₃ : c₃ ≤ n₃) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (d₁, d₂, d₃) (n₁, n₂, n₃) := by
  refine measureLt ?_
  simp only [MLt] at h
  omega

/-- **The decrease a structural forget descent exhibits.**  The chain half is the
    ordinary `Descends`-then-renormalise composition (`Descends.trans_MLe`); the
    forgettability half contributes a `≤` to the first component and a strict
    `<` to the third.  One `omega`: if the first components tie then the chain's
    own `comp₂`/`comp₃` drop carries the step, and if `comp₂` ties too then the
    derivation's strict size drop does. -/
theorem MLt.forget_step {m m' m'' : Nat × Nat × Nat} {fn fs gn gs : Nat}
    (hd : Descends m m') (hn : MLe m' m'') (hfn : fn ≤ gn) (hfs : fs < gs) :
    MLt (m.1 + fn, m.2.1, m.2.2 + fs) (m''.1 + gn, m''.2.1, m''.2.2 + gs) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-! ## Compatibility along a chain

`Subtype-Bot` asks for `Compat D τ_b a` where the derivation that produced the
`⊥` only supplies it at the chain's *mid*.  Compatibility is an equivalence and
subtyping between well-formed values is one (`Subtype.wellFormed_compat`), so it
composes along the chain with no recursion into `compose`. -/

/-- **A chain is a compatibility.**  Needs the left value's well-formedness, and
    pushes it along the chain through `Subtype.wellFormed_compat`'s `iff`. -/
theorem GenChain.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) : {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    a.WellFormed D Δ → Compat D a b
  | _, _, .single g, hwa =>
      (Subtype.wellFormed_compat hD g.denote.out_cov.toProp).2 hwa
  | _, _, .cons g t, hwa =>
      Compat.trans ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).2 hwa)
        (GenChain.compat hD t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa))

/-! ## The recursive call, as a parameter

Exactly `ComposeRec`'s discipline: each case is its own declaration taking the
recursion as an argument, so it elaborates independently and contributes one
`decreasing_by` goal. -/

/-- **The forget-back recursive call, as a parameter.** -/
abbrev ForgetRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c' : GenChain D Δ Γ' .covariant a' b') (hf' : ForgettableT D Δ Γ' ins' b'),
    MLt (c'.npromoAt + hf'.npromo, c'.decl, c'.mass + hf'.size) m →
    Option (ForgettableT D Δ Γ' ins' a')

/-- **The shapes that are forgettable outright**, whatever the chain says: `⊥`
    (`Forgettable-Bot`), a literal (`Forgettable-Literal`) and a shared borrow
    (`Forgettable-SharedBorrow`) have no premise at all.  These are the base
    cases of the transport — every other shape has to descend. -/
def forgetShape? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} :
    (a : Value) → Option (ForgettableT D Δ Γ ins a)
  | .bot _ => some (.bot rfl)
  | .lit _ => some (.lit rfl)
  | .shrBorrow _ _ => some (.shrBorrow rfl)
  | _ => none

/-- **The box case.**  The whole chain descends into the box contents
    (`GenChain.asBox?`) and the carried derivation descends with it
    (`ForgettableT.descBox`); `Forgettable-Box` puts the answer back. -/
noncomputable def forgetBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asBox? nc hnr with
  | none => none
  | some v => by
      obtain ⟨τ, τ', ⟨ha⟩, ⟨hb⟩, c', hdesc, _⟩ := v
      subst hb
      exact match rec c' hf.descBox.1
          (MLt.forget_step hdesc hle hf.descBox.2.1 hf.descBox.2.2) with
        | none => none
        | some r => some (.box ha r)

/-- **The tuple case**, one recursive call per component.  The answer exists only
    if *every* component's transport succeeds, so the components are collected
    through a classical `dite` on `Option.isSome` rather than a `mapM`. -/
noncomputable def forgetTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asTuple? nc hnr with
  | none => none
  | some v => by
      obtain ⟨σs, σs', ⟨ha⟩, ⟨hb⟩, hlen, cs, hcs⟩ := v
      subst hb
      exact @dite _
        (∀ i (hi : i < σs.length),
          (rec (cs i hi (by omega)) (hf.descTuple.1 i (by omega))
            (MLt.forget_step (hcs i hi (by omega)).1 hle
              (hf.descTuple.2 i (by omega)).1
              (hf.descTuple.2 i (by omega)).2)).isSome = true)
        (Classical.propDecidable _)
        (fun hall => some (.tuple ha (fun i hi => Option.get _ (hall i hi))))
        (fun _ => none)

/-- **The structural mutable-loan case.**  `Forgettable-MutableLoan` needs the
    loan's own lifetime dead (or the `inside` flag set); the derivation supplies
    that at the chain's *right* loan and `Subtype-MutableLoan`'s `LftLe` moves it
    to the left one by `Lft-Le-Dead`. -/
noncomputable def forgetMutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asMutLoan? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ, β, τ', ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, c', hdesc, _⟩ := v
      subst hb
      have hle' : LftLe Γ α β := hlc
      exact match rec c' hf.descMutLoan.1.1
          (MLt.forget_step hdesc hle hf.descMutLoan.1.2.1
            hf.descMutLoan.1.2.2) with
        | none => none
        | some r =>
            some (.mutLoan ha r
              (hf.descMutLoan.2.down.imp_right fun hd =>
                LftDead.leDead hd hle'))

/-- **The structural shared-loan case.**  The exact mirror of `forgetMutLoan`
    over `Subtype-SharedLoan` / `Forgettable-SharedLoan`. -/
noncomputable def forgetShrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asShrLoan? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ, β, τ', ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, c', hdesc, _⟩ := v
      subst hb
      have hle' : LftLe Γ α β := hlc
      exact match rec c' hf.descShrLoan.1.1
          (MLt.forget_step hdesc hle hf.descShrLoan.1.2.1
            hf.descShrLoan.1.2.2) with
        | none => none
        | some r =>
            some (.shrLoan ha r
              (hf.descShrLoan.2.down.imp_right fun hd =>
                LftDead.leDead hd hle'))

/-- **The mutable-loan-introduction case (`Subtype-MutableLoan-Same`).**  The
    chain's last element puts a loan on the right that the left end does not
    have, so the content chain already runs from the chain's own left end: the
    carried derivation drops its loan layer (`ForgettableT.descMutLoan`) and the
    recursive answer *is* the answer.  Unlike the dead-left peels, no `LftDead`
    side condition arises — the loan being removed is on the **right**. -/
noncomputable def forgetMutLoanSame {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asMutLoanSame? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ', build, ⟨hb⟩, c', hdesc, _⟩ := v
      subst hb
      exact rec c' hf.descMutLoan.1.1
        (MLt.forget_step hdesc hle hf.descMutLoan.1.2.1 hf.descMutLoan.1.2.2)

/-- **The shared-loan-introduction case (`Subtype-SharedLoan-Right`).**  The
    exact mirror of `forgetMutLoanSame`. -/
noncomputable def forgetShrLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asShrLoanRight? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ', build, ⟨hb⟩, c', hdesc, _⟩ := v
      subst hb
      exact rec c' hf.descShrLoan.1.1
        (MLt.forget_step hdesc hle hf.descShrLoan.1.2.1 hf.descShrLoan.1.2.2)

/-- **The dispatch**, shared by the two branches of normalisation: try each
    structural descent in turn. -/
noncomputable def forgetDispatch {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {cm : Nat × Nat × Nat}
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure cm)
    (rec : ForgetRec D Δ (cm.1 + hf.npromo, cm.2.1, cm.2.2 + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetBox nc hnr hf hle rec with
  | some r => some r
  | none =>
  match forgetTuple nc hnr hf hle rec with
  | some r => some r
  | none =>
  match forgetMutLoan nc hf hle rec with
  | some r => some r
  | none =>
  match forgetShrLoan nc hf hle rec with
  | some r => some r
  | none =>
  match forgetMutLoanSame nc hf hle rec with
  | some r => some r
  | none => forgetShrLoanRight nc hf hle rec

set_option linter.unusedVariables false in
/-- **Transporting forgettability backwards along a chain**, in fuel form.

    Normalise, then dispatch.  Unlike `composeFuel`, the single-element branch of
    `GenChain.normaliseFull` is *not* a base case — a one-element chain still has
    to be descended — so both branches run the same dispatch; that is why
    `normaliseFull`'s `.inl` reports an `MLe` on the singleton chain rather than
    a bare `npromoAt` bound.  A reflexivity element *is* a base case: the two
    ends coincide and the derivation transports by `▸`. -/
noncomputable def forgetBackFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (h₁ : c.npromoAt + hf.npromo ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass + hf.size ≤ n₃) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a with
  | some r => some r
  | none =>
      match GenChain.normaliseFull (c.decl + 1) c (Nat.lt_succ_self _) with
      | .inl g =>
          match hg : g.1.isRefl? with
          | some hab => some (hab.down ▸ hf)
          | none =>
              forgetDispatch (GenChain.single g.1) hg hf g.2
                (fun c' hf' hlt =>
                  forgetBackFuel (c'.npromoAt + hf'.npromo) c'.decl
                    (c'.mass + hf'.size) c' hf'
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      | .inr w =>
          forgetDispatch w.1 w.2.2.2.1 hf w.2.1
            (fun c' hf' hlt =>
              forgetBackFuel (c'.npromoAt + hf'.npromo) c'.decl
                (c'.mass + hf'.size) c' hf'
                (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
termination_by (n₁, n₂, n₃)
decreasing_by
  · exact forgetFuelLt hlt h₁ h₂ h₃
  · exact forgetFuelLt hlt h₁ h₂ h₃

/-- **Transporting forgettability backwards along a chain.**  The fuel is the
    state's own measure, so nothing is lost. -/
noncomputable def forgetBack {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : Option (ForgettableT D Δ Γ ins a) :=
  forgetBackFuel (c.npromoAt + hf.npromo) c.decl (c.mass + hf.size) c hf
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! ## The forget-back-gated rules, as one view

Three rules have a **bare forgettability premise** about their own left value,
plus compatibility side conditions and no subtyping premise at all:

* `Subtype-Bot` — `ForgettableT false v₀`, `Compat D τ_b v₀`;
* `Subtype-MutableBorrow-Dead-Right` — `ForgettableT false v₀`, `Compat D τ_p τ_c`,
  `Compat D v₀ (mutBorrow α τ_p τ_c)`;
* `Subtype-SharedBorrow-Dead-Right` — `ForgettableT false v₀`,
  `Compat D v₀ (shrBorrow α τ)`.

They are therefore *the same case*: read the last element, transport its
`ForgettableT` back to the chain's left end, and re-apply the rule there.  The
re-application is a **builder closure** (§40.1) taking the forgettability at the
new left end and a compatibility between the two left ends — which is all the
three rules' side conditions need, `Compat` being an equivalence.

(`Subtype-MutableLoan-Right`, the fourth gated rule, is **not** of this shape: it
also carries a subtyping premise at the *killed* context, so it needs the `GC`
recursion as well and is still in the fallback.) -/

/-- **A single derivation, viewed as a forget-back-gated rule.**  `none` on every
    other rule, and at every variance but `covariant` — at the others the same
    right end reads as a *left* end of the reversed derivation, a disjoint
    analysis.

    The builder takes forgettability at a new left value `x` together with
    `Compat D x a`, and rebuilds the rule with `x` as its left end. -/
def SubtypeVT.asForgetGate? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ p x b)) ×' ForgettableT D Δ Γ false a) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | bot hv hv' hfb hc =>
          subst hv
          exact some ⟨fun {_} hfx hcx =>
            .covariant (.bot rfl hv' hfx (Compat.trans hc (Compat.symm hcx))),
            hfb⟩
      | mutBorrowDeadRight hv' hdead hfb hpc hc =>
          exact some ⟨fun {_} hfx hcx =>
            .covariant (.mutBorrowDeadRight hv' hdead hfx hpc
              (Compat.trans hcx hc)),
            hfb⟩
      | shrBorrowDeadRight hv' hdead hfb hc =>
          exact some ⟨fun {_} hfx hcx =>
            .covariant (.shrBorrowDeadRight hv' hdead hfx (Compat.trans hcx hc)),
            hfb⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant _ _ => exact none

/-- **The last element of a chain, viewed as a forget-back-gated rule.**  Only a
    `base` element can be one: the block elements compare *declared* types, which
    all three rules' right ends refute.

    ⚠ Kept **variance-polymorphic**: `cases` on a `Gen` at a fixed variance fails
    on the `flip` constructor (dependent elimination cannot solve
    `Variance.covariant = p.reverse`).  The covariant restriction lives one level
    down, in `SubtypeVT.asForgetGate?`. -/
noncomputable def Gen.asForgetGate? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ p x b)) ×' ForgettableT D Δ Γ false a) := by
  cases g with
  | base h => exact h.asForgetGate?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The whole chain ends in a forget-back-gated rule.**  Walks to the last
    element, then transports back **one element at a time** — which is what
    avoids needing an empty chain when the gated element is the only one.  Each
    step moves the forgettability by `forgetBack` and re-aims the builder's
    compatibility argument through `GenChain.compat` on that one element. -/
noncomputable def GenChain.forgetGateBack? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) → a.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ .covariant x b)) ×' ForgettableT D Δ Γ false a)
  | _, _, .single g, _ => g.asForgetGate?
  | _, _, .cons g t, hwa =>
      match GenChain.forgetGateBack? hD t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) with
      | none => none
      | some v =>
          match forgetBack (GenChain.single g) v.2 with
          | none => none
          | some hfa =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx
                  (GenChain.compat hD (GenChain.single g) hwa)),
                hfa⟩

end BorrowCheck.BC
