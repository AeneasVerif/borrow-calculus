/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance — the `Type`-valued form of variance
  soundness.

  `Subtype.trans` needs the derivation produced by `WfVariance.substDecl` as
  *data*, because the termination measure inspects it.  This module therefore
  mirrors, in `Type`, first the variance-indexed smart constructors of
  `BC.Proofs.Variance` and then `WfVariance.substDecl` itself, as
  `Value.substDeclT`.

  `WfVariance` is **not** duplicated: it stays a `Prop` premise.  What replaces
  the induction on it is a recursion on the declared type `σ`, with the
  `Prop`-valued inversion lemmas of `BC.Proofs.VarianceTransport`
  (`WfVariance.box_inv`, `…tuple_inv`, `…adt_inv`, …) supplying the premises at
  each head.  `SharedSubtype` stays in `Prop` throughout, so
  `WfVariance-SharedBorrow` still appeals to `WfVariance.substDeclShared`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeT
import BorrowCheck.BC.Proofs.Substitution

namespace BorrowCheck.BC

/-! ## Variance-indexed smart constructors, in `Type`

One for one, these mirror the `SubtypeV.*` helpers of `BC.Proofs.Variance`.
They have to be `def`s rather than `theorem`s, and they may not eliminate a
`Prop` disjunction into `Type`: where the `Prop` proofs `rcases` on
`Variance.le_elim`, these match on the variance itself and use the resulting
equation. -/

/-- A variance-indexed comparison follows from having subtyping both ways. -/
def SubtypeVT.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeT D Δ Γ τ τ') (h' : SubtypeT D Δ Γ τ' τ) :
    SubtypeVT D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

def SubtypeVT.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVT D Δ Γ .covariant τ τ') : SubtypeT D Δ Γ τ τ' := by
  cases h with | covariant h₀ => exact h₀

def SubtypeVT.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVT D Δ Γ .contravariant τ τ') : SubtypeT D Δ Γ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

def SubtypeVT.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVT D Δ Γ .invariant τ τ') :
    SubtypeT D Δ Γ τ τ' × SubtypeT D Δ Γ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

def SubtypeVT.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeVT D Δ Γ q τ τ') : SubtypeVT D Δ Γ p τ τ' := by
  match q, h with
  | .invariant, .invariant h₀ h₁ => exact SubtypeVT.of_both h₀ h₁
  | .covariant, h =>
      have hp : p = .covariant := hpq
      exact hp ▸ h
  | .contravariant, h =>
      have hp : p = .contravariant := hpq
      exact hp ▸ h

def SubtypeVT.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeVT D Δ Γ p.reverse τ τ') : SubtypeVT D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

def SubtypeVT.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : SubtypeVT D Δ Γ p τ τ :=
  SubtypeVT.of_both (.refl rfl) (.refl rfl)

/-- Reversing a comparison's variance and its two sides at once.  A `p`-indexed
    comparison of `x` and `y` is literally the same data as a `p.reverse`-indexed
    comparison of `y` and `x`. -/
def SubtypeVT.reverseVariance {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y) :
    SubtypeVT D Δ Γ v.reverse y x := by
  cases h with
  | covariant h => exact .contravariant h
  | contravariant h => exact .covariant h
  | invariant h h' => exact .invariant h' h

def SubtypeVT.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SubtypeVT D Δ Γ p (.bot a) (.bot b) :=
  SubtypeVT.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)))
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))))

def SubtypeVT.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeVT D Δ Γ p τs[i] τs'[i]) :
    SubtypeVT D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

def SubtypeVT.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeVT D Δ Γ p τ τ') :
    SubtypeVT D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

def SubtypeVT.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeVT D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVT D Δ Γ p τ_c τ'_c) :
    SubtypeVT D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

def SubtypeVT.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SubtypeVT D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

def SubtypeVT.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVT D Δ Γ p τ τ') :
    SubtypeVT D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

def SubtypeVT.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVT D Δ Γ p τ τ') :
    SubtypeVT D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2)

def SubtypeVT.adtV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose ((D.lookup U).lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ (p.compose ((D.lookup U).tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeVT D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hlenα hα hlenτ hτ)
  · refine .contravariant (.adt rfl rfl hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeVT.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hlenα ?_ hlenτ ?_)
      (.adt rfl rfl hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeVT.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := (D.lookup U).lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeVT.of_reverse (p := (D.lookup U).tyVarVariance j)
          (SubtypeVT.of_le Variance.le_invariant (hτ j (by omega)))

def SubtypeVT.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs υs' : List Value}
    (hadt : SubtypeVT D Δ Γ p (.adt U αs τs) (.adt U αs' τs'))
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVT D Δ Γ p υs[k] υs'[k]) :
    SubtypeVT D Δ Γ p (.cons U n αs τs υs) (.cons U n αs' τs' υs') := by
  cases p
  · exact .covariant
      (.cons rfl rfl hadt.out_cov hlen fun k hk => (h k hk).out_cov)
  · exact .contravariant
      (.cons rfl rfl hadt.out_contra hlen.symm fun k hk => (h k (by omega)).out_contra)
  · exact .invariant
      (.cons rfl rfl hadt.out_inv.1 hlen fun k hk => (h k hk).out_inv.1)
      (.cons rfl rfl hadt.out_inv.2 hlen.symm fun k hk => (h k (by omega)).out_inv.2)

/-- **`Subtype-Cons-Adt` / `Subtype-Adt-Struct` at any variance**, for a
    single-constructor type (`constructors.length = 1`, so `n = 0`).  Measure-free
    — the reconstruction term the ADT-field case builds when the left endpoint is
    a constructor value and the right is its folded ADT.

    At `covariant` a `cons ≤ adt` is `Subtype-Cons-Adt`; at `contravariant` the
    same field pair reads `adt ≤ cons`, which for a struct is `Subtype-Adt-Struct`
    (§20.1); `invariant` needs both.  The per-field premises `SubtypeVT p υs[k]
    τf[k]` and the header `SubtypeVT p (.adt …) (.adt …)` are projected by variance,
    exactly as in `consV`.

    ⚠ **Two stamps, not one** (§51.7).  `SubtypeVT.nodes (.invariant h h')` is
    `h.nodes ++ h'.nodes`, so the `invariant` branch writes **two** ADT-unfolding
    nodes; giving both the same `Nat` would be the only place in the tree that
    invents a stamp collision, and INV-F (`GenChain.Fresh`) would be unprovable
    for any chain holding the result.  `s` stamps the `Subtype-Cons-Adt` half and
    `s'` the `Subtype-Adt-Struct` half — exactly the disjoint-block discipline
    `SubtypeVT.stampAt` follows.  See `SubtypeVT.stamps_consAdtV_invariant`. -/
def SubtypeVT.consAdtV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value}
    (s s' : Nat)
    (hadt : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (hstruct : (D.lookup T).constructors.length = 1)
    (hn : n < (D.lookup T).constructors.length)
    (hf : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlen : υs.length = τf.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVT D Δ Γ p υs[k] τf[k]) :
    SubtypeVT D Δ Γ p (.cons T n αs τs υs) (.adt T αs' τs') := by
  have hn0 : n = 0 := by omega
  subst hn0
  cases p
  · exact .covariant
      (.consAdt s rfl rfl hadt.out_cov hn hf hlen fun k hk => (h k hk).out_cov)
  · exact .contravariant
      (.adtStruct s rfl rfl hstruct hadt.out_contra hf hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  · exact .invariant
      (.consAdt s rfl rfl hadt.out_inv.1 hn hf hlen fun k hk => (h k hk).out_inv.1)
      (.adtStruct s' rfl rfl hstruct hadt.out_inv.2 hf hlen.symm
        fun k hk => (h k (by omega)).out_inv.2)

/-- **`Subtype-Adt-Struct` / `Subtype-Cons-Adt` at any variance**, the mirror of
    `consAdtV`: the left endpoint is the folded ADT, the right is the constructor
    value, for a single-constructor type.  `covariant` emits `Subtype-Adt-Struct`,
    `contravariant` emits `Subtype-Cons-Adt`, `invariant` both.  The field types
    are computed from the *adt* (left) arguments `αs τs`.

    ⚠ Two stamps, for the reason given on `consAdtV`: `s` stamps the
    `Subtype-Adt-Struct` half and `s'` the `Subtype-Cons-Adt` half. -/
def SubtypeVT.adtStructV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value}
    (s s' : Nat)
    (hadt : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (hstruct : (D.lookup T).constructors.length = 1)
    (hn : n < (D.lookup T).constructors.length)
    (hf : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : τf.length = υs.length)
    (h : ∀ k (hk : k < τf.length), SubtypeVT D Δ Γ p τf[k] υs[k]) :
    SubtypeVT D Δ Γ p (.adt T αs τs) (.cons T n αs' τs' υs) := by
  have hn0 : n = 0 := by omega
  subst hn0
  cases p
  · exact .covariant
      (.adtStruct s rfl rfl hstruct hadt.out_cov hf hlen fun k hk => (h k hk).out_cov)
  · exact .contravariant
      (.consAdt s rfl rfl hadt.out_contra hn hf hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  · exact .invariant
      (.adtStruct s rfl rfl hstruct hadt.out_inv.1 hf hlen
        fun k hk => (h k hk).out_inv.1)
      (.consAdt s' rfl rfl hadt.out_inv.2 hn hf hlen.symm
        fun k hk => (h k (by omega)).out_inv.2)

/-! ## Variance soundness, in `Type`

`Value.substDeclT` is `WfVariance.substDecl` with a `SubtypeVT` conclusion.  The
`Prop` proof inducts on the `WfVariance` derivation; that is unavailable here,
since a `Prop` cannot be eliminated into `Type`.  Instead this recurses on the
declared type `σ` and inverts `WfVariance` at each head with the `Prop`-valued
lemmas of `BC.Proofs.VarianceTransport`.

The type-argument premises are indexed by a *total* position lookup rather than
by a bounded one: `WfVariance-Var` only provides its index existentially, and
the index has to be recovered by `Exists.choose` — which is why the definition
is `noncomputable`.  That costs nothing: `substDeclT` only ever feeds
`SubtypeT.toProp`. -/

/-- The name of the `i`-th type parameter of `T_d`; total, as
    `TypeDecl.tyVarVariance`. -/
def TypeDecl.tyVarName (T_d : TypeDecl) (i : Nat) : String :=
  (T_d.typeVars[i]?.map TyVarBinder.name).getD ""

/-- Inverting `WfVariance` at a type variable, stated with the total lookups so
    that the index is the only piece of data to recover.

    The in-range bound is part of the statement: `TypeDecl.tyVarName` defaults
    out-of-range indices to `""`, which is a name a declaration may legitimately
    bind, and `p ≤ TypeDecl.tyVarVariance i` is vacuously true out of range, so
    without the bound the witness would not be usable. -/
theorem WfVariance.var_inv {D : DeclCtx} {shared : Bool} {p : Variance}
    {T_d : TypeDecl} {a : String} (h : WfVariance D shared p T_d (.var a)) :
    ∃ i : Nat, i < T_d.typeVars.length ∧
      (T_d.tyVarName i = a ∧ p ≤ T_d.tyVarVariance i) := by
  cases h with
  | @var _ _ _ _ b i hi heq hname hle =>
      injection heq with ha
      refine ⟨i, hi, ?_, ?_⟩
      · simp only [TypeDecl.tyVarName, List.getElem?_eq_getElem hi, Option.map_some,
          Option.getD_some, hname, ha]
      · simpa only [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some] using hle
  | _ => simp_all

/-- **Variance soundness, `Type`-valued.**  Instantiating a declared type
    consistently with the declared variances is monotone in those variances,
    and the resulting derivation is data. -/
noncomputable def Value.substDeclT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτ : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs') :
    ∀ (σ : Value) (p : Variance), WfVariance D false p T_d σ →
      σ.WellFormed D T_d.boundTyVarCtx → σ.ArityOk D →
      SubtypeVT D Δ Γ p (σ.substDecl T_d αs τs) (σ.substDecl T_d αs' τs')
  | .lit _, _, _, _, _ => by
      simp only [Value.substDecl]
      exact SubtypeVT.refl_self
  | .bot _, _, _, hwf, har => by
      rw [Value.WellFormed.bot_iff] at hwf
      simp only [Value.substDecl]
      exact SubtypeVT.botV (Value.compat_substDecl hok hwf har)
  | .var a, _, hv, _, _ => by
      have hinv := hv.var_inv
      simp only [Value.substDecl]
      exact hinv.choose_spec.2.1 ▸
        SubtypeVT.of_le hinv.choose_spec.2.2 (hτ hinv.choose hinv.choose_spec.1)
  | .box σ₀, p, hv, hwf, har => by
      rw [Value.WellFormed.box_iff] at hwf
      simp only [Value.substDecl]
      exact SubtypeVT.boxV
        (Value.substDeclT hα hτ hτsh hok σ₀ p hv.box_inv hwf har)
  | .tuple σs, p, hv, hwf, har => by
      rw [Value.WellFormed.tuple_iff] at hwf
      simp only [Value.ArityOk] at har
      simp only [Value.substDecl]
      refine SubtypeVT.tupleV (by simp) ?_
      intro i hi
      have hi' : i < σs.length := by simpa using hi
      simp only [List.getElem_map]
      exact Value.substDeclT hα hτ hτsh hok σs[i] p (hv.tuple_inv i hi')
        (hwf σs[i] (List.getElem_mem hi')) (har.get i hi')
  | .mutBorrow α σ_p σ_c, p, hv, hwf, har => by
      have hinv := hv.mutBorrow_inv
      rw [Value.WellFormed.mutBorrow_iff] at hwf
      simp only [Value.substDecl]
      have hlft : LftComp Γ p (α.bind (T_d.lftArg αs)) (α.bind (T_d.lftArg αs')) := by
        obtain ⟨i, hi, hα', hle, _⟩ := hinv
        subst hα'
        simpa only [Option.bind_some] using LftComp.of_le hle (hα i hi)
      refine SubtypeVT.mutBorrowV hlft
        (Value.substDeclT hα hτ hτsh hok σ_p p.reverse hv.mutBorrow_inv_promise
          hwf.2.1 har.1)
        (Value.substDeclT hα hτ hτsh hok σ_c p ?_ hwf.2.2 har.2)
      obtain ⟨_, _, _, _, hc⟩ := hinv
      exact hc
  | .shrBorrow α σ₀, p, hv, hwf, har => by
      have hinv := hv.shrBorrow_inv
      rw [Value.WellFormed.shrBorrow_iff] at hwf
      simp only [Value.substDecl]
      have hlft : LftComp Γ p (α.bind (T_d.lftArg αs)) (α.bind (T_d.lftArg αs')) := by
        obtain ⟨i, hi, hα', hle, _⟩ := hinv
        subst hα'
        simpa only [Option.bind_some] using LftComp.of_le hle (hα i hi)
      refine SubtypeVT.shrBorrowV hlft ?_
      obtain ⟨_, _, _, _, hsh⟩ := hinv
      exact hsh.substDeclShared hok.shape hα hτsh hok hwf har
  | .mutLoan α σ₀, p, hv, hwf, har => by
      have hinv := hv.mutLoan_inv
      rw [Value.WellFormed.mutLoan_iff] at hwf
      simp only [Value.substDecl]
      have hlft :
          LftComp Γ p.reverse (α.bind (T_d.lftArg αs)) (α.bind (T_d.lftArg αs')) := by
        obtain ⟨i, hi, hα', hle, _⟩ := hinv
        subst hα'
        simpa only [Option.bind_some] using LftComp.of_le hle (hα i hi)
      refine SubtypeVT.mutLoanV hlft
        (Value.substDeclT hα hτ hτsh hok σ₀ p ?_ hwf har)
      obtain ⟨_, _, _, _, h⟩ := hinv
      exact h
  | .shrLoan α σ₀, p, hv, hwf, har => by
      have hinv := hv.shrLoanRegular_inv
      rw [Value.WellFormed.shrLoan_iff] at hwf
      simp only [Value.substDecl]
      have hlft :
          LftComp Γ p.reverse (α.bind (T_d.lftArg αs)) (α.bind (T_d.lftArg αs')) := by
        obtain ⟨i, hi, hα', hle, _⟩ := hinv
        subst hα'
        simpa only [Option.bind_some] using LftComp.of_le hle (hα i hi)
      refine SubtypeVT.shrLoanV hlft
        (Value.substDeclT hα hτ hτsh hok σ₀ p ?_ hwf har)
      obtain ⟨_, _, _, _, h⟩ := hinv
      exact h
  | .adt U βs σs, p, hv, hwf, har => by
      have hinv := hv.adt_inv
      rw [Value.WellFormed.adt_iff] at hwf
      simp only [Value.ArityOk] at har
      simp only [Value.substDecl]
      refine SubtypeVT.adtV (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨l, hl, hβ, hle⟩ := hinv.2.1 i hi
        simp only [List.getElem_map, hβ, Option.bind_some]
        exact LftComp.of_le hle (hα l hl)
      · intro j hj
        have hj' : j < σs.length := by simpa using hj
        simp only [List.getElem_map]
        exact Value.substDeclT hα hτ hτsh hok σs[j] _ (hinv.2.2.2 j hj')
          (hwf.2 σs[j] (List.getElem_mem hj')) (har.2.get j hj')
  | .cons U n βs σs υs, p, hv, hwf, har => by
      have hinv := hv.cons_inv
      have hadt := hinv.1.adt_inv
      rw [Value.WellFormed.cons_iff] at hwf
      rw [Value.WellFormed.adt_iff] at hwf
      simp only [Value.ArityOk] at har
      simp only [Value.substDecl]
      refine SubtypeVT.consV (SubtypeVT.adtV (by simp) ?_ (by simp) ?_) (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨l, hl, hβ, hle⟩ := hadt.2.1 i hi
        simp only [List.getElem_map, hβ, Option.bind_some]
        exact LftComp.of_le hle (hα l hl)
      · intro j hj
        have hj' : j < σs.length := by simpa using hj
        simp only [List.getElem_map]
        exact Value.substDeclT hα hτ hτsh hok σs[j] _ (hadt.2.2.2 j hj')
          (hwf.1.2 σs[j] (List.getElem_mem hj')) (har.2.1.get j hj')
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact Value.substDeclT hα hτ hτsh hok υs[k] p (hinv.2 k hk')
          (hwf.2.2 υs[k] (List.getElem_mem hk')) (har.2.2.get k hk')
  termination_by σ => sizeOf σ
  decreasing_by
    all_goals
      simp only [Value.tuple.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
        Value.mutLoan.sizeOf_spec, Value.shrLoan.sizeOf_spec,
        Value.box.sizeOf_spec, Value.adt.sizeOf_spec, Value.cons.sizeOf_spec]
    all_goals
      first
        | omega
        | (have := List.sizeOf_lt_of_mem (List.getElem_mem ‹_›); omega)

/-! ## Both polarities force invariance

The sandwich — `σ_c[A0] ≤ σ_c[A1] ≤ σ_p[A1] ≤ σ_p[A0]`, which is what
transporting `Forgettable-MutableBorrow` through a substitution block needs —
uses the *same* premise family at **both** polarities: `WfVariance-MutableBorrow`
checks the current type at `p` and the promise at `p.reverse`.

A type parameter that occurs on both sides is therefore checked at `p` and at
`p.reverse`, and since `Variance.Le` is equality except that `invariant` is the
top element, its declared variance must be `invariant`.  Its premise is then a
`SubtypeVT.invariant` node, whose two halves are **disjoint sub-derivations** —
one per polarity.

That is what lets the termination measure charge a premise family once, as a
plain sum: the two uses the sandwich makes of a shared parameter are two
different parts of the same premise, not the same part twice.  See §32 of
`reports/report-main-subtype-trans-height-bound.md`. -/

/-- A variance that dominates both a polarity and its reverse is `invariant`. -/
theorem Variance.eq_invariant_of_le_reverse {p v : Variance}
    (h : p ≤ v) (h' : p.reverse ≤ v) : v = .invariant := by
  cases p <;> cases v <;>
    simp_all [Variance.reverse, LE.le, Variance.Le]

end BorrowCheck.BC
