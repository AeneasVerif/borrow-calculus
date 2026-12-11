module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403

/-!
# The reserved-loan dead clauses along the transparent paths (round m504B, ENDABLE-RES)

`reports/bc3-wB-m504.md`; m502C's ENDABLE-RES (`reports/bc3-wC-m502.md` cp. 2, 7). The twin of
m256A's `BC.Ty.DeadGood_m256A` (`DeadGoodPath256.lean`) for Endable-ReservedLoan's dead clause:
`BC.Ty.ResGood_m504B Γ τ` says every reserved-loan type `res_loan(α, p, c, β, f)` with a DEAD reservation
lifetime `α` read along a transparent path of `τ` (`BC.Ty.GPath_m256A`, ADT steps at non-dead
existentials) has its dead clause in the form `&α mut (p | c)` forgettable outside an indirection at
`∅` (Endable-ReservedLoan's clause `&α mut (p | c) ≤ ⊥` read through the trans-free inversion of
Subtype-Bot).

* `BC.Forgettable.resGood_m504B`: a forgettable type is res-good (`ForgetHead`'s reserved-loan clause;
  inside an indirection the index is inert).
* `BC.Ty.ResGoodN_m504B.down`: res-goodness goes DOWN any regular subtyping (the congruence carries the
  clause by Forgettable-Subtype, Subtype-ReservedLoan-Activate carries it as its premise).
* `BC.Ty.declDescentX_m504B`: m256A's declared-field descent for a dead mutable-borrow OR a dead
  reserved-loan head (`BC.Ty.DeadHead_m504B`).
* `BC.Ty.Endable.resGood_m504B`: an endable type is res-good.
* `Value.resGood_pinAlong_m504B`, `Env.DeadGoodW_m403I.rootRes_m504B`, `Value.foldFieldResGood_m504B`:
  the value-level descent (copies of m256A's / m409B's, the fact replaced).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m504B): a head with a dead region: a mutable-borrow type with a dead region or a
    reserved-loan type with a dead reservation lifetime. -/
def Ty.DeadHead_m504B (Θ : LftCtx) (u : Ty) : Prop :=
  (∃ (b : Option Lifetime) (p c : Ty), u = .mutBorrow (LftVar.ofOpt b) p c ∧ LftDead Θ b) ∨
  (∃ (b : Option Lifetime) (p c : Ty) (β : Option LftVar) (f : Ty),
    u = .resLoan (LftVar.ofOpt b) p c β f ∧ LftDead Θ b)

/-- Proof-only (round m504B): **every reserved-loan type with a dead reservation lifetime read along a
    path of `τ` (of length at most `k`) whose ADT steps take non-dead existentials has its dead clause**
    (`&α mut (p | c)` forgettable outside an indirection at `∅`). -/
def Ty.ResGoodN_m504B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (k : Nat) (τ : Ty) : Prop :=
  ∀ (P : PathElems) (a : Option Lifetime) (p c : Ty) (β : Option LftVar) (f : Ty), P.length ≤ k →
    Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P (.resLoan (LftVar.ofOpt a) p c β f) →
    LftDead Γ a → Forgettable D Δ Γ ∅ false (.mutBorrow (LftVar.ofOpt a) p c)

/-- Proof-only (round m504B): `Ty.ResGoodN_m504B` at every length. -/
def Ty.ResGood_m504B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Ty) : Prop :=
  ∀ k, Ty.ResGoodN_m504B D Δ Γ k τ

theorem Ty.ResGood_m504B.of_forall {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}
    (h : ∀ (P : PathElems) (a : Option Lifetime) (p c : Ty) (β : Option LftVar) (f : Ty),
      Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P (.resLoan (LftVar.ofOpt a) p c β f) →
      LftDead Γ a → Forgettable D Δ Γ ∅ false (.mutBorrow (LftVar.ofOpt a) p c)) :
    Ty.ResGood_m504B D Δ Γ τ :=
  fun _ P a p c β f _ hp ha => h P a p c β f hp ha

theorem Ty.ResGood_m504B.apply {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}
    (h : Ty.ResGood_m504B D Δ Γ τ) {P : PathElems} {a : Option Lifetime} {p c : Ty}
    {β : Option LftVar} {f : Ty}
    (hp : Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P (.resLoan (LftVar.ofOpt a) p c β f))
    (ha : LftDead Γ a) : Forgettable D Δ Γ ∅ false (.mutBorrow (LftVar.ofOpt a) p c) :=
  h P.length P a p c β f le_rfl hp ha

/-- The res-good fact is inherited along a path. -/
theorem Ty.ResGood_m504B.along {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ m : Ty}
    {Q : PathElems} (h : Ty.ResGood_m504B D Δ Γ τ)
    (hq : Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ Q m) : Ty.ResGood_m504B D Δ Γ m :=
  Ty.ResGood_m504B.of_forall fun _ _ _ _ _ _ hp ha => h.apply (hq.append hp) ha

/-! ### The res-good fact, head by head -/

namespace Ty.ResGoodN_m504B

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- A head with no path step (and no reserved-loan head) is res-good. -/
theorem leaf {k : Nat} {τ : Ty}
    (hτ : ∀ (a : Option LftVar) (p c : Ty) (β : Option LftVar) (f : Ty), τ ≠ .resLoan a p c β f)
    (hstep : ∀ {P u}, Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P u → P = [] ∧ u = τ) :
    Ty.ResGoodN_m504B D Δ Γ k τ := by
  intro P a p c β f _ hp _
  obtain ⟨-, hu⟩ := hstep hp
  exact absurd hu.symm (hτ _ _ _ _ _)

theorem mutBorrow_intro {k : Nat} {ρ : Option LftVar} {τ_p τ_c : Ty}
    (hc : ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ_c) :
    Ty.ResGoodN_m504B D Δ Γ k (.mutBorrow ρ τ_p τ_c) := by
  intro P a p c β f hl hp ha
  cases hp with
  | mutBorrow hp' =>
      simp only [List.length_cons] at hl
      exact hc _ (by omega) _ a p c β f le_rfl hp' ha

theorem mutBorrow_elim {k : Nat} {ρ : Option LftVar} {τ_p τ_c : Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.mutBorrow ρ τ_p τ_c)) :
    ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ_c :=
  fun _ hk' P a p c β f hl hp ha =>
    h (.deref :: P) a p c β f (by simp only [List.length_cons]; omega) (.mutBorrow hp) ha

theorem box_intro {k : Nat} {τ : Ty} (hc : ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ) :
    Ty.ResGoodN_m504B D Δ Γ k (.box τ) := by
  intro P a p c β f hl hp ha
  cases hp with
  | box hp' =>
      simp only [List.length_cons] at hl
      exact hc _ (by omega) _ a p c β f le_rfl hp' ha

theorem box_elim {k : Nat} {τ : Ty} (h : Ty.ResGoodN_m504B D Δ Γ k (.box τ)) :
    ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ :=
  fun _ hk' P a p c β f hl hp ha =>
    h (.deref :: P) a p c β f (by simp only [List.length_cons]; omega) (.box hp) ha

theorem tuple_intro {k : Nat} {τs : List Ty}
    (hc : ∀ (i : Nat) (τ : Ty), τs[i]? = some τ → ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ) :
    Ty.ResGoodN_m504B D Δ Γ k (.tuple τs) := by
  intro P a p c β f hl hp ha
  cases hp with
  | tuple hget hp' =>
      simp only [List.length_cons] at hl
      exact hc _ _ hget _ (by omega) _ a p c β f le_rfl hp' ha

theorem tuple_elim {k : Nat} {τs : List Ty} (h : Ty.ResGoodN_m504B D Δ Γ k (.tuple τs)) :
    ∀ (i : Nat) (τ : Ty), τs[i]? = some τ → ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ :=
  fun _ _ hget _ hk' P a p c β f hl hp ha =>
    h (.field _ :: P) a p c β f (by simp only [List.length_cons]; omega) (.tuple hget hp) ha

theorem cons_intro {k : Nat} {T : String} {n : Nat} {τs υs : List Ty}
    (hc : ∀ (i : Nat) (υ : Ty), υs[i]? = some υ → ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' υ) :
    Ty.ResGoodN_m504B D Δ Γ k (.cons T n τs υs) := by
  intro P a p c β f hl hp ha
  cases hp with
  | cons hget hp' =>
      simp only [List.length_cons] at hl
      exact hc _ _ hget _ (by omega) _ a p c β f le_rfl hp' ha

theorem cons_elim {k : Nat} {T : String} {n : Nat} {τs υs : List Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.cons T n τs υs)) :
    ∀ (i : Nat) (υ : Ty), υs[i]? = some υ → ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' υ :=
  fun _ _ hget _ hk' P a p c β f hl hp ha =>
    h (.field _ :: P) a p c β f (by simp only [List.length_cons]; omega) (.cons hget hp) ha

theorem mutLoan_intro {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (hc : Ty.ResGoodN_m504B D Δ Γ k τ) : Ty.ResGoodN_m504B D Δ Γ k (.mutLoan ρ τ) := by
  intro P a p c β f hl hp ha
  cases hp with
  | mutLoan hp' => exact hc P a p c β f hl hp' ha

theorem mutLoan_elim {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.mutLoan ρ τ)) : Ty.ResGoodN_m504B D Δ Γ k τ :=
  fun P a p c β f hl hp ha => h P a p c β f hl (.mutLoan hp) ha

theorem shrLoan_intro {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (hc : Ty.ResGoodN_m504B D Δ Γ k τ) : Ty.ResGoodN_m504B D Δ Γ k (.shrLoan ρ τ) := by
  intro P a p c β f hl hp ha
  cases hp with
  | shrLoan hp' => exact hc P a p c β f hl hp' ha

theorem shrLoan_elim {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.shrLoan ρ τ)) : Ty.ResGoodN_m504B D Δ Γ k τ :=
  fun P a p c β f hl hp ha => h P a p c β f hl (.shrLoan hp) ha

/-- The reserved-loan head: its own dead clause, its current (one step below) and its future. -/
theorem resLoan_intro {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (hcl : ∀ a : Option Lifetime, α = LftVar.ofOpt a → LftDead Γ a →
      Forgettable D Δ Γ ∅ false (.mutBorrow (LftVar.ofOpt a) τ_p τ_c))
    (hc : ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ_c)
    (hf : Ty.ResGoodN_m504B D Δ Γ k (.mutLoan β τ_f)) :
    Ty.ResGoodN_m504B D Δ Γ k (.resLoan α τ_p τ_c β τ_f) := by
  intro P a p c β' f hl hp ha
  cases hp with
  | nil => exact hcl a rfl ha
  | resLoan hp' => exact hf P a p c β' f hl hp' ha
  | resLoanCur hp' =>
      simp only [List.length_cons] at hl
      exact hc _ (by omega) _ a p c β' f le_rfl hp' ha

theorem resLoan_elim {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.resLoan α τ_p τ_c β τ_f)) :
    (∀ a : Option Lifetime, α = LftVar.ofOpt a → LftDead Γ a →
      Forgettable D Δ Γ ∅ false (.mutBorrow (LftVar.ofOpt a) τ_p τ_c)) ∧
    (∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' τ_c) ∧
      Ty.ResGoodN_m504B D Δ Γ k (.mutLoan β τ_f) :=
  ⟨fun a ha hd => by
      subst ha
      exact h [] a τ_p τ_c β τ_f (Nat.zero_le _) .nil hd,
    fun _ hk' P a p c β' f hl hp ha =>
      h (.loan :: P) a p c β' f (by simp only [List.length_cons]; omega) (.resLoanCur hp) ha,
    fun P a p c β' f hl hp ha => h P a p c β' f hl (.resLoan hp) ha⟩

theorem resBorrow_intro {k : Nat} {α β : Option LftVar} {τ_p τ_f : Ty}
    (hc : Ty.ResGoodN_m504B D Δ Γ k (.mutBorrow β τ_f τ_p)) :
    Ty.ResGoodN_m504B D Δ Γ k (.resBorrow α τ_p β τ_f) := by
  intro P a p c β' f hl hp ha
  cases hp with
  | resBorrow hp' => exact hc P a p c β' f hl hp' ha

theorem resBorrow_elim {k : Nat} {α β : Option LftVar} {τ_p τ_f : Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.resBorrow α τ_p β τ_f)) :
    Ty.ResGoodN_m504B D Δ Γ k (.mutBorrow β τ_f τ_p) :=
  fun P a p c β' f hl hp ha => h P a p c β' f hl (.resBorrow hp) ha

theorem ite_intro {k : Nat} {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h₀ : Ty.ResGoodN_m504B D Δ Γ k τ₀) (h₁ : Ty.ResGoodN_m504B D Δ Γ k τ₁) :
    Ty.ResGoodN_m504B D Δ Γ k (.ifThenElse s τ₀ τ₁) := by
  intro P a p c β f hl hp ha
  cases hp with
  | ite0 hp' => exact h₀ P a p c β f hl hp' ha
  | ite1 hp' => exact h₁ P a p c β f hl hp' ha

theorem ite_elim {k : Nat} {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.ifThenElse s τ₀ τ₁)) :
    Ty.ResGoodN_m504B D Δ Γ k τ₀ ∧ Ty.ResGoodN_m504B D Δ Γ k τ₁ :=
  ⟨fun P a p c β f hl hp ha => h P a p c β f hl (.ite0 hp) ha,
    fun P a p c β f hl hp ha => h P a p c β f hl (.ite1 hp) ha⟩

/-- The ADT step: every field instance at non-dead existentials. -/
def AdtFields (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (k : Nat) (T : String)
    (αs : List (Option Lifetime)) (τs : List Ty) : Prop :=
  ∀ (T_d : TypeDecl) (n : Nat) (γs : List (Option Lifetime)) (i : Nat) (F : Ty),
    D.HasTypeDecl T T_d → γs.length = (T_d.ctorExists n).length → (∀ g ∈ γs, ¬ LftDead Γ g) →
    (T_d.fieldTypesExists n αs τs γs)[i]? = some F →
    ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' F

theorem adt_intro {k : Nat} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    (hc : AdtFields D Δ Γ k T αs τs) :
    Ty.ResGoodN_m504B D Δ Γ k (.adt T (αs.map LftVar.ofOpt) τs) := by
  intro P a p c β f hl hp ha
  generalize hτ : Ty.adt T (αs.map LftVar.ofOpt) τs = τ at hp
  cases hp with
  | nil => cases hτ
  | adt hd hlen hok hF hp' =>
      injection hτ with hT hαs hτs
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hT hαs hτs
      simp only [List.length_cons] at hl
      exact hc _ _ _ _ _ hd hlen hok hF _ (by omega) _ a p c β f le_rfl hp' ha
  | _ => cases hτ

theorem adt_elim {k : Nat} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.adt T (αs.map LftVar.ofOpt) τs)) :
    AdtFields D Δ Γ k T αs τs :=
  fun _ _ _ _ _ hd hlen hok hF _ hk' P a p c β f hl hp ha =>
    h (.field _ :: P) a p c β f (by simp only [List.length_cons]; omega)
      (.adt hd hlen hok hF hp) ha

/-- Round m638B: the fields of the present variants of a set of variants. -/
theorem variants_intro {k : Nat} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (hc : ∀ (m : Nat) (υs : List Ty), Variants.lookup V m = some υs → ∀ (i : Nat) (υ : Ty),
      υs[i]? = some υ → ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' υ) :
    Ty.ResGoodN_m504B D Δ Γ k (.variants T τs V) := by
  intro P a p c β f hl hp ha
  cases hp with
  | variants hlk hget hp' =>
      simp only [List.length_cons] at hl
      exact hc _ _ hlk _ _ hget _ (by omega) _ a p c β f le_rfl hp' ha

theorem variants_elim {k : Nat} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : Ty.ResGoodN_m504B D Δ Γ k (.variants T τs V)) :
    ∀ (m : Nat) (υs : List Ty), Variants.lookup V m = some υs → ∀ (i : Nat) (υ : Ty),
      υs[i]? = some υ → ∀ k', k' < k → Ty.ResGoodN_m504B D Δ Γ k' υ :=
  fun _ _ hlk _ _ hget _ hk' P a p c β f hl hp ha =>
    h (.field _ :: P) a p c β f (by simp only [List.length_cons]; omega)
      (.variants hlk hget hp) ha

end Ty.ResGoodN_m504B

/-! ### Forgettability gives the reserved-loan dead clauses -/

/-- **A forgettable type is res-good** (round m504B): forgettability descends along the paths
    (`BC.ForgetHead.gpath_m256A`) to `ForgetHead` of the reserved loan, whose first half is the kill-step
    and the forgettability (inside an indirection, at any index) of `&α mut (p | c)`'s current. -/
theorem Forgettable.resGood_m504B {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty} (hw : τ.WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside τ) : Ty.ResGood_m504B D Δ Γ τ := by
  refine Ty.ResGood_m504B.of_forall fun P a p c β f hp _ => ?_
  obtain ⟨-, Α', ins', hh⟩ := ForgetHead.gpath_m256A hD hp hw (hf.forgetHead hD hw)
  simp only [ForgetHead, LftVar.toFree?_ofOpt] at hh
  obtain ⟨⟨hkill, hfc⟩, -⟩ := hh
  exact .mutBorrow (β := a) (by rw [LftVar.monadLift_eq_ofOpt]) hkill hfc.change_alpha_inside

/-- **Endable-ReservedLoan's dead clause, read through Subtype-Bot** (m502C's ENDABLE-RES): a dead
    borrow view `&α mut (p | c)` below its `⊥` is forgettable outside an indirection. -/
theorem Ty.Endable.resClause_m504B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {a : Option LftVar} {p c : Ty} (hwm : (Ty.mutBorrow a p c).WellFormed D Δ)
    (h : Subtype D Δ Γ ∅ (.mutBorrow a p c) (.bot (.mutBorrow a p c))) :
    Forgettable D Δ Γ ∅ false (.mutBorrow a p c) := by
  have ht := Subtype.toTransFree hD hwm h
  rcases SubtypeTF.bot_inv ht rfl with hf | heq | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩
  · exact hf
  · cases heq
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

theorem substDecl_eq_resLoanA_m504B {U : TypeDecl} {L : List (Option LftVar)} {τs : List Ty}
    {f : Ty} {α β : Option LftVar} {p c t : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .resLoan α p c β t) :
    ∃ α_d p_d c_d β_d t_d, f = .resLoan α_d p_d c_d β_d t_d ∧ U.substLftVar L α_d = α := by
  cases f with
  | resLoan α_d p_d c_d β_d t_d =>
      simp only [Ty.substDecl, Ty.resLoan.injEq] at h
      exact ⟨α_d, p_d, c_d, β_d, t_d, rfl, h.1⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

/-! ### (GD) for the reserved-loan dead clauses -/

/-- **(GD) for res-goodness** (round m504B; m256A's `BC.Ty.DeadGoodN_m256A.down`, the fact replaced):
    the Subtype-ReservedLoan congruence carries the dead clause down by Forgettable-Subtype over the
    mutable-borrow congruence (the target's reservation lifetime is below the source's, the promise
    contravariant, the current at an index of dead lifetimes); Subtype-ReservedLoan-Activate carries it
    as its premise; the rules whose source is forgettable are covered by `BC.Forgettable.resGood_m504B`. -/
theorem Ty.ResGoodN_m504B.down {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ (k : Nat) {Γ : LftCtx} {Α : LftSet} {a b : Ty}, Subtype D Δ Γ Α a b → a.WellFormed D Δ →
      Ty.ResGoodN_m504B D Δ Γ k b → Ty.ResGoodN_m504B D Δ Γ k a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  have key : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {a b : Ty}
      (h : SubtypeM D Δ Γ Α m a b),
      (fun Γ _ m a b _ => m = .regular → a.WellFormed D Δ →
        Ty.ResGoodN_m504B D Δ Γ k b → Ty.ResGoodN_m504B D Δ Γ k a) Γ Α m a b h := by
    refine @SubtypeM.recAll D Δ
      (fun Γ _ m a b _ => m = .regular → a.WellFormed D Δ →
        Ty.ResGoodN_m504B D Δ Γ k b → Ty.ResGoodN_m504B D Δ Γ k a)
      (fun _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants
    case refl =>
      intro Γ Α m v₀ τ he _ _ hG
      subst he
      exact hG
    case transRule =>
      intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm hw hG
      exact ih₀ hm hw (ih₁ hm (h₀.wf_fwd hD hw) hG)
    case literalValue =>
      intro Γ Α m v₀ v₁ lit he₀ _ _ _ _
      subst he₀
      exact Ty.ResGoodN_m504B.leaf (fun _ _ _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case mutBorrow =>
      intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ _ _ hc _ _ hm hw hG
      subst he₀ he₁ hm
      have hcur := Ty.ResGoodN_m504B.mutBorrow_elim hG
      have hwc := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact Ty.ResGoodN_m504B.mutBorrow_intro (fun k' hk' => ihk k' hk' hc hwc (hcur k' hk'))
    case shrBorrow =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀
      intros
      subst he₀
      exact Ty.ResGoodN_m504B.leaf (fun _ _ _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case mutLoan =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.mutLoan_intro
        (ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 (Ty.ResGoodN_m504B.mutLoan_elim hG))
    case shrLoan =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.shrLoan_intro
        (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 (Ty.ResGoodN_m504B.shrLoan_elim hG))
    case resBorrow =>
      intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ _ hp _ _ _ hm hw hG
      subst he₀ he₁ hm
      have hcur := Ty.ResGoodN_m504B.mutBorrow_elim (Ty.ResGoodN_m504B.resBorrow_elim hG)
      have hpw := (Ty.WellFormed.resBorrow_iff.mp hw).2.1
      exact Ty.ResGoodN_m504B.resBorrow_intro (Ty.ResGoodN_m504B.mutBorrow_intro
        (fun k' hk' => ihk k' hk' hp hpw (hcur k' hk')))
    case resBorrowActivate =>
      intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ _ hG
      subst he₀ he₁
      exact Ty.ResGoodN_m504B.resBorrow_intro hG
    case resBorrowRight =>
      intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ hG
      subst he₀ he₁
      exact Ty.ResGoodN_m504B.resBorrow_elim hG
    case resLoan =>
      intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge _ hp hc _ _ _ ihf hm hw hG
      subst he₀ he₁ hm
      obtain ⟨hcl, hcur, hfut⟩ := Ty.ResGoodN_m504B.resLoan_elim hG
      obtain ⟨-, -, -, hwc, hwf, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      refine Ty.ResGoodN_m504B.resLoan_intro (fun a ha hd => ?_)
        (fun k' hk' => ihk k' hk' hc hwc (hcur k' hk'))
        (Ty.ResGoodN_m504B.mutLoan_intro (ihf rfl hwf (Ty.ResGoodN_m504B.mutLoan_elim hfut)))
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at ha
      subst ha
      have hcl' := hcl α' (LftVar.monadLift_eq_ofOpt α') (hd.leDead hge)
      have hc' : SubtypeM D Δ Γ ∅ .regular τ_c τ'_c :=
        hc.to_empty_alpha (fun x hx => hd.leDead (LftSet.le_of_mem_filterLe hx))
      refine .subtype (.mutBorrow (by rw [LftVar.monadLift_eq_ofOpt])
        (by rw [LftVar.monadLift_eq_ofOpt]) hge hp ?_) hcl'
      rw [LftSet.filterLe_empty]
      exact hc'
    case resLoanActivate =>
      intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ hforg _ _ hw hG
      subst he₀ he₁
      obtain ⟨hpc, -, hwp, hwc, -, hcα, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      have hgm := Forgettable.resGood_m504B hD
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hcα⟩) hforg
      refine Ty.ResGoodN_m504B.resLoan_intro (fun a ha _ => ?_)
        (fun k' _ => Ty.ResGoodN_m504B.mutBorrow_elim (hgm (k' + 1)) k' (by omega)) hG
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at ha
      subst ha
      simpa only [LftVar.monadLift_eq_ofOpt] using hforg
    case resLoanDeadRight =>
      intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ hG
      subst he₀ he₁
      exact (Ty.ResGoodN_m504B.resLoan_elim hG).2.2
    case shrLoanSubsumed =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.shrLoan_intro (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 hG)
    case box =>
      intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hs _ hm hw hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.box_intro fun k' hk' =>
        ihk k' hk' hs (Ty.WellFormed.box_iff.mp hw) (Ty.ResGoodN_m504B.box_elim hG k' hk')
    case tuple =>
      intro Γ Α m v₀ v₁ τs τs' he₀ he₁ hlen hall _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.ResGoodN_m504B.tuple_intro fun i τ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ihk k' hk' (hall i hi) (Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Ty.ResGoodN_m504B.tuple_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
    case bot =>
      intro Γ Α m v₀ v₁ τ τ_b he₀ _ hf _ _ _ _ hw _
      subst he₀
      exact Forgettable.resGood_m504B hD hw hf k
    case mutBorrowDeadRight =>
      intro Γ Α m v₀ v₁ α τ_0 τ_p τ_c he₀ _ _ _ hf _ _ _ _ hw _
      subst he₀
      exact Forgettable.resGood_m504B hD hw hf k
    case shrBorrowDeadRight =>
      intro Γ Α m v₀ v₁ α τ_0 τ he₀ _ _ _ hf _ _ _ hw _
      subst he₀
      exact Forgettable.resGood_m504B hD hw hf k
    case mutLoanDeadLeft =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.mutLoan_intro (ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 hG)
    case shrLoanDeadLeft =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.shrLoan_intro (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 hG)
    case mutLoanRightForget =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ hf _ _ _ hw _
      subst he₀
      exact Forgettable.resGood_m504B hD hw hf k
    case mutLoanRight =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw hG
      subst he₀ he₁ hm
      exact ih rfl hw (Ty.ResGoodN_m504B.mutLoan_elim hG)
    case shrLoanRight =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw hG
      subst he₀ he₁ hm
      exact ih rfl hw (Ty.ResGoodN_m504B.shrLoan_elim hG)
    case adt =>
      intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm hw hG
      subst he₀ he₁ hm
      have hw' := (SubtypeM.adtOld (Α := Α) rfl rfl hd hlenα hα hlenτ hτ).wf_fwd hD hw
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hdw
      obtain ⟨-, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hw'
      have hok : SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
          fun v hv => (hargs' v hv).toL,
          List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
            simp only [List.getElem_map]
            exact (hτ j (by simpa using hj)).toShape,
          fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
      have hG' := Ty.ResGoodN_m504B.adt_elim hG
      refine Ty.ResGoodN_m504B.adt_intro fun T_d' n γs i F hd' hlen hokγ hF k' hk' => ?_
      obtain rfl := hd.unique hd'
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      have hsub := TypeDecl.fieldTypesExists_subtype (Α := ∅) (n := n) (γs := γs)
        (hD.consistent hd) (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hok
        hlenα hα hlenτ hτ hargs hargs' i hi
      exact ihk k' hk' hsub (TypeDecl.fieldTypesExists_wellFormed hD hd hw i hi)
        (hG' T_d n γs i _ hd hlen hokγ (List.getElem?_eq_getElem _) k' hk')
    case cons =>
      intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀ he₁ _ _ hlenυ hυ _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.ResGoodN_m504B.cons_intro fun i υ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ihk k' hk' (hυ i hi) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (Ty.ResGoodN_m504B.cons_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
    case consAdt =>
      intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀ he₁ hd _ _ _ _ hτf hlenυ hυ _ _ hex hm hw hG
      subst he₀ he₁ hm hτf
      have hG' := Ty.ResGoodN_m504B.adt_elim hG
      refine Ty.ResGoodN_m504B.cons_intro fun i υ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hF : (T_d.fieldTypesExists n αs' τs' [])[i]? =
          some ((T_d.fieldTypes n αs' τs')[i]'(by omega)) := by
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]
        exact List.getElem?_eq_getElem _
      exact ihk k' hk' (hυ i hi) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (hG' T_d n [] i _ hd (by simp [hex]) (by simp) hF k' hk')
    case adtStruct =>
      intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf hlenυ hυ _ _ hex hm hw hG
      subst he₀ he₁ hm hτf
      refine Ty.ResGoodN_m504B.adt_intro fun T_d' n γs i F hd' hlen hokγ hF k' hk' => ?_
      obtain rfl := hd.unique hd'
      cases n with
      | zero =>
          rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hF
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hF
          have hFw : ((T_d.fieldTypes 0 αs τs)[i]).WellFormed D Δ := by
            have h := TypeDecl.fieldTypesExists_wellFormed (n := 0) (γs := []) hD hd hw i
              (by rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]; exact hi)
            simpa only [TypeDecl.fieldTypes_of_ctorExists_nil hex] using h
          exact ihk k' hk' (hυ i hi) hFw
            (Ty.ResGoodN_m504B.cons_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
      | succ n =>
          simp [TypeDecl.fieldTypesExists, TypeDecl.ctor,
            List.getElem?_eq_none (show T_d.constructors.length ≤ n + 1 by omega)] at hF
    case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
      intros
      unfold Ty.replaceDead at hv₀
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
      exact Ty.ResGoodN_m504B.leaf (fun _ _ _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case symbolicElim =>
      intro Γ Α m v₀ v₁ s τ_lit he₀
      intros
      subst he₀
      exact Ty.ResGoodN_m504B.leaf (fun _ _ _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case symbolicSubtype =>
      intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀
      intros
      subst he₀
      exact Ty.ResGoodN_m504B.leaf (fun _ _ _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case ifThenElse =>
      intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hm hw hG
      subst he₀ he₁ hm
      obtain ⟨g₀, g₁⟩ := Ty.ResGoodN_m504B.ite_elim hG
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      exact Ty.ResGoodN_m504B.ite_intro (ih₀ rfl hw₀ g₀) (ih₁ rfl hw₁ g₁)
    case sharedShrLoanLeft =>
      intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedBot =>
      intro _ _ m _ _ _ _ hsh _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedMutBorrowDeadRight =>
      intro _ _ m _ _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedShrBorrowDeadRight =>
      intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedMutLoanRight =>
      intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedResLoan =>
      intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedResLoanActivate =>
      intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case covariant => intros; trivial
    case contravariant => intros; trivial
    case invariant => intros; trivial
    case fSubtype => intros; trivial
    case fVar => intros; trivial
    case fBox => intros; trivial
    case fTuple => intros; trivial
    case fLit => intros; trivial
    case fMutBorrow => intros; trivial
    case fShrBorrow => intros; trivial
    case fMutLoan => intros; trivial
    case fShrLoan => intros; trivial
    case fResBorrow => intros; trivial
    case fResLoan => intros; trivial
    case fAdt => intros; trivial
    case fCons => intros; trivial
    case fVariants => intros; trivial
    case variants =>
      intro Γ Α m v₀ v₁ T T_d τs τs' V V' σ he₀ he₁ _ _ _ _ _ _ hnone hlenυ hυ _ _ _ _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.ResGoodN_m504B.variants_intro fun n υs hn i υ hget k' hk' => ?_
      obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hnone n (by simp [hn]))
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hl := hlenυ n υs υs' ⟨hn, hn'⟩
      exact ihk k' hk' (hυ n υs υs' ⟨hn, hn'⟩ i hi (hl ▸ hi))
        ((Ty.WellFormed.variants_inv hw).2 n υs hn i hi)
        (Ty.ResGoodN_m504B.variants_elim hG n υs' hn' i _
          (List.getElem?_eq_getElem (hl ▸ hi)) k' hk')
    case variantsCons =>
      intro Γ Α m v₀ v₁ T T_d n τs τs' υs υs' V he₀ he₁ _ _ _ _ hn hnone hlenυ hυ _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.ResGoodN_m504B.variants_intro fun n' υs₀ hn' i υ hget k' hk' => ?_
      obtain ⟨-, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone hn'
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ihk k' hk' (hυ i hi) ((Ty.WellFormed.variants_inv hw).2 n _ hn i hi)
        (Ty.ResGoodN_m504B.cons_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
    case variantsAdt =>
      intro Γ Α m v₀ v₁ T T_d αs' τs τs' V σ he₀ he₁ hd _ _ _ _ _ hex hσ hlen hυ _ hm hw hG
      subst he₀ he₁ hm hσ
      have hG' := Ty.ResGoodN_m504B.adt_elim hG
      refine Ty.ResGoodN_m504B.variants_intro fun n υs hn i υ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hi' : i < (T_d.ctor n).fields.length := hlen n υs hn ▸ hi
      have hif : i < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hi'
      have hF : (T_d.fieldTypesExists n αs' τs' [])[i]? =
          some (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[i]) := by
        rw [TypeDecl.fieldTypes_of_ctorExists_nil (hex n υs hn), List.getElem?_eq_getElem hif,
          TypeDecl.getElem_fieldTypes hif hi']
      exact ihk k' hk' (hυ n υs hn i hi hi') ((Ty.WellFormed.variants_inv hw).2 n υs hn i hi)
        (hG' T_d n [] i _ hd (by simp [hex n υs hn]) (by simp) hF k' hk')
    case consVariants =>
      intro Γ Α m v₀ v₁ T T_d n τs υs V he₀ he₁ _ _ hn _ hm _ hG
      subst he₀ he₁ hm
      exact Ty.ResGoodN_m504B.cons_intro fun i υ hget k' hk' =>
        Ty.ResGoodN_m504B.variants_elim hG n υs hn i υ hget k' hk'
    case fStruct => intros; trivial
    case fBot => intros; trivial
    case fFnPtr => intros; trivial
    case fSymbolic => intros; trivial
    case fIfThenElse => intros; trivial
  intro Γ Α a b h hw hG
  exact key h rfl hw hG


/-- (GD) at every length. -/
theorem Ty.ResGood_m504B.down {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {a b : Ty} (h : Subtype D Δ Γ Α a b) (hw : a.WellFormed D Δ)
    (hG : Ty.ResGood_m504B D Δ Γ b) : Ty.ResGood_m504B D Δ Γ a :=
  fun k => Ty.ResGoodN_m504B.down hD k h hw (hG k)

/-- **The declared-field descent for a dead head** (round m504B; m256A's `BC.Ty.declDescent_m256A`
    with the dead mutable-borrow head generalized to `BC.Ty.DeadHead_m504B`: a dead reserved-loan head
    is no node of the declaration either, its reservation lifetime being a binder instantiated by a
    non-dead lifetime). -/
theorem Ty.declDescentX_m504B {D : DeclCtx} (hD : D.WellFormed) {Θ : LftCtx} :
    ∀ (k : Nat) {t : Ty} {P : PathElems} {u : Ty},
      Ty.GPath_m256A D (fun g => ¬ LftDead Θ g) t P u → P.length ≤ k →
      Ty.DeadHead_m504B Θ u →
      ∀ {Δ_d : TyVarCtx} {Γ_d : LftCtx} {ins : Bool} {Α : LftSet} {U : TypeDecl}
        {Lv : List (Option Lifetime)} {τs : List Ty} {s : Ty},
        s.substDecl U (Lv.map LftVar.ofOpt) τs = t → s.WellFormed D Δ_d →
        ForgetHead D Δ_d Γ_d ins Α s → s.noEmptyLifetime →
        (∀ x ∈ s.lifetimes, x ∈ U.boundLifetimes) → (∀ g ∈ Lv, ¬ LftDead Θ g) →
        U.lifetimes.length ≤ Lv.length →
        ∃ a, TyVarForget Δ_d a ∧ (∃ P₁, Ty.GPath_m256A D (fun _ => True) s P₁ (.var a)) ∧
          ∃ P₂ : PathElems, P₂.length ≤ P.length ∧
            Ty.GPath_m256A D (fun g => ¬ LftDead Θ g) ((U.tyArg τs a).getD (.var a)) P₂ u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro t P u hp
  induction hp with
  | @nil τ =>
      intro _ hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht .nil
      have hv' : ∀ a, s ≠ .var a := fun a h => hv ⟨a, h⟩
      rcases hu with ⟨b, p, c, rfl, hb⟩ | ⟨b, p, c, β, f, rfl, hb⟩
      · obtain ⟨β_d, p_d, c_d, rfl, hβ, -, -⟩ := substDecl_eq_mutBorrow_m256A hv' ht
        obtain ⟨-, -, -, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hsw
        simp only [Ty.noEmptyLifetime] at hne
        rw [LftVar.eq_ofOpt_m256A hcl] at hβ hne hbnd
        obtain ⟨x, hx⟩ : ∃ x, LftVar.toFree? β_d = some x := by
          cases h : LftVar.toFree? β_d with
          | none => exact absurd (by rw [h]; rfl) hne.1
          | some x => exact ⟨x, rfl⟩
        rw [hx, TypeDecl.substLftVar_ofOpt, LftVar.ofOpt_inj] at hβ
        have hxm : x ∈ U.boundLifetimes := by
          rw [hx] at hbnd
          refine hbnd x ?_
          simp only [Ty.lifetimes, Finset.mem_union]
          left; left
          simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]
        have hmem := TypeDecl.lftArg_mem_m256A (Lv := Lv) hxm hLl
        simp only [Option.bind_some] at hβ
        exact absurd (hβ ▸ hb) (hLv _ hmem)
      · obtain ⟨α_d, p_d, c_d, β_d, t_d, rfl, hα⟩ := substDecl_eq_resLoanA_m504B hv' ht
        obtain ⟨-, -, -, -, -, hcl, -⟩ := Ty.WellFormed.resLoan_iff.mp hsw
        simp only [Ty.noEmptyLifetime] at hne
        rw [LftVar.eq_ofOpt_m256A hcl] at hα hne hbnd
        obtain ⟨x, hx⟩ : ∃ x, LftVar.toFree? α_d = some x := by
          cases h : LftVar.toFree? α_d with
          | none => exact absurd (by rw [h]; rfl) hne.1
          | some x => exact ⟨x, rfl⟩
        rw [hx, TypeDecl.substLftVar_ofOpt, LftVar.ofOpt_inj] at hα
        have hxm : x ∈ U.boundLifetimes := by
          rw [hx] at hbnd
          refine hbnd x ?_
          simp only [Ty.lifetimes, Finset.mem_union]
          left; left; left; left
          simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]
        have hmem := TypeDecl.lftArg_mem_m256A (Lv := Lv) hxm hLl
        simp only [Option.bind_some] at hα
        exact absurd (hα ▸ hb) (hLv _ hmem)
  | @box τ' u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.box hp')
      obtain ⟨g, rfl, hg⟩ := substDecl_eq_box_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hgw := Ty.WellFormed.box_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hg hgw
        (hsf.forgetHead hD hgw) hne (fun x hx => hbnd x (by simpa [Ty.lifetimes] using hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .box hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @tuple ts i τ' u' P' hget hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.tuple hget hp')
      obtain ⟨gs, rfl, hgs⟩ := substDecl_eq_tuple_m256A (fun a h => hv ⟨a, h⟩) ht
      rw [← hgs] at hget
      obtain ⟨g, hgget, hg⟩ := getElem?_map_substDecl_m256A hget
      have hgm := List.mem_of_getElem? hgget
      simp only [ForgetHead] at hsf
      have hgw := Ty.WellFormed.tuple_iff.mp hsw g hgm
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hg hgw
        ((hsf g hgm).forgetHead hD hgw) (hne g hgm)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes]
          exact Tys.mem_foldl_lifetimes hgm hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .tuple hgget hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @cons T n ts us i υ u' P' hget hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.cons hget hp')
      obtain ⟨gs, ws, rfl, hws⟩ := substDecl_eq_cons_m256A (fun a h => hv ⟨a, h⟩) ht
      rw [← hws] at hget
      obtain ⟨g, hgget, hg⟩ := getElem?_map_substDecl_m256A hget
      have hgm := List.mem_of_getElem? hgget
      simp only [ForgetHead] at hsf
      have hgw := (Ty.WellFormed.cons_iff.mp hsw).2.2 g hgm
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hg hgw
        ((hsf g hgm).forgetHead hD hgw) (hne.2 g hgm)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes]
          exact Tys.mem_foldl_lifetimes hgm hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .cons hgget hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @variants T τs₀ V m i υs υ u' P' hlk hget hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.variants hlk hget hp')
      obtain ⟨gs, gV, rfl, hgV⟩ := substDecl_eq_variants_m256A (fun a h => hv ⟨a, h⟩) ht
      subst hgV
      obtain ⟨gυs, hgl, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hlk
      obtain ⟨g, hgget, hg⟩ := getElem?_map_substDecl_m256A hget
      have hgm := List.mem_of_getElem? hgget
      have hmV := Variants.lookup_mem hgl
      simp only [ForgetHead] at hsf
      have hgw : g.WellFormed D Δ_d := by
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hgget
        exact (Ty.WellFormed.variants_inv hsw).2 _ _ hgl _ hk
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hg hgw
        ((hsf gυs hmV g hgm).forgetHead hD hgw) (hne.2 gυs hmV g hgm)
        (fun x hx => hbnd x (Ty.mem_lifetimes_variants.mpr ⟨gυs, hmV, g, hgm, hx⟩)) hLv hLl
      exact ⟨a, hfa, ⟨_, .variants hgl hgget hP₁⟩, P₂, by simp only [List.length_cons]; omega,
        hp₂⟩
  | @mutBorrow ρ τ_p τ_c u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.mutBorrow hp')
      obtain ⟨β_d, p_d, c_d, rfl, -, -, hc⟩ := substDecl_eq_mutBorrow_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hcw := (Ty.WellFormed.mutBorrow_iff.mp hsw).2.2.1
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hc hcw
        (hsf.2.forgetHead hD hcw) hne.2.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .mutBorrow hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @mutLoan ρ τ' u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.mutLoan hp')
      obtain ⟨β_d, t_d, rfl, htd⟩ := substDecl_eq_mutLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu htd
        (Ty.WellFormed.mutLoan_iff.mp hsw).1 hsf.2.2 hne.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .mutLoan hP₁⟩, P₂, hl₂, hp₂⟩
  | @shrLoan ρ τ' u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.shrLoan hp')
      obtain ⟨β_d, t_d, rfl, htd⟩ := substDecl_eq_shrLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu htd
        (Ty.WellFormed.shrLoan_iff.mp hsw).1 hsf.2.2 hne.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .shrLoan hP₁⟩, P₂, hl₂, hp₂⟩
  | @resLoan α β τ_p τ_c τ_f u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.resLoan hp')
      obtain ⟨α_d, p_d, c_d, β_d, t_d, rfl, -, hml⟩ :=
        substDecl_eq_resLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      obtain ⟨-, -, -, -, hfw, -, hβc⟩ := Ty.WellFormed.resLoan_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu hml
        (Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβc⟩) (by simp only [ForgetHead]; exact hsf.2)
        (by simp only [Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · exact .inl (.inr hx)
          · exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .resLoan hP₁⟩, P₂, hl₂, hp₂⟩
  | @resLoanCur α β τ_p τ_c τ_f u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.resLoanCur hp')
      obtain ⟨α_d, p_d, c_d, β_d, t_d, rfl, hc, -⟩ :=
        substDecl_eq_resLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hcw := (Ty.WellFormed.resLoan_iff.mp hsw).2.2.2.1
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hc hcw
        (hsf.1.2.forgetHead hD hcw) hne.2.2.2.1
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inl (.inl (.inr hx)))) hLv hLl
      exact ⟨a, hfa, ⟨_, .resLoanCur hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @resBorrow α β τ_p τ_f u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.resBorrow hp')
      obtain ⟨α_d, p_d, β_d, t_d, rfl, hmb⟩ :=
        substDecl_eq_resBorrow_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      obtain ⟨hcpt, hpw, hfw, -, hβc⟩ := Ty.WellFormed.resBorrow_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (ins := ins) hl hu hmb
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hcpt, hfw, hpw, hβc⟩)
        (by simp only [ForgetHead]; exact hsf)
        (by simp only [Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact .inl (.inr hx)
          · exact .inr hx
          · exact .inl (.inl (.inr hx)))) hLv hLl
      exact ⟨a, hfa, ⟨_, .resBorrow hP₁⟩, P₂, hl₂, hp₂⟩
  | @ite0 sy τ₀ τ₁ u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.ite0 hp')
      obtain ⟨g₀, g₁, rfl, h₀, -⟩ := substDecl_eq_ite_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hw₀ := (Ty.WellFormed.ifThenElse_iff.mp hsw).2.1
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu h₀ hw₀
        (hsf.1.forgetHead hD hw₀) hne.1
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inl hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .ite0 hP₁⟩, P₂, hl₂, hp₂⟩
  | @ite1 sy τ₀ τ₁ u' P' hp' ih =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.ite1 hp')
      obtain ⟨g₀, g₁, rfl, -, h₁⟩ := substDecl_eq_ite_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hw₁ := (Ty.WellFormed.ifThenElse_iff.mp hsw).2.2
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu h₁ hw₁
        (hsf.2.forgetHead hD hw₁) hne.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .ite1 hP₁⟩, P₂, hl₂, hp₂⟩
  | @adt T' T_d' n' k' αs' τs' γs' F' u' P' hd' hlen' hok' hF' hp' _ =>
      intro hl hu Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.adt hd' hlen' hok' hF' hp')
      obtain ⟨Ld, gs, rfl, hLd, hgs⟩ := substDecl_eq_adt_m256A (fun a h => hv ⟨a, h⟩) ht
      obtain ⟨⟨T_dw, hdw, hlα, hlτ⟩, hargs, hclosed⟩ := Ty.WellFormed.adt_iff.mp hsw
      obtain rfl := hd'.unique hdw
      have hLdo : Ld = (Ld.map LftVar.toFree?).map LftVar.ofOpt :=
        (LftVar.map_ofOpt_toFree?_of_closed hclosed).symm
      set αs_d := Ld.map LftVar.toFree? with hαs_d
      rw [hLdo, TypeDecl.map_substLftVar_ofOpt, LftVar.map_ofOpt_inj] at hLd
      subst hLd hgs
      simp only [Ty.noEmptyLifetime] at hne
      -- the lifetime arguments of the nested node are not dead
      have hαnd : ∀ α ∈ αs_d.map (fun b => b.bind (U.lftArg Lv)), ¬ LftDead Θ α := by
        intro α hα
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hα
        obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
        have hℓne := hne.1 ℓ hℓ
        rw [LftVar.eq_ofOpt_m256A (hclosed ℓ hℓ)] at hℓne
        obtain ⟨y, hy⟩ : ∃ y, LftVar.toFree? ℓ = some y := by
          cases h : LftVar.toFree? ℓ with
          | none => exact absurd (by rw [h]; rfl) hℓne
          | some y => exact ⟨y, rfl⟩
        rw [hy, Option.bind_some]
        refine hLv _ (TypeDecl.lftArg_mem_m256A (hbnd y ?_) hLl)
        simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        exact .inl ⟨ℓ, hℓ, by simp [hy]⟩
      obtain ⟨hcons', f', hFf, hfw, hffh, hfne, hfbnd, i_f, hif⟩ := TypeDecl.fieldFacts_m256A hD hd' hF'
      have hlenαs : (αs_d.map (fun b => b.bind (U.lftArg Lv))).length = T_d'.lifetimes.length := by
        simp [αs_d, hlα]
      -- first descent: inside the nested declaration's field
      have hLv' : ∀ g ∈ T_d'.lifetimes.mapIdx
          (fun i _ => ((αs_d.map (fun b => b.bind (U.lftArg Lv)))[i]?).getD none) ++ γs',
          ¬ LftDead Θ g := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
          rw [List.getElem?_eq_getElem (by rw [hlenαs]; exact hi), Option.getD_some]
          exact hαnd _ (List.getElem_mem _)
        · exact hok' g hg
      have hLl' : (T_d'.ctorBinders n').lifetimes.length ≤ (T_d'.lifetimes.mapIdx
          (fun i _ => ((αs_d.map (fun b => b.bind (U.lftArg Lv)))[i]?).getD none) ++ γs').length := by
        simp [TypeDecl.ctorBinders, hlen']
      simp only [List.length_cons] at hl
      obtain ⟨a', hfa', ⟨P₁', hP₁'⟩, P₂', hl₂', hp₂'⟩ :=
        ihk P'.length (by omega) hp' le_rfl hu hFf.symm hfw hffh hfne hfbnd hLv' hLl'
      obtain ⟨j', hj', hvj', rfl⟩ := TypeDecl.tyVarForget_m256A hfa'
      have hjτ : j' < gs.length := by omega
      have htyA : ((T_d'.ctorBinders n').tyArg (gs.map (Ty.substDecl U (Lv.map LftVar.ofOpt) τs))
          (T_d'.typeVars[j']).name).getD (.var (T_d'.typeVars[j']).name) =
          (gs[j']).substDecl U (Lv.map LftVar.ofOpt) τs := by
        have htyArg : (T_d'.ctorBinders n').tyArg (gs.map (Ty.substDecl U (Lv.map LftVar.ofOpt) τs)) =
            T_d'.tyArg (gs.map (Ty.substDecl U (Lv.map LftVar.ofOpt) τs)) := rfl
        rw [htyArg, TypeDecl.tyArg_getElem hcons'.2.2.2.2.2.1 hj', List.getElem?_map,
          List.getElem?_eq_getElem hjτ]
        rfl
      rw [htyA] at hp₂'
      -- the argument is forgettable in `s`'s declaration
      simp only [ForgetHead] at hsf
      have hGmem : (T_d'.fieldTypesExists n' αs_d gs γs')[i_f]? =
          some (f'.substDecl (T_d'.ctorBinders n')
            ((T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs').map LftVar.ofOpt) gs) := by
        rw [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map, hif]
        rfl
      have hGf := hsf T_d' hd' n' γs' _ (List.mem_of_getElem? hGmem)
      have hGw : (f'.substDecl (T_d'.ctorBinders n')
          ((T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs').map LftVar.ofOpt)
            gs).WellFormed D Δ_d := by
        have hk := (List.getElem?_eq_some_iff.mp hGmem).1
        rw [← (List.getElem?_eq_some_iff.mp hGmem).2]
        refine TypeDecl.fieldTypesExists_wellFormed hD hd' ?_ i_f hk
        rw [← hLdo]
        exact hsw
      have hPs := Ty.GPath_m256A.substDecl (U := T_d'.ctorBinders n')
        (Lv := T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs') (τs := gs) hD hP₁' hfw
      have htyA' : (Ty.var (T_d'.typeVars[j']).name).substDecl (T_d'.ctorBinders n')
          ((T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs').map LftVar.ofOpt) gs =
          gs[j'] := by
        have htyArg : (T_d'.ctorBinders n').tyArg gs = T_d'.tyArg gs := rfl
        simp only [Ty.substDecl]
        rw [htyArg, TypeDecl.tyArg_getElem hcons'.2.2.2.2.2.1 hj', List.getElem?_eq_getElem hjτ]
        rfl
      rw [htyA'] at hPs
      obtain ⟨hgw, Α', ins', hgfh⟩ := ForgetHead.gpath_m256A hD hPs hGw (hGf.forgetHead hD hGw)
      have hgm : gs[j'] ∈ gs := List.getElem_mem _
      -- second descent: back in `s`'s declaration, at the argument
      obtain ⟨a, hfa, ⟨P₁'', hP₁''⟩, P₂, hl₂, hp₂⟩ :=
        ihk P₂'.length (by omega) hp₂' le_rfl hu rfl hgw hgfh (hne.2 _ hgm)
          (fun x hx => hbnd x (by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr (Tys.mem_foldl_lifetimes hgm hx))) hLv hLl
      refine ⟨a, hfa, ⟨.field i_f :: (P₁' ++ P₁''), ?_⟩, P₂,
        by simp only [List.length_cons]; omega, hp₂⟩
      rw [hLdo]
      exact .adt hd' hlen' (fun _ _ => trivial) hGmem (hPs.append hP₁'')


/-- **An endable type is res-good** (round m504B; m256A's `BC.Ty.Endable.deadGoodN_m256A`, the fact
    replaced): Endable-ReservedLoan's dead clause at the head; a pending ADT is forgettable; a
    non-pending one sends the dead reserved loan into a forget-marked, hence endable, argument
    (`BC.Ty.declDescentX_m504B`). -/
theorem Ty.Endable.resGoodN_m504B {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : LftCtx} : ∀ (k : Nat) {τ : Ty}, τ.Endable D Δ Θ → τ.WellFormed D Δ →
      Ty.ResGoodN_m504B D Δ Θ k τ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  suffices h : ∀ {t : Ty} {P : PathElems} {u : Ty},
      Ty.GPath_m256A D (fun g => ¬ LftDead Θ g) t P u → P.length ≤ k → t.Endable D Δ Θ →
      t.WellFormed D Δ → ∀ {b : Option Lifetime} {p c : Ty} {β : Option LftVar} {f : Ty},
      u = .resLoan (LftVar.ofOpt b) p c β f → LftDead Θ b →
      Forgettable D Δ Θ ∅ false (.mutBorrow (LftVar.ofOpt b) p c) by
    intro τ hend hw P b p c β f hl hp hb
    exact h hp hl hend hw rfl hb
  intro t P u hp
  induction hp with
  | nil =>
      intro _ hend hw b p c β ft hu hb
      subst hu
      obtain ⟨hpc, -, hwp, hwc, -, hcl, hclβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      rw [LftVar.eq_ofOpt_m256A hclβ] at hend
      exact Ty.Endable.resClause_m504B hD
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hcl⟩) ((Ty.Endable_resLoan.mp hend).2.2 hb)
  | box _ ih =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      exact ih (by omega) (Ty.Endable_box.mp hend) (Ty.WellFormed.box_iff.mp hw) hu hb
  | tuple hget _ ih =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      have hmem := List.mem_of_getElem? hget
      exact ih (by omega) (Ty.Endable_tuple.mp hend _ hmem) (Ty.WellFormed.tuple_iff.mp hw _ hmem)
        hu hb
  | cons hget _ ih =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      have hmem := List.mem_of_getElem? hget
      exact ih (by omega) (Ty.Endable_cons.mp hend _ hmem)
        ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) hu hb
  | variants hlk hget _ ih =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (by omega) (hend.variants_field_m638B hlk _ hi)
        ((Ty.WellFormed.variants_inv hw).2 _ _ hlk _ hi) hu hb
  | @mutBorrow ρ τ_p τ_c u' P' _ ih =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      have hc : τ_c.Endable D Δ Θ := by
        cases hend with
        | mutBorrow heq _ hc =>
            injection heq with _ _ h3
            subst h3
            exact hc
        | _ => cases ‹_ = _›
      exact ih (by omega) hc (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hu hb
  | mutLoan _ ih =>
      intro hl hend hw b p c β ft hu hb
      exact ih hl (SubtypeInvNodes.endable_mutLoan_inner hend) (Ty.WellFormed.mutLoan_iff.mp hw).1
        hu hb
  | shrLoan _ ih =>
      intro hl hend hw b p c β ft hu hb
      exact ih hl (SubtypeInvNodes.endable_shrLoan_inner hend) (Ty.WellFormed.shrLoan_iff.mp hw).1
        hu hb
  | resLoan _ ih =>
      intro hl hend hw b p c β ft hu hb
      obtain ⟨-, -, -, -, hfw, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact ih hl (SubtypeInvNodes.endable_resLoan_inner hend).2
        (Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβ⟩) hu hb
  | resLoanCur _ ih =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      exact ih (by omega) (SubtypeInvNodes.endable_resLoan_inner hend).1
        (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1 hu hb
  | resBorrow _ ih =>
      intro hl hend hw b p c β ft hu hb
      obtain ⟨hc, hpw, hfw, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      exact ih hl (SubtypeInvNodes.endable_resBorrow_inner hend)
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hc, hfw, hpw, hβ⟩) hu hb
  | ite0 _ ih =>
      intro hl hend hw b p c β ft hu hb
      exact ih hl (Ty.Endable_ifThenElse.mp hend).1 (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hu hb
  | ite1 _ ih =>
      intro hl hend hw b p c β ft hu hb
      exact ih hl (Ty.Endable_ifThenElse.mp hend).2 (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hu hb
  | @adt T T_d n k' αs τs γs F u' P' hd hlen hok hF hp' _ =>
      intro hl hend hw b p c β ft hu hb
      simp only [List.length_cons] at hl
      obtain ⟨T_d', hd', hcase⟩ := Ty.Endable_adt.mp hend
      obtain rfl := hd.unique hd'
      have hk : k' < (T_d.fieldTypesExists n αs τs γs).length := (List.getElem?_eq_some_iff.mp hF).1
      have hFw : F.WellFormed D Δ := by
        rw [← (List.getElem?_eq_some_iff.mp hF).2]
        exact TypeDecl.fieldTypesExists_wellFormed hD hd hw k' hk
      by_cases hpend : AdtLftPending Θ αs
      · rw [if_pos hpend] at hcase
        have hh := hcase.forgetHead hD hw
        simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
          List.map_id'] at hh
        have hfg := hh T_d hd n γs F (List.mem_of_getElem? hF)
        subst hu
        exact (Forgettable.resGood_m504B hD hFw hfg).apply hp' hb
      · rw [if_neg hpend] at hcase
        obtain ⟨⟨T_dw, hdw, hlα, hlτ⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
        obtain rfl := hd.unique hdw
        simp only [List.length_map] at hlα
        obtain ⟨hcons, f, hFf, hfw, hffh, hfne, hfbnd, -⟩ := TypeDecl.fieldFacts_m256A hD hd hF
        have hLv : ∀ g ∈ T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs,
            ¬ LftDead Θ g := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact fun hd' => hpend ⟨i, by omega, hd'⟩
          · exact hok g hg
        have hLl : (T_d.ctorBinders n).lifetimes.length ≤
            (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).length := by
          simp [TypeDecl.ctorBinders, hlen]
        obtain ⟨a, hfa, -, P₂, hl₂, hp₂⟩ :=
          Ty.declDescentX_m504B hD P'.length hp' le_rfl (.inr ⟨b, p, c, β, ft, hu, hb⟩) hFf.symm hfw
            hffh hfne hfbnd hLv hLl
        obtain ⟨j, hj, hvj, rfl⟩ := TypeDecl.tyVarForget_m256A hfa
        have hjτ : j < τs.length := by omega
        have htyArg : (T_d.ctorBinders n).tyArg τs = T_d.tyArg τs := rfl
        rw [htyArg, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj, List.getElem?_eq_getElem hjτ,
          Option.getD_some] at hp₂
        obtain ⟨-, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
        subst hu
        exact ihk P₂.length (by omega) (hcase j hjτ hvj) (hargs _ (List.getElem_mem hjτ)) P₂ b p c β
          ft le_rfl hp₂ hb


/-- An endable type is res-good, at every length. -/
theorem Ty.Endable.resGood_m504B {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : LftCtx} {τ : Ty} (hend : τ.Endable D Δ Θ) (hw : τ.WellFormed D Δ) :
    Ty.ResGood_m504B D Δ Θ τ :=
  fun k => Ty.Endable.resGoodN_m504B hD k hend hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck BorrowCheck.BC

/-- **One step of the pin-path descent for res-goodness** (round m504B; m256A's
    `Value.deadGood_pinChild_m256A`, the fact replaced). -/
theorem Value.resGood_pinChild_m504B {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {v c : Value} {e : PathElem}
    (hpc : v.pinChildAt e = some c) (hwf : v.WellFormed D Δ Θ Α ad) (hah : v.AnchorsHidden)
    (hhl : v.HiddenLive Θ) (hcw : c.toBC.WellFormed D Δ.toBC)
    (hg : BC.Ty.ResGood_m504B D Δ.toBC Θ v.toBC) : BC.Ty.ResGood_m504B D Δ.toBC Θ c.toBC := by
  unfold Value.pinChildAt at hpc
  split at hpc
  next vs i =>
    simp only [Value.toBC] at hg
    exact hg.along (.tuple (by rw [List.getElem?_map, hpc]; rfl) .nil)
  next ℓ α₀ α τp0 τp w =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.mutBorrow .nil)
  next α w =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.mutLoan .nil)
  next vis ℓ α w =>
    cases hpc
    cases vis with
    | true =>
        simp only [Value.toBC] at hg
        exact hg.along (.shrLoan .nil)
    | false =>
        simp only [Value.toBC] at hg
        exact hg
  next ℓ α₀ α τp w vis β₀ β τf τs =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.resLoanCur .nil)
  next w =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.box .nil)
  next T n cn h τs vs ηs ζ φ i =>
    cases cn with
    | true =>
        simp only [Value.toBC] at hg
        exact hg.along (.cons (by rw [List.getElem?_map, hpc]; rfl) .nil)
    | false =>
        simp only [Value.AnchorsHidden] at hah
        obtain ⟨rfl, -⟩ := hah
        simp only [Value.WellFormed] at hwf
        obtain ⟨T_d, hd, hcn, -, -, -, -, hex, hlenv, -, htyp, -, -⟩ := hwf
        cases h with
        | none => exact absurd (hcn.mpr rfl) (by simp)
        | some hd' =>
            obtain ⟨αs, θ₀⟩ := hd'
            simp only [Value.toBC] at hg
            rw [coe_list_ofOpt_m256A] at hg
            simp only [Option.map_some, Option.getD_some, if_false, Bool.false_eq_true] at hlenv htyp
            obtain ⟨hηl, -, -⟩ := hex trivial
            obtain ⟨hik, rfl⟩ := List.getElem?_eq_some_iff.mp hpc
            have hik' : i < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by omega
            have hty := htyp trivial i hik hik'
            simp only [BC.LftCtx.killOpt] at hty
            have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Θ g := by
              intro g hg' hdead
              obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
              cases hdead with
              | dead heq hnl =>
                  cases heq
                  exact hnl (hhl η (by simp [Value.hidden, hη]))
              | emptyDead heq => cases heq
            have hF := hg.along (.adt hd (by simpa using hηl) hok
              (List.getElem?_eq_getElem hik') .nil)
            exact BC.Ty.ResGood_m504B.down hD hty hcw hF
  next T n τs vs V i =>
    have hn : n < V.length := hwf.variants_lt_length_ksb
    simp only [Value.toBC] at hg
    exact hg.along (.variants (BC.Variants.lookup_set_self hn)
      (by rw [List.getElem?_map, hpc]; rfl) .nil)
  next s b w τi0 τ =>
    cases hpc
    cases b with
    | true =>
        simp only [Value.toBC, if_true] at hg
        exact hg.along (.ite0 .nil)
    | false =>
        simp only [Value.toBC, if_false, Bool.false_eq_true] at hg
        exact hg.along (.ite1 .nil)
  next α τ_p β τ_f w =>
    cases hpc
    simp only [Value.WellFormed] at hwf
    obtain ⟨-, -, hty⟩ := hwf
    simp only [Value.toBC] at hg
    exact BC.Ty.ResGood_m504B.down hD hty hcw (hg.along (.resBorrow .nil))
  next α τ_p τ_c β τ_f w =>
    cases hpc
    simp only [Value.WellFormed] at hwf
    obtain ⟨-, -, -, hty⟩ := hwf
    simp only [Value.toBC] at hg
    exact BC.Ty.ResGood_m504B.down hD hty hcw (hg.along (.resLoan .nil))
  next => cases hpc

/-- **The res-good fact along a pin path** (round m504B; m256A's `Value.deadGood_pinAlong_m256A`, the
    fact replaced). -/
theorem Value.resGood_pinAlong_m504B {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} : ∀ {Q : PathElems} {v u : Value} {Α : BC.LftSet} {ad : Bool},
      v.PinAlong Q → Read v Q u → v.WellFormed D Δ Θ Α ad → v.AnchorsHidden → v.HiddenLive Θ →
      BC.Ty.ResGood_m504B D Δ.toBC Θ v.toBC → BC.Ty.ResGood_m504B D Δ.toBC Θ u.toBC
  | [], v, u, _, _, _, hr, _, _, _, hg => by
      obtain rfl : u = v := hr.det (.base rfl rfl)
      exact hg
  | e :: Q, v, u, _, _, hpa, hr, hwf, hah, hhl, hg => by
      obtain ⟨c, hpc, hQ⟩ := hpa
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hpc] at hc'
      cases hc'
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, Value.pinChildAt_childAt hpc, .base rfl rfl⟩
      obtain ⟨Α', hcw⟩ := hwf.read hr1 hD
      have he : PathElem.bot ∉ [e] := Value.PinAlong.bot_not_mem_m256A (Q := [e]) ⟨c, hpc, trivial⟩
      exact Value.resGood_pinAlong_m504B hD hQ hrc hcw (hr1.anchorsHidden he hah)
        (fun η hη => hhl η (hr1.hidden_subset η hη))
        (Value.resGood_pinChild_m504B hD hpc hwf hah hhl (hcw.weak hD).toBCWF hg)


/-- **The root's reserved-loan dead clauses** (round m504B; m409B's `Env.DeadGoodW_m403I.root_m409B`,
    the fact replaced): at a current-frame binding named by an endable entry root, the BC view is
    res-good in `Γ^Ω`. -/
theorem Env.DeadGoodW_m403I.rootRes_m504B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω)
    (hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hlt : p < Ω.curFrame.bindings.length)
    (hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x) :
    BC.Ty.ResGood_m504B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) root.toBC := by
  have hD : D.WellFormed := hwfL.declsWf
  have hcurget : Ω.curFrame.bindings[p]? = some (.named x, root) := by
    have hget' := hget
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget'
    exact hget'
  have hendr : root.toBC.Endable D Δ.toBC (Γ.endLifetimes Alpha) := by
    apply hdg x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hw := ((hwfL.bindingsWf _ hmem).weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  exact BC.Ty.Endable.resGood_m504B hD (BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed)
    hw


/-- **The reserved-loan dead clauses of a fold field's declared type** (round m504B; m409B's
    `Value.foldFieldDeadGood_m409B`, the fact replaced). -/
theorem Value.foldFieldResGood_m504B {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} {root : Value} {Α : BC.LftSet} {ad : Bool} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl} {k : Nat}
    {F : BC.Ty} (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ)
    (hg : BC.Ty.ResGood_m504B D Δ.toBC Θ root.toBC) (hd : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F) :
    BC.Ty.ResGood_m504B D Δ.toBC Θ F := by
  have hgK := Value.resGood_pinAlong_m504B hD (hQ.pinAlong Q) hrK hwf hah hhl hg
  have hwfK := Value.WellFormed.read_at_spine hrK hwf hQ
  obtain ⟨T_d', hd', -, -, -, -, -, hex, -⟩ := hwfK
  obtain rfl := hd.unique hd'
  obtain ⟨hηl, -, -⟩ := hex rfl
  have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Θ g := by
    intro g hg' hdead
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    cases hdead with
    | dead heq hnl =>
        cases heq
        exact hnl (hhl η (hrK.hidden_subset η (by simp [Value.hidden, hη])))
    | emptyDead heq => cases heq
  simp only [Value.toBC] at hgK
  rw [coe_list_ofOpt_m256A] at hgK
  exact hgK.along (.adt hd (by simpa using hηl) hok hF .nil)


end BorrowCheck.LLBCA
