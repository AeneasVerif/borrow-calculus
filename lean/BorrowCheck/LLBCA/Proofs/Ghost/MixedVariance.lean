/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedVariance — variance soundness for the mixed shared
  subtyping `⊢_G`.

  The mixed analogue of BC's `TypeDecl.fieldTypes_sharedSubtype` (`BC/Proofs/Variance.lean`):
  instantiating the field types of a declaration with lifetime arguments related in `Γ` and
  type arguments related by `⊢_G` gives field types related by `⊢_G`. The induction follows
  BC's shared half node by node; a function-pointer node is compared in `kill(Γ, G)`, where
  BC's variance soundness applies to the hypotheses read there (`toKill`, `Ctx.Le.flat`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.BC.Proofs.Variance

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftComp Variance)

/-! ### Variance-indexed mixed shared subtyping -/

theorem SharedSubtypeMixedV.out_cov {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε .covariant τ τ') : SharedSubtypeMixed D Δ Γ G ε τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SharedSubtypeMixedV.out_contra {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε .contravariant τ τ') :
    SharedSubtypeMixed D Δ Γ G ε τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem SharedSubtypeMixedV.out_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε .invariant τ τ') :
    SharedSubtypeMixed D Δ Γ G ε τ τ' ∧ SharedSubtypeMixed D Δ Γ G ε τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

theorem SharedSubtypeMixedV.of_both {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (h' : SharedSubtypeMixed D Δ Γ G ε τ' τ) :
    SharedSubtypeMixedV D Δ Γ G ε p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem SharedSubtypeMixedV.refl_self {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {τ : BC.Value} :
    SharedSubtypeMixedV D Δ Γ G ε p τ τ :=
  SharedSubtypeMixedV.of_both (.refl rfl) (.refl rfl)

theorem SharedSubtypeMixedV.of_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p q : Variance} {τ τ' : BC.Value}
    (hpq : p ≤ q) (h : SharedSubtypeMixedV D Δ Γ G ε q τ τ') :
    SharedSubtypeMixedV D Δ Γ G ε p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

theorem SharedSubtypeMixedV.of_reverse {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε p.reverse τ τ') : SharedSubtypeMixedV D Δ Γ G ε p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

theorem SharedSubtypeMixedV.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {p : Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G .circ p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.toShape
  | contravariant h => exact h.toShape.symm
  | invariant h _ => exact h.toShape

/-- Weakening of `⊢_G` at a variance (`SharedSubtypeMixed.mono`). -/
theorem SharedSubtypeMixedV.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {p : Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G .circ p τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    SharedSubtypeMixedV D Δ Γ' G' .circ p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ hK)
  | contravariant h => exact .contravariant (h.mono hΓ hK)
  | invariant h h' => exact .invariant (h.mono hΓ hK) (h'.mono hΓ hK)

/-- `⊢_G` at a variance ⇒ BC's at that variance in `kill(Γ, G)`. -/
theorem SharedSubtypeMixedV.toKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {p : Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G .circ p τ τ') :
    BC.SharedSubtypeV D Δ.toBC (Γ.toLftCtx.killSet G) p τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toKill
  | contravariant h => exact .contravariant h.toKill
  | invariant h h' => exact .invariant h.toKill h'.toKill

/-- On two function-pointer types, BC's variance-indexed comparison in `kill(Γ, G)` is the
    mixed one at `G`. -/
theorem SharedSubtypeMixedV.of_kill_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {p : Variance} {n : Nat} {C C' : List BC.LftVarConstraint}
    {τs τs' : List BC.Value} {τ τ' : BC.Value}
    (h : BC.SharedSubtypeV D Δ.toBC (Γ.toLftCtx.killSet G) p (.fnPtr n C τs τ)
      (.fnPtr n C' τs' τ')) :
    SharedSubtypeMixedV D Δ Γ G .circ p (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') := by
  cases h with
  | covariant h => exact .covariant (.fnPtr rfl rfl rfl h)
  | contravariant h => exact .contravariant (.fnPtr rfl rfl rfl h)
  | invariant h h' => exact .invariant (.fnPtr rfl rfl rfl h) (.fnPtr rfl rfl rfl h')

/-- BC's variance-indexed shared subtyping at a reversed variance. -/
theorem bcSharedSubtypeV_of_reverse {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {p : Variance} {τ τ' : BC.Value} (h : BC.SharedSubtypeV D Δ Γ p.reverse τ τ') :
    BC.SharedSubtypeV D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

/-- `SharedSubtypeMixed-Adt` at a variance: at `ε ≠ ∘` the guarded type arguments are also
    related by BC's shared subtyping in `Γ` (RC-18b). -/
theorem SharedSubtypeMixedV.adtV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {U : String} {U_d : BC.TypeDecl}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeMixedV D Δ Γ G ε (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hbc : ∀ j (hj : j < τs.length), ε ≠ .circ → Guarded D U_d j →
      BC.SharedSubtypeV D Δ.toBC Γ.toLftCtx (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SharedSubtypeMixedV D Δ Γ G ε p (.adt U (αs.map BC.LftVar.ofOpt) τs)
      (.adt U (αs'.map BC.LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hlenτ hα hτ hbc)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm hlenτ.symm ?_ ?_ ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SharedSubtypeMixedV.of_reverse (hτ j (by omega))
    · intro j hj hne hg
      exact bcSharedSubtypeV_of_reverse (hbc j (by omega) hne hg)
  · refine .invariant (.adt rfl rfl hd hlenα hlenτ ?_ ?_ ?_)
      (.adt rfl rfl hd hlenα.symm hlenτ.symm ?_ ?_ ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SharedSubtypeMixedV.of_le Variance.le_invariant (hτ j hj)
    · exact fun j hj hne hg => BC.SharedSubtypeV.of_le Variance.le_invariant (hbc j hj hne hg)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SharedSubtypeMixedV.of_reverse (p := U_d.tyVarVariance j)
          (SharedSubtypeMixedV.of_le Variance.le_invariant (hτ j (by omega)))
    · exact fun j hj hne hg =>
        bcSharedSubtypeV_of_reverse (p := U_d.tyVarVariance j)
          (BC.SharedSubtypeV.of_le Variance.le_invariant (hbc j (by omega) hne hg))

theorem SharedSubtypeMixedV.tupleV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance}
    {τs τs' : List BC.Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SharedSubtypeMixedV D Δ Γ G ε p τs[i] τs'[i]) :
    SharedSubtypeMixedV D Δ Γ G ε p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

theorem SharedSubtypeMixedV.boxV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance}
    {τ τ' : BC.Value} (h : SharedSubtypeMixedV D Δ Γ G ε p τ τ') :
    SharedSubtypeMixedV D Δ Γ G ε p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

theorem SharedSubtypeMixedV.mutBorrowV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {α β : Option BC.Lifetime}
    {τ_p τ'_p τ_c τ'_c : BC.Value}
    (hlft : LftComp Γ p α β)
    (hp : SharedSubtypeMixedV D Δ Γ G ε p.reverse τ_p τ'_p)
    (hc : SharedSubtypeMixedV D Δ Γ G ε p τ_c τ'_c) :
    SharedSubtypeMixedV D Δ Γ G ε p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

theorem SharedSubtypeMixedV.resLoanV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {α α' β β' : Option BC.Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : BC.Compat D τ_p τ'_p)
    (hc : SharedSubtypeMixedV D Δ Γ G ε p τ_c τ'_c)
    (hf : SharedSubtypeMixedV D Δ Γ G ε p τ_f τ'_f) :
    SharedSubtypeMixedV D Δ Γ G ε p (.resLoan α τ_p τ_c β τ_f)
      (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp hc.out_cov hf.out_cov)
  | contravariant =>
      exact .contravariant (.resLoan rfl rfl hα hβ hp.symm hc.out_contra hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp hc.out_inv.1 hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.symm hc.out_inv.2 hf.out_inv.2)

theorem SharedSubtypeMixedV.resBorrowV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {α α' β β' : Option BC.Lifetime}
    {τ_p τ'_p τ_f τ'_f : BC.Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SharedSubtypeMixedV D Δ Γ G ε p τ_p τ'_p)
    (hf : SharedSubtypeMixedV D Δ Γ G ε p.reverse τ_f τ'_f) :
    SharedSubtypeMixedV D Δ Γ G ε p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov hf.out_contra)
  | contravariant => exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra hf.out_cov)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1 hf.out_inv.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2 hf.out_inv.1)

theorem SharedSubtypeMixedV.shrBorrowV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {α β : Option BC.Lifetime} {τ τ' : BC.Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeMixedV D Δ Γ G ε p τ τ') :
    SharedSubtypeMixedV D Δ Γ G ε p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

theorem SharedSubtypeMixedV.mutLoanV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {α β : Option BC.Lifetime} {τ τ' : BC.Value}
    (hlft : LftComp Γ p.reverse α β) (h : SharedSubtypeMixedV D Δ Γ G ε p τ τ') :
    SharedSubtypeMixedV D Δ Γ G ε p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

theorem SharedSubtypeMixedV.shrLoanV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {α β : Option BC.Lifetime} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε p τ τ') :
    SharedSubtypeMixedV D Δ Γ G ε p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p
  · exact .covariant (.shrLoan rfl rfl h.out_cov)
  · exact .contravariant (.shrLoan rfl rfl h.out_contra)
  · exact .invariant (.shrLoan rfl rfl h.out_inv.1) (.shrLoan rfl rfl h.out_inv.2)

theorem SharedSubtypeMixedV.consV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {U : String} {n : Nat}
    {τs τs' υs υs' : List BC.Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SharedSubtypeMixedV D Δ Γ G ε p υs[k] υs'[k]) :
    SharedSubtypeMixedV D Δ Γ G ε p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

theorem SharedSubtypeMixedV.botV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : Variance} {a b : BC.Value} (hc : BC.Compat D a b) :
    SharedSubtypeMixedV D Δ Γ G ε p (.bot a) (.bot b) :=
  SharedSubtypeMixedV.of_both
    (.bot rfl rfl (BC.Compat.bot rfl hc))
    (.bot rfl rfl (BC.Compat.bot rfl (BC.Compat.symm hc)))

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed SharedSubtypeMixedV)

/-! ### Variance soundness for `⊢_G` -/

/-- The binder-indexed `⊢_G` hypothesis on the type arguments. -/
def VarSharedHypMixed (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (T_d : TypeDecl) (τs τs' : List Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeMixedV D Δ Γ G .circ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

theorem VarSharedHypMixed.toKill {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {T_d : TypeDecl} {τs τs' : List Value}
    (h : VarSharedHypMixed D Δ Γ G T_d τs τs') :
    VarSharedHyp D Δ.toBC (Γ.toLftCtx.killSet G) T_d τs τs' :=
  fun j hj => (h j hj).toKill

/-- The shared half of variance soundness, mixed. -/
def SubstDeclSharedMixedStmt (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (T_d : TypeDecl) (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHypMixed D Δ Γ G T_d τs τs' →
    SubstWfOk D T_d Δ.toBC τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedSubtypeMixedV D Δ Γ G .circ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

private theorem WfVariance.substDeclSharedMixed_nodes {D : DeclCtx} {Δ : LLBCA.TyVarCtx} :
    ∀ (N : Nat) (τ : Value), τ.nodes < N →
      ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {T_d : TypeDecl} {shared : Bool}
        {p : Variance}, WfVariance D shared p T_d τ → SubstDeclSharedMixedStmt D Δ Γ G T_d p τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ G T_d shared p h
  have h₀ := h
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihc : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ_c := IH τ_c (by omega) (Γ := Γ) (G := G) hc
      have ihf : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ_f := IH τ_f (by omega) (Γ := Γ) (G := G) hf
      intro _ _ _ _ hs hα hτsh hok hw ha hne
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact SharedSubtypeMixedV.resLoanV (hℓ.lftComp hα)
        (hℓ'.lftComp hα)
        (Value.compat_substDecl hok hw.2.2.1)
        (ihc hs hα hτsh hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
        (ihf hs hα hτsh hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) hp
      have ihf : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ_f := IH τ_f (by omega) (Γ := Γ) (G := G) hf
      intro _ _ _ _ hs hα hτsh hok hw ha hne
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact SharedSubtypeMixedV.resBorrowV (hℓ.lftComp hα)
        (hℓ'.lftComp hα)
        (ihp hs hα hτsh hok hw.2.1 ha.1 hne.2.2.1)
        (ihf hs hα hτsh hok hw.2.2.1 ha.2 hne.2.2.2)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact SharedSubtypeMixedV.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ hok hwfτ _ _
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SharedSubtypeMixedV.botV (Value.compat_substDecl hok hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτsh _ _ _ _
      simp only [Value.substDecl]
      exact SharedSubtypeMixedV.of_le hle (hτsh i hi)
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), SubstDeclSharedMixedStmt D Δ Γ G T_d p vs[i] := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (G := G)
          (hvs i hi)
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl]
      refine SharedSubtypeMixedV.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτsh
        hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
        (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      intro _ _ _ _ hs hα hτsh hok hw ha hne
      have hK := h₀.substDeclShared (Δ := Δ.toBC) (Γ := Γ.toLftCtx.killSet G) hs
        (fun l hl => LftComp.mono (Ctx.Le.flat Γ.toLftCtx G) (hα l hl)) hτsh.toKill hok hw ha hne
      simp only [Value.substDecl] at hK ⊢
      exact SharedSubtypeMixedV.of_kill_fnPtr hK
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedMixedStmt D Δ Γ G T_d _ v₀ := IH v₀ (by omega) (Γ := Γ) (G := G) hv₀
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.boxV (ih hs hα hτsh hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) hp
      have ihc : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ_c := IH τ_c (by omega) (Γ := Γ) (G := G) hc
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.mutBorrowV (hℓ.lftComp hα)
        (ihp hs hα hτsh hok hwfτ.2.1 haτ.1 hne.2.1)
        (ihc hs hα hτsh hok hwfτ.2.2.1 haτ.2 hne.2.2)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.shrBorrowV (hℓ.lftComp hα)
        (ih hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.mutLoanV (hℓ.lftComp hα)
        (ih hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.shrLoanV (ih hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedMixedStmt D Δ Γ G T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.shrLoanV (ih hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @adt _ _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), SubstDeclSharedMixedStmt D Δ Γ G T_d _ ts[j] := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (G := G)
          (hts j hj)
      intro αs αs' τs τs' hs hα hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, _⟩ := hwfτ
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
      have heq := hd.unique hd'
      subst U_d'
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine SharedSubtypeMixedV.adtV hd (by simp) ?_ (by simp) ?_ (fun _ _ hne => absurd rfl hne)
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' hs hα hτsh hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
          (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), SubstDeclSharedMixedStmt D Δ Γ G T_d p υs[k] := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (G := G)
          (hυs k hk)
      intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨_, _, _, _, hArityFields⟩ := haτ
      simp only [Value.substDecl]
      refine SharedSubtypeMixedV.consV (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact ihf k hk' hs hα hτsh hok
          (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
          (hne.2 _ (List.getElem_mem hk'))

/-- Variance soundness for `⊢_G`. -/
theorem WfVariance.substDeclSharedMixed {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {T_d : TypeDecl} {shared : Bool}
    {p : Variance} {τ : Value} (h : WfVariance D shared p T_d τ) :
    SubstDeclSharedMixedStmt D Δ Γ G T_d p τ :=
  WfVariance.substDeclSharedMixed_nodes (τ.nodes + 1) τ (Nat.lt_succ_self _) h

/-- The positional-to-binder bridge for `⊢_G` type arguments. -/
theorem TypeDecl.tyArg_bridgeSharedMixed {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeMixedV D Δ Γ G .circ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    VarSharedHypMixed D Δ Γ G T_d τs τs' := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SharedSubtypeMixedV.refl_self

/-- **Field types under `⊢_G`-related instantiations** (the mixed
    `TypeDecl.fieldTypes_sharedSubtype`). -/
theorem TypeDecl.fieldTypes_sharedSubtypeMixed {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ.toLftCtx (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeMixedV D Δ Γ G .circ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedSubtypeMixed D Δ Γ G .circ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHypMixed D Δ Γ G T_d τs τs' :=
    TypeDecl.tyArg_bridgeSharedMixed hcons.2.2.2.2.1 hlenτ hτ
  exact (hwf.substDeclSharedMixed hok.shape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh hok hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

end BorrowCheck.BC

end
