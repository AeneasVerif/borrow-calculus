module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndContext

@[expose] public section

namespace BorrowCheck.BC

/-! ### Endability of lists of type arguments -/

theorem Values.EndableAll.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ) :
    Values.EndableAll D Δ Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

private theorem Values.EndableAll.mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value}
    (h : Values.EndableAll D Δ Γ τs) :
    ∀ τ ∈ τs, τ.Endable D Δ Γ := by
  induction τs with
  | nil => intro τ hτ; simp at hτ
  | cons σ τs ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 τ hmem

theorem Values.EndableAll.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value}
    (h : Values.EndableAll D Δ Γ τs)
    (i : Nat) (hi : i < τs.length) :
    τs[i].Endable D Δ Γ :=
  h.mem _ (List.getElem_mem hi)

theorem Values.EndableSel.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ) :
    Values.EndableSel D Δ Γ τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun _ => h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

/-- The selected entries of an `EndableSel` list, by index. -/
theorem Values.EndableSel.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} {bs : List Bool}
    (h : Values.EndableSel D Δ Γ τs bs)
    (i : Nat) (hi : i < τs.length) (hb : bs[i]? = some true) :
    τs[i].Endable D Δ Γ := by
  induction τs generalizing bs i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
              exact h.1 hb
          | succ i =>
              simp only [List.getElem?_cons_succ] at hb
              exact ih h.2 i (by simpa using hi) hb

/-! ### Composing ADT rules with the lifetime-ending judgements

The delicate point for the results below is that `Subtype-Cons-Adt` and
`SharedSubtype-Cons-Adt` compare the field values against the *instantiated
declared* field types
`subst({T_d.lifetimes[i] ↦ α'?_i, T_d.typeVars[j] ↦ τ'_j}, T_d.C_n.fields)`,
which come from `𝒟` and are unrelated to the size of either compared value, and
that transporting those premises along `End-Adt`/`StrongEnd-Adt` (which rewrite
the lifetime arguments through `endLftArgs`) needs the soundness of the declared
variances (`WfVariance`, doc/BC/14-adt.typ). See the header of
`BC/Proofs/Subtyping.lean`.

`Value.EndLifetimes.refl_of_noLifetime` avoids both: `noLifetimeFor` lists an
ADT's lifetime arguments, so on a value it holds of, `endLftArgs` is the
identity (`endLftArgs_eq_self`) and no variance reasoning is needed. -/

theorem Value.EndLifetimes.refl_of_noLifetime
    {Γ : LftCtx} :
    ∀ {τ : Value}, τ.noLifetimeFor Γ →
      τ.EndLifetimes D Γ τ := by
  intro τ hnone
  induction τ using Value.induct with
  | lit l => exact .lit rfl rfl
  | symbolic s l => exact .symbolic rfl rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.noLifetimeFor] at hnone
      exact .ifThenElse rfl rfl (ih₀ hnone.1) (ih₁ hnone.2)
  | var name => exact .var rfl rfl
  | tuple τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      exact .tuple rfl rfl rfl (fun i hi =>
        ihs τs[i] (List.getElem_mem hi)
          (hnone τs[i] (List.getElem_mem hi)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .mutBorrowDead rfl rfl .empty (ihp hnone.2.1) (ihc hnone.2.2)
      | some α =>
          exact .mutBorrowLive rfl rfl hnone.1 (ihp hnone.2.1) (ihc hnone.2.2)
  | shrBorrow α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .shrBorrowDead rfl rfl .empty (ih hnone.2)
      | some α => exact .shrBorrowLive rfl rfl hnone.1 (ih hnone.2)
  | mutLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .mutLoanDead rfl rfl .empty (ih hnone.2)
      | some α => exact .mutLoanLive rfl rfl hnone.1 (ih hnone.2)
  | shrLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .shrLoanDead rfl rfl .empty (ih hnone.2)
      | some α => exact .shrLoanLive rfl rfl hnone.1 (ih hnone.2)
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.noLifetimeFor] at hnone
      exact .resLoan rfl rfl (endLifetime_eq_self hnone.1).symm
        (endLifetime_eq_self hnone.2.1).symm
        (ihp hnone.2.2.1) (ihc hnone.2.2.2.1) (ihf hnone.2.2.2.2)
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.noLifetimeFor] at hnone
      exact .resBorrow rfl rfl (endLifetime_eq_self hnone.1).symm
        (endLifetime_eq_self hnone.2.1).symm (ihp hnone.2.2.1) (ihf hnone.2.2.2)
  | box τ ih =>
      exact .box rfl rfl
        (ih (by simpa only [Value.noLifetimeFor] using hnone))
  | adt T αs τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      refine .adt rfl ?_ rfl (fun j hj =>
        ihs τs[j] (List.getElem_mem hj) (hnone.2 τs[j] (List.getElem_mem hj)))
      rw [endLftArgs_eq_self hnone.1]
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.noLifetimeFor] at hnone
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) rfl
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hnone υs[k] (List.getElem_mem hk)))
  | bot τ => exact .bot rfl rfl (Compat.refl rfl)
  | fnPtr τs τ ihs ih =>
      simp only [Value.noLifetimeFor] at hnone
      exact .fnPtr rfl rfl rfl
        (fun k hk => ihs τs[k] (List.getElem_mem hk) (hnone.1 τs[k] (List.getElem_mem hk)))
        (ih hnone.2)

private theorem Value.EndLifetimes.noLifetimeFor_right
    {Γ : LftCtx} :
    ∀ {τ τ' : Value}, τ.EndLifetimes D Γ τ' →
      τ'.noLifetimeFor Γ := by
  intro τ τ' hend
  induction hend with
  | symbolic he he' => subst_vars; simp only [Value.noLifetimeFor]
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨ih₀, ih₁⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨endLifetime_valid Γ _, endLifetime_valid Γ _, ihp, ihc, ihf⟩
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨endLifetime_valid Γ _, endLifetime_valid Γ _, ihp, ihf⟩
  | lit hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]
  | var hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      intro out hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ih i (by grind)
  | mutBorrowDead hτ hτ' hmem hp hc ihp ihc =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨True.intro, ihp, ihc⟩
  | mutBorrowLive hτ hτ' hnot hp hc ihp ihc =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot.valid, ihp, ihc⟩
  | shrBorrowDead hτ hτ' hmem hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨True.intro, ih⟩
  | shrBorrowLive hτ hτ' hnot hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot.valid, ih⟩
  | mutLoanDead hτ hτ' hmem hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨True.intro, ih⟩
  | mutLoanLive hτ hτ' hnot hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot.valid, ih⟩
  | shrLoanDead hτ hτ' hmem hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨True.intro, ih⟩
  | shrLoanLive hτ hτ' hnot hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot.valid, ih⟩
  | box hτ hτ' hinner ih =>
      subst_vars
      simpa only [Value.noLifetimeFor] using ih
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      refine ⟨endLftArgs_valid, fun out hmem => ?_⟩
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ih j (by grind)
  | cons hτ hτ' hlenτ hcompat hlenυ hendsυ ihυ =>
      subst_vars
      simp only [Value.noLifetimeFor]
      intro out hmem
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ihυ k (by omega)
  | bot hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]
  | fnPtr hτ hτ' hlen hends hend ihs ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      refine ⟨fun out hmem => ?_, ih⟩
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ihs k (by omega)

private theorem allValid_list_of_forall {Γ : LftCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ) :
    Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun υ hυ => h υ (by simp [hυ]))⟩

private theorem liveOpt_mono {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α)
    {α : Option Lifetime} (h : LftLiveOpt Γ α) : LftLiveOpt Γ' α := by
  cases α with
  | none => trivial
  | some α => exact hmap α h

private theorem allValid_of_noLifetime_mono {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Value}
    (h : τ.noLifetimeFor Γ) : τ.AllValidLifetimes Γ' := by
  induction τ using Value.induct with
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, liveOpt_mono hmap h.2.1,
        ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, liveOpt_mono hmap h.2.1,
        ihp h.2.2.1, ihf h.2.2.2⟩
  | lit l => trivial
  | symbolic s l => trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.noLifetimeFor] at h
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | var a => trivial
  | tuple τs ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact allValid_list_of_forall (fun τ hτ => ih τ hτ (h τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ih h.2⟩
  | box τ ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | bot τ ih => trivial
  | adt T αs τs ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨fun α hα => liveOpt_mono hmap (h.1 α hα),
        allValid_list_of_forall (fun τ hτ => ih τ hτ (h.2 τ hτ))⟩
  | cons T n τs υs iht ihυ =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact allValid_list_of_forall (fun υ hυ => ihυ υ hυ (h υ hυ))
  | fnPtr τs τ ihs ih =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨allValid_list_of_forall (fun τ hτ => ihs τ hτ (h.1 τ hτ)), ih h.2⟩

theorem Value.noLifetimeFor.allValid {Γ : LftCtx} {τ : Value}
    (h : τ.noLifetimeFor Γ) : τ.AllValidLifetimes Γ :=
  allValid_of_noLifetime_mono (fun _ ha => ha) h

/-- Ending normalizes every non-layout lifetime, even in an arbitrary
    previously nonlive binder annotation. No source validity is required. -/
theorem Value.EndLifetimes.allValid_right {Γ : LftCtx} {τ τ' : Value}
    (h : τ.EndLifetimes D Γ τ') : τ'.AllValidLifetimes Γ :=
  h.noLifetimeFor_right.allValid

theorem Value.EndLifetimes.allValid_mono {Γ Γ' : LftCtx} {τ τ' : Value}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α)
    (h : τ.EndLifetimes D Γ τ') : τ'.AllValidLifetimes Γ' :=
  allValid_of_noLifetime_mono hmap h.noLifetimeFor_right

theorem Value.EndLifetimes.shape {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    τ'.shape = τ.shape := by
  induction h with
  | symbolic he he' => subst_vars; rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst_vars
      simpa only [Value.shape] using ih₀
  | resLoan hτ hτ' _ _ _ _ _ _ ihc _ =>
      subst hτ; subst hτ'
      simpa only [Value.shape] using ihc
  | resBorrow hτ hτ' _ _ _ _ ihp ihf =>
      subst hτ; subst hτ'
      simp only [Value.shape, ihp, ihf]
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi')
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ _ ih
  | shrBorrowLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | mutLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | shrLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj')
  | cons hτ hτ' hlenτ hcompat _ _ _ =>
      subst_vars
      -- `Value.shape` sends a constructor application to the shape of its ADT
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompat j (by simpa using hj')).toShape.symm
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' hc =>
      subst_vars
      simpa only [Value.shape] using hc.toShape.symm
  | fnPtr hτ hτ' hlen _ _ ihs ih =>
      subst_vars
      simp only [Value.shape, Shape.fnPtr.injEq, ih, and_true]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro k hk hk'
        simpa only [List.getElem_map] using ihs k (by simpa using hk')

/-- Optional validity preserves the field, including the legal empty field. -/
theorem Value.EndLifetimes.mutBorrow_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value}
    (hα : LftLiveOpt Γ α) (hp : τ_p.EndLifetimes D Γ τ'_p)
    (hc : τ_c.EndLifetimes D Γ τ'_c) :
    (Value.mutBorrow α τ_p τ_c).EndLifetimes D Γ (.mutBorrow α τ'_p τ'_c) := by
  cases α with
  | none => exact .mutBorrowDead rfl rfl .empty hp hc
  | some α => exact .mutBorrowLive rfl rfl hα hp hc

theorem Value.EndLifetimes.shrBorrow_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value}
    (hα : LftLiveOpt Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Value.shrBorrow α τ).EndLifetimes D Γ (.shrBorrow α τ') := by
  cases α with
  | none => exact .shrBorrowDead rfl rfl .empty h
  | some α => exact .shrBorrowLive rfl rfl hα h

theorem Value.EndLifetimes.mutLoan_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value}
    (hα : LftLiveOpt Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Value.mutLoan α τ).EndLifetimes D Γ (.mutLoan α τ') := by
  cases α with
  | none => exact .mutLoanDead rfl rfl .empty h
  | some α => exact .mutLoanLive rfl rfl hα h

theorem Value.EndLifetimes.shrLoan_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value}
    (hα : LftLiveOpt Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Value.shrLoan α τ).EndLifetimes D Γ (.shrLoan α τ') := by
  cases α with
  | none => exact .shrLoanDead rfl rfl .empty h
  | some α => exact .shrLoanLive rfl rfl hα h

/-- **Ending is deterministic up to compatibility.**

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal; but ending
    preserves the memory layout (`Value.EndLifetimes.shape`), so they are always
    compatible. -/
theorem Value.EndLifetimes.mutBorrow_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ_p τ_c out : Value}
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes D Γ out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (endLifetime Γ α) τ'_p τ'_c ∧
      τ_p.EndLifetimes D Γ τ'_p ∧
      τ_c.EndLifetimes D Γ τ'_c := by
  cases h with
  | mutBorrowDead hτ hτ' hmem hp hc =>
      injection hτ
      subst_vars
      exact ⟨_, _, by simp [endLifetime, hmem], hp, hc⟩
  | mutBorrowLive hτ hτ' hnot hp hc =>
      injection hτ
      subst_vars
      exact ⟨_, _, by simp [endLifetime, hnot.not_dead], hp, hc⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.lit_inv {Γ : LftCtx}
    {l : Literal.Ty} {out : Value}
    (h : (Value.lit l).EndLifetimes D Γ out) :
    out = .lit l := by
  cases h with
  | lit hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.var_inv {Γ : LftCtx}
    {name : String} {out : Value}
    (h : (Value.var name).EndLifetimes D Γ out) :
    out = .var name := by
  cases h with
  | var hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.tuple_inv {Γ : LftCtx}
    {τs : List Value} {out : Value}
    (h : (Value.tuple τs).EndLifetimes D Γ out) :
    ∃ τe, out = .tuple τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ i (hi : i < τs.length),
          τs[i].EndLifetimes D Γ (τe[i]'(by omega)) := by
  cases h with
  | tuple hsource hout hlen hcomponents =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hlen, hcomponents⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.fnPtr_inv {Γ : LftCtx}
    {τs : List Value} {τ out : Value}
    (h : (Value.fnPtr τs τ).EndLifetimes D Γ out) :
    ∃ τe τ', out = .fnPtr τe τ' ∧
      ∃ _hlen : τs.length = τe.length,
        (∀ i (hi : i < τs.length),
          τs[i].EndLifetimes D Γ (τe[i]'(by omega))) ∧
        τ.EndLifetimes D Γ τ' := by
  cases h with
  | fnPtr hsource hout hlen hcomponents hinner =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hlen, hcomponents, hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.box_inv {Γ : LftCtx}
    {τ out : Value}
    (h : (Value.box τ).EndLifetimes D Γ out) :
    ∃ τ', out = .box τ' ∧ τ.EndLifetimes D Γ τ' := by
  cases h with
  | box hsource hout hinner =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.bot_inv {Γ : LftCtx}
    {τ out : Value}
    (h : (Value.bot τ).EndLifetimes D Γ out) :
    ∃ τ', out = .bot τ' ∧ Compat D τ τ' := by
  cases h with
  | bot hsource hout hcompat =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hcompat⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.shrBorrow_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrBorrow α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .shrBorrow (endLifetime Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | shrBorrowDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hmem], hinner⟩
  | shrBorrowLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hnot.not_dead], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.mutLoan_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.mutLoan α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .mutLoan (endLifetime Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | mutLoanDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hmem], hinner⟩
  | mutLoanLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hnot.not_dead], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.shrLoan_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrLoan α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .shrLoan (endLifetime Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | shrLoanDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hmem], hinner⟩
  | shrLoanLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hnot.not_dead], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.adt_inv {Γ : LftCtx}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value} {out : Value}
    (h : (Value.adt T αs τs).EndLifetimes D Γ out) :
    ∃ τe, out = .adt T (endLftArgs Γ αs) τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ j (hj : j < τs.length),
          τs[j].EndLifetimes D Γ (τe[j]'(by omega)) := by
  cases h with
  | adt hsource hout hlen hargs =>
      injection hsource with hT hα hτ
      subst_vars
      exact ⟨_, rfl, hlen, hargs⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.cons_inv {Γ : LftCtx}
    {T : String} {n : Nat}
    {τs υs : List Value} {out : Value}
    (h : (Value.cons T n τs υs).EndLifetimes D Γ out) :
    ∃ τe υe, out = .cons T n τe υe ∧
      ∃ _hlenτ : τs.length = τe.length,
      ∃ _hlenυ : υs.length = υe.length,
        (∀ j (hj : j < τs.length),
          Compat D τs[j] (τe[j]'(by omega))) ∧
        ∀ k (hk : k < υs.length),
          υs[k].EndLifetimes D Γ (υe[k]'(by omega)) := by
  cases h with
  | cons hsource hout hlenτ hargs hlenυ hfields =>
      injection hsource with hT hn hτ hυ
      subst_vars
      exact ⟨_, _, rfl, hlenτ, hlenυ, hargs, hfields⟩
  | _ => simp only [reduceCtorEq] at *

/-- The folded-ADT WF step, shared by ordinary and strong ending. -/
private theorem adtEnd_wellFormed_iff {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (ih : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ ↔ τs'[j].WellFormed D Δ) :
    (Value.adt T αs τs).WellFormed D Δ ↔
      (Value.adt T (endLftArgs Γ αs) τs').WellFormed D Δ := by
  simp only [Value.WellFormed.adt_iff, endLftArgs, List.length_map]
  constructor
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by simpa using hlenα, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by simpa using hlenα, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))

private theorem consEnd_wellFormed_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (ih : ∀ k (hk : k < υs.length),
      (υs[k].WellFormed D Δ ↔ υs'[k].WellFormed D Δ) ∧
        (υs[k].WellFormed D Δ → Compat D υs[k] υs'[k])) :
    ((Value.cons T n τs υs).WellFormed D Δ ↔
      (Value.cons T n τs' υs').WellFormed D Δ) ∧
      ((Value.cons T n τs υs).WellFormed D Δ →
        Compat D (.cons T n τs υs) (.cons T n τs' υs')) := by
  have fwd : (Value.cons T n τs υs).WellFormed D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, hfields⟩ :=
      Value.WellFormed.cons_iff.mp hw
    apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs)
    · exact .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
        hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm)
    · apply Compat.symm
      refine .consAdt rfl rfl hd (by simp) hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hn rfl (by omega) ?_
      intro k hk
      exact ((ih k (by omega)).2 (hfields _ (List.getElem_mem (by omega)))).symm.trans
        (hlayout k (by omega) (by omega)).symm
  have bwd : (Value.cons T n τs' υs').WellFormed D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, hfields⟩ :=
      Value.WellFormed.cons_iff.mp hw
    apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs')
    · refine .consAdt rfl rfl hd (by simp) hlenτ hτ hn rfl (by omega) ?_
      intro k hk
      have hwk := (ih k hk).1.mpr (hfields _ (List.getElem_mem (by omega)))
      exact ((ih k hk).2 hwk).trans (hlayout k (by omega) (by omega)).symm
    · exact Compat.symm (.consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
        hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm))
  exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
    fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩

private theorem resLoanEnd_wellFormed_compat {D : DeclCtx} {Δ : TyVarCtx}
    {α α' β β' : Option Lifetime} {p p' c c' f f' : Value}
    (ihp : (p.WellFormed D Δ ↔ p'.WellFormed D Δ) ∧ (p.WellFormed D Δ → Compat D p p'))
    (ihc : (c.WellFormed D Δ ↔ c'.WellFormed D Δ) ∧ (c.WellFormed D Δ → Compat D c c'))
    (ihf : (f.WellFormed D Δ ↔ f'.WellFormed D Δ) ∧ (f.WellFormed D Δ → Compat D f f')) :
    ((Value.resLoan α p c β f).WellFormed D Δ ↔
      (Value.resLoan α' p' c' β' f').WellFormed D Δ) ∧
    ((Value.resLoan α p c β f).WellFormed D Δ →
      Compat D (.resLoan α p c β f) (.resLoan α' p' c' β' f')) := by
  refine ⟨?_, ?_⟩
  · simp only [Value.WellFormed.resLoan_iff]
    constructor
    · intro hw
      exact ⟨(ihp.2 hw.2.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2.2.1)),
        (ihp.2 hw.2.2.1).symm.trans (hw.2.1.trans (ihf.2 hw.2.2.2.2)),
        ihp.1.mp hw.2.2.1, ihc.1.mp hw.2.2.2.1, ihf.1.mp hw.2.2.2.2⟩
    · intro hw
      exact ⟨(ihp.2 (ihp.1.mpr hw.2.2.1)).trans
          (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2.2.1)).symm),
        (ihp.2 (ihp.1.mpr hw.2.2.1)).trans
          (hw.2.1.trans (ihf.2 (ihf.1.mpr hw.2.2.2.2)).symm),
        ihp.1.mpr hw.2.2.1, ihc.1.mpr hw.2.2.2.1, ihf.1.mpr hw.2.2.2.2⟩
  · intro hw
    have h := Value.WellFormed.resLoan_iff.mp hw
    have hp := ihp.2 h.2.2.1
    have hc := ihc.2 h.2.2.2.1
    have hf := ihf.2 h.2.2.2.2
    have hpc := hp.symm.trans (h.1.trans hc)
    have hcf := hc.symm.trans ((h.1.symm.trans h.2.1).trans hf)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      (hc.trans (.symm (.resLoan rfl hpc hcf (.refl rfl))))

private theorem resBorrowEnd_wellFormed_compat {D : DeclCtx} {Δ : TyVarCtx}
    {α α' β β' : Option Lifetime} {p p' f f' : Value}
    (ihp : (p.WellFormed D Δ ↔ p'.WellFormed D Δ) ∧ (p.WellFormed D Δ → Compat D p p'))
    (ihf : (f.WellFormed D Δ ↔ f'.WellFormed D Δ) ∧ (f.WellFormed D Δ → Compat D f f')) :
    ((Value.resBorrow α p β f).WellFormed D Δ ↔
      (Value.resBorrow α' p' β' f').WellFormed D Δ) ∧
    ((Value.resBorrow α p β f).WellFormed D Δ →
      Compat D (.resBorrow α p β f) (.resBorrow α' p' β' f')) := by
  refine ⟨?_, ?_⟩
  · simp only [Value.WellFormed.resBorrow_iff]
    constructor
    · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihf.2 hw.2.2)),
        ihp.1.mp hw.2.1, ihf.1.mp hw.2.2⟩
    · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
        (hw.1.trans (ihf.2 (ihf.1.mpr hw.2.2)).symm),
        ihp.1.mpr hw.2.1, ihf.1.mpr hw.2.2⟩
  · intro hw
    have hw' := Value.WellFormed.resBorrow_iff.mp hw
    exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf.2 hw'.2.2) (ihp.2 hw'.2.1)).trans
      (.symm (.resBorrow rfl (.refl rfl))))

/-- **Lifetime ending preserves well-formedness and compatibility.**
Constructor annotations are compared by compatibility; only fields are ended.
The simultaneous induction supplies field compatibility at strict sub-derivations,
and the constructor case routes through its declared empty-lifetime layout. -/
theorem Value.EndLifetimes.wellFormed_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
      (τ.WellFormed D Δ → Compat D τ τ') := by
  induction h with
  | symbolic he he' => subst_vars; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | @ifThenElse τ τ' τ₀ τ₁ τ'₀ τ'₁ s he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      have hw : (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
          (Value.ifThenElse s τ'₀ τ'₁).WellFormed D Δ := by
        simp only [Value.WellFormed.ifThenElse_iff]
        constructor
        · intro hw
          exact ⟨(ih₀.2 hw.2.1).symm.trans (hw.1.trans (ih₁.2 hw.2.2)),
            ih₀.1.mp hw.2.1, ih₁.1.mp hw.2.2⟩
        · intro hw
          exact ⟨(ih₀.2 (ih₀.1.mpr hw.2.1)).trans
              (hw.1.trans (ih₁.2 (ih₁.1.mpr hw.2.2)).symm),
            ih₀.1.mpr hw.2.1, ih₁.1.mpr hw.2.2⟩
      refine ⟨hw, fun h => Compat.ofShape h (hw.mp h) ?_⟩
      simpa only [Value.shape] using h₀.shape.symm
  | resLoan he he' _ _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      exact resLoanEnd_wellFormed_compat ihp ihc ihf
  | resBorrow he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      exact resBorrowEnd_wellFormed_compat ihp ihf
  | lit he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | var he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | @tuple _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormed.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | @adt _ _ T αs τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact ⟨adtEnd_wellFormed_iff hlen (fun j hj => (ih j hj).1),
        fun hw => .adt rfl rfl (by simp [endLftArgs]) hlen (fun j hj =>
          (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 τs[j]
            (List.getElem_mem hj)))⟩
  | @cons _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      exact consEnd_wellFormed_compat hD hlenτ hτ hlenυ ihυ
  | mutBorrowDead he he' _ _ _ ihp ihc | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormed.mutBorrow_iff]
        constructor
        · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2)),
            ihp.1.mp hw.2.1, ihc.1.mp hw.2.2⟩
        · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
            (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2)).symm),
            ihp.1.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormed.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 hw.2.1) (ihc.2 hw.2.2)
  | shrBorrowDead he he' _ _ ih | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  | mutLoanDead he he' _ _ ih | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanDead he he' _ _ ih | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | box he he' _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  | bot he he' hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff] using Compat.wellFormed_iff hD hc,
        fun _ => (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm⟩
  | @fnPtr _ _ _ _ τs τs' he he' hlen _ _ ihs ih =>
      subst he; subst he'
      refine ⟨?_, fun hw => .fnPtr rfl rfl hlen (fun k hk =>
        (ihs k hk).2 ((Value.WellFormed.fnPtr_iff.mp hw).1 τs[k] (List.getElem_mem hk)))
        (ih.2 (Value.WellFormed.fnPtr_iff.mp hw).2)⟩
      simp only [Value.WellFormed.fnPtr_iff]
      refine and_congr ⟨fun hw w hw' => ?_, fun hw w hw' => ?_⟩ ih.1
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihs i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihs i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))

/-- Well-formedness is preserved by lifetime ending. -/
theorem Value.EndLifetimes.wellFormed_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

/-- Strong ending preserves a well-formed source and its compatibility class.
    Source WF is necessary: reserved activation discards unchecked annotations. -/
theorem Value.StrongEndLifetimes.wellFormed_compat (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Γ τ') (hw : τ.WellFormed D Δ) :
    (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
      (τ.WellFormed D Δ → Compat D τ τ') := by
  suffices hc : Compat D τ τ' from ⟨Compat.wellFormed_iff hD hc, fun _ => hc⟩
  induction h with
  | symbolic he he' => subst_vars; exact .refl rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      rename_i τ₀ τ₁ τ'₀ τ'₁ s
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      have hc₀ := ih₀ hr.2.1
      have hc₁ := ih₁ hr.2.2
      have htarget := Compat.ifThenElse (s := s) rfl (Compat.refl rfl)
        (hc₁.symm.trans (hr.1.symm.trans hc₀))
      exact .ifThenElse rfl (hc₀.trans htarget.symm)
        ((hr.1.symm.trans hc₀).trans htarget.symm)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hp := ihp hr.2.2.1
      have hc := ihc hr.2.2.2.1
      have hf := ihf hr.2.2.2.2
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        (hc.trans (.symm (.resLoan rfl
          (hp.symm.trans (hr.1.trans hc))
          (hc.symm.trans ((hr.1.symm.trans hr.2.1).trans hf)) (.refl rfl))))
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hr.2.2) (ihp hr.2.1)).trans
        (.symm (.resBorrow rfl (.refl rfl))))
  | resLoanActivate he hd hinner ih =>
      subst he
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hc := ih (Value.WellFormed.mutLoan_iff.mpr hr.2.2.2.2)
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        ((hr.1.symm.trans hr.2.1).trans (Compat.mutLoan_left hc))
  | resBorrowActivate he _ _ ih =>
      subst he
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
  | lit he he' => subst he; subst he'; exact .refl rfl
  | var he he' => subst he; subst he'; exact .refl rfl
  | @tuple _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))
  | box he he' _ ih =>
      subst he; subst he'
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw))
  | @adt _ _ T αs τs τs' he he' _ hlen _ ih =>
      subst he; subst he'
      exact .adt rfl rfl rfl hlen (fun j hj =>
        ih j hj ((Value.WellFormed.adt_iff.mp hw).2 τs[j] (List.getElem_mem hj)))
  | adtDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | resBorrowDead he he' _ _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @cons _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      have hfields := (Value.WellFormed.cons_iff.mp hw).2.2
      exact (consEnd_wellFormed_compat hD hlenτ hτ hlenυ
        (fun k hk => ⟨Compat.wellFormed_iff hD (ihυ k hk (hfields _ (List.getElem_mem hk))),
          ihυ k hk⟩)).2 hw
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (ihp hr.2.1) (ihc hr.2.2)
  | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrBorrow rfl rfl (ih (Value.WellFormed.shrBorrow_iff.mp hw))
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl (ih (Value.WellFormed.mutLoan_iff.mp hw))
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl (ih (Value.WellFormed.shrLoan_iff.mp hw))
  | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl ((ih (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl ((ih (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | bot he he' hc =>
      subst he; subst he'
      exact (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm
  | fnPtrDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @fnPtrLive _ _ _ _ τs τs' he he' _ hlen _ _ ihs ih =>
      subst he; subst he'
      have hr := Value.WellFormed.fnPtr_iff.mp hw
      exact .fnPtr rfl rfl hlen (fun k hk => ihs k hk (hr.1 τs[k] (List.getElem_mem hk)))
        (ih hr.2)

/-- Well-formedness is preserved by strong lifetime ending. -/
private theorem Value.StrongEndLifetimes.wellFormed_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.StrongEndLifetimes D Γ τ') (hw : τ.WellFormed D Δ) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  (h.wellFormed_compat hD hw).1

theorem Compat.endLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormed_compat hD (Δ := Δ)).2 ((Compat.wellFormed_iff hD h).mp hw)))

namespace Reorg

private theorem refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg D Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

private theorem trans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg D Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg D Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

private theorem single {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.BC

end
