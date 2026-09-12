module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndContext

@[expose] public section

namespace BorrowCheck.BC

/-! ### Endability of lists of type arguments -/

theorem Values.EndableAll.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha) :
    Values.EndableAll D Δ Γ Alpha τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

private theorem Values.EndableAll.mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value}
    (h : Values.EndableAll D Δ Γ Alpha τs) :
    ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha := by
  induction τs with
  | nil => intro τ hτ; simp at hτ
  | cons σ τs ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 τ hmem

theorem Values.EndableAll.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value}
    (h : Values.EndableAll D Δ Γ Alpha τs)
    (i : Nat) (hi : i < τs.length) :
    τs[i].Endable D Δ Γ Alpha :=
  h.mem _ (List.getElem_mem hi)

theorem Values.EndableSel.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha) :
    Values.EndableSel D Δ Γ Alpha τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun _ => h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

/-- The selected entries of an `EndableSel` list, by index. -/
theorem Values.EndableSel.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value} {bs : List Bool}
    (h : Values.EndableSel D Δ Γ Alpha τs bs)
    (i : Nat) (hi : i < τs.length) (hb : bs[i]? = some true) :
    τs[i].Endable D Δ Γ Alpha := by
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
  | box τ ih =>
      exact .box rfl rfl
        (ih (by simpa only [Value.noLifetimeFor] using hnone))
  | adt T αs τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      refine .adt rfl ?_ rfl (fun j hj =>
        ihs τs[j] (List.getElem_mem hj) (hnone.2 τs[j] (List.getElem_mem hj)))
      rw [endLftArgs_eq_self hnone.1]
  | cons T n αs τs υs ihτ ihυ =>
      simp only [Value.noLifetimeFor] at hnone
      refine .cons rfl ?_ rfl
        (fun j hj => ihτ τs[j] (List.getElem_mem hj)
          (hnone.2.1 τs[j] (List.getElem_mem hj)))
        rfl
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hnone.2.2 υs[k] (List.getElem_mem hk)))
      rw [endLftArgs_eq_self hnone.1]
  | bot τ => exact .bot rfl rfl (Compat.refl rfl)

private theorem Value.EndLifetimes.noLifetimeFor_right
    {Γ : LftCtx} :
    ∀ {τ τ' : Value}, τ.EndLifetimes D Γ τ' →
      τ'.noLifetimeFor Γ := by
  intro τ τ' hend
  induction hend with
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
  | cons hτ hτ' hlenτ hendsτ hlenυ hendsυ ihτ ihυ =>
      subst_vars
      simp only [Value.noLifetimeFor]
      refine ⟨endLftArgs_valid, fun out hmem => ?_, fun out hmem => ?_⟩
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
        subst heq
        exact ihτ j (by grind)
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
        subst heq
        exact ihυ k (by grind)
  | bot hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]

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
  | lit l => trivial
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
  | cons T n αs τs υs iht ihυ =>
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨fun α hα => liveOpt_mono hmap (h.1 α hα),
        allValid_list_of_forall (fun τ hτ => iht τ hτ (h.2.1 τ hτ)),
        allValid_list_of_forall (fun υ hυ => ihυ υ hυ (h.2.2 υ hυ))⟩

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
  | cons hτ hτ' hlenτ hendsτ _ _ ihτ _ =>
      subst_vars
      -- `Value.shape` sends a constructor application to the shape of its ADT
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ihτ j (by simpa using hj')
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' hc =>
      subst_vars
      simpa only [Value.shape] using hc.toShape.symm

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
    {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List Value} {out : Value}
    (h : (Value.cons T n αs τs υs).EndLifetimes D Γ out) :
    ∃ τe υe, out = .cons T n (endLftArgs Γ αs) τe υe ∧
      ∃ _hlenτ : τs.length = τe.length,
      ∃ _hlenυ : υs.length = υe.length,
        (∀ j (hj : j < τs.length),
          τs[j].EndLifetimes D Γ (τe[j]'(by omega))) ∧
        ∀ k (hk : k < υs.length),
          υs[k].EndLifetimes D Γ (υe[k]'(by omega)) := by
  cases h with
  | cons hsource hout hlenτ hargs hlenυ hfields =>
      injection hsource with hT hn hα hτ hυ
      subst_vars
      exact ⟨_, _, rfl, hlenτ, hlenυ, hargs, hfields⟩
  | _ => simp only [reduceCtorEq] at *

/-- The `End-Adt` step of `Value.EndLifetimes.wellFormed_compat`, factored out so
    that `End-Cons` can reuse it on its header without a non-structural
    recursive call. -/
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

/-- **Lifetime ending preserves well-formedness, and relates the two sides by
compatibility.**

`End-Bottom` may replace a bottom's annotation by any compatible type, and
`End-Cons` keeps the constructor index while ending the type arguments, so the
constructor's field compatibility has to be re-established at the ended
arguments — which needs `TypeDecl.fieldTypes_compat`, hence the declaration
context. Preservation and compatibility are proved by a single induction
because `End-Cons`'s field compatibility needs the compatibility of the fields
at a strict sub-derivation. -/
theorem Value.EndLifetimes.wellFormed_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
      (τ.WellFormed D Δ → Compat D τ τ') := by
  induction h with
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
  | @cons _ _ T n αs τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihτ ihυ =>
      subst he; subst he'
      have hadtIff : (Value.adt T αs τs).WellFormed D Δ ↔
          (Value.adt T (endLftArgs Γ αs) τs').WellFormed D Δ :=
        adtEnd_wellFormed_iff hlenτ (fun j hj => (ihτ j hj).1)
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
        simp only [List.getElem_map]
        exact ((hτ j (by simpa using hj)).shape).symm
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.cons T n (endLftArgs Γ αs) τs' υs').WellFormed D Δ := by
        intro hw
        obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt' := hadtIff.mp hadt
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' hshape
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 (hυ υs[k] (List.getElem_mem (by omega)))))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k (by omega)).1.mp (hυ υs[k] (List.getElem_mem (by omega)))
      have bwd : (Value.cons T n (endLftArgs Γ αs) τs' υs').WellFormed D Δ →
          (Value.cons T n αs τs υs).WellFormed D Δ := by
        intro hw
        obtain ⟨hadt', ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt := hadtIff.mpr hadt'
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' hshape
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · have hwk : υs[k].WellFormed D Δ :=
            (ihυ k (by omega)).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
          exact (hc1 k hk (by omega)).trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 hwk).symm)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k hk).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
      refine ⟨⟨fwd, bwd⟩, fun hw => ?_⟩
      obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
        Value.WellFormed.cons_iff.mp hw
      obtain ⟨hadt', ⟨T_d', hd', hn', hlf', hfields'⟩, hυ'⟩ :=
        Value.WellFormed.cons_iff.mp (fwd hw)
      have heq := hd.unique hd'
      subst T_d'
      have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' hshape
      refine Compat.trans (Compat.consAdt
        (τf := T_d.fieldTypes n (endLftArgs Γ αs) τs')
        rfl rfl hd (Compat.adt rfl rfl (by simp [endLftArgs]) hlenτ (fun j hj =>
          (ihτ j hj).2 ((Value.WellFormed.adt_iff.mp hadt).2 τs[j]
            (List.getElem_mem hj)))) hn rfl (by omega)
        (fun k hk => ?_))
        (Compat.symm (Compat.consAdt
          (τf := T_d.fieldTypes n (endLftArgs Γ αs) τs')
          rfl rfl hd (.refl rfl) hn rfl (by omega) (fun k hk => ?_)))
      · exact ((hfields k (by omega) (by omega)).symm).trans (hc1 k (by omega) (by omega))
      · exact (hfields' k (by omega) (by omega)).symm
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

/-- Well-formedness is preserved by lifetime ending. -/
theorem Value.EndLifetimes.wellFormed_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

/-- **Strong lifetime ending preserves well-formedness, and relates the two
sides by compatibility.**  Same shape as `Value.EndLifetimes.wellFormed_compat`;
the dead-borrow rules replace the borrow by a bottom whose annotation the rule
already requires to be compatible with it. -/
theorem Value.StrongEndLifetimes.wellFormed_compat (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Γ τ') :
    (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
      (τ.WellFormed D Δ → Compat D τ τ') := by
  induction h with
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
  | box he he' _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  | @adt _ _ T αs τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact ⟨adtEnd_wellFormed_iff hlen (fun j hj => (ih j hj).1),
        fun hw => .adt rfl rfl (by simp [endLftArgs]) hlen (fun j hj =>
          (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 τs[j]
            (List.getElem_mem hj)))⟩
  | @cons _ _ T n αs τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihτ ihυ =>
      subst he; subst he'
      have hadtIff : (Value.adt T αs τs).WellFormed D Δ ↔
          (Value.adt T (endLftArgs Γ αs) τs').WellFormed D Δ :=
        adtEnd_wellFormed_iff hlenτ (fun j hj => (ihτ j hj).1)
      have hshape : (Value.adt T αs τs).WellFormed D Δ →
          τs.map Value.shape = τs'.map Value.shape := fun hadt =>
        List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
          simp only [List.getElem_map]
          exact ((ihτ j (by simpa using hj)).2
            ((Value.WellFormed.adt_iff.mp hadt).2 _
              (List.getElem_mem (by simpa using hj)))).toShape
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.cons T n (endLftArgs Γ αs) τs' υs').WellFormed D Δ := by
        intro hw
        obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt' := hadtIff.mp hadt
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' (hshape hadt)
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 (hυ υs[k] (List.getElem_mem (by omega)))))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k (by omega)).1.mp (hυ υs[k] (List.getElem_mem (by omega)))
      have bwd : (Value.cons T n (endLftArgs Γ αs) τs' υs').WellFormed D Δ →
          (Value.cons T n αs τs υs).WellFormed D Δ := by
        intro hw
        obtain ⟨hadt', ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt := hadtIff.mpr hadt'
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' (hshape hadt)
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · have hwk : υs[k].WellFormed D Δ :=
            (ihυ k (by omega)).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
          exact (hc1 k hk (by omega)).trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 hwk).symm)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k hk).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
      refine ⟨⟨fwd, bwd⟩, fun hw => ?_⟩
      obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
        Value.WellFormed.cons_iff.mp hw
      obtain ⟨hadt', ⟨T_d', hd', hn', hlf', hfields'⟩, hυ'⟩ :=
        Value.WellFormed.cons_iff.mp (fwd hw)
      have heq := hd.unique hd'
      subst T_d'
      have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' (hshape hadt)
      refine Compat.trans (Compat.consAdt
        (τf := T_d.fieldTypes n (endLftArgs Γ αs) τs')
        rfl rfl hd (Compat.adt rfl rfl (by simp [endLftArgs]) hlenτ (fun j hj =>
          (ihτ j hj).2 ((Value.WellFormed.adt_iff.mp hadt).2 τs[j]
            (List.getElem_mem hj)))) hn rfl (by omega) (fun k hk => ?_))
        (Compat.symm (Compat.consAdt
          (τf := T_d.fieldTypes n (endLftArgs Γ αs) τs')
          rfl rfl hd (.refl rfl) hn rfl (by omega) (fun k hk => ?_)))
      · exact ((hfields k (by omega) (by omega)).symm).trans (hc1 k (by omega) (by omega))
      · exact (hfields' k (by omega) (by omega)).symm
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff]
          using (Compat.wellFormed_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff]
          using (Compat.wellFormed_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  | mutBorrowLive he he' _ _ _ ihp ihc =>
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
  | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormed.mutLoan_iff.mp hw))⟩
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | bot he he' hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff] using Compat.wellFormed_iff hD hc,
        fun _ => (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm⟩

/-- Well-formedness is preserved by strong lifetime ending. -/
private theorem Value.StrongEndLifetimes.wellFormed_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.StrongEndLifetimes D Γ τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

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
