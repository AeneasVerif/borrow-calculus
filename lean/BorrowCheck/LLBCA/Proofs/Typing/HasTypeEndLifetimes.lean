import BorrowCheck.LLBCA.Proofs.WellFormed
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.LftLe.toEnded
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (α : Option Lifetime) :
    BC.LftLe (Γ.killSet Alpha) α (BC.endLifetime Alpha α) := by
  cases α with
  | none => exact .refl rfl
  | some α =>
      by_cases hα : α ∈ Alpha
      · exact .deadLe (.mem (by
          simp [BC.LftLive, BC.LftCtx.killSet, hα]))
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.refl rfl :
            BC.LftLe (Γ.killSet Alpha) (some α) (some α))

private theorem BC.LftLe.fromEnded
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (α : Option Lifetime) :
    BC.LftLe (Γ.killSet Alpha) (BC.endLifetime Alpha α) α := by
  cases α with
  | none => exact .refl rfl
  | some α =>
      by_cases hα : α ∈ Alpha
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.deadLe BC.LftDead.empty :
            BC.LftLe (Γ.killSet Alpha) none (some α))
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.refl rfl :
            BC.LftLe (Γ.killSet Alpha) (some α) (some α))

theorem latestFuture.endLifetimes
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes Alpha τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes Alpha τs[i] τs'[i]) :
    (latestFuture τ_f τs).EndLifetimes Alpha
      (latestFuture τ'_f τs') := by
  induction τs generalizing τs' τ_f τ'_f with
  | nil =>
      cases τs' with
      | nil => exact hf
      | cons τ τs => simp at hlen
  | cons τ τs ih =>
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          apply ih (hs 0 (by simp)) hlen
          intro i hi
          have h := hs (Nat.succ i) (by simp; omega)
          change BC.Value.EndLifetimes Alpha τs[i] τs'[i] at h
          exact h

theorem Value.EndLifetimes.toBCSubtype {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v v' : Value} {τ' : BC.Value},
      v.EndLifetimes Alpha v' →
      v.toBC.EndLifetimes Alpha τ' →
      BC.Subtype Δ.toBC (Γ.killSet Alpha) v'.toBC τ' := by
  intro v v' τ' hend hbc
  induction hend generalizing τ' with
  | lit hsource hout =>
      rename_i l
      subst_vars
      have hexpected :
          BC.Value.EndLifetimes Alpha
            (Value.lit l).toBC (.lit l.ty) :=
        .lit (by
          simp only [Value.toBC, BC.Literal.Val.toType])
          rfl
      exact .refl (by
        simpa only [Value.toBC, BC.Literal.Val.toType] using
          (hbc.unique hexpected).symm)
  | var hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      exact .refl (by
        simpa only [Value.toBC] using
          (hbc.unique (.var rfl rfl)).symm)
  | tuple hsource hout hlen hends ih =>
      rename_i source ended
      subst_vars
      cases hbc with
      | tuple hsourceBC houtBC hlenBC hendsBC =>
        simp only [Value.toBC] at hsourceBC
        injection hsourceBC
        subst_vars
        exact .tuple (τs := ended.map Value.toBC)
          (by simp only [Value.toBC]) rfl
          (by
            simpa using hlen.symm.trans (by simpa using hlenBC))
          (fun i hi => by
            have hiEnded : i < ended.length := by simpa using hi
            have hiSource : i < source.length := by omega
            have hb := hendsBC i (by simpa using hiSource)
            rw [List.getElem_map] at hb
            simpa only [List.getElem_map] using ih i hiSource hb)
      | _ => simp_all [Value.toBC]
  | mutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i ℓ α₀ α τ_f τ'_f τs τs'
      simp only [Value.toBC] at hbc
      have hlatest := latestFuture.endLifetimes hf hlen hs
      obtain ⟨τ_inner, houtBC, hinner⟩ := hbc.mutLoan_inv
      rw [houtBC]
      exact .mutLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded (some α))
        (.refl (hinner.unique hlatest).symm)
  | mutBorrow hsource hout hp hc ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (.refl (hpBC.unique hp)) (ih hcBC)
  | deadMutBorrowNone hsource hout hp hc =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (.refl (hpBC.unique hp)) (.refl (hc.unique hcBC))
  | deadMutBorrowSome hsource hout hp hc hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (.refl (hpBC.unique hp)) (.refl (hc.unique hcBC))
  | virtualMutLoan hsource hout hinner hf hlen hs ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      have hlatest := latestFuture.endLifetimes hf hlen hs
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.mutLoan_inv
      rw [houtBC]
      exact .mutLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded _)
        (.refl (hinnerBC.unique hlatest).symm)
  | fakeMutLoan hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.mutLoan_inv
      rw [houtBC]
      exact .mutLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded _) (ih hinnerBC)
  | shrLoan hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrLoan_inv
      rw [houtBC]
      exact .shrLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded _) (ih hinnerBC)
  | shrBorrow hsource hout h₀ hb =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (.refl (hb.unique hinnerBC))
  | deadShrBorrowNone hsource hout hb =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (.refl (hb.unique hinnerBC))
  | deadShrBorrowSome hsource hout hb hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (.refl (hb.unique hinnerBC))
  | box hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      cases hbc with
      | box hsourceBC houtBC hinnerBC =>
        injection hsourceBC
        subst_vars
        exact .box (by simp only [Value.toBC]) rfl (ih hinnerBC)
      | lit hsource _ => cases hsource
      | var hsource _ => cases hsource
      | tuple hsource _ _ _ => cases hsource
      | mutBorrowDead hsource _ _ _ _ => cases hsource
      | mutBorrowLive hsource _ _ _ _ => cases hsource
      | shrBorrowDead hsource _ _ _ => cases hsource
      | shrBorrowLive hsource _ _ _ => cases hsource
      | mutLoanDead hsource _ _ _ => cases hsource
      | mutLoanLive hsource _ _ _ => cases hsource
      | shrLoanDead hsource _ _ _ => cases hsource
      | shrLoanLive hsource _ _ _ => cases hsource
      | bot hsource _ => cases hsource
  | botNone hsource hout =>
      subst_vars
      simp only [Value.toBC] at hbc
      exact .refl (by
        simpa only [Value.toBC] using
          (hbc.unique (.bot rfl rfl)).symm)
  | botSome hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      exact .refl (by
        simpa only [Value.toBC] using
          (hbc.unique (.bot rfl rfl)).symm)

theorem BC.Value.existsEndLifetimes
    (Alpha : Finset Lifetime) :
    ∀ τ : BC.Value, ∃ τ', τ.EndLifetimes Alpha τ' := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l => exact ⟨.lit l, .lit rfl rfl⟩
  | var name => exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      have listExists :
          ∃ τs' : List BC.Value,
            ∃ hlen : τs.length = τs'.length,
            ∀ i (hi : i < τs.length),
              BC.Value.EndLifetimes Alpha τs[i] τs'[i] := by
        induction τs with
        | nil =>
            refine ⟨[], rfl, ?_⟩
            intro i hi
            simp at hi
        | cons τ τs ihTail =>
            obtain ⟨τ', hτ⟩ := ihs τ (by simp)
            obtain ⟨τs', hlen, hends⟩ :=
              ihTail (fun source hmem => ihs source (by simp [hmem]))
            refine ⟨τ' :: τs', by simp [hlen], ?_⟩
            intro i hi
            cases i with
            | zero => exact hτ
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hends i (by simpa using hi)
      obtain ⟨τs', hlen, hends⟩ := listExists
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      obtain ⟨τ'_p, hp⟩ := ihp
      obtain ⟨τ'_c, hc⟩ := ihc
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.mutBorrow none τ'_p τ'_c,
          .mutBorrowDead rfl rfl hα hp hc⟩
      · exact ⟨.mutBorrow α τ'_p τ'_c,
          .mutBorrowLive rfl rfl hα hp hc⟩
  | shrBorrow α τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hα hτ⟩
      · exact ⟨.shrBorrow α τ', .shrBorrowLive rfl rfl hα hτ⟩
  | mutLoan α τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hα hτ⟩
      · exact ⟨.mutLoan α τ', .mutLoanLive rfl rfl hα hτ⟩
  | shrLoan α τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hα hτ⟩
      · exact ⟨.shrLoan α τ', .shrLoanLive rfl rfl hα hτ⟩
  | box τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      exact ⟨.box τ', .box rfl rfl hτ⟩
  | bot τ ih => exact ⟨.bot τ, .bot rfl rfl⟩

/-- LLBCα typing is preserved when an endable lifetime group is ended in the
    observed BC type. -/
theorem HasType.endLifetimes {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType Δ Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    HasType Δ (Γ.killSet Alpha) v' τ' := by
  obtain ⟨τ_v, hto, hsub⟩ := hty
  obtain ⟨τ'_v, hendτ_v⟩ :=
    BC.Value.existsEndLifetimes Alpha τ_v
  have hendSource : v.toBC.EndLifetimes Alpha τ'_v := by
    rw [hto.toBC_eq]
    exact hendτ_v
  exact ⟨v'.toBC, ToBC.total v',
    BC.Subtype.trans
      (hendv.toBCSubtype hendSource)
      (hsub.endLifetimes hgroup hendτ_v hend)⟩

end BorrowCheck.LLBCA
