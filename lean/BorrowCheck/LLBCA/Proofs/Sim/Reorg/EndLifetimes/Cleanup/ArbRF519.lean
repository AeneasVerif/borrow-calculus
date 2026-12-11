module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRes458

/-!
# The RightForget head of a lockstep stop: WRAP-V-RES self-typed (round m519A, AC-3 / AC-5)

`reports/bc3-wA-m519.md`; the row `Env.ProgressOpen.arbCurStep_m323I`'s STUCK′ (RL) class
(`Env.ArbRLStuck_m458B`): a stop `v₁` of the lockstep (image `τ₁`, no peel) above or at the first live
reservation `C` below it, typed by Subtype-MutableLoan-RightForget at a live `α_t`
(`τ₁ = mut_loan(α_t, τ')`, `v₁ ≤ τ'` in `kill α_t`, `v₁` forgettable inside).

The SELF-TYPED WRAP-V-RES leaf `VML(α_t, α_t, C, C.toBC, [])` closes it at ANY position of `C` below
the stop: its killed typing is Refl at `C`'s own LLBCα index (no index retarget, so AC-5's lockstep
member blocking the retarget plays no role), and the written stop re-checks by RightForget itself —
in `kill α_t` the leaf's view `mut_loan(α_t, C.toBC)` is below `C.toBC` (MutableLoan-Dead-Left), so
the written stop is below `v₁` there (a congruence along the forgettability-transparent path,
`BC.Ty.LoanReplaceFP.subtype_src_m519A`) and below `τ'` by transitivity; it stays forgettable inside
(`BC.Forgettable.replaceGI_m519A`: the leaf's view is forgettable inside wherever `C`'s view is).

This file: the BC-level pieces. The LLBCα step is `Env.arbRF_m519A` (`Cleanup/WalkArbStuck434.lean`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m519A): **a RightForget head** of a typing `σ ≤ τ`: the target is a mutable loan
    `mut_loan(α_t, τ')` reached by Subtype-MutableLoan-RightForget (`σ ≤ τ'` in `kill α_t`, `σ`
    forgettable inside). -/
def Ty.RFHead_m519A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty) : Prop :=
  ∃ (αt : Option Lifetime) (τ' : Ty), τ = .mutLoan αt τ' ∧
    SubtypeTF D Δ (Γ.killOpt αt) Α σ τ' ∧ Forgettable D Δ Γ Α true σ

/-- **Source-side replacement along a loan path** (round m519A; `Ty.LoanReplaceFP.subtype_tgt_m368I`
    reversed): replacing a node `u` of a well-formed `σ` by a `w` BELOW `u` at every index gives a
    subtype of `σ`, at every index. -/
theorem Ty.LoanReplaceFP.subtype_src_m519A {Γ : LftCtx} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.LoanReplaceFP σ P u w σ' →
      σ.WellFormed D Δ → (∀ Α, Subtype D Δ Γ Α w u) → ∀ Α, Subtype D Δ Γ Α σ' σ := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hw => hw
  | box _ ih =>
      intro hσ hw Α
      exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hσ) hw Α)
  | @tuple τs i τ τ' u w P hg _ ih =>
      intro hσ hw Α
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have h1 := ih (hall _ (List.getElem_mem hi)) hw Α
      refine .tuple rfl rfl (by simp) (fun j hj => ?_)
      by_cases hij : i = j
      · subst hij
        simpa using h1
      · simp only [List.getElem_set_ne hij]
        exact .refl
  | @cons T n τs υs k υ υ' u w P hg _ ih =>
      intro hσ hw Α
      obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have h1 := ih (hυs _ (List.getElem_mem hk)) hw Α
      refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp) (fun j hj => ?_)
      by_cases hkj : k = j
      · subst hkj
        simpa using h1
      · simp only [List.getElem_set_ne hkj]
        exact .refl
  | @mutBorrow a τ_p τ_c τ'_c u w P _ ih =>
      intro hσ hw Α
      obtain ⟨-, -, hcw, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      rw [LftVar.eq_ofOpt_m256A hcl]
      exact SubtypeM.mutBorrow (α := LftVar.toFree? a) (β := LftVar.toFree? a)
        (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl .refl
        (ih hcw hw _)
  | @mutLoan a τ τ' u w P _ ih =>
      intro hσ hw Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      rw [LftVar.eq_ofOpt_m256A hcl]
      exact SubtypeM.mutLoan (α := LftVar.toFree? a) (β := LftVar.toFree? a)
        (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl
        (ih hτ hw Α)
  | @shrLoan a τ τ' u w P _ ih =>
      intro hσ hw Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      rw [LftVar.eq_ofOpt_m256A hcl]
      exact SubtypeM.shrLoan (α := LftVar.toFree? a) (β := LftVar.toFree? a)
        (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl
        (ih hτ hw _)
  | ite0 _ ih =>
      intro hσ hw Α
      obtain ⟨-, h0, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl (ih h0 hw Α) .refl
  | ite1 _ ih =>
      intro hσ hw Α
      obtain ⟨-, -, h1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl .refl (ih h1 hw Α)
  | @variants T τs V n υs k υ υ' u w P hl hg _ ih =>
      intro hσ hw Α
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have h1 := ih ((Ty.WellFormed.variants_inv hσ).2 n υs hl k hk) hw Α
      obtain ⟨-, ⟨T_d, hd, hτlen, hVlen, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hσ.toL
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      /- The variant `n` of the written set is `υs` with its field `k` replaced; the other
         variants are unchanged. -/
      have hlk : ∀ m μs, Variants.lookup (V.set n (some (υs.set k υ'))) m = some μs →
          (m = n ∧ μs = υs.set k υ') ∨ (m ≠ n ∧ Variants.lookup V m = some μs) := by
        intro m μs hm
        by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          exact .inl ⟨rfl, rfl⟩
        · rw [Variants.lookup_set_ne hmn] at hm
          exact .inr ⟨hmn, hm⟩
      refine .variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl) (by simp) hVlen.symm
        (fun m hm => ?_) (fun m μs μs' ⟨hm, hm'⟩ => ?_) (fun m μs μs' ⟨hm, hm'⟩ j hj hj' => ?_)
        rfl (fun m μs' ⟨hm, hm'⟩ => ?_) (fun m μs' ⟨hm, hm'⟩ => ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [hl]
          exact Option.some_ne_none _
        · rw [Variants.lookup_set_ne hmn] at hm
          exact hm
      · rcases hlk m μs hm with ⟨rfl, rfl⟩ | ⟨-, hm₀⟩
        · rw [hl] at hm'
          cases hm'
          simp
        · rw [hm₀] at hm'
          cases hm'
          rfl
      · rcases hlk m μs hm with ⟨rfl, rfl⟩ | ⟨-, hm₀⟩
        · rw [hl] at hm'
          cases hm'
          by_cases hjk : k = j
          · subst hjk
            simpa using h1
          · simp only [List.getElem_set_ne hjk]
            exact .refl
        · rw [hm₀] at hm'
          cases hm'
          exact .refl
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
        · rw [Variants.lookup_set_ne hmn, hm'] at hm
          cases hm
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
        · rw [Variants.lookup_set_ne hmn, hm'] at hm
          cases hm

/-- **Replacing a node off any mutable borrow keeps forgettability INSIDE when the replacement is
    forgettable inside wherever the replaced node is** (round m519A; `Forgettable.replaceG_m458B`
    with the flag kept `true`: inside an indirection the flag never goes back to `false` along a
    loan path). -/
theorem Forgettable.replaceGI_m519A (hD : D.WellFormed) {Γ : LftCtx} {u w : Ty}
    (hw : ∀ (Α : LftSet) (ins : Bool), ins = true → Forgettable D Δ Γ Α ins u →
      Forgettable D Δ Γ Α ins w) :
    ∀ {σ σ' : Ty} {R : PathElems}, Ty.LoanReplaceFP σ R u w σ' → σ.WellFormed D Δ →
      (∀ (R₁ R₂ : PathElems) (a : Option LftVar) (p c : Ty), R = R₁ ++ .deref :: R₂ →
        ¬ Ty.LoanAtFP σ R₁ (.mutBorrow a p c)) →
      ∀ {Α : LftSet} {ins : Bool}, ins = true → Forgettable D Δ Γ Α ins σ →
        Forgettable D Δ Γ Α ins σ' := by
  intro σ σ' R hr
  induction hr with
  | nil => intro _ _ Α ins hins hF; exact hw Α ins hins hF
  | box _ ih =>
      intro hwf hnm Α ins _ hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .box rfl (ih hw (Ty.WellFormed.box_iff.mp hwf) (fun R₁ R₂ a p c hR h =>
        hnm (.deref :: R₁) R₂ a p c (by simp [hR]) (.box h)) rfl hh)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        have hmem : τ ∈ τs := List.mem_of_getElem? hget
        exact ih hw (Ty.WellFormed.tuple_iff.mp hwf _ hmem) (fun R₁ R₂ a p c hR h =>
          hnm (.field j :: R₁) R₂ a p c (by simp [hR]) (.tuple hget h)) hins (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := Ty.WellFormed.cons_iff.mp hwf
      refine .cons rfl hT hlenτ hn (by simpa [TypeDecl.length_fieldTypes] using hlenυ.symm)
        fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        have hmem : υ ∈ υs := List.mem_of_getElem? hget
        exact ih hw (hυwf _ hmem) (fun R₁ R₂ a p c hR h =>
          hnm (.field j :: R₁) R₂ a p c (by simp [hR]) (.cons hget h)) hins (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | mutBorrow _ _ =>
      intro _ hnm
      exact absurd .nil (hnm [] _ _ _ _ rfl)
  | @mutLoan α τ τ' u w P _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.mutLoan_iff.mp hwf
      exact .mutLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (fun R₁ R₂ a p c hR h => hnm (.loan :: R₁) R₂ a p c (by simp [hR])
          (.mutLoan h)) hins hh.2.1) hh.1
  | @shrLoan α τ τ' u w P _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.shrLoan_iff.mp hwf
      exact .shrLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (fun R₁ R₂ a p c hR h => hnm (.loan :: R₁) R₂ a p c (by simp [hR])
          (.shrLoan h)) hins (by
            have e : Α ∪ {LftVar.toFree? α} = insert (LftVar.toFree? α) Α := by
              ext x; simp [or_comm]
            rw [e]; exact hh.2.1)) hh.1
  | ite0 _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.1
        (fun R₁ R₂ a p c hR h => hnm (.field 0 :: R₁) R₂ a p c (by simp [hR]) (.ite0 h)) hins
        hh.1) hh.2
  | ite1 _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl hh.1 (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.2
        (fun R₁ R₂ a p c hR h => hnm (.field 1 :: R₁) R₂ a p c (by simp [hR]) (.ite1 h)) hins hh.2)
  | @variants T τs V n υs k υ υ' u w P hl hget _ ih =>
      intro hwf hnm Α ins hins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hd, hτlen, hVlen, hflen, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hmemV := Variants.lookup_mem hl
      refine .variants rfl hd hτlen (by simp [hVlen]) (fun m μs hm => ?_) (fun m μs hm j hj => ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          simpa using (hflen m υs hl).symm
        · rw [Variants.lookup_set_ne hmn] at hm
          exact (hflen m μs hm).symm
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact ih hw ((Ty.WellFormed.variants_inv hwf).2 m υs hl j hk)
              (fun R₁ R₂ a p c hR h => hnm (.field m :: .field j :: R₁) R₂ a p c (by simp [hR])
                (.variants hl hget h)) hins (hh υs hmemV _ (List.getElem_mem hk))
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hh υs hmemV _ (List.getElem_mem hj')
        · rw [Variants.lookup_set_ne hmn] at hm
          exact hh μs (Variants.lookup_mem hm) _ (List.getElem_mem hj)

/-- **The written stop re-checks against a RightForget head** (round m519A): replacing the node `u`
    (read along a loan path off any mutable borrow) of a stop `σ` typed by Subtype-MutableLoan-RightForget
    at `α_t` by the leaf view `mut_loan(α_t, u)` keeps the typing: in `kill α_t` the leaf view is below
    `u` (MutableLoan-Dead-Left), so the written stop is below `σ` and below `τ'`; it stays forgettable
    inside. -/
theorem SubtypeTF.rfHeadReplace_m519A (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {σ σ' u : Ty} {R : PathElems} {αt : Option Lifetime} {τ' : Ty}
    (hrep : Ty.LoanReplaceFP σ R u (.mutLoan αt u) σ') (hwσ : σ.WellFormed D Δ)
    (hwσ' : σ'.WellFormed D Δ)
    (hnm : ∀ (R₁ R₂ : PathElems) (a : Option LftVar) (p c : Ty), R = R₁ ++ .deref :: R₂ →
      ¬ Ty.LoanAtFP σ R₁ (.mutBorrow a p c))
    (hk : SubtypeTF D Δ (Γ.killOpt αt) Α σ τ') (hf : Forgettable D Δ Γ Α true σ) :
    SubtypeTF D Δ Γ Α σ' (.mutLoan αt τ') := by
  have hdt : LftDead (Γ.killOpt αt) αt :=
    LftDead.of_le_kill ((LftLe.refl : LftLe Γ αt αt).kill_mono αt)
  have hsrc : Subtype D Δ (Γ.killOpt αt) Α σ' σ :=
    hrep.subtype_src_m519A hwσ (fun _ => SubtypeM.mutLoanDeadLeft rfl (by decide) hdt .refl) Α
  refine .mutLoanRightForget rfl rfl ((hsrc.trans hk.toSubtype).toTransFree hD hwσ') ?_
  exact Forgettable.replaceGI_m519A hD
    (fun _ ins hins hfu => Forgettable.mutLoan rfl hfu (.inl hins)) hrep hwσ hnm rfl hf

end BorrowCheck.BC
