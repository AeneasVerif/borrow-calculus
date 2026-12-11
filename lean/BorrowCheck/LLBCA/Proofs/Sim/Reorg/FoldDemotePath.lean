module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Demote

/-!
# The BC view of a P-DEMOTE along a loan spine (the twin of `Write.toBC_normPath`)

KI-d part 2, round 3. P-DEMOTE rewrites `u = RL(true; …, τ_p, v_c, …, β, τ_f)` into
`u' = RL(false; ∅, …)` at a loan spine `P` of a fold field. Its BC view goes from
`res_loan α (τ_p | v_c) β τ_f` to `mut_loan β τ_f`. The BC views of the field before and after are
related by `BC.Ty.SpinePath` with leaf `(u.toBC, u'.toBC)`, crossed borrows' promises in `S`
(with the old and new BC contents), visible shared-loan regions in `R`, crossed reserved loans with
a current in `S` and `E`; this is the input `BC.SubtypeTF.demotePath` asks (with `E = False`: the
demoted node is the **outermost** `RL(true)` on the spine, R27.16 / `bc3-inv-rlrec.md` §1 item 3).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The node condition of a demotion spine at a crossed node `x` rewritten into `x'`. -/
def Value.DemoteNodeOK (S : BC.Ty → BC.Ty → BC.Ty → Prop) (R : Option Lifetime → Prop)
    (E : BC.Ty → BC.Ty → BC.Ty → Prop) : Value → Value → Prop
  | .mutBorrow _ _ _ _ τ_p w, .mutBorrow _ _ _ _ _ w' => S w.toBC w'.toBC τ_p
  | .shrLoan true _ β _, _ => R β
  | .resLoan true _ _ _ τ_p w _ _ _ _ _, .resLoan true _ _ _ _ w' _ _ _ _ _ =>
      S w.toBC w'.toBC τ_p ∧ E τ_p w.toBC w'.toBC
  | _, _ => True

/-- Every node strictly above the end of `P`, with its rewritten form, satisfies the node
    condition. -/
def Value.DemoteSpineOK (S : BC.Ty → BC.Ty → BC.Ty → Prop) (R : Option Lifetime → Prop)
    (E : BC.Ty → BC.Ty → BC.Ty → Prop) (u' source : Value) (P : PathElems) : Prop :=
  ∀ P₁ e P₂ x x', P = P₁ ++ e :: P₂ → Read source P₁ x → Write x (e :: P₂) u' x' →
    Value.DemoteNodeOK S R E x x'

section
variable {S : BC.Ty → BC.Ty → BC.Ty → Prop} {R : Option Lifetime → Prop}
  {E : BC.Ty → BC.Ty → BC.Ty → Prop} {u' : Value}

theorem Value.DemoteSpineOK.root {source target : Value} {e : PathElem} {P : PathElems}
    (h : Value.DemoteSpineOK S R E u' source (e :: P)) (hw : Write source (e :: P) u' target) :
    Value.DemoteNodeOK S R E source target :=
  h [] e P source target rfl (.base rfl rfl) hw

theorem Value.DemoteSpineOK.child {source c : Value} {e : PathElem} {P : PathElems}
    (h : Value.DemoteSpineOK S R E u' source (e :: P)) (hc : source.childAt e = some c) :
    Value.DemoteSpineOK S R E u' c P :=
  fun P₁ e' P₂ x x' hP hr hw =>
    h (e :: P₁) e' P₂ x x' (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩) hw

end

/-- **The BC view of a P-DEMOTE along a loan spine is a spine path** (`BC.Ty.SpinePath`, leaf
    `res_loan ↦ mut_loan`): hidden shared loans are transparent. -/
theorem Write.toBC_demotePath {S : BC.Ty → BC.Ty → BC.Ty → Prop}
    {R : Option Lifetime → Prop} {E : BC.Ty → BC.Ty → BC.Ty → Prop}
    {u u' : Value} :
    ∀ (P : PathElems) {source target : Value},
      source.LoanSpineAlong false P → Value.DemoteSpineOK S R E u' source P →
      Read source P u → Write source P u' target →
      BC.Ty.SpinePath S R E u.toBC u'.toBC source.toBC target.toBC
  | [], source, target, _, _, hr, hw => by
      obtain rfl := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho =>
          subst ho
          exact .here
      | _ => simp_all
  | e :: P, source, target, hP, hok, hr, hw => by
      have hroot := hok.root hw
      cases source with
      | box w =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .box (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ' α₀' α' τ0' τ' w =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutBorrow hroot (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutLoan (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ' β w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases vis with
                  | true =>
                      simp only [Value.toBC]
                      exact .shrLoan hroot (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC]
                      exact Write.toBC_demotePath P hP (hok.child rfl) hrc hin
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ' α₀' α' τ_p' w vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC]
                      exact .resLoan hroot.1 hroot.2
                        (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases b with
                  | true =>
                      simp only [Value.toBC, if_true]
                      exact .iteLeft (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC, Bool.false_eq_true, if_false]
                      exact .iteRight (Write.toBC_demotePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, List.map_set]
                  exact .tuple (by simp [hv])
                    (Write.toBC_demotePath P hPv (hok.child (by simp [Value.childAt, hv])) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC, List.map_set]
                      exact .cons (by simp [hv])
                        (Write.toBC_demotePath P hPv (hok.child (by simp [Value.childAt, hv]))
                          hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  have ih := Write.toBC_demotePath (E := E) P hPv
                    (hok.child (by simp [Value.childAt, hv])) hrc hin
                  simp only [Value.toBC, List.map_set]
                  /- round m639A: the present variant `n` is in the BC view when `n < V.length`;
                     otherwise the view drops it and the write is invisible -/
                  by_cases hn : n < V.length
                  · have h := BC.Ty.SpinePath.variants (T := T) (τs := τs) (k := i)
                      (BC.Variants.lookup_set_self (x := some (vs.map Value.toBC)) hn)
                      (by simp [hv]) ih
                    rwa [List.set_set] at h
                  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
                    exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan => exact absurd hP.1 (by simp)
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan => exact absurd hP.1 (by simp)
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


/-- **P-DEMOTE's field re-check** (the premise of `Env.DemoteStepAtDepthFG` /
    `Env.DemoteStepAtDepthF`): a field typed against `τ` keeps its typing once the reserved loan
    `u` at the loan spine `P` is demoted, when no `RL(true)` is crossed above `u` (`E = False`: `u`
    is the outermost one), the crossed borrows' promises and the target `τ` carry no reserved-loan
    type at `u`'s image (`BC.DemoteImgOK`), and `u` is well formed (`BC.SubtypeTF.demotePath`). -/
theorem Value.demote_fieldRecheck {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ' : BC.LftCtx} {Α : BC.LftSet} {f f' : Value} {P : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_f : List BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ' Α f.toBC τ) (hwfσ : f.toBC.WellFormed D Δ.toBC)
    (hP : f.LoanSpineAlong false P)
    (hok : Value.DemoteSpineOK
      (fun σ σ' p => BC.DemoteImgOK D α β τ_p v_c.toBC (latestFuture τ_f τs_f) σ σ' p)
      (fun _ => ¬ False) (fun _ _ _ => False)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) f P)
    (hr : Read f P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f))
    (hw : Write f P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) f')
    (hτ : f.toBC ≠ f'.toBC →
      BC.DemoteImgOK D α β τ_p v_c.toBC (latestFuture τ_f τs_f) f.toBC f'.toBC τ) :
    BC.Subtype D Δ.toBC Γ' Α f'.toBC τ := by
  have hsp := Write.toBC_demotePath P hP hok hr hw
  simp only [Value.toBC] at hsp
  exact (BC.SubtypeTF.demotePath (Θ₀ := Γ') hD hsp hwfσ (BC.CtxBelow.refl Γ') hτ
    (hsub.toTransFree hD hwfσ)).toSubtype

end BorrowCheck.LLBCA

end
