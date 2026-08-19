/-
  BorrowCheck.BC.Proofs.Transitivity — transitivity of subtyping, and
  backward preservation of forgettability.

  These live in their own module because their ADT cases need
  `SharedSubtype.substDeclTrans` from `BC.Proofs.VarianceTransport`, which in
  turn needs `WfVariance.substDeclShared` from `BC.Proofs.Variance` — and
  `Variance.lean` imports `BC.Proofs.Subtyping`, where the rest of the subtyping
  theory lives.  Splitting them out is what breaks that cycle.

  Transitivity of *shared* subtyping is proved upstream, in
  `BC.Proofs.SharedTransitivity`.

  ⚠ **The termination measures below are placeholders.**  `Subtype.trans` and
  `Forgettable.of_subtype` are mutually recursive, and no measure is yet known
  that decreases at every recursive call: `Subtype-Adt-Struct` grows a term
  covariantly by unfolding a structure and `Subtype-Cons-Adt` grows it
  contravariantly by introducing a constructor, so neither side of a derivation
  shrinks.  Both declarations therefore use the size of the compared values as a
  dummy `termination_by` and discharge every obligation with `sorry` in
  `decreasing_by`.

  Every rule case of `Forgettable.of_subtype` goes through, so there the
  recursion scheme really is the only thing missing.  `Subtype.trans`
  additionally leaves its four ADT alternatives open; see the comment at that
  `sorry`.
-/
import BorrowCheck.BC.Proofs.Substitution
/- The transitivity construction: the `Type`-valued mirrors of the judgements,
   the termination measure, and the composition that uses it.  `Subtype.trans`
   below is the theorem they exist to prove, so it imports the whole group. -/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeT
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTGen
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots
import BorrowCheck.BC.Proofs.Transitivity.GenNodes
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRooted
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTTrans
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTWitness
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTGhost

namespace BorrowCheck.BC

set_option maxHeartbeats 2000000 in
mutual

/-- Subtyping is transitive. The proof simultaneously establishes that
forgettability is preserved backward through subtyping. -/
theorem Subtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ v₀ v₁) (h₁ : Subtype D Δ Γ v₁ v₂) : Subtype D Δ Γ v₀ v₂ := by
  have key : ∀ n,
      ∀ {Γ : LftCtx} {a b c : Value},
        Subtype D Δ Γ a b → Subtype D Δ Γ b c → a.WellFormed D Δ →
        sizeOf a + sizeOf b + sizeOf c < n → Subtype D Δ Γ a c := by
    intro n
    induction n with
    | zero =>
        exact fun _ _ _ h => by omega
    | succ n ih =>
        intro Γ a b c hab hbc hwa hsize
        by_cases hmb : ∃ α τ_p τ_c,
            c = .mutBorrow α τ_p τ_c ∧
            LftDead Γ α ∧ Forgettable D Δ Γ false b ∧
            Compat D τ_p τ_c ∧
            Compat D b (.mutBorrow α τ_p τ_c)
        · obtain ⟨α, τ_p, τ_c, rfl, hdead, hforget, hpc, hc⟩ := hmb
          exact .mutBorrowDeadRight rfl hdead
            (Forgettable.of_subtype hD hwa hab hforget)
            hpc
            (Compat.trans (hab.toCompat hD hwa) hc)
        by_cases hsb : ∃ α τ,
            c = .shrBorrow α τ ∧
            LftDead Γ α ∧ Forgettable D Δ Γ false b ∧
            Compat D b (.shrBorrow α τ)
        · obtain ⟨α, τ, rfl, hdead, hforget, hc⟩ := hsb
          exact .shrBorrowDeadRight rfl hdead
            (Forgettable.of_subtype hD hwa hab hforget)
            (Compat.trans (hab.toCompat hD hwa) hc)
        cases hab with
        | refl he =>
            subst he
            exact hbc
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .mutLoanDeadLeft rfl rfl hdead
              (ih hinner hbc (Value.WellFormed.mutLoan_iff.mp hwa) (by simp_all; omega))
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .shrLoanDeadLeft rfl rfl hdead
              (ih hinner hbc (Value.WellFormed.shrLoan_iff.mp hwa) (by simp_all; omega))
        | mutBorrowDeadRight hb hdead hforget hpc hc =>
            have hbase :=
              Subtype.mutBorrowDeadRight hb hdead hforget hpc hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | mutBorrow hb hc' hle hp hcur =>
                injection hb
                subst_vars
                have hwb := (hbase.wellFormed_iff hD).mp hwa
                have hwc :=
                  ((Subtype.mutBorrow rfl rfl hle hp hcur).wellFormed_iff hD).mp hwb
                have hpc' :=
                  Compat.trans
                    (hp.toCompat hD (Value.WellFormed.mutBorrow_iff.mp hwc).2.1)
                    (Compat.trans hpc
                      (hcur.toCompat hD (Value.WellFormed.mutBorrow_iff.mp hwb).2.2))
                exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  hpc'
                  (Compat.trans hc
                    ((Subtype.mutBorrow rfl rfl hle hp hcur).toCompat hD hwb))
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc' hinner =>
                subst hb; subst hc'
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | _ => simp_all
        | shrBorrowDeadRight hb hdead hforget hc =>
            have hbase := Subtype.shrBorrowDeadRight hb hdead hforget hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | shrBorrow hb hc' hle hinner =>
                injection hb
                subst_vars
                exact .shrBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  (Compat.trans hc
                    ((Subtype.shrBorrow rfl rfl hle hinner).toCompat hD
                      ((hbase.wellFormed_iff hD).mp hwa)))
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc' hinner =>
                subst hb; subst hc'
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | _ => simp_all
        | mutBorrow ha hb hle hp hc =>
            subst ha
            subst hb
            have hbase := Subtype.mutBorrow rfl rfl hle hp hc
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutBorrow hb hc' hle' hp' hcurrent' =>
                injection hb
                subst_vars
                have hwc :=
                  ((Subtype.mutBorrow rfl rfl hle' hp' hcurrent').wellFormed_iff hD).mp
                    ((hbase.wellFormed_iff hD).mp hwa)
                exact .mutBorrow rfl rfl (LftLe.trans hle' hle)
                  (ih hp' hp (Value.WellFormed.mutBorrow_iff.mp hwc).2.1 (by simp_all; omega))
                  (ih hc hcurrent' (Value.WellFormed.mutBorrow_iff.mp hwa).2.2 (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | _ => simp_all
        | shrBorrow ha hb hle hshared =>
            subst ha
            subst hb
            have hbase := Subtype.shrBorrow rfl rfl hle hshared
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrBorrow hb hc hle' hshared' =>
                injection hb
                subst_vars
                exact .shrBorrow rfl rfl (LftLe.trans hle' hle)
                  (SharedSubtype.trans hD (Value.WellFormed.shrBorrow_iff.mp hwa)
                    hshared hshared')
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | _ => simp_all
        | mutLoan ha hb hle hinner =>
            subst ha
            subst hb
            have hbase := Subtype.mutLoan rfl rfl hle hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc hle' hinner' =>
                injection hb
                subst_vars
                exact .mutLoan rfl rfl (LftLe.trans hle hle')
                  (ih hinner hinner' (Value.WellFormed.mutLoan_iff.mp hwa) (by simp_all; omega))
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih hinner hinner' (Value.WellFormed.mutLoan_iff.mp hwa) (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | _ => simp_all
        | shrLoan ha hb hle hinner =>
            subst ha
            subst hb
            have hbase := Subtype.shrLoan rfl rfl hle hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrLoan hb hc hle' hinner' =>
                injection hb
                subst_vars
                exact .shrLoan rfl rfl (LftLe.trans hle hle')
                  (ih hinner hinner' (Value.WellFormed.shrLoan_iff.mp hwa) (by simp_all; omega))
            | shrLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih hinner hinner' (Value.WellFormed.shrLoan_iff.mp hwa) (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | _ => simp_all
        | box ha hb hinner =>
            subst ha
            subst hb
            have hbase := Subtype.box rfl rfl hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | box hb hc hinner' =>
                injection hb
                subst_vars
                exact .box rfl rfl (ih hinner hinner' (Value.WellFormed.box_iff.mp hwa) (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | _ => simp_all
        | tuple ha hb hhead htail =>
            rename_i as bs
            subst ha
            subst hb
            have hbase := Subtype.tuple rfl rfl hhead htail
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | tuple hb hc hhead' htail' =>
                rename_i cs ds
                injection hb with hlist
                subst hlist
                subst hc
                exact .tuple rfl rfl (hhead.trans hhead')
                  (fun i hi =>
                    ih (htail i hi) (htail' i (by grind))
                      (Value.WellFormed.tuple_iff.mp hwa _ (List.getElem_mem hi)) (by
                      have ha := Value.getElem_size_lt as i hi
                      have hb :=
                        Value.getElem_size_lt bs i (by grind)
                      have hc :=
                        Value.getElem_size_lt ds i (by grind)
                      omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | _ => simp_all
        | bot ha hb hforget hcompat =>
            subst ha
            subst hb
            have hbase := Subtype.bot rfl rfl hforget hcompat
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | bot hb hc hforget' hcompat' =>
                subst hb
                subst hc
                exact .bot rfl rfl hforget
                  (Compat.trans (Compat.bot_right hcompat') hcompat)
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner hwa (by simp_all; omega))
            | _ => simp_all
        | @mutLoanRight _ _ _ δ τ τ' ha hb hinner hforgetBase =>
            have hbase := Subtype.mutLoanRight ha hb hinner hforgetBase
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc hle hinner' =>
                injection hb
                subst_vars
                exact .mutLoanRight rfl rfl
                  (ih
                    (hinner.mono (Ctx.Le.kill_le hle))
                    (hinner'.mono (Ctx.Le.kill_self Γ _))
                    hwa (by simp_all; omega))
                  hforgetBase
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact ih
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hinner' hwa (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | _ => simp_all
        | @mutLoanSame _ _ _ δ τ τ' ha hb hinner =>
            have hbase := Subtype.mutLoanSame ha hb hinner
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc _ hinner' =>
                injection hb
                subst_vars
                exact .mutLoanSame rfl rfl
                  (ih hinner hinner' hwa (by simp_all; omega))
            | mutLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih hinner hinner' hwa (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | _ => simp_all
        | @shrLoanRight _ _ _ δ τ τ' ha hb hinner =>
            have hbase := Subtype.shrLoanRight ha hb hinner
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrLoan hb hc _ hinner' =>
                injection hb
                subst_vars
                exact .shrLoanRight rfl rfl
                  (ih hinner hinner' hwa (by simp_all; omega))
            | shrLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih hinner hinner' hwa (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (Forgettable.of_subtype hD hwa hbase hforget)
                  (Compat.trans hcompat (Compat.symm (hbase.toCompat hD hwa)))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' hwa (by simp_all; omega))
                  (Forgettable.of_subtype hD hwa hbase hforget')
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih hbase hinner' hwa (by simp_all; omega))
            | _ => simp_all
        | adt
        | cons
        | consAdt
        | adtStruct =>
        -- ADT TRANSITIVITY — the decreasing measure has to change.
        --
        -- The proof runs on the fuel `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`.  That
        -- measure is *unusable* for the ADT rules, and so is every other measure
        -- built from the three compared values:
        --
        --   * `Subtype-Cons-Adt` / `Subtype-Adt-Struct` compare the constructor
        --     fields against `T_d.fieldTypes n ᾱ? τ̄`, i.e. against types produced
        --     by substitution into the *declaration*.  A declaration such as
        --     `struct T⟨X⟩ { (X, X, X) }` makes `fieldTypes` strictly larger than
        --     the ADT value it came from, so `sizeOf` can grow across a step.
        --   * Restricting the measure to `sizeOf v₀` fails on
        --     `SharedSubtype-MutableLoan-Right`/`-SharedLoan-Right`, which keep
        --     `v₀` fixed; restricting it to `sizeOf v₁ + sizeOf v₂` fails on
        --     `-MutableLoan-Dead-Left`/`-SharedLoan-Left`, which keep both fixed;
        --     the lexicographic combination `(sizeOf v₀, sizeOf v₁ + sizeOf v₂)`
        --     handles those but is defeated by `Adt ∘ Adt-Struct`, where the middle
        --     field types again come from `𝒟`.
        --
        -- The measure that does work is lexicographic on the two *derivations*,
        -- `(h₁, h₀)`: every recursive call in the case analysis below either
        -- shrinks `h₁` (the `-Right` rules, which keep `h₀` fixed up to
        -- `kill_mono`) or keeps `h₁` and shrinks `h₀` (the `-Dead-Left` rules and
        -- the ADT field premises).  Concretely: an outer `SharedSubtype.rec` on
        -- `h₁` with motive
        --     fun Γ v₁ v₂ _ => ∀ v₀, SharedSubtype D Δ Γ v₀ v₁ →
        --                            SharedSubtype D Δ Γ v₀ v₂
        -- (which generalizes Γ, so the `mutLoanRight` premise is available at
        -- `Γ.kill α`), and an inner `SharedSubtype.rec` on `h₀`.  Both recursions
        -- are then structural.  Making that switch means restructuring this whole
        -- `key` block, and the same for `Subtype.trans` and
        -- `SharedSubtype.botTrans` below.
        --
        -- Variance soundness itself is *not* missing any more: `fieldTypes` is
        -- monotone in the declared variances by `TypeDecl.fieldTypes_subtype`
        -- and `TypeDecl.fieldTypes_sharedSubtype` (`BC.Proofs.Variance`), both
        -- proved and in scope here through `BC.Proofs.Substitution`.  What
        -- these cases still lack is the recursion scheme above: `adt ∘ adt`
        -- composes the variance premises at strictly smaller arguments and so
        -- fits the `sizeOf` fuel, but `adt ∘ adt-struct` and `cons-adt ∘ _`
        -- recurse on declared field types coming from `𝒟`, which the fuel does
        -- not bound.
        sorry
  exact key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1) h₀ h₁ hw₀ (Nat.lt_succ_self _)
/- Placeholder measure: see the module header. -/
termination_by sizeOf v₀ + sizeOf v₁ + sizeOf v₂
decreasing_by all_goals sorry

/-- **Forgettability is preserved backwards along subtyping.**

`Subtype-Bot`, `Subtype-MutableBorrow-Dead-Right`,
`Subtype-SharedBorrow-Dead-Right` and `Subtype-MutableLoan-Right` each carry a
`Forgettable` premise on their *source*, which is what makes `Subtype.trans`
depend on this statement.  Conversely `Forgettable-MutableBorrow` and
`-MutableBorrow-Endable` carry a subtyping premise between the borrow's current
and promise types, which has to be composed with the two sides of
`Subtype-MutableBorrow` — so this statement depends on transitivity.  The two are
therefore proved together. -/
theorem Forgettable.of_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a := by
  have hwb : b.WellFormed D Δ := (h.wellFormed_iff hD).mp hwa
  cases h with
  | refl he =>
      subst he
      exact hb
  | mutBorrowDeadRight _ _ hsource _ _ => exact hsource.change_indices
  | shrBorrowDeadRight _ _ hsource _ => exact hsource.change_indices
  | bot ha _ hforget _ =>
      subst ha
      exact hforget.change_indices
  | mutBorrow ha hb' hle hp hc =>
      rename_i α₀ _ _ _ _ _
      subst ha
      subst hb'
      obtain ⟨_, _, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp hwa
      cases hb with
      | mutBorrow hb' hpc hcurrent =>
          injection hb'
          subst_vars
          have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
          have hpc' := hpc.mono (Ctx.Le.kill_le hle)
          have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
          exact .mutBorrow rfl
            (Subtype.trans hD hwc (Subtype.trans hD hwc hc' hpc') hp')
            (Forgettable.of_subtype hD hwc hc hcurrent)
      | mutBorrowEndable hb' hpc =>
          injection hb'
          subst_vars
          exact .mutBorrowEndable rfl
            (Subtype.trans hD hwc (Subtype.trans hD hwc hc hpc) hp)
      | _ => simp_all
  | shrBorrow ha hb' hle hshared =>
      subst ha
      subst hb'
      cases hb with
      | shrBorrow hb' =>
          injection hb'
          exact .shrBorrow rfl
      | _ => simp_all
  | mutLoan ha hb' hle hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.mutLoan_iff.mp hwa
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          exact .mutLoan rfl
            (Forgettable.of_subtype hD hwi hinner hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead hle)
      | _ => simp_all
  | shrLoan ha hb' hle hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          exact .shrLoan rfl
            (Forgettable.of_subtype hD hwi hinner hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead hle)
      | _ => simp_all
  | box ha hb' hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.box_iff.mp hwa
      cases hb with
      | box hb' hforget =>
          injection hb'
          subst_vars
          exact .box rfl (Forgettable.of_subtype hD hwi hinner hforget)
      | _ => simp_all
  | tuple ha hb' hlen htail =>
      rename_i as bs
      subst ha
      subst hb'
      have hwi := Value.WellFormed.tuple_iff.mp hwa
      cases hb with
      | tuple hb' hforget =>
          injection hb' with hlist
          subst hlist
          exact .tuple rfl (fun i hi =>
            Forgettable.of_subtype hD (hwi as[i] (List.getElem_mem hi))
              (htail i hi) (hforget i (by grind)))
      | _ => simp_all
  | mutLoanDeadLeft ha hb' hdead hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.mutLoan_iff.mp hwa
      exact .mutLoan rfl
        (Forgettable.of_subtype hD hwi hinner hb)
        (loanAllowed_of_dead inside hdead)
  | shrLoanDeadLeft ha hb' hdead hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      exact .shrLoan rfl
        (Forgettable.of_subtype hD hwi hinner hb)
        (loanAllowed_of_dead inside hdead)
  | mutLoanRight ha hb' hinner hsource =>
      subst ha
      subst hb'
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          rcases hallow with rfl | hdead
          · exact hsource
          · exact Forgettable.of_subtype hD hwa
              (hinner.mono (Ctx.Le.kill_dead hdead)) hforget
      | _ => simp_all
  | mutLoanSame ha hb' hinner =>
      subst ha
      subst hb'
      cases hb with
      | mutLoan hb' hforget _ =>
          injection hb'
          subst_vars
          exact Forgettable.of_subtype hD hwa hinner hforget
      | _ => simp_all
  | shrLoanRight ha hb' hinner =>
      subst ha
      subst hb'
      cases hb with
      | shrLoan hb' hforget _ =>
          injection hb'
          subst_vars
          exact Forgettable.of_subtype hD hwa hinner hforget
      | _ => simp_all
  | adt ha hb' hlenα hα hlenτ hτ =>
      rename_i T αs αs' τs τs'
      subst ha
      subst hb'
      obtain ⟨hndl, hndt⟩ := hD.lookup_nodup T
      obtain ⟨⟨_, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormed.adt_iff.mp hwa
      obtain ⟨⟨_, _, hlenτd'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwb
      cases hb with
      | adt hb2 _ _ hforget hinside hent hfg =>
          injection hb2 with hT hα2 hτ2
          subst hT
          subst hα2
          subst hτ2
          refine .adt rfl hlenαd hlenτd hforget hinside
            (AdtLftForgettable.ofComp hlenα hα hent) ?_
          intro j hj insj hvj
          /- `TypeDecl.WfForgettable` forbids contravariant forget-selected
             parameters, so the header premise at `j` can be read covariantly. -/
          have hcov : Variance.covariant ≤ (D.lookup T).tyVarVariance j := by
            have hne := hD.forget_var_ne_contravariant hforget (by omega) hvj
            cases hv : (D.lookup T).tyVarVariance j with
            | covariant => exact Variance.le_refl
            | contravariant => exact absurd hv hne
            | invariant => exact Variance.le_invariant
          exact Forgettable.of_subtype hD (hwτs _ (List.getElem_mem hj))
            ((hτ j hj).of_le hcov).out_cov (hfg j (by omega) insj hvj)
      | struct hb2 _ _ hone hτf2 hfg =>
          injection hb2 with hT hα2 hτ2
          subst hT
          subst hα2
          subst hτ2
          subst hτf2
          /- The target is forgettable through its *unfolded* fields, so the
             source's own unfolding has to be compared against it.  Both come
             from the same declared field types, at the two instantiations the
             `Subtype-Adt` header relates: `Forgettable.substDeclTrans` moves
             forgettability across that header. -/
          have hsubwf : SubstWfOk D (D.lookup T) Δ τs τs' :=
            ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
              List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                simp only [List.length_map] at h₀ h₁
                simp only [List.getElem_map]
                exact (hτ i h₀).toShape)⟩
          have hdr : SubstHdrT D Δ Γ (D.lookup T) αs αs' τs τs' :=
            SubstHdrT.ofPositional hD hndl hndt hsubwf hlenα hα hlenτ hτ
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD ((hs.wellFormed_iff hD).mpr
                    (hwτs _ (List.getElem_mem hj)))
                  hs (((hτ j hj).of_le hp).out_cov.mono hΓ'))
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD ((hs.wellFormed_iff hD).mpr
                    (hwτs' _ (List.getElem_mem (by omega))))
                  hs (((hτ j hj).of_le hp).out_contra.mono hΓ'))
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD (hwτs _ (List.getElem_mem hj))
                  (((hτ j hj).of_le hp).out_cov.mono hΓ') hs)
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD (hwτs' _ (List.getElem_mem (by omega)))
                  (((hτ j hj).of_le hp).out_contra.mono hΓ') hs)
              (fun j hj hp _ _ hΓ' hf =>
                Forgettable.of_subtype hD (hwτs _ (List.getElem_mem hj))
                  (((hτ j hj).of_le hp).out_cov.mono hΓ') hf)
              (fun j hj hp _ _ hΓ' hf =>
                Forgettable.of_subtype hD (hwτs' _ (List.getElem_mem (by omega)))
                  (((hτ j hj).of_le hp).out_contra.mono hΓ') hf)
          refine .struct rfl hlenαd hlenτd hone rfl ?_
          intro k hk
          have hk' : k < ((D.lookup T).ctor 0).fields.length := by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk
          have hf : WfDeclTy D false .covariant (D.lookup T)
              ((D.lookup T).ctor 0).fields[k] :=
            ⟨hD.ctor_wfVariance T 0 (List.getElem_mem hk'),
              hD.ctor_wellFormed T 0 (List.getElem_mem hk')⟩
          have hd := hfg k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
          simp only [TypeDecl.fieldTypes, List.getElem_map]
          refine (Forgettable.substDeclTrans hD hdr hd (Ctx.Le.refl Γ) hf).1
            Variance.le_refl ?_
          simp only [TypeDecl.fieldTypes, List.getElem_map]
      | _ => simp_all
  | cons ha hb' hhdr hlenυ hfields =>
      subst ha
      subst hb'
      obtain ⟨hwadt, _, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwadt
      cases hb with
      | cons hb2 _ _ hn hlenυ' hfg =>
          injection hb2 with hT hn2 _ _ hυ
          subst hT
          subst hn2
          subst hυ
          exact .cons rfl hlenα hlenτ hn (by omega) (fun k hk =>
            Forgettable.of_subtype hD (hwυ _ (List.getElem_mem hk))
              (hfields k hk) (hfg k (by omega)))
      | _ => simp_all
  | consAdt ha hb' hhdr hn hτf hlenυ hfields =>
      rename_i T n αs αs' τs τs' υs _
      subst ha
      subst hb'
      subst hτf
      obtain ⟨hwadt, ⟨_, hlenf, _⟩, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwadt
      obtain ⟨⟨hmem', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwb
      /- The target's forgettability hands down to the *declared* field types
         instantiated at the target's arguments; the source's fields are below
         those by `Subtype-Cons-Adt`'s premise. -/
      have hff : ∀ τ ∈ (D.lookup T).fieldTypes n αs' τs',
          Forgettable D Δ Γ inside τ := by
        cases hb with
        | adt hb2 _ _ hforget hinside hent hfg =>
            injection hb2 with hT hα hτ
            subst hT
            subst hα
            subst hτ
            intro τ hτmem
            exact (TypeDecl.fieldTypes_forgettable hD hmem' hforget hlenτ'.symm
              hwτs' hent hfg n hτmem).mono_inside hinside
        | struct hb2 _ _ hone hτf2 hfg =>
            injection hb2 with hT hα hτ
            subst hT
            subst hα
            subst hτ
            subst hτf2
            have hn0 : n = 0 := by omega
            subst hn0
            intro τ hτmem
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτmem
            exact hfg k hk
        | _ => simp_all
      refine .cons rfl hlenα hlenτ hn
        (by simp only [TypeDecl.fieldTypes, List.length_map] at hlenf; omega) ?_
      intro k hk
      exact Forgettable.of_subtype hD (hwυ _ (List.getElem_mem hk))
        (hfields k hk) (hff _ (List.getElem_mem (by omega)))
  | adtStruct ha hb' hone hhdr hτf hlenυ hfields =>
      subst ha
      subst hb'
      subst hτf
      obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwa
      cases hb with
      | cons hb2 _ _ _ _ hfg =>
          injection hb2 with hT _ _ _ hυ
          subst hT
          subst hυ
          exact .struct rfl hlenα hlenτ hone rfl (fun k hk =>
            Forgettable.of_subtype hD (TypeDecl.fieldTypes_wellFormed hD hwa k hk)
              (hfields k hk) (hfg k (by omega)))
      | _ => simp_all
/- Placeholder measure: see the module header. -/
termination_by sizeOf a + sizeOf b
decreasing_by all_goals sorry

end

/-- **Forgettability is preserved backwards along subtyping.**

Directional alias of `Forgettable.of_subtype`. -/
theorem Subtype.forgettable_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a :=
  Forgettable.of_subtype hD hwa h hb

/-
  suffices key : ∀ m : Nat,
      (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf b < m → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
        sizeOf b < m → Subtype D Δ Γ a (.bot a)) by
    exact (key (sizeOf v₁ + 1)).1 h₀ h₁ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
             fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ihm =>
    suffices key2 : ∀ k : Nat,
        (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
          sizeOf b < m + 1 → sizeOf a + sizeOf c < k → Subtype D Δ Γ a c) ∧
        (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
          sizeOf b < m + 1 → sizeOf a + sizeOf (Value.bot b) < k → Subtype D Δ Γ a (.bot a)) by
      exact ⟨fun {Γ a b c} h0 h1 hb => (key2 (sizeOf a + sizeOf c + 1)).1 h0 h1 hb (Nat.lt_succ_self _),
             fun {Γ a b} h0 h1 hb => (key2 (sizeOf a + sizeOf (Value.bot b) + 1)).2 h0 h1 hb (Nat.lt_succ_self _)⟩
    intro k
    induction k with
    | zero =>
        exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
               fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      have iht : ∀ {Γ' : LftCtx} {a b c : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b c →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf c < k)) → Subtype D Δ Γ' a c := by
        intro Γ' a b c h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.1 h0 h1 h
        · exact ihk.1 h0 h1 hb hs
      have ihf : ∀ {Γ' : LftCtx} {a b : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b (.bot b) →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf (Value.bot b) < k)) →
          Subtype D Δ Γ' a (.bot a) := by
        intro Γ' a b h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.2 h0 h1 h
        · exact ihk.2 h0 h1 hb hs
      refine ⟨?_, ?_⟩
      · -- transitivity
        intro Γ a b c h₀ h₁ hbm hsz
        cases h₀ with
        | refl heq => subst heq; exact h₁
        | botBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.botBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.botBot rfl rfl hcompat) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.botBot rfl rfl (Compat.trans hcompat hc1)
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | mutLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.mutLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | shrLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.shrLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrow rfl rfl hle hp hc
            | mutBorrow he0' he1' hle1 hp1 hc1 =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                  (iht hp1 hp (by simp at *; omega)) (iht hc hc1 (by simp at *; omega))
            | mutBorrowBot he0' he1' hcompat1 hpc1 hbot1 =>
                injection he0' with eβ ep ec; subst_vars
                refine Subtype.mutBorrowBot rfl rfl
                  (Compat.trans (Subtype.mutBorrow rfl rfl hle hp hc).toCompat hcompat1)
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpc1.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbot1.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrow rfl rfl hle hp hc).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at *; omega))
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrBorrow _ _ _ a b _ _ he0 he1 hle hss =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrow rfl rfl hle hss
            | shrBorrow he0' he1' hle1 hss1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrow rfl rfl (LftLe.trans hle1 hle) (SharedSubtype.trans hss hss1)
            | shrBorrowBot he0' he1' hcompat1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrowBot rfl rfl
                  (Compat.trans (Subtype.shrBorrow rfl rfl hle hss).toCompat hcompat1)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrow rfl rfl hle hss).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrow rfl rfl hle hss) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoan rfl rfl hle hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoan rfl rfl hle hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoan rfl rfl (LftLe.trans hle hle1)
                  (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @box _ _ _ a b he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.box rfl rfl hs
            | box he0' he1' hs1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.box rfl rfl (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.box rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' he1' hcompat1 hdrop1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl
                  (Compat.trans (Subtype.box rfl rfl hs).toCompat hcompat1)
                  (ihf hs hdrop1 (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
            | pair he0' he1' k1 k2 =>
                injection he0' with ea eb; subst_vars
                exact Subtype.pair rfl rfl (iht hs1 k1 (by simp at *; omega))
                  (iht hs2 k2 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pair rfl rfl hs1 hs2) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl
                  (Compat.trans (Subtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | boxBot he0 he1 hcompat hdrop =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.boxBot rfl rfl hcompat hdrop
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.boxBot rfl rfl hcompat hdrop).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.boxBot rfl rfl hcompat hdrop) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | litBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.litBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.litBot rfl rfl (Compat.trans hcompat hc1)
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hpc hbot
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrowBot rfl rfl hcompat hpc hbot).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrowBot rfl rfl hcompat hpc hbot) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1) hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrowBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
        | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoanRight rfl rfl hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanRight rfl rfl
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoanRight rfl rfl hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanRight rfl rfl (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht hs hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
      · -- forgettability monotonicity
        intro Γ a b hab hb hbm hsz
        cases hab with
        | refl heq => subst heq; exact hb
        | botBot he0 he1 hcompat => subst he0; exact Subtype.botBot rfl rfl (Compat_iff_shape.mpr (by simp [Value.shape]))
        | @mutLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.mutLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
        | @shrLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.shrLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
        | @mutBorrow _ _ _ α β _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow _ he1' _ _ _ => exact absurd he1' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' he1' hcompatB hpcB hbotB =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrowBot rfl rfl Compat.refl
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpcB.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbotB.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrBorrow _ _ _ α β _ _ he0 he1 hle hss =>
            subst he0; subst he1
            exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | @mutLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                have h2 := ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                have h2 := ihf hs h1 (by simp at *; omega)
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | litBot he0 he1 hcompat =>
            subst he0; exact Subtype.litBot rfl rfl Compat.refl
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; exact Subtype.mutBorrowBot rfl rfl Compat.refl hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | boxBot he0 he1 _ hdrop =>
            subst he0; subst he1
            exact Subtype.boxBot rfl rfl Compat.refl hdrop
        | pairBot he0 he1 _ hdrop1 hdrop2 =>
            subst he0; subst he1
            exact Subtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
        | @box _ _ _ σ σ' he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box _ he1' _ => exact absurd he1' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' he1' _ hdrop =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl Compat.refl
                  (ihf hs hdrop (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @pair _ _ _ σ₁ σ₂ σ₁' σ₂' he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair _ he1' _ _ => exact absurd he1' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' _ hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl Compat.refl
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @mutLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                exact ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                exact ihf hs h1 (by simp at *; omega)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)

-/

end BorrowCheck.BC

