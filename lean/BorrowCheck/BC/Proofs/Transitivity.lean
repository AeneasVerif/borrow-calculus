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
-/
import BorrowCheck.BC.Proofs.Substitution

namespace BorrowCheck.BC

set_option maxHeartbeats 2000000 in
/-- Subtyping is transitive. The proof simultaneously establishes that
forgettability is preserved backward through subtyping. -/
theorem Subtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed)
    (h₀ : Subtype D Δ Γ v₀ v₁) (h₁ : Subtype D Δ Γ v₁ v₂) : Subtype D Δ Γ v₀ v₂ := by
  have key : ∀ n,
      (∀ {Γ : LftCtx} {a b c : Value},
        Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf a + sizeOf b + sizeOf c < n → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {inside : Bool}
        {a b : Value}, Subtype D Δ Γ a b →
        Forgettable D Δ Γ inside b →
        sizeOf a + sizeOf b < n →
        Forgettable D Δ Γ inside a) := by
    intro n
    induction n with
    | zero =>
        exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
    | succ n ih =>
      constructor
      · intro Γ a b c hab hbc hsize
        by_cases hmb : ∃ α τ_p τ_c,
            c = .mutBorrow α τ_p τ_c ∧
            LftDead Γ α ∧ Forgettable D Δ Γ false b ∧
            Compat D τ_p τ_c ∧
            Compat D b (.mutBorrow α τ_p τ_c)
        · obtain ⟨α, τ_p, τ_c, rfl, hdead, hforget, hpc, hc⟩ := hmb
          exact .mutBorrowDeadRight rfl hdead
            (ih.2 hab hforget (by simp_all; omega))
            hpc
            (Compat.trans hab.toCompat hc)
        by_cases hsb : ∃ α τ,
            c = .shrBorrow α τ ∧
            LftDead Γ α ∧ Forgettable D Δ Γ false b ∧
            Compat D b (.shrBorrow α τ)
        · obtain ⟨α, τ, rfl, hdead, hforget, hc⟩ := hsb
          exact .shrBorrowDeadRight rfl hdead
            (ih.2 hab hforget (by simp_all; omega))
            (Compat.trans hab.toCompat hc)
        cases hab with
        | refl he =>
            subst he
            exact hbc
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .mutLoanDeadLeft rfl rfl hdead
              (ih.1 hinner hbc (by simp_all; omega))
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .shrLoanDeadLeft rfl rfl hdead
              (ih.1 hinner hbc (by simp_all; omega))
        | mutBorrowDeadRight hb hdead hforget hpc hc =>
            have hbase :=
              Subtype.mutBorrowDeadRight hb hdead hforget hpc hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | mutBorrow hb hc' hle hp hcur =>
                injection hb
                subst_vars
                have hpc' := Compat.trans hp.toCompat
                  (Compat.trans hpc hcur.toCompat)
                exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  hpc'
                  (Compat.trans hc
                    (Subtype.mutBorrow rfl rfl hle hp hcur).toCompat)
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc' hinner =>
                subst hb; subst hc'
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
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
                    (Subtype.shrBorrow rfl rfl hle hinner).toCompat)
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc' hinner =>
                subst hb; subst hc'
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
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
                exact .mutBorrow rfl rfl (LftLe.trans hle' hle)
                  (ih.1 hp' hp (by simp_all; omega))
                  (ih.1 hc hcurrent' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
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
                  (SharedSubtype.trans hD hshared hshared')
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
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
                  (ih.1 hinner hinner' (by simp_all; omega))
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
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
                  (ih.1 hinner hinner' (by simp_all; omega))
            | shrLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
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
                exact .box rfl rfl (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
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
                    ih.1 (htail i hi) (htail' i (by grind)) (by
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
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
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
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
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
                  (ih.1
                    (hinner.mono (Ctx.Le.kill_le hle))
                    (hinner'.mono (Ctx.Le.kill_self Γ _))
                    (by simp_all; omega))
                  hforgetBase
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact ih.1
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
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
                  (ih.1 hinner hinner' (by simp_all; omega))
            | mutLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih.1 hinner hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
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
                  (ih.1 hinner hinner' (by simp_all; omega))
            | shrLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih.1 hinner hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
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
        -- The ADT cases additionally need variance soundness (`fieldTypes` is
        -- monotone in the declared variances), which is deferred by agreement.
        sorry
      · intro Γ inside a b hab hforget hsize
        cases hab with
        | refl he =>
            subst he
            exact hforget
        | mutBorrowDeadRight _ _ hsource _ =>
            exact hsource.change_indices
        | shrBorrowDeadRight _ _ hsource _ =>
            exact hsource.change_indices
        | @mutBorrow _ _ _ α₀ β τ_p τ'_p τ_c τ'_c ha hb hle hp hc =>
            subst ha
            subst hb
            cases hforget with
            | mutBorrow hb hpc hcurrent =>
                injection hb
                subst_vars
                have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
                have hpc' := hpc.mono (Ctx.Le.kill_le hle)
                have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
                have hcp := ih.1 (ih.1 hc' hpc' (by simp_all; omega))
                  hp' (by simp_all; omega)
                exact .mutBorrow rfl hcp
                  (ih.2 hc hcurrent (by simp_all; omega))
            | mutBorrowEndable hb hpc =>
                injection hb
                subst_vars
                have hcp := ih.1 (ih.1 hc hpc (by simp_all; omega))
                  hp (by simp_all; omega)
                exact .mutBorrowEndable rfl hcp
            | _ => simp_all
        | shrBorrow ha hb hle hshared =>
            subst ha
            subst hb
            cases hforget with
            | shrBorrow hb =>
                injection hb
                exact .shrBorrow rfl
            | _ => simp_all
        | @mutLoan _ _ _ α₀ β τ τ' ha hb hle hinner =>
            subst ha
            subst hb
            cases hforget with
            | mutLoan hb hforget hallow =>
                injection hb
                subst_vars
                exact .mutLoan rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  (hallow.imp_right fun hdead =>
                    LftDead.leDead hdead hle)
            | _ => simp_all
        | shrLoan ha hb hle hinner =>
            subst ha
            subst hb
            cases hforget with
            | shrLoan hb hforget hallow =>
                injection hb
                subst_vars
                exact .shrLoan rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  (hallow.imp_right fun hdead =>
                    LftDead.leDead hdead hle)
            | _ => simp_all
        | box ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | box hb hforget =>
                injection hb
                subst_vars
                exact .box rfl (ih.2 hinner hforget (by simp_all; omega))
            | _ => simp_all
        | tuple ha hb hhead htail =>
            rename_i as bs
            subst ha
            subst hb
            cases hforget with
            | tuple hb hforget =>
                rename_i cs
                injection hb with hlist
                subst hlist
                exact .tuple rfl (fun i hi =>
                  ih.2 (htail i hi) (hforget i (by grind)) (by
                    have ha := Value.getElem_size_lt as i hi
                    have hb :=
                      Value.getElem_size_lt bs i (by grind)
                    omega))
            | _ => simp_all
        | bot ha hb hforget' _ =>
            subst ha
            subst hb
            exact hforget'.change_indices
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .mutLoan rfl
              (ih.2 hinner hforget (by simp_all; omega))
              (loanAllowed_of_dead inside hdead)
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .shrLoan rfl
              (ih.2 hinner hforget (by simp_all; omega))
              (loanAllowed_of_dead inside hdead)
        | mutLoanRight ha hb hinner hsource =>
            subst ha
            subst hb
            cases hforget with
            | mutLoan hb hforget hallow =>
                injection hb
                subst_vars
                rcases hallow with rfl | hdead
                · exact hsource
                · exact ih.2
                    (hinner.mono (Ctx.Le.kill_dead hdead))
                    hforget (by simp_all; omega)
            | _ => simp_all
        | mutLoanSame ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | mutLoan hb hforget _ =>
                injection hb
                subst_vars
                exact ih.2 hinner hforget (by simp_all; omega)
            | _ => simp_all
        | shrLoanRight ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | shrLoan hb hforget _ =>
                injection hb
                subst_vars
                exact ih.2
                  hinner hforget (by simp_all; omega)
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
        -- The ADT cases additionally need variance soundness (`fieldTypes` is
        -- monotone in the declared variances), which is deferred by agreement.
        sorry
  exact (key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1)).1
    h₀ h₁ (Nat.lt_succ_self _)

theorem Subtype.forgettable_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed)
    (h : Subtype D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a := by
  have key : ∀ n, ∀ {inside : Bool}
      {a b : Value}, Subtype D Δ Γ a b →
      Forgettable D Δ Γ inside b →
      sizeOf a + sizeOf b < n →
      Forgettable D Δ Γ inside a := by
    intro n
    induction n with
    | zero => intro inside a b h hb hsize; omega
    | succ n ih =>
      intro inside a b h hb hsize
      cases h with
      | refl he =>
          subst he
          exact hb
      | mutBorrowDeadRight _ _ hsource _ =>
          exact hsource.change_indices
      | shrBorrowDeadRight _ _ hsource _ =>
          exact hsource.change_indices
      | @mutBorrow _ _ _ α₀ β τ_p τ'_p τ_c τ'_c
          ha hb' hle hp hc =>
          subst ha
          subst hb'
          cases hb with
          | mutBorrow hb' hpc hcurrent =>
              injection hb'
              subst_vars
              have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
              have hpc' := hpc.mono (Ctx.Le.kill_le hle)
              have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
              have hcp := Subtype.trans hD (Subtype.trans hD hc' hpc') hp'
              exact .mutBorrow rfl hcp
                (ih hc hcurrent (by simp_all; omega))
          | mutBorrowEndable hb' hpc =>
              injection hb'
              subst_vars
              exact .mutBorrowEndable rfl
                (Subtype.trans hD (Subtype.trans hD hc hpc) hp)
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
          cases hb with
          | mutLoan hb' hforget hallow =>
              injection hb'
              subst_vars
              exact .mutLoan rfl
                (ih hinner hforget (by simp_all; omega))
                (hallow.imp_right fun hdead =>
                  LftDead.leDead hdead hle)
          | _ => simp_all
      | shrLoan ha hb' hle hinner =>
          subst ha
          subst hb'
          cases hb with
          | shrLoan hb' hforget hallow =>
              injection hb'
              subst_vars
              exact .shrLoan rfl
                (ih hinner hforget (by simp_all; omega))
                (hallow.imp_right fun hdead =>
                  LftDead.leDead hdead hle)
          | _ => simp_all
      | box ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | box hb' hforget =>
              injection hb'
              subst_vars
              exact .box rfl (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | tuple ha hb' hhead htail =>
          rename_i as bs
          subst ha
          subst hb'
          cases hb with
          | tuple hb' hforget =>
              rename_i cs
              injection hb' with hlist
              subst hlist
              exact .tuple rfl (fun i hi =>
                ih (htail i hi) (hforget i (by grind)) (by
                  have hleft := Value.getElem_size_lt as i hi
                  have hright :=
                    Value.getElem_size_lt bs i (by grind)
                  omega))
          | _ => simp_all
      | bot ha hb' hforget' _ =>
          subst ha
          subst hb'
          exact hforget'.change_indices
      | mutLoanDeadLeft ha hb' hdead hinner =>
          subst ha
          subst hb'
          exact .mutLoan rfl
            (ih hinner hb (by simp_all; omega))
            (loanAllowed_of_dead inside hdead)
      | shrLoanDeadLeft ha hb' hdead hinner =>
          subst ha
          subst hb'
          exact .shrLoan rfl
            (ih hinner hb (by simp_all; omega))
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
              · exact ih
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hforget (by simp_all; omega)
          | _ => simp_all
      | mutLoanSame ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | mutLoan hb' hforget _ =>
              injection hb'
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | _ => simp_all
      | shrLoanRight ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | shrLoan hb' hforget _ =>
              injection hb'
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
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
      -- The ADT cases additionally need variance soundness (`fieldTypes` is
      -- monotone in the declared variances), which is deferred by agreement.
      sorry
  exact key (sizeOf a + sizeOf b + 1) h hb (Nat.lt_succ_self _)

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

