/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPlace — structural place simulation for
  `.noShrDeref` (used by Rv-SharedBorrow-Fresh).

  `.noShrDeref` never dereferences a shared borrow. `Subtype-SharedLoan-Right` is handled by
  recursively evaluating the same concrete value because the corresponding loan wrapper is
  virtual and consumes no LLBC^α place projection.
-/
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-- A `.noShrDeref` place evaluation corresponds to a structural `Read` on the same binding.
    Unlike `.mut`, the read path may contain `loan` elements (from `enterSharedLoan`). -/
theorem placeEval_shared_read {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .noShrDeref → ∃ Pi : PathElems, π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv => intro _; subst hv; exact ⟨[], by simp, Read.base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc], Read.derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α τ_p P Q k hv hP _ _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc], Read.derefMutBorrow hv rfl hread⟩
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ _ =>
      intro hk
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | @enterSharedLoan π π' v v₀ v' ℓ α P k hv hkne _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.loan :: Pi, by rw [hπ]; simp [List.append_assoc], Read.shrLoan hv rfl hread⟩
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.bot :: Pi, by rw [hπ]; simp [List.append_assoc],
        Read.bot hv rfl hread⟩
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.fst :: Pi, by rw [hπ]; simp [List.append_assoc], Read.fieldFst hv rfl hread⟩
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.snd :: Pi, by rw [hπ]; simp [List.append_assoc], Read.fieldSnd hv rfl hread⟩

/-- From a `.noShrDeref` `Place` reaching value `v` at path `⟨i, Pi⟩`, an `EnvWrite` of any new value
    exists at that path. -/
theorem writeExists_of_place_shared {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Γ Ω p .noShrDeref v ⟨i, Pi⟩) :
    ∀ nv, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ nv Ω' := by
  intro nv
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, hread⟩ := placeEval_shared_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hpos, hPi⟩ := hπ
      subst hpos; subst hPi
      obtain ⟨out, hw⟩ := read_write_exists hread nv
      exact ⟨_, EnvWrite.base hlook hw rfl⟩

/-- Structural place-evaluation simulation for `.noShrDeref`. -/
theorem placeEval_sim_shared {Γ : LftCtx} {Ω_l : Env} (hwf : Env.WellFormedAndLive Γ Ω_l)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ' : BC.Value} {Pi : PathElems}
    (hbc : BC.Access Γ σ P k τ' Pi) :
    BCValueAllLive Γ σ → k = .noShrDeref →
      ∀ (v : Value) (pre : Path), PathElem.bot ∉ pre.projs →
      HasType Γ Ω_l v σ → Value.AllLive Γ v →
      ∃ v' π', PlaceEval Γ Ω_l pre v P (.noShrDeref : Capa) v' π' ∧
               HasType Γ Ω_l v' τ' ∧ Value.AllLive Γ v' ∧
               PathElem.bot ∉ π'.projs := by
  /- BLOCKER (documented, not a rule/invariant issue): the commented-out proof below destructures
     `hty : HasType Γ Ω_l v_i σ` as `⟨s, hto, hsub⟩` and then feeds `hsub` to `subtype_shrLoan_right_inv`,
     which expects a `BC.Subtype` witness. But `HasType`'s current definition
     (`Subtyping.lean`: `HasType.intro : Subtype Γ Ω Ω.loanSet v v' → ToBC v' τ → HasType Γ Ω v τ`)
     only has 2 explicit fields, and the `Subtype` field is now the richer LLBCA-level
     `Subtype Γ Ω Λ v v'` relation (over concrete `Value`s), not a `BC.Subtype` over BC shapes —
     so `subtype_shrLoan_right_inv` (a `BC.Subtype`-level inversion lemma) no longer applies to it
     directly. Additionally `ToBC` now has more than one constructor, breaking the anonymous
     `⟨...⟩` constructor notation used in the `derefBox`/`fieldFst`/etc. cases lower down. Fixing
     this needs an LLBCA-`Subtype`-level analogue of `subtype_shrLoan_right_inv` (inverting on the
     concrete-value `Subtype` relation, which — per findings elsewhere in this session — is now
     mutually inductive and requires the `Subtype.brecOnly` custom recursor rather than plain
     `induction`/`rcases`), a substantial rewrite not attempted here. Left as a documented sorry;
     the commented-out proof below reflects the pre-drift proof structure. -/
  sorry
/-
  induction hbc with
  | base hp hτ hpi =>
      intro _ _ v pre hpre hty hal; subst hp; subst hτ; subst hpi
      exact ⟨v, pre, PlaceEval.base rfl rfl, hty, hal, hpre⟩
  | derefBox hv0 hps hps' _ ih =>
      intro halσ hk v pre hpre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v_i, hveq, hty_i, hal_i⟩ := hasType_box_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal', hnoBot⟩ :=
        ih halσ hk v_i (pre ++ [PathElem.deref]) (by simpa using hpre) hty_i hal_i
      exact ⟨v', π', PlaceEval.derefBox (Ω := Ω_l) (π := pre) rfl rfl hpe,
        hty', hal', hnoBot⟩
  | derefMutBorrow hv0 hps hps' _ _ ih =>
      intro halσ hk v pre hpre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨ℓ, β, σ_p, v_cur, hveq, hty_c, hal_c⟩ :=
        hasType_mutBorrow_inv hwf.lftWf hal halσ.1 hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal', hnoBot⟩ :=
        ih halσ.2.2 hk v_cur (pre ++ [PathElem.deref]) (by simpa using hpre) hty_c hal_c
      exact ⟨v', π', PlaceEval.derefMutBorrow (Ω := Ω_l) (π := pre)
        rfl rfl (Or.inr (Or.inr rfl)) hpe,
        hty', hal', hnoBot⟩
  | derefSharedBorrow _ _ _ hallow _ _ =>
      intro _ hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterSharedLoan hv0 hkne hps hps' _ ih =>
      intro halσ hk v pre hpre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨s, hto, hsub⟩ := hty
      rcases subtype_shrLoan_right_inv hsub with
        ⟨ρ', τ0, hσ, hs⟩ | hresid | ⟨ρ', τ0, hml, hdead⟩ | ⟨ρ', τ0, hsl, hdead⟩
      · subst hσ
        obtain ⟨ℓ, v_inner, hv, hto_inner⟩ := toBC_shrLoan_inv hto
        subst hv
        obtain ⟨v', π', hpe, hty', hal', hnoBot⟩ :=
          ih halσ.2 hk v_inner (pre ++ [PathElem.loan]) (by simpa using hpre)
            ⟨τ0, hto_inner, hs⟩ hal.2
        exact ⟨v', π',
          PlaceEval.enterSharedLoan (Ω := Ω_l) (π := pre) rfl (by decide) hpe,
          hty', hal', hnoBot⟩
      · -- `Subtype-SharedLoan-Right`: value subtypes the loan body but is not a loan
        exact ih halσ.2 hk v pre hpre ⟨s, hto, hresid⟩ hal
      · rcases toBC_mutLoan_inv (hml ▸ hto) with
          ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩
        · subst hv; exact absurd hal.2.1 (lftDead_not_live hwf.lftWf hdead)
        · subst hv; exact absurd hal.2.1 (lftDead_not_live hwf.lftWf hdead)
      · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | fieldFst hv0 hps hps' _ ih =>
      intro halσ hk v pre hpre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v₁, v₂, hveq, hty1, _, hal1, _⟩ := hasType_pair_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal', hnoBot⟩ :=
        ih halσ.1 hk v₁ (pre ++ [PathElem.fst]) (by simpa using hpre) hty1 hal1
      exact ⟨v', π', PlaceEval.fieldFst (Ω := Ω_l) (π := pre) rfl rfl hpe,
        hty', hal', hnoBot⟩
  | fieldSnd hv0 hps hps' _ ih =>
      intro halσ hk v pre hpre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v₁, v₂, hveq, _, hty2, _, hal2⟩ := hasType_pair_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal', hnoBot⟩ :=
        ih halσ.2 hk v₂ (pre ++ [PathElem.snd]) (by simpa using hpre) hty2 hal2
      exact ⟨v', π', PlaceEval.fieldSnd (Ω := Ω_l) (π := pre) rfl rfl hpe,
        hty', hal', hnoBot⟩
-/

end BorrowCheck.LLBCA
