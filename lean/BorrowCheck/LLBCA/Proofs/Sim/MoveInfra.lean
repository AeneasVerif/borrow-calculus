/-
  BorrowCheck.LLBCA.Proofs.Sim.MoveInfra — Reusable infrastructure for the move / borrow cases.

  Provides:
  * `read_write_exists` — a value readable along a path can be written along it.
  * `placeEval_mut_read` — a `.mut` place evaluation corresponds to a structural `Read` on the
    starting value (no environment jump under `.mut`).
  * `writeExists_of_place` — from a `.mut` `Place`, an `EnvWrite` of any new value exists at the
    accessed path.
  * `moveable_transfer` — under liveness, a value whose BC type is moveable is itself moveable.
  * `wf_move_relocate` — moving a value out (writing `⊥` at its path, holding it as an anon
    binding) preserves the well-formedness invariant.
  * `envSubtype_write` — parallel writes at name-corresponding paths preserve env-subtyping.
-/
import BorrowCheck.LLBCA.Proofs.Sim.AccessSim
import BorrowCheck.LLBCA.Proofs.Sim.WriteCongr
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### Write existence along a readable path -/

/-- A value readable along `P` can be written along `P` with any new value. -/
theorem read_write_exists {v r : Value} {P : PathElems} (h : Read v P r) :
    ∀ nv, ∃ out, Write v P nv out := by
  induction h with
  | base hp hv => intro nv; exact ⟨nv, Write.base hp rfl⟩
  | derefBox hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.derefBox hv hp rfl hw⟩
  | derefMutBorrow hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.derefMutBorrow hv hp rfl hw⟩
  | shrLoan hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.shrLoan hv hp rfl hw⟩
  | fieldFst hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.fieldFst hv hp rfl hw⟩
  | fieldSnd hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.fieldSnd hv hp rfl hw⟩

/-! ### `.mut` place evaluation is a structural read -/

/-- Under `.mut`, place evaluation performs no environment jump, so it corresponds to a `Read`
    of the accessed value along the produced path suffix. -/
theorem placeEval_mut_read {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Ω π v P k v' π') :
    k = .mut → ∃ Pi : PathElems, π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv _ =>
      intro _
      refine ⟨[], ?_, ?_⟩
      · subst hv; simp
      · subst hv; exact Read.base rfl rfl
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.derefBox hv rfl hread
  | @derefMutBorrow π π' v v_c v' ℓ α τ_p P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.derefMutBorrow hv rfl hread
  | derefShrBorrow _ hk' _ _ _ _ =>
      intro hk; subst hk; rcases hk' with h | ⟨t, h⟩ <;> exact absurd h (by simp)
  | enterSharedLoan _ hkne _ _ => intro hk; exact absurd hk hkne
  | selectSharedBorrow _ _ _ _ => intro hk; exact absurd hk (by simp)
  | selectSharedLoan _ _ _ => intro hk; exact absurd hk (by simp)
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.fst :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.fieldFst hv rfl hread
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.snd :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.fieldSnd hv rfl hread

/-- From a `.mut` `Place` reaching value `v` at path `⟨i, Pi⟩`, an `EnvWrite` of any new value
    exists at that path. -/
theorem writeExists_of_place {Ω : Env} {p : BC.Place} {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Ω p .mut v ⟨i, Pi⟩) :
    ∀ nv, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ nv Ω' := by
  intro nv
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, hread⟩ := placeEval_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hpos, hPi⟩ := hπ
      subst hpos; subst hPi
      obtain ⟨out, hw⟩ := read_write_exists hread nv
      exact ⟨_, EnvWrite.base hlook hw rfl⟩

/-! ### Moveability transfer -/

/-- `ToBC` preserves moveability: a value and its BC image have the same moveability. -/
theorem toBC_isMoveable {v : Value} {τ_v : BC.Value} (h : ToBC v τ_v) :
    v.isMoveable = τ_v.isMoveable := by
  induction h with
  | lit hv hτ => subst hv; subst hτ; rfl
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ; simp only [Value.isMoveable, BC.Value.isMoveable, ih₁, ih₂]
  | mutLoan hv hτ => subst hv; subst hτ; rfl
  | mutBorrow hv _ hτ _ => subst hv; subst hτ; rfl
  | shrLoan hv _ hτ _ => subst hv; subst hτ; rfl
  | shrBorrow hv hτ => subst hv; subst hτ; rfl
  | box hv _ hτ _ => subst hv; subst hτ; rfl
  | bot hv hτ => subst hv; subst hτ; rfl

/-- `ToBC` maps a live value to a BC type all of whose lifetimes are live. -/
theorem toBC_allLive {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hal : Value.AllLive Γ v) (h : ToBC v τ_v) : BCValueAllLive Γ τ_v := by
  induction h with
  | lit _ hτ => subst hτ; trivial
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨ih₁ hal.1, ih₂ hal.2⟩
  | mutLoan hv hτ =>
      subst hv; subst hτ; simp only [Value.AllLive] at hal; exact hal
  | mutBorrow hv _ hτ ih =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨hal.1, hal.2.1, ih hal.2.2⟩
  | shrLoan hv _ hτ ih =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨hal.1, ih hal.2⟩
  | shrBorrow hv hτ =>
      subst hv; subst hτ; simp only [Value.AllLive] at hal; exact hal
  | box hv _ hτ ih =>
      subst hv; subst hτ; simp only [Value.AllLive] at hal; exact ih hal
  | bot hv hτ => subst hv; subst hτ; trivial

/-- Backward preservation of moveability along BC subtyping, under liveness: if `τ_v ≤ τ`, all
    lifetimes in `τ_v` are live, and `τ` is moveable, then `τ_v` is moveable. Liveness rules out
    the dead-lifetime loan-forgetting rules that would let a loan subtype a moveable type. -/
theorem bc_subtype_moveable {Γ : LftCtx} {τ_v τ : BC.Value} (hsub : BC.Subtype Γ τ_v τ) :
    BCValueAllLive Γ τ_v → LftCtxWellFormed Γ → τ.isMoveable = true → τ_v.isMoveable = true := by
  induction hsub with
  | refl h => intro _ _ hmv; rw [h]; exact hmv
  | mutBorrow hv₀ _ _ _ _ => intro _ _ _; subst hv₀; rfl
  | mutToShrBorrow hv₀ _ _ _ _ _ _ => intro _ _ _; subst hv₀; rfl
  | shrBorrow hv₀ _ _ _ => intro _ _ _; subst hv₀; rfl
  | box hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | pair hv₀ hv₁ _ _ ih₁ ih₂ =>
      intro hal hwf hmv; subst hv₀; subst hv₁
      simp only [BCValueAllLive] at hal
      simp only [BC.Value.isMoveable, Bool.and_eq_true] at hmv ⊢
      exact ⟨ih₁ hal.1 hwf hmv.1, ih₂ hal.2 hwf hmv.2⟩
  | litBot hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | mutBorrowBot hv₀ _ _ _ _ => intro _ _ _; subst hv₀; rfl
  | shrBorrowBot hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | botBot hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | mutLoan _ hv₁ _ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | shrLoan _ hv₁ _ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | mutLoanRight hv₀ hv₁ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | shrLoanRight hv₀ hv₁ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | mutLoanDeadLeft hv₀ _ hdead _ =>
      intro hal hwf _; subst hv₀
      simp only [BCValueAllLive] at hal
      exact absurd hal.1 (lftDead_not_live hwf hdead)
  | shrLoanDeadLeft hv₀ _ hdead _ =>
      intro hal hwf _; subst hv₀
      simp only [BCValueAllLive] at hal
      exact absurd hal.1 (lftDead_not_live hwf hdead)

/-- A live value whose BC type is moveable is itself moveable. -/
theorem moveable_transfer {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (hty : HasType Γ v τ) (hmv : τ.isMoveable = true) :
    v.isMoveable = true := by
  obtain ⟨τ_v, hto, hsub⟩ := hty
  rw [toBC_isMoveable hto]
  exact bc_subtype_moveable hsub (toBC_allLive hal hto) hwf hmv

/-! ### Invariant preservation under a move (write `⊥`, hold the value) -/

/-- `⊥(τ_v)` (an LLBC^α bottom value) has BC type `⊥(τ)` whenever `τ_v ≤ τ`. Uses the
    `Subtype-Bot-Bot` rule (bottoms are interchangeable up to compatibility). -/
theorem hasType_bot_bot {Γ : LftCtx} {τ_v τ : BC.Value}
    (hsub : BC.Subtype Γ τ_v τ) :
    HasType Γ (.bot τ_v) (.bot τ) :=
  ⟨.bot τ_v, ToBC.bot rfl rfl, BC.Subtype.botBot rfl rfl (BC.Subtype.toCompat hsub)⟩

/-- Moving a value out — writing `⊥` at its path and holding it as a fresh anonymous binding —
    preserves the well-formedness invariant.

    STATUS: documented `sorry`. This is the deepest remaining invariant-preservation obligation of
    the whole simulation. Strategy (read-preserving relocation): classify every
    `EnvRead (consAnon v Ω') π r` by `π`'s position:

    1. **Position 0** (the held `v`), path `Q`: `EnvRead (consAnon v Ω') ⟨0,Q⟩ r ↔
       EnvRead Ω ⟨i, Pi ++ Q⟩ r`, via `EnvRead.append`/`split` composed with
       `EnvRead Ω ⟨i,Pi⟩ v` (from `hpl`). *Clean.*
    2. **Position `j+1`, `j ≠ i`**: `Ω'.bindings[j] = Ω.bindings[j]`, so
       `EnvRead (consAnon v Ω') ⟨j+1,R⟩ r ↔ EnvRead Ω ⟨j,R⟩ r`. *Clean* (`consAnon_envRead_succ`
       + `EnvWrite.read_disjoint` for the disjoint position).
    3. **Position `i+1`** (the vacated slot `Ω'[i]`), path `R`: split on `R` vs `Pi`:
       - `R` disjoint from `Pi`: unchanged (`EnvWrite.read_disjoint`).
       - `Pi ⊑ R`: the read enters `⊥(τ_v)`, which is loan-free and not itself loan-like ⇒ no
         loan/borrow read arises here (discharges the `ml/mb/sb/sl` fields by contradiction).
       - `R ⊏ Pi` (**hard case**): the node at `R` is `Ω[i]`'s node with `⊥(τ_v)` substituted
         deeper. Under `.mut` the only loan-like node this can be is a **mutable borrow** (the
         path descends `deref`s of boxes and mutable borrows only — never shared loans/borrows,
         cf. `Access.enterSharedLoan`'s `k ≠ .mut`). So `r = .mutBorrow ℓ β τ_p v_cur'` with
         `v_cur' = v_cur[⊥(τ_v)/·]`, **same header** `(ℓ,β,τ_p)`. The `mbToMl`/`mbUnique`/
         `borrowPromiseCompat` obligations transfer because: (a) the loan id `ℓ` and matching
         mutLoan are unchanged (relocate via cases 1/2); (b) `relatedMutb`/`Compat τ_p τ_c'` is
         preserved by a **`ToBC`/`Compat` congruence under ⊥-substitution**: since `ToBC v τ_v`
         (`hto`) is exactly the current type at the substituted position, replacing `v` by
         `⊥(τ_v)` (whose `ToBC` is `⊥(τ_v)`) keeps compatibility with `τ_p` by `Compat.bot_left`.

    Remaining to mechanize: the case-3 relocation read-correspondence for the written binding, and
    the ⊥-substitution `ToBC`/`Compat`/`relatedMutb` congruence lemma (case 3, `R ⊏ Pi`). Cases 1,
    2, and the `Pi ⊑ R` sub-case of 3 are routine (reuse `EnvWrite.read_disjoint`,
    `consAnon_envRead_*`, `EnvRead.append`/`split`). Generalizes `boxShift`/`wf_tail_loanFree`. -/
theorem wf_move_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value} {i : Nat}
    {Pi : PathElems} {τ_v : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hpl : Place Ω p .mut v ⟨i, Pi⟩)
    (hto : ToBC v τ_v) (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot τ_v) Ω') :
    WellFormedVal Γ v Ω' := by
  sorry

/-! ### Env-subtyping preservation under parallel writes -/

/-- Parallel writes at the `.mut`-accessed place, with related new values, preserve
    env-subtyping. Assembled from `write_congr_along_access` (the accessed binding stays related
    after writing related values along the `.mut` path — the access pins pointer kinds, avoiding
    the mutable→shared collapse) and `bindingsSubtype_update` (all other bindings are unchanged;
    the two updated positions are the corresponding named binding). -/
theorem envSubtype_write {Γ : LftCtx} {Ω_l Ω_l' : Env} {Ω_r Ω_r' : BC.Env}
    {p : BC.Place} {i_l i_r : Nat} {Pi : PathElems} {v : Value} {τ : BC.Value}
    {nv : Value} {nt : BC.Value}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hpl : Place Ω_l p .mut v ⟨i_l, Pi⟩)
    (hacc : BC.EnvAccess Ω_r p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω_l ⟨i_l, Pi⟩ nv Ω_l') (hwr : BC.EnvWrite Ω_r ⟨i_r, Pi⟩ nt Ω_r')
    (hnt : HasType Γ nv nt) :
    EnvSubtype Γ Ω_l' Ω_r' := by
  cases hacc with
  | base hfind_r hlook_r hacc_inner hpath_r =>
    simp only [Path.mk.injEq] at hpath_r
    obtain ⟨hir, hPir⟩ := hpath_r; subst hir; subst hPir
    cases hpl with
    | base hfind_l hlook_l hpe =>
      obtain ⟨Pi', hπ, _⟩ := placeEval_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hil, _⟩ := hπ; subst hil
      cases hwl with
      | base hlook_wl hwrite_l hΩl' =>
        cases hwr with
        | base hlook_wr hwrite_r hΩr' =>
          dsimp only at hlook_wl hlook_wr hwrite_l hwrite_r hΩl' hΩr'
          subst hΩl'; subst hΩr'
          -- resolve the accessed named binding: the left value subtypes the BC type
          obtain ⟨iL, w, hfi, hvi, hty⟩ := bindingsSubtype_resolve hsub hfind_r hlook_r
          have hiL : iL = i_l := by
            have e : Ω_l.bindings.findIdx? (fun q => q.1.binder == BC.Binder.named p.var)
                = some i_l := hfind_l
            exact Option.some.inj (hfi.symm.trans e)
          subst iL
          have hwv : w = _ := Option.some.inj (hvi.symm.trans hlook_wl)
          rw [hwv] at hty
          have hσ : _ = _ := Option.some.inj (hlook_r.symm.trans hlook_wr)
          rw [hσ] at hty hacc_inner
          -- the accessed left value is all-live
          obtain ⟨pr_l, hpr_l, hpr_l2⟩ := Option.map_eq_some_iff.mp hlook_wl
          have hal := hpr_l2 ▸ hwf.allLive pr_l (List.mem_of_getElem? hpr_l)
          -- write congruence: the updated accessed binding stays related
          have hnt' := write_congr_along_access hwf.lftWf hnt hacc_inner rfl hty hal hwrite_l hwrite_r
          -- the BC binder name at `i_r` is `p.var`
          obtain ⟨⟨y_r, ov_r⟩, hpr_r, _⟩ := Option.map_eq_some_iff.mp hlook_wr
          have hyname : y_r = p.var := by
            rw [BC.Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind_r
            obtain ⟨hlt, hp, _⟩ := hfind_r
            have hget : Ω_r.bindings[i_r] = (y_r, ov_r) :=
              Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hpr_r)
            rw [hget] at hp; simpa using hp
          subst hyname
          have hupd := bindingsSubtype_update hnt' hsub hfind_l hpr_l hfind_r hpr_r
          simpa only [EnvSubtype, Env.update, BC.Env.update, hpr_l, hpr_r] using hupd

end BorrowCheck.LLBCA
