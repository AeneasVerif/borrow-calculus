import BorrowCheck.LLBCA.Proofs.Sim.Operand
import BorrowCheck.LLBCA.Proofs.Sim.ExactAccess
import BorrowCheck.LLBCA.Proofs.Sim.ExactWrite

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Env.VmlTyped.consAnon_lit {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (h : Env.VmlTyped Γ Ω) : Env.VmlTyped Γ (Env.consAnon (.lit lv) Ω) := by
  intro π α v τ hread
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      obtain ⟨hp, hv⟩ := Read.lit_eq hread
      simp at hv
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact h hread

def Value.NoVml (v : Value) : Prop :=
  ∀ {P : BC.PathElems} {α : Lifetime} {w : Value} {τ : BC.Value},
    Read v P (.virtualMutLoan α w τ) → False

theorem Value.NoVml.lit {lv : Literal} : Value.NoVml (.lit lv) := by
  intro P α w τ h
  cases h <;> simp_all

theorem Value.NoVml.shrBorrow {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value} :
    Value.NoVml (.shrBorrow ℓ P α τ) := by
  intro Q β w τ' h
  cases h <;> simp_all

theorem Value.NoVml.pair {v₁ v₂ : Value} (h₁ : v₁.NoVml) (h₂ : v₂.NoVml) :
    Value.NoVml (.pair v₁ v₂) := by
  intro P α w τ h
  cases h with
  | base _ hv => simp at hv
  | fieldFst hv _ hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₁ hr
  | fieldSnd hv _ hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₂ hr
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv

theorem Env.VmlTyped.consAnon_noVml {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VmlTyped Γ Ω) (hnv : v.NoVml) :
    Env.VmlTyped Γ (Env.consAnon v Ω) := by
  intro π α w τ hread
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      exact (hnv hread).elim
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact h hread

theorem opLit_exact {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant Γ [] Ω) :
    ExactOpSim Γ Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨hwf, hvml, hanon⟩ := hinv
  refine ⟨Ω, .lit lv, EvalOp.lit rfl rfl rfl, ?_, rfl, ToBC.lit rfl rfl⟩
  refine ⟨?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwf rfl (WellTyped.lit rfl) trivial
  · change Env.VmlTyped Γ (Env.consAnon (.lit lv) Ω)
    exact Env.VmlTyped.consAnon_lit hvml

theorem Env.VmlTyped.move_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : BC.PathElems} {τ : BC.Value}
    (hvml : Env.VmlTyped Γ Ω) (hpl : Place Ω p .mut v ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) Ω') :
    Env.VmlTyped Γ (Env.consAnon v Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi0, hπeq, hReadv, hlf⟩ := place_mut_read_lf hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπeq
      obtain ⟨rfl, rfl⟩ := hπeq
      cases hwr with
      | base hlook_w hWrite hΩ =>
          have hold := Option.some.inj (hlook.symm.trans hlook_w)
          subst hold
          subst hΩ
          intro π α v_inner τ_v hread
          obtain ⟨σ, hrel, hread_old⟩ :=
            reloc_in_simple hlook hReadv hWrite hlf
              ⟨by simp, by simp, by simp, by simp⟩ hread
          exact hvml hread_old

theorem Env.AnonDroppable.update_named {Γ : LftCtx} {Ω : Env} {i : Nat}
    {b : TypedBinder} {old new : Value} {x : String}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hget : Ω.bindings[i]? = some (b, old)) (hb : b.binder = .named x) :
    Env.AnonDroppable Γ (Ω.update i new) := by
  intro b' v' hmem hAnon
  unfold Env.update at hmem
  rw [hget] at hmem
  simp only at hmem
  rcases List.mem_or_eq_of_mem_set hmem with hmem | hEq
  · exact hdrop hmem hAnon
  · injection hEq with hBinder hValue
    subst b'
    rw [hb] at hAnon
    simp at hAnon

theorem Env.AnonDroppable.write_place {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v nv : Value} {π : BC.Path}
    (hdrop : Env.AnonDroppable Γ Ω) (hpl : Place Ω p .mut v π)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ := placeEval_mut_read hpe rfl
      cases hwr with
      | @base old out hlook_w hWrite hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
          subst hval
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hp, _⟩ := hfind
            have hentry :=
              Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hp
            simpa using hp
          intro b' v' hmem hAnon
          exact (Env.AnonDroppable.update_named (new := out) hdrop hget hb) hmem hAnon

theorem opMove_exact {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    ExactOpSim Γ Ω (.move p) τ Ω_r' := by
  obtain ⟨hwf, hvml, hanon⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl, hto, hal⟩ := access_sim_mut_exact hwf hacc
  have hmv_v : v.isMoveable = true := by
    rw [toBC_isMoveable hto]
    exact hmv
  obtain ⟨Ω', hwl⟩ := writeExists_of_place hpl (.bot none τ)
  refine ⟨Ω', v, EvalOp.move rfl hpl hmv_v hto hwl, ?_,
    envWrite_exact hpl hacc hwl hwr (ToBC.bot rfl rfl), hto⟩
  refine ⟨wf_move_relocate hwf hpl hto hwl, ?_, ?_⟩
  · exact hvml.move_relocate hpl hwl
  · exact hanon.write_place hpl hwl

theorem Copy.loans_subset {v v' : Value} (h : Copy v v') :
    v'.loanSet ⊆ v.loanSet := by
  induction h with
  | lit hv hv' => subst hv; subst hv'; exact Finset.Subset.rfl
  | shrBorrow hv hv' => subst hv; subst hv'; exact Finset.Subset.rfl
  | pair hv hv' _ _ ih₁ ih₂ =>
      subst hv; subst hv'
      rw [Value.loanSet_pair, Value.loanSet_pair]
      exact Finset.union_subset_union ih₁ ih₂
  | shrLoan hv _ ih =>
      subst hv
      exact Finset.Subset.trans ih (by
        rw [Value.loanSet_shrLoan]
        exact Finset.subset_insert _ _)

theorem PlaceEval.envRead_output {Ω : Env} {π π' ρ : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Ω π v P k v' π') (hread : EnvRead Ω ρ v) :
    ∃ ρ', EnvRead Ω ρ' v' := by
  induction h generalizing ρ with
  | base hP hv =>
      subst hP; subst hv; exact ⟨ρ, hread⟩
  | derefBox hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
  | derefMutBorrow hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefShrBorrow hv hloan hPk _ ih =>
      exact ih (hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterSharedLoan hv _ _ ih =>
      subst hv
      exact ih (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | fieldFst hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
  | fieldSnd hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))

theorem Place.envRead {Ω : Env} {p : BC.Place} {k : Capa} {v : Value} {π : BC.Path}
    (h : Place Ω p k v π) : ∃ ρ, EnvRead Ω ρ v := by
  cases h with
  | @base i v₀ hfind hlook hpe =>
      refine hpe.envRead_output (ρ := ⟨i, []⟩) ?_
      exact EnvRead.base hlook (Read.base rfl rfl)

theorem consAnon_shrBorrow_read {Ω : Env} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value} {π : BC.Path} {r : Value}
    (h : EnvRead (Env.consAnon (.shrBorrow ℓ P α τ) Ω) π r) :
    (π = ⟨0, []⟩ ∧ r = .shrBorrow ℓ P α τ) ∨
      ∃ π', π = ⟨π'.pos + 1, π'.projs⟩ ∧ EnvRead Ω π' r := by
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hQ hr =>
          subst hQ; subst hr
          exact Or.inl ⟨rfl, rfl⟩
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldFst hv _ _ => simp at hv
      | fieldSnd hv _ _ => simp at hv
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact Or.inr ⟨⟨i, Q⟩, rfl, h⟩

theorem SharedSubtypeVT.trans {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (h : SharedSubtypeVT Γ v τ) (h' : BC.SharedSubtype Γ τ τ') :
    SharedSubtypeVT Γ v τ' := by
  obtain ⟨σ, hto, hsub⟩ := h
  exact ⟨σ, hto, BC.SharedSubtype.trans hsub h'⟩

theorem wf_consAnon_shrBorrow_existing {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hal : Value.AllLive Γ (.shrBorrow ℓ P α τ))
    (hmatch : ∃ (π_l : BC.Path) (β : Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ α β ∧ Read v_l (P.map projToPathElem) v' ∧ SharedSubtypeVT Γ v' τ) :
    Env.WellFormed Γ (Env.consAnon (.shrBorrow ℓ P α τ) Ω) := by
  refine
    { lftWf := hwf.lftWf
      bindingsWt := ?_
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat := ?_
      allLive := ?_
      mlUnique := ?_
      mbUnique := ?_
      sbToSl := ?_ }
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact WellTyped.shrBorrow rfl
    · exact hwf.bindingsWt q hq
  · intro π_l k β σ hread
    rcases consAnon_shrBorrow_read hread with ⟨_, hv⟩ | ⟨π, hπ, hr⟩
    · simp at hv
    · subst hπ
      obtain ⟨π_b, γ, τ_p, v_cur, τ_c, hEb, hto, hd, hrel⟩ := hwf.mlToMb hr
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩, γ, τ_p, v_cur, τ_c,
        (consAnon_envRead_succ (v := .shrBorrow ℓ P α τ)).mpr hEb,
        hto, (Path.disjoint_succ).mpr hd, hrel⟩
  · intro π_b k β τ_p v_cur hread
    rcases consAnon_shrBorrow_read hread with ⟨_, hv⟩ | ⟨π, hπ, hr⟩
    · simp at hv
    · subst hπ
      obtain ⟨π_l, γ, σ, τ_c, hEl, hto, hd, hrel⟩ := hwf.mbToMl hr
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, γ, σ, τ_c,
        (consAnon_envRead_succ (v := .shrBorrow ℓ P α τ)).mpr hEl,
        hto, (Path.disjoint_succ).mpr hd, hrel⟩
  · intro π k β τ_p v_cur hread
    rcases consAnon_shrBorrow_read hread with ⟨_, hv⟩ | ⟨π', hπ, hr⟩
    · simp at hv
    · exact hwf.borrowPromiseCompat hr
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hal
    · exact hwf.allLive q hq
  · intro π π' k β β' σ σ' hr hr'
    rcases consAnon_shrBorrow_read hr with ⟨_, hv⟩ | ⟨ρ, hρ, hread⟩
    · simp at hv
    · rcases consAnon_shrBorrow_read hr' with ⟨_, hv⟩ | ⟨ρ', hρ', hread'⟩
      · simp at hv
      · subst hρ; subst hρ'
        have heq := hwf.mlUnique hread hread'
        subst heq
        rfl
  · intro π π' k β β' τ_p τ_p' v v' hr hr'
    rcases consAnon_shrBorrow_read hr with ⟨_, hv⟩ | ⟨ρ, hρ, hread⟩
    · simp at hv
    · rcases consAnon_shrBorrow_read hr' with ⟨_, hv⟩ | ⟨ρ', hρ', hread'⟩
      · simp at hv
      · subst hρ; subst hρ'
        have heq := hwf.mbUnique hread hread'
        subst heq
        rfl
  · intro π_b k Q β σ hread
    rcases consAnon_shrBorrow_read hread with ⟨hπ, hv⟩ | ⟨ρ, hρ, hr⟩
    · subst hπ
      injection hv with hk hQ hβ hσ
      subst hk; subst hQ; subst hβ; subst hσ
      obtain ⟨π_l, γ, v_l, v', hEl, hle, hrv, hsub⟩ := hmatch
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, γ, v_l, v',
        (consAnon_envRead_succ (v := .shrBorrow k Q β σ)).mpr hEl,
        by simp [BC.Path.Disjoint, BC.Path.IsPrefix],
        hle, hrv, hsub⟩
    · subst hρ
      obtain ⟨π_l, γ, v_l, v', hEl, hd, hle, hrv, hsub⟩ := hwf.sbToSl hr
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, γ, v_l, v',
        (consAnon_envRead_succ (v := .shrBorrow ℓ P α τ)).mpr hEl,
        (Path.disjoint_succ).mpr hd, hle, hrv, hsub⟩

inductive Value.CopyShape : Value → Prop where
  | lit : ∀ {lv : Literal}, CopyShape (.lit lv)
  | shrBorrow : ∀ {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      CopyShape (.shrBorrow ℓ P α τ)
  | pair : ∀ {v₁ v₂ : Value}, CopyShape v₁ → CopyShape v₂ → CopyShape (.pair v₁ v₂)

def Value.SharedBorrowLinked (Γ : LftCtx) (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α τ) →
    ∃ (π_l : BC.Path) (β : Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ α β ∧ Read v_l (P.map projToPathElem) v' ∧ SharedSubtypeVT Γ v' τ

theorem Value.SharedBorrowLinked.consAnon {Γ : LftCtx} {Ω : Env} {v v₀ : Value}
    (h : v.SharedBorrowLinked Γ Ω) :
    v.SharedBorrowLinked Γ (Env.consAnon v₀ Ω) := by
  intro Q ℓ P α τ hread
  obtain ⟨π_l, β, v_l, v', hEl, hle, hrv, hsub⟩ := h hread
  exact ⟨⟨π_l.pos + 1, π_l.projs⟩, β, v_l, v',
    (consAnon_envRead_succ (v := v₀)).mpr hEl, hle, hrv, hsub⟩

theorem WellTyped.pair_inv {Γ : LftCtx} {v₁ v₂ : Value}
    (h : WellTyped Γ (.pair v₁ v₂)) : WellTyped Γ v₁ ∧ WellTyped Γ v₂ := by
  cases h <;> simp_all

theorem wf_consAnon_copyShape {Γ : LftCtx} {Ω : Env} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hshape : v.CopyShape)
    (hlinked : v.SharedBorrowLinked Γ Ω)
    (hwt : WellTyped Γ v) (hal : Value.AllLive Γ v) :
    Env.WellFormed Γ (Env.consAnon v Ω) := by
  induction hshape generalizing Ω with
  | lit =>
      exact wf_consAnon_loanFree hwf rfl hwt hal
  | shrBorrow =>
      apply wf_consAnon_shrBorrow_existing hwf hal
      exact hlinked (Read.base rfl rfl)
  | @pair v₁ v₂ hs₁ hs₂ ih₁ ih₂ =>
      obtain ⟨hwt₁, hwt₂⟩ := hwt.pair_inv
      have hal₁ := hal.1
      have hal₂ := hal.2
      have hlinked₁ : v₁.SharedBorrowLinked Γ Ω := by
        intro Q ℓ P α τ hread
        exact hlinked (Read.fieldFst rfl rfl hread)
      have hwf₁ := ih₁ hwf hlinked₁ hwt₁ hal₁
      have hlinked₂ : v₂.SharedBorrowLinked Γ (Env.consAnon v₁ Ω) := by
        apply Value.SharedBorrowLinked.consAnon
        intro Q ℓ P α τ hread
        exact hlinked (Read.fieldSnd rfl rfl hread)
      have hwf₂ := ih₂ hwf₁ hlinked₂ hwt₂ hal₂
      exact wf_pair_of_stack hwf₂

theorem Value.SharedBorrowLinked.shrBorrow_of_read {Γ : LftCtx} {Ω : Env}
    {ρ : BC.Path} {ℓ : LoanId} {P : Projs} {α β : Lifetime} {τ τ_b : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hread : EnvRead Ω ρ (.shrBorrow ℓ P α τ))
    (hle : BC.LftLe Γ β α) (hsub : BC.SharedSubtype Γ τ τ_b) :
    Value.SharedBorrowLinked Γ Ω (.shrBorrow ℓ P β τ_b) := by
  intro Q k R γ σ hr
  cases hr with
  | base hQ hv =>
      subst hQ
      injection hv with hk hR hγ hσ
      subst hk; subst hR; subst hγ; subst hσ
      obtain ⟨π_l, δ, v_l, v', hEl, hd, hle', hrv, hsub'⟩ := hwf.sbToSl hread
      exact ⟨π_l, δ, v_l, v', hEl, BC.LftLe.trans hle hle', hrv,
        SharedSubtypeVT.trans hsub' hsub⟩
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem hasType_shrBorrow_exact {Γ : LftCtx} {v : Value} {β : Lifetime} {τ_b : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (h : HasType Γ v (.shrBorrow β τ_b)) :
    ∃ ℓ P α τ, v = .shrBorrow ℓ P α τ ∧
      BC.LftGe Γ α β ∧ BC.SharedSubtype Γ τ τ_b := by
  obtain ⟨σ, hto, hsub⟩ := h
  cases hsub with
  | refl heq =>
      subst heq
      obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto
      exact ⟨ℓ, P, β, τ_b, hv, BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  | shrBorrow hσ htarget hle hss =>
      injection htarget with hβ hτ
      subst hβ; subst hτ; subst hσ
      obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto
      exact ⟨ℓ, P, _, _, hv, hle, hss⟩
  | mutLoanDeadLeft hσ _ hdead _ =>
      subst hσ
      rcases toBC_mutLoan_inv hto with ⟨_, hv⟩ | ⟨_, hv⟩
      · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
      · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
  | shrLoanDeadLeft hσ _ hdead _ =>
      subst hσ
      obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv hto
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf hdead)
  | mutBorrow _ htarget _ _ _ => simp at htarget
  | mutLoan _ htarget _ _ => simp at htarget
  | shrLoan _ htarget _ _ => simp at htarget
  | box _ htarget _ => simp at htarget
  | pair _ htarget _ _ => simp at htarget
  | boxBot _ htarget _ _ => simp at htarget
  | pairBot _ htarget _ _ _ => simp at htarget
  | litBot _ htarget _ => simp at htarget
  | mutBorrowBot _ htarget _ _ _ => simp at htarget
  | shrBorrowBot _ htarget _ => simp at htarget
  | botBot _ htarget _ => simp at htarget
  | mutLoanRight _ htarget _ => simp at htarget
  | shrLoanRight _ htarget _ => simp at htarget

/-- Copy the actual LLBC^α value first, then explicitly retarget the copy to the exact BC result.
    The result contains only literals, pairs, and shared borrows, and every copied shared borrow
    remains linked to its original shared loan in `Ω`. -/
theorem copy_value_exact {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω ρ v) (hal : Value.AllLive Γ v)
    (hvalid : v.loanSet ⊆ Λ) (hty : HasType Γ v τ) (hcp : BC.Copy τ τ')
    (hal' : BCValueAllLive Γ τ') :
    ∃ v' v_c, Copy v v' ∧ Subtype Γ Λ v' v_c ∧ ToBC v_c τ' ∧
      v_c.NoVml ∧ WellTyped Γ v_c ∧ Value.AllLive Γ v_c ∧
      v_c.CopyShape ∧ v_c.SharedBorrowLinked Γ Ω := by
  induction hcp generalizing Λ v ρ with
  | lit he he' =>
      subst he; subst he'
      obtain ⟨lv, hv, hty_lit⟩ := canonical_forms_lit hwf.lftWf hal hty
      subst v
      exact ⟨.lit lv, .lit lv, Copy.lit rfl rfl, Subtype.refl rfl,
        ToBC.lit rfl (by simpa [BC.Literal.Val.toType] using hty_lit.symm), Value.NoVml.lit,
        WellTyped.lit rfl, trivial, .lit, by
          intro Q k P α τ hr
          cases hr <;> simp_all⟩
  | @shrBorrow source target β τ_b he he' =>
      subst he; subst he'
      obtain ⟨ℓ, P, α, τ, hv, hle, hss⟩ :=
        hasType_shrBorrow_exact hwf.lftWf hal hty
      subst hv
      exact ⟨.shrBorrow ℓ P α τ, .shrBorrow ℓ P β τ_b,
        Copy.shrBorrow rfl rfl, Subtype.shrBorrow rfl rfl hle hss,
        ToBC.shrBorrow rfl rfl, Value.NoVml.shrBorrow, WellTyped.shrBorrow rfl, hal',
        .shrBorrow, Value.SharedBorrowLinked.shrBorrow_of_read hwf hread hle hss⟩
  | pair he he' hcp₁ hcp₂ ih₁ ih₂ =>
      subst he; subst he'
      obtain ⟨v₁, v₂, hv, hty₁, hty₂, hal₁, hal₂⟩ :=
        hasType_pair_inv hwf.lftWf hal hty
      subst hv
      have hread₁ : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [.fst]⟩ v₁ :=
        hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))
      have hread₂ : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [.snd]⟩ v₂ :=
        hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro ℓ hmem
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hmem))
      have hvalid₂ : v₂.loanSet ⊆ Λ := by
        intro ℓ hmem
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))
      obtain ⟨v₁', v_c₁, hcopy₁, hsub₁, hto₁, hnv₁, hwt₁, halc₁, hshape₁, hlink₁⟩ :=
        ih₁ hread₁ hal₁ hvalid₁ hty₁ hal'.1
      have hvalid₂' : v₂.loanSet ⊆ Λ ∪ v_c₁.loanSet :=
        Finset.Subset.trans hvalid₂ Finset.subset_union_left
      obtain ⟨v₂', v_c₂, hcopy₂, hsub₂, hto₂, hnv₂, hwt₂, halc₂, hshape₂, hlink₂⟩ :=
        ih₂ hread₂ hal₂ hvalid₂' hty₂ hal'.2
      exact ⟨.pair v₁' v₂', .pair v_c₁ v_c₂,
        Copy.pair rfl rfl hcopy₁ hcopy₂, Subtype.pair rfl rfl hsub₁ hsub₂,
        ToBC.pair rfl rfl hto₁ hto₂, hnv₁.pair hnv₂,
        WellTyped.pair rfl hwt₁ hwt₂, ⟨halc₁, halc₂⟩, .pair hshape₁ hshape₂, by
          intro Q k P α τ hr
          cases hr with
          | base _ hv => simp at hv
          | fieldFst hv _ hrd =>
              injection hv with e₁ e₂
              subst e₁; subst e₂
              exact hlink₁ hrd
          | fieldSnd hv _ hrd =>
              injection hv with e₁ e₂
              subst e₁; subst e₂
              exact hlink₂ hrd
          | derefBox hv _ _ => simp at hv
          | derefMutBorrow hv _ _ => simp at hv
          | virtualMutLoan hv _ _ => simp at hv
          | bot hv _ _ => simp at hv
          | shrLoan hv _ _ => simp at hv⟩
  | shrLoan he hcp_inner ih =>
      subst he
      obtain ⟨σ, hto, hsub⟩ := hty
      rcases subtype_shrLoan_right_inv hsub with
        ⟨α, τ₀, hσ, hs⟩ | hresid | ⟨α, τ₀, hml, hdead⟩ | ⟨α, τ₀, hsl, hdead⟩
      · subst hσ
        obtain ⟨ℓ, v_inner, hv, hto_inner⟩ := toBC_shrLoan_inv hto
        subst hv
        have hreadInner : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [.loan]⟩ v_inner :=
          hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hvalidInner : v_inner.loanSet ⊆ Λ := by
          intro k hmem
          exact hvalid (by rw [Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
        obtain ⟨v', v_c, hcopy, hsub, hto, hnv, hwt, halc, hshape, hlink⟩ :=
          ih hreadInner hal.2 hvalidInner ⟨τ₀, hto_inner, hs⟩ hal'
        exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto, hnv, hwt, halc,
          hshape, hlink⟩
      · obtain ⟨v', v_c, hcopy, hsub, hto, hnv, hwt, halc, hshape, hlink⟩ :=
          ih hread hal hvalid ⟨σ, hto, hresid⟩ hal'
        exact ⟨v', v_c, hcopy, hsub, hto, hnv, hwt, halc, hshape, hlink⟩
      · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
        · subst hv; exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
        · subst hv; exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
      · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto)
        subst hv
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)

theorem EnvRead.loanSet_subset {Ω : Env} {ρ : BC.Path} {v : Value}
    (h : EnvRead Ω ρ v) : v.loanSet ⊆ Ω.loanSet := by
  intro ℓ hmem
  have hmem' : ℓ ∈ v.loans := by
    simpa [Value.loanSet] using hmem
  cases h with
  | base hlook hread =>
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hlook
      have hroot : ℓ ∈ pr.2.loans := by
        rw [hpr2]
        exact Read.loans_subset hread ℓ hmem'
      have henv : ℓ ∈ Ω.loans :=
        List.mem_flatMap.mpr ⟨pr, List.mem_of_getElem? hpr, hroot⟩
      simpa [Env.loanSet] using henv

theorem opCopy_exact {Γ : LftCtx} {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    ExactOpSim Γ Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨hwf, hvml, hanon⟩ := hinv
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v, π', hpl, hty, hal⟩ := access_sim_immut_exactEnv hwf hacc
  obtain ⟨ρ, hread⟩ := hpl.envRead
  have halτ := exactAccess_allLive hwf hacc
  have halτ' := bcCopy_allLive hcp halτ
  obtain ⟨v', v_c, hcopy, hsub, hto, hnv, hwt, halc, hshape, hlinked⟩ :=
    copy_value_exact hwf hread hal hread.loanSet_subset hty hcp halτ'
  refine ⟨Ω, v_c, EvalOp.copy rfl hpl hcopy hsub rfl, ?_, rfl, hto⟩
  refine ⟨?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_copyShape hwf hshape hlinked hwt halc
  · change Env.VmlTyped Γ (Env.consAnon v_c Ω)
    change Env.VmlTyped Γ Ω at hvml
    intro ρ α w σ hread'
    exact (@Env.VmlTyped.consAnon_noVml Γ Ω v_c hvml hnv) hread'

end BorrowCheck.LLBCA
