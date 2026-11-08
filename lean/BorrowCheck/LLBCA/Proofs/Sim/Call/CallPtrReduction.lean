module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

/-!
# The BC side of the reduction of `Eval-CallPtr` to `Eval-Call`

`Eval-CallPtr-Body-Return` runs the callee in `Γ₀ = Γ.freshBelow γ`, with the `∅`
lifetimes of the instantiation of the function pointer replaced by `γ`. This file
collects the BC facts which carry the premises of BC `Eval-CallPtr` in `Γ` over to
the premises of BC `Eval-Call` in `Γ₀`.

Since function pointers bind their lifetimes (higher-ranked function pointers),
only the generic facts remain here; the `∅ ↦ γ` instantiation lemmas for the
signature and for the move/forget clauses were removed with the reduction itself
(TODO(HR), see `callPtr_frozen_induction_step`).
-/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.LLBCA.FrozenForget

/-- Ending nothing but the lifetimes dead in `Γ` sends `Γ` into `Γ.freshBelow γ`. -/
theorem freshBelow_morphism {Γ : BC.LftCtx} {γ : Lifetime} :
    LftMorphism (killOptFree Γ) Γ (Γ.freshBelow γ) := by
  have hdead : ∀ {α}, BC.LftDead Γ α →
      BC.LftDead (Γ.freshBelow γ) (killOptFree Γ α) := by
    intro α hd
    rw [killOptFree, if_pos hd]
    exact .empty
  have hle : ∀ {α β}, BC.LftLe Γ α β →
      BC.LftDead Γ α ∨ BC.LftLe (Γ.freshBelow γ) α β := by
    intro α β h
    induction h with
    | refl he => exact Or.inr (.refl he)
    | assum hc => exact Or.inr (.assum (Finset.mem_union_left _ hc))
    | trans h₁ _ ih₁ ih₂ =>
        rcases ih₁ with hd | h₁'
        · exact Or.inl hd
        · rcases ih₂ with hd | h₂'
          · exact Or.inl (hd.leDead h₁)
          · exact Or.inr (.trans h₁' h₂')
    | deadLe hd => exact Or.inl hd
  refine ⟨ite_self none, ?_, hdead⟩
  intro α β h
  by_cases hα : BC.LftDead Γ α
  · exact .deadLe (hdead hα)
  · have hβ : ¬ BC.LftDead Γ β := fun hd => hα (hd.leDead h)
    rcases hle h with hd | h'
    · exact absurd hd hα
    · rw [killOptFree, killOptFree, if_neg hα, if_neg hβ]
      exact h'

/-- Valid lifetimes are fixed by ending the lifetimes dead in `Γ`. -/
theorem allValid_killRel {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ) : BC.KillRel Γ τ τ :=
  BC.KillRel.of_allLive h

/-- Subtyping between types valid in `Γ` carries over to `Γ.freshBelow γ`. -/
theorem Subtype.freshBelow {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {γ : Lifetime} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ ∅ a b) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hva : a.AllValidLifetimes Γ) (hvb : b.AllValidLifetimes Γ) :
    BC.Subtype D Δ (Γ.freshBelow γ) ∅ a b := by
  simpa only [Finset.image_empty] using
    subtype_morphism hD h _ freshBelow_morphism hwa hwb hwa hwb
      (allValid_killRel hva) (allValid_killRel hvb)

/-- Forgettability of a type valid in `Γ` carries over to `Γ.freshBelow γ`. -/
theorem Forgettable.freshBelow {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {γ : Lifetime} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hv : τ.AllValidLifetimes Γ) :
    BC.Forgettable D Δ (Γ.freshBelow γ) ∅ inside τ := by
  simpa only [Finset.image_empty] using
    forgettable_morphism hD h _ freshBelow_morphism hw hw (allValid_killRel hv)

/-- Reading a valid value gives a valid value. -/
theorem read_allValid {Γ : BC.LftCtx} {τ τ' : BC.Value} {Pi : BC.PathElems}
    (h : BC.Read τ Pi τ') : τ.AllValidLifetimes Γ → τ'.AllValidLifetimes Γ := by
  induction h with
  | base hp he => subst he; exact id
  | derefBox hv hp hs ih => subst hv; simpa only [BC.Value.AllValidLifetimes_box] using ih
  | derefMutBorrow hv hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hw
      exact ih hw.2.2
  | derefShrBorrow hv hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hw
      exact ih hw.2
  | mutLoan hv hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_mutLoan] at hw
      exact ih hw.2
  | shrLoan hv hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_shrLoan] at hw
      exact ih hw.2
  | resLoan hv hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_resLoan] at hw
      exact ih hw.2.2.2.1
  | fieldTuple hv hg hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_tuple] at hw
      exact ih (hw _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes_cons] at hw
      exact ih (hw _ (List.mem_of_getElem? hg))

/-- A value accessed in a valid environment is valid. -/
theorem envAccess_allValid {Γ Γ' : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : BC.Path} (hΩ : BC.Env.AllValidLifetimes Γ Ω)
    (h : BC.EnvAccess Γ' Ω p k τ π) : τ.AllValidLifetimes Γ := by
  cases envAccess_read h with
  | @base τ₀ hl hr =>
      apply read_allValid hr
      cases hg : Ω.bindings[π.pos]? with
      | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at hl
      | some q =>
          have he : q.2 = τ₀ := by
            simpa only [BC.Env.lookup, hg, Option.map_some, Option.some.injEq] using hl
          exact he ▸ hΩ q (List.mem_of_getElem? hg)



/-- A copy of a valid value is valid. -/
theorem copy_allValid {Γ : BC.LftCtx} {Δ : BC.TyVarCtx} {τ τ' : BC.Value}
    (h : BC.Copy D Δ τ τ') : τ.AllValidLifetimes Γ → τ'.AllValidLifetimes Γ := by
  induction h with
  | lit hv hv' | var hv hv' _ | shrBorrow hv hv' | symbolic hv hv' | fnPtr hv hv' =>
      subst hv hv'
      exact id
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hw
      rw [BC.Value.AllValidLifetimes_tuple] at hw ⊢
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hw _ (List.getElem_mem _))
  | shrLoan hv _ ih =>
      subst hv
      intro hw
      exact ih (BC.Value.AllValidLifetimes_shrLoan.mp hw).2
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      intro hw
      have hw_u := BC.Value.AllValidLifetimes_ifThenElse.mp hw
      exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨ih₀ hw_u.1, ih₁ hw_u.2⟩
  | adt hv hv' _ _ _ _ =>
      subst hv hv'
      exact id
  | cons hv hv' hlen _ ih =>
      subst hv hv'
      intro hw
      rw [BC.Value.AllValidLifetimes_cons] at hw ⊢
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hw _ (List.getElem_mem _))

/-- An operand evaluated in a valid environment has a valid value. -/
theorem evalOp_value_allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {Ω : BC.Env} {op : BC.Operand} {τ : BC.Value} {Ω' : BC.Env},
      BC.EvalOp D Δ Γ Ω op τ Ω' → BC.Env.AllValidLifetimes Γ Ω →
        τ.AllValidLifetimes Γ := by
  intro Ω op τ Ω' h
  induction h with
  | move hop hacc hm hw =>
      intro hΩ
      exact envAccess_allValid hΩ hacc
  | copy hop hacc hc hΩ' =>
      intro hΩ
      exact copy_allValid hc (envAccess_allValid hΩ hacc)
  | lit hop hτ hΩ' =>
      intro _
      subst hτ
      exact BC.Value.AllValidLifetimes_lit.mpr trivial
  | literalValue hop hτ hΩ' =>
      intro _
      subst hτ
      simp
  | tuple hop hτ henvs h0 hlast htypes hsteps ih =>
      intro hΩ
      rename_i Ωs
      subst hτ
      have hvalid : ∀ i (hi : i < Ωs.length), BC.Env.AllValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (BC.EvalOp.freshBelow (γ := ⟨""⟩) (hsteps i (by omega))
              (ihi (by omega))).2
      rw [BC.Value.AllValidLifetimes_tuple]
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hvalid i (by omega))
  | cons hop hτ hdecl hn hlτ hwτ henvs h0 hlast htypes hsteps hf hlenf hcompat ih =>
      intro hΩ
      rename_i Ωs _
      subst hτ
      have hvalid : ∀ i (hi : i < Ωs.length), BC.Env.AllValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (BC.EvalOp.freshBelow (γ := ⟨""⟩) (hsteps i (by omega))
              (ihi (by omega))).2
      rw [BC.Value.AllValidLifetimes_cons]
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hvalid i (by omega))

/-- An rvalue evaluated in a valid environment has a valid value. -/
theorem evalRv_value_allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω' : BC.Env}
    (hD : D.WellFormed) (h : BC.EvalRv D Δ Γ Ω rv τ Ω') (hΩ : BC.Env.AllValidLifetimes Γ Ω) :
    τ.AllValidLifetimes Γ := by
  cases h with
  | op hrv hop => exact evalOp_value_allValid hop hΩ
  | mutBorrow hrv hacc hcompat hp hβ hge hw hτ =>
      subst hτ
      exact .mutBorrow (α := some _) rfl hβ hp (envAccess_allValid hΩ hacc)
  | resBorrow hrv hτ hacc hα hβ hle hcp hcf hp hf hw =>
      subst hτ
      exact .resBorrow (α := some _) (β := some _) rfl hα hβ hp hf
  | shrBorrowFresh hrv hacc hβ hge ha hw hτ =>
      subst hτ
      exact .shrBorrow (α := some _) rfl hβ ha
  | shrBorrowBorrow hrv hacc hβ hge hacc' ha hτ hΩ' =>
      subst hτ
      exact .shrBorrow (α := some _) rfl hβ ha
  | shrBorrowLoan hrv hacc hβ hge hacc' ha hτ hΩ' =>
      subst hτ
      exact .shrBorrow (α := some _) rfl hβ ha
  | boolNot hrv hop hτ | binOpCmp hrv hop₁ hop₂ hτ | binOpBoolCmp hrv hop₁ hop₂ hτ
  | binOpBoolBit hrv hop₁ hop₂ hτ =>
      subst hτ
      exact .lit rfl
  | binOpArith hrv hop₁ hop₂ hτ | intNot hrv hop hτ | intNeg hrv hop hsigned hτ
  | binOpBit hrv hop₁ hop₂ hτ | binOpShift hrv hop₁ hop₂ hτ | intCast hrv hop hτ
  | boolCast hrv hop hτ =>
      subst hτ
      exact .lit rfl
  | new hrv hop hτ =>
      subst hτ
      exact .box rfl (evalOp_value_allValid hop hΩ)
  | fnPtr hrv hf hlenα hlenτ hfresh hsig hfn hlive hΓ' hτs hwτs hmove hcopy hforget hsym hτ hΩ' =>
      rw [hτ, hsig, hf.fnSig_eq]
      refine _root_.BorrowCheck.BC.FunDecl.sig_allValid hD hf ?_ ?_ (fun τ hτ => (hτs τ hτ).allValid)
        (fun τ hτ => (hwτs τ hτ).closed)
      · have h := hfresh.mono (Finset.subset_union_left.trans Finset.subset_union_left)
        exact ⟨rfl, h.2.1, h.2.2⟩
      · intro κ hκ
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hκ
        exact (hlive α hα).liveOpt

/-- Writing along a path does not depend on the written value. -/
theorem write_exists {v a b o : BC.Value} {P : BC.PathElems} (h : BC.Write v P a o) :
    ∃ o', BC.Write v P b o' := by
  induction h with
  | base hp _ => exact ⟨b, .base hp rfl⟩
  | derefBox hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefBox hv hp rfl h'⟩
  | derefMutBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefMutBorrow hv hp rfl h'⟩
  | mutLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .mutLoan hv hp rfl h'⟩
  | derefShrBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefShrBorrow hv hp rfl h'⟩
  | shrLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .shrLoan hv hp rfl h'⟩
  | resLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .resLoan hv hp rfl h'⟩
  | fieldTuple hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldTuple hv hg hp rfl h'⟩
  | fieldCons hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldCons hv hg hp rfl h'⟩

/-- Writing at an environment path does not depend on the written value. -/
theorem envWrite_exists {Ω Ω' : BC.Env} {π : BC.Path} {a : BC.Value} (b : BC.Value)
    (h : BC.EnvWrite Ω π a Ω') : ∃ Ω'', BC.EnvWrite Ω π b Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o', h'⟩ := write_exists (b := b) hw
      exact ⟨_, .base hl h' rfl⟩

/-- Writing related values at the same path gives related values. -/
theorem write_subtype_congr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {a b : BC.Value}
    (hab : ∀ Α, BC.Subtype D Δ Γ Α a b) :
    ∀ {v o o' : BC.Value} {P : BC.PathElems}, BC.Write v P a o → BC.Write v P b o' →
      o.WellFormed D Δ → ∀ Α, BC.Subtype D Δ Γ Α o o' := by
  intro v o o' P hw₁ hw₂
  induction hw₁ generalizing o' with
  | base hp ho =>
      subst hp ho
      cases hw₂ with
      | base _ ho' =>
          subst ho'
          intro _ Α
          exact hab Α
      | derefBox _ hp' _ _ | derefMutBorrow _ hp' _ _ | mutLoan _ hp' _ _
      | derefShrBorrow _ hp' _ _ | shrLoan _ hp' _ _ | resLoan _ hp' _ _
      | fieldTuple _ _ hp' _ _ | fieldCons _ _ hp' _ _ => cases hp'
  | derefBox hv hp ho hinner ih =>
      cases hw₂ with
      | derefBox hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hτ
            injection hp' with _ hPi
            subst hτ hPi ho'
            intro hwo Α
            exact .box rfl rfl (ih hab hinner' (BC.Value.WellFormed.box_iff.mp hwo) Α)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | derefMutBorrow hv hp ho hinner ih =>
      cases hw₂ with
      | derefMutBorrow hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτp hτc
            rw [BC.LftVar.monadLift_inj] at hα
            injection hp' with _ hPi
            subst hα hτp hτc hPi ho'
            intro hwo Α
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (ih hab hinner' (BC.Value.WellFormed.mutBorrow_iff.mp hwo).2.2.1 _)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | mutLoan hv hp ho hinner ih =>
      cases hw₂ with
      | mutLoan hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτ
            rw [BC.LftVar.monadLift_inj] at hα
            injection hp' with _ hPi
            subst hα hτ hPi ho'
            intro hwo Α
            exact .mutLoan rfl rfl (.refl rfl)
              (ih hab hinner' (BC.Value.WellFormed.mutLoan_iff.mp hwo).1 Α)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | derefShrBorrow hv hp ho hinner ih =>
      cases hw₂ with
      | derefShrBorrow hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτ
            rw [BC.LftVar.monadLift_inj] at hα
            injection hp' with _ hPi
            subst hα hτ hPi ho'
            intro hwo Α
            have hwi := (BC.Value.WellFormed.shrBorrow_iff.mp hwo).1
            exact .shrBorrow rfl rfl (.refl rfl) ((ih hab hinner' hwi ∅).toSharedRec)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | shrLoan hv hp ho hinner ih =>
      cases hw₂ with
      | shrLoan hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτ
            rw [BC.LftVar.monadLift_inj] at hα
            injection hp' with _ hPi
            subst hα hτ hPi ho'
            intro hwo Α
            exact .shrLoan rfl rfl (.refl rfl)
              (ih hab hinner' (BC.Value.WellFormed.shrLoan_iff.mp hwo).1 _)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | resLoan hv hp ho hinner ih =>
      cases hw₂ with
      | resLoan hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτp hτc hβ hτf
            rw [BC.LftVar.monadLift_inj] at hα hβ
            injection hp' with _ hPi
            subst hα hτp hτc hβ hτf hPi ho'
            intro hwo Α
            exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
              (ih hab hinner' (BC.Value.WellFormed.resLoan_iff.mp hwo).2.2.2.1 _) (.refl rfl)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hg hp ho hinner ih =>
      cases hw₂ with
      | fieldTuple hv' hg' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hτs
            injection hp' with hi hPi
            injection hi with hi
            subst hτs hi hPi ho'
            rw [hg] at hg'
            injection hg' with hτ
            subst hτ
            intro hwo Α
            have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hg).1
            refine .tuple rfl rfl (by simp) (fun j hj => ?_)
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              rw [BC.Value.WellFormed.tuple_iff] at hwo
              exact ih hab hinner' (hwo _ (List.getElem_mem (by simpa using hj))
                |> (by simpa only [List.getElem_set_self] using ·)) Α
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact .refl rfl
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | @fieldCons _ _ _ _ _ _ _ _ _ i _ _ hv hg hp ho hinner ih =>
      cases hw₂ with
      | fieldCons hv' hg' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hT hn hτs hυs
            injection hp' with hi hPi
            injection hi with hi
            subst hT hn hτs hυs hi hPi ho'
            rw [hg] at hg'
            injection hg' with hτ
            subst hτ
            intro hwo Α
            refine .cons rfl rfl rfl (fun j _ => .refl rfl)
              (by simp) (fun j hj => ?_)
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              rw [BC.Value.WellFormed.cons_iff] at hwo
              exact ih hab hinner' (hwo.2.2 _ (List.getElem_mem (by simpa using hj))
                |> (by simpa only [List.getElem_set_self] using ·)) Α
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact .refl rfl
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _ =>
          subst hv
          cases hv'

/-- Writing related values at the same environment path gives related
    environments. -/
theorem envWrite_subtype_congr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {a b : BC.Value} {E Ω₁ Ω₂ : BC.Env} {π : BC.Path}
    (hab : ∀ Α, BC.Subtype D Δ Γ Α a b)
    (h₁ : BC.EnvWrite E π a Ω₁) (h₂ : BC.EnvWrite E π b Ω₂)
    (hw : ∀ q ∈ Ω₁.bindings, q.2.WellFormed D Δ) :
    BC.EnvSubtype D Δ Γ Ω₁ Ω₂ := by
  cases h₁ with
  | @base root o hl hw₁ he₁ =>
      cases h₂ with
      | @base root' o' hl' hw₂ he₂ =>
          rw [hl] at hl'
          injection hl' with hroot
          subst hroot he₁ he₂
          cases hg : E.bindings[π.pos]? with
          | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at hl
          | some q =>
              obtain ⟨x, υ⟩ := q
              have hwo : o.WellFormed D Δ := by
                apply hw (x, o)
                simp only [BC.Env.update, hg]
                exact List.mem_set (List.getElem?_eq_some_iff.mp hg).1 _
              have hsub := write_subtype_congr hab hw₁ hw₂ hwo ∅
              simp only [BC.EnvSubtype, BC.Env.update, hg]
              have hlt : π.pos < E.bindings.length := (List.getElem?_eq_some_iff.mp hg).1
              apply List.forall₂_iff_get.mpr
              refine ⟨by simp, fun i h₁ h₂ => ?_⟩
              by_cases hi : i = π.pos
              · subst hi
                simp only [List.get_eq_getElem, List.getElem_set_self]
                exact ⟨trivial, hsub⟩
              · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hi)]
                exact ⟨trivial, .refl rfl⟩

