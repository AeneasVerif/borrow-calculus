module

public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bc_forgettable_mutLoan_dead {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α false (.mutLoan α τ)) : BC.LftDead Γ α := by
  cases h with
  | resLoan he | resBorrow he => cases he
  | mutLoan he hf hd =>
      cases he
      rcases hd with hfalse | hdead
      · cases hfalse
      · exact hdead
  | var he | lit he | tuple he | mutBorrow he | shrBorrow he | shrLoan he
  | box he | adt he | cons he | struct he | bot he | symbolic he | ifThenElse he => cases he

/-- A well-formed, live, cycle-closed forgettable value can be overwritten. -/
theorem Forgettable.overwritable_of_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {v : Value} {π : Path} {allowDead : Bool}
    (hf : Forgettable D Δ Γ ∅ false v)
    (hEnv : Env.WellFormedAndLive D Δ Γ Ω)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead)
    (hal : v.AllValidLifetimes Γ) (hc : v.ClosedCycles)
    (hr : EnvRead Ω π v) : Overwritable Ω v := by
  have hwf : v.WellFormed D Δ Γ ∅ true := hwf.to_allowDead
  have key : ∀ n, ∀ {v : Value} {π : Path}, sizeOf v < n →
      v.WellFormed D Δ Γ ∅ true → v.AllValidLifetimes Γ →
      v.ClosedCycles → EnvRead Ω π v →
      Forgettable D Δ Γ ∅ false v → Overwritable Ω v := by
    intro n
    induction n with
    | zero =>
        intro v π hsize
        omega
    | succ n ih =>
        intro v π hsize hwf hal hc hr hf
        cases hf with
        | resLoan hv hf ht hfuture =>
            subst hv
            exact (((bc_forgettable_mutLoan_dead hfuture).leDead hwf.2.1).not_live hal.2.2.1).elim
        | resBorrow hv hf =>
            subst hv
            exact .resBorrow rfl
        | cyclicResBorrow hv hf =>
            subst hv
            exact .cyclicResBorrow rfl
        | cyclicResLoan hv hf =>
            subst hv
            exact ((bc_forgettable_mutLoan_dead hf).not_live hal.2.1).elim
        | @activatedResLoan _ _ source inner α β p c f hv hf hi =>
            subst hv
            have hread : Read (.activatedResLoan α p c β f inner) _ inner :=
              .activatedResLoan rfl rfl (.base rfl rfl)
            exact .activatedResLoan rfl (ih (by simp at hsize; omega)
              hwf.2.2.1 hal.2.2.1 (hc.read_without_cycle hread (by simp)) (hr.append hread) hi)
        | @activatedResBorrow _ _ source inner α β p f hv hf hi =>
            subst hv
            have hread : Read (.activatedResBorrow α p β f inner) _ inner :=
              .activatedResBorrow rfl rfl (.base rfl rfl)
            exact .activatedResBorrow rfl (ih (by simp at hsize; omega)
              hwf.2.1 hal.2.2.1 (hc.read_without_cycle hread (by simp)) (hr.append hread) hi)
        | var hv htyvar =>
            rename_i v_inner name
            subst hv
            obtain ⟨τ, hlook, hwi, hty, hfreeze, hτ, hforget⟩ := hwf
            have hread : Read (.var name v_inner) _ v_inner :=
              .var rfl rfl (.base rfl rfl)
            have hinner := ih (by simp only [Value.var.sizeOf_spec] at hsize; omega)
              hwi hal (hc.read_without_cycle hread (by simp)) (hr.append hread)
              (hforget htyvar)
            exact .var rfl hinner
        | lit hv =>
            subst hv
            exact .lit rfl
        | symbolic hv =>
            subst hv
            exact .symbolic rfl
        | @ifThenElse _ _ source inner s b τ hv hi hτ =>
            subst hv
            have hread : Read (.ifThenElse s b inner τ) _ inner :=
              .ifThenElse rfl rfl (.base rfl rfl)
            exact .ifThenElse rfl (ih
              (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
              hwf.1 hal.1 (hc.read_without_cycle hread (by simp)) (hr.append hread) hi)
        | tuple hv hfields =>
            rename_i vs
            subst hv
            refine .tuple rfl ?_
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hread : Read (.tuple vs) _ vs[i] :=
              .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact ih (by simp only [Value.tuple.sizeOf_spec] at hsize; omega)
              (Values.WellFormed.get hwf i hi) (Values.AllValidLifetimes.get hal i hi)
              (hc.read_without_cycle hread (by simp)) (hr.append hread) (hfields i hi)
        | mutBorrow hv hsub hinner =>
            subst hv
            exact .mutBorrow rfl
        | deadMutBorrow hv hbc =>
            rename_i α τ_p τ_c ov
            subst hv
            cases ov with
            | none => exact .deadMutBorrowNone rfl
            | some v_inner =>
                obtain ⟨hcompat, hdead, hty, hforget, hwi, hτp, hτc⟩ := hwf
                have hread : Read (.deadMutBorrow α τ_p τ_c (some v_inner)) _ v_inner :=
                  .deadMutBorrow rfl rfl (.base rfl rfl)
                have hinner := ih (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwi hal.2.2.2 (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
                exact .deadMutBorrowSome rfl hinner
        | mutLoan hv hbc =>
            subst hv
            exact ((bc_forgettable_mutLoan_dead hbc).not_live hal.2.1).elim
        | cyclicMutLoan hv hbc =>
            subst hv
            obtain ⟨Q, β, τ_p, τ_c, v_c, hread, hpre⟩ := hc.1 (Read.base rfl rfl)
            have hlen := hpre.length_le
            simp at hlen
        | cyclicMutBorrow hv hsub hbc =>
            subst hv
            exact .cyclicMutBorrow rfl
        | virtualMutLoan hv hbc hinner =>
            subst hv
            exact ((bc_forgettable_mutLoan_dead hbc).not_live hal.2.1).elim
        | fakeMutLoan hv hdead hforget =>
            rename_i v_inner β
            subst hv
            have hread : Read (.fakeMutLoan β v_inner) _ v_inner :=
              .fakeMutLoan rfl rfl (.base rfl rfl)
            have hinner := ih (v := v_inner)
              (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
              hwf hal.2 (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
            exact .fakeMutLoan rfl hinner
        | shrLoan hv hguard hforget =>
            rename_i v_inner vis ℓ β
            subst hv
            have hdead : BC.LftDead Γ β := by
              cases vis with
              | true =>
                  rcases hguard rfl with hfalse | hdead | ⟨γ, hγ, hle⟩
                  · cases hfalse
                  · exact hdead
                  · simp at hγ
              | false =>
                  rcases hwf.1 rfl with hdead | ⟨γ, hγ, hle⟩
                  · exact hdead.2
                  · simp at hγ
            have hβ : β = none := by
              cases β with
              | none => rfl
              | some β => exact (hdead.not_live hal.1).elim
            have hreadEmpty : EnvRead Ω π (.shrLoan vis ℓ none v_inner) := by
              simpa only [hβ] using hr
            have hno : Ω.NoSharedBorrowFor ℓ := by
              intro π_b P α₀ τ₀ α τ hb
              exact hEnv.no_sharedBorrow_for_emptyLoan hreadEmpty hb
            have hwi : v_inner.WellFormed D Δ Γ ∅ true := by
              refine hwf.2.to_empty_alpha (fun γ hγ => ?_)
              cases vis with
              | true =>
                  rcases Finset.mem_insert.mp hγ with rfl | hγ
                  · exact hdead
                  · simp at hγ
              | false => simp at hγ
            have hread : Read (.shrLoan vis ℓ β v_inner) _ v_inner :=
              .shrLoan rfl rfl (.base rfl rfl)
            have hinner := ih (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
              hwi hal.2 (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
            exact .shrLoan rfl hno hinner
        | shrBorrow hv =>
            subst hv
            exact .shrBorrow rfl
        | deadShrBorrow hv =>
            rename_i α τ ov
            subst hv
            cases ov with
            | none => exact .deadShrBorrowNone rfl
            | some v_inner =>
                obtain ⟨hdead, hcompat, hforget, hwi, hτ⟩ := hwf
                have hread : Read (.deadShrBorrow α τ (some v_inner)) _ v_inner :=
                  .deadShrBorrow rfl rfl (.base rfl rfl)
                have hinner := ih (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwi hal.2.2 (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
                exact .deadShrBorrowSome rfl hinner
        | box hv => exact .box hv
        | adt hv hd hα hτ hn hlen hclause hfields =>
            rename_i Τ T_d n cons αs τs vs
            subst hv
            refine .adt rfl ?_
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hread : Read (.adt Τ n cons αs τs vs) _ vs[i] :=
              .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact ih (by simp only [Value.adt.sizeOf_spec] at hsize; omega)
              (Values.WellFormed.get hwf.2.1 i hi) (hal.read hread)
              (hc.read_without_cycle hread (by simp)) (hr.append hread) (hfields i hi)
        | bot hv =>
            rename_i ov τ
            subst hv
            cases ov with
            | none => exact .botNone rfl
            | some v_inner =>
                obtain ⟨hforget, hcompat, hwi, hτ⟩ := hwf
                have hread : Read (.bot (some v_inner) τ) _ v_inner :=
                  .bot rfl rfl (.base rfl rfl)
                have hinner := ih (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwi hal (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
                exact .botSome rfl hinner
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal hc hr hf

theorem Env.SimInvariant.overwritable_held_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {held : List Value}
    {p : BC.Place} {v : Value} {π : Path}
    (h : Env.SimInvariant D Δ Γ held Ω) (hp : Place Γ Ω p .mut v π)
    (hf : Forgettable D Δ Γ ∅ false v) :
    Overwritable (Env.consAnonList held Ω) v := by
  have hp' := place_mut_lift (held := held) hp
  have hwf := h.core.wellFormedAndLive
  obtain ⟨hw, ha⟩ := hwf.mutable_place_wf hp'
  exact hf.overwritable_of_wellFormed hwf hw ha (hp'.closedCycles h.closedCycles) (place_envRead hp')

theorem Env.SimInvariant.overwritable_box_payload
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {v : Value} {π : Path}
    (h : Env.SimInvariant D Δ Γ [] Ω) (hp : Place Γ Ω p .mut (.box v) π)
    (hf : Forgettable D Δ Γ ∅ false v) : Overwritable Ω v := by
  have hwf := h.core.wellFormedAndLive
  obtain ⟨hw, ha⟩ := hwf.mutable_place_wf hp
  have hr : Read (.box v) _ v := .derefBox rfl rfl (.base rfl rfl)
  have hc : Value.ClosedCycles (.box v) := hp.closedCycles h.closedCycles
  exact hf.overwritable_of_wellFormed hwf hw ha
    (hc.read_without_cycle hr (by simp)) ((place_envRead hp).append hr)

end BorrowCheck.LLBCA

end
