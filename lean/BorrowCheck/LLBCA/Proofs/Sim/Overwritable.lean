module

public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The hidden lifetimes of a value read in a binding are live in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Read.hiddenLive_of_binding {Γ : BC.LftCtx} {Ω : Env} {p : Binder × Value}
    (hp : p ∈ Ω.bindings) {P : PathElems} {r : Value} (hr : Read p.2 P r) :
    r.HiddenLive (Γ.extend Ω.hidden []) :=
  fun η hη => (BC.LftCtx.extend_nil_live Γ Ω.hidden η).2
    (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr.hidden_subset η hη⟩))

/-- A value read in a binding along a bottom-free path has hidden fold anchors
    (`hidden_wf`), hence dead ones in every context. -/
theorem Read.anchorsDead_of_binding {Γ Γ' : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : Binder × Value} (hp : p ∈ Ω.bindings) {P : PathElems} {r : Value} (hr : Read p.2 P r)
    (hP : PathElem.bot ∉ P) : r.AnchorsDead Γ' :=
  (hr.anchorsHidden hP (hhw.2.2.2 p.1 p.2 hp)).anchorsDead

/-- A value read in the environment along a bottom-free path has dead fold anchors in every
    context (`hidden_wf`). -/
theorem EnvRead.anchorsDead_of_hiddenWf {Γ Γ' : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hP : PathElem.bot ∉ π.projs) :
    v.AnchorsDead Γ' := by
  cases hr with
  | base hl hread =>
      obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hl
      exact Read.anchorsDead_of_binding hhw hm hread hP

/-- LLBCα forgettability with the hidden lifetimes `X` live, from BC forgettability in `Γ`, for
    a value well formed in `Γ ∪ {X, ∅}` whose BC view avoids `X`. -/
theorem Forgettable.of_toBC_extend_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {inside allowDead : Bool} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ (Γ.extend X []) ∅ allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hvis : ∀ a ∈ τ.lifetimes, a ∉ X) (hto : v.toBC = τ)
    (hforget : BorrowCheck.BC.Forgettable D Δ.toBC Γ ∅ inside τ)
    (hHL : v.HiddenLive (Γ.extend X [])) (hanc : v.AnchorsDead (Γ.extend X [])) :
    Forgettable D Δ (Γ.extend X []) ∅ inside v := by
  have hweak := hwf.weak hD
  have hw : τ.WellFormedL D Δ.toBC := hto ▸ hweak.toBC
  have hc : τ.Closed := hto ▸ hweak.toBC_closed
  exact Forgettable.of_toBC hD hwf hval hto
    (BC.Forgettable.extend_nil_of_not_mem hD (fun x hx ha => hvis x ha hx) hw hc hforget) hHL hanc

/-- `Forgettable.of_toBC_extend_nil` in `Env.hctx Γ Ω`: LLBCα forgettability from BC
    forgettability in `Γ`, for a value whose BC view avoids the hidden lifetimes
    (`BC.Forgettable.hctx_hidden`; body-independent). -/
theorem Forgettable.of_toBC_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {inside allowDead : Bool} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hvis : ∀ a ∈ τ.lifetimes, a ∉ Ω.hidden) (hto : v.toBC = τ)
    (hforget : BorrowCheck.BC.Forgettable D Δ.toBC Γ ∅ inside τ)
    (hHL : v.HiddenLive (Env.hctx Γ Ω)) (hanc : v.AnchorsDead (Env.hctx Γ Ω)) :
    Forgettable D Δ (Env.hctx Γ Ω) ∅ inside v := by
  have hweak := hwf.weak hD
  have hw : τ.WellFormedL D Δ.toBC := hto ▸ hweak.toBC
  have hc : τ.Closed := hto ▸ hweak.toBC_closed
  exact Forgettable.of_toBC hD hwf hval hto
    (BC.Forgettable.hctx_hidden hD (fun x hx ha => hvis x ha hx) hw hc hforget) hHL hanc

/-- A well-formed, live, cycle-closed forgettable value can be overwritten. -/
theorem Forgettable.overwritable_of_wellFormed_hctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {v : Value} {π : Path} {allowDead : Bool}
    (hf' : Forgettable D Δ (Env.hctx Γ Ω) ∅ false v)
    (hEnv : Env.WellFormedAndLive D Δ Γ Ω)
    (hwf : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead)
    (hal : v.AllValidLifetimes (Γ.extend Ω.hidden [])) (hc : v.ClosedCycles)
    (hr : EnvRead Ω π v) : Overwritable Ω v := by
  have hwf : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ true := hwf.to_allowDead hEnv.declsWf
  /- The context `Ξ` varies: Forgettable-Adt checks the fields of a folded value in
     `Ξ ∪ {η⃗, ζ ≤ η⃗}`, which only adds constraints since `η⃗` is hidden, hence live in `Ξ`. -/
  have key : ∀ n, ∀ {Ξ : BC.LftCtx} {v : Value} {π : Path}, (∀ η ∈ Ω.hidden, η ∈ Ξ.live) →
      sizeOf v < n →
      v.WellFormed D Δ Ξ ∅ true → v.AllValidLifetimes Ξ →
      v.ClosedCycles → EnvRead Ω π v →
      Forgettable D Δ Ξ ∅ false v → Overwritable Ω v := by
    intro n
    induction n with
    | zero =>
        intro Ξ v π hΞ hsize
        omega
    | succ n ih =>
        intro Ξ v π hΞ hsize hwf hal hc hr hf
        cases hf with
        | fnPtr hv => exact .fnPtr hv
        | resLoan hv hf ht hfuture =>
            subst hv
            exact (((bcForgettable_mutLoanLatest_inv hEnv.declsWf hwf.2.2.2.2.2.2.2.2.2.2.1
              hwf.2.2.2.2.2.2.2.2.2.2.2 hfuture).1.leDead hwf.2.1).not_live hal.2.2.1).elim
        | resBorrow hv hf =>
            subst hv
            exact .resBorrow rfl
        | cyclicResBorrow hv hf =>
            subst hv
            exact .cyclicResBorrow rfl
        | cyclicResLoan hv hf =>
            subst hv
            exact ((bcForgettable_mutLoanLatest_inv hEnv.declsWf hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2
              hf).1.not_live hal.2.1).elim
        | activatedResLoan hv hf hi =>
            subst hv
            rename_i inner α β p c f
            have hread : Read (.activatedResLoan α p c β f inner) _ inner :=
              .activatedResLoan rfl rfl (.base rfl rfl)
            exact .activatedResLoan rfl (ih hΞ (by simp at hsize; omega)
              hwf.2.2.1 hal.2.2.1 (hc.read_without_cycle hread (by simp)) (hr.append hread) hi)
        | activatedResBorrow hv hf hi =>
            subst hv
            rename_i inner α β p f
            have hread : Read (.activatedResBorrow α p β f inner) _ inner :=
              .activatedResBorrow rfl rfl (.base rfl rfl)
            exact .activatedResBorrow rfl (ih hΞ (by simp at hsize; omega)
              hwf.2.1 hal.2.2.1 (hc.read_without_cycle hread (by simp)) (hr.append hread) hi)
        | var hv htyvar =>
            rename_i v_inner name
            subst hv
            obtain ⟨τ, hlook, hwi, hty, hfreeze, hτ, hforget, -⟩ := hwf
            have hread : Read (.var name v_inner) _ v_inner :=
              .var rfl rfl (.base rfl rfl)
            have hinner := ih hΞ (by simp only [Value.var.sizeOf_spec] at hsize; omega)
              hwi hal (hc.read_without_cycle hread (by simp)) (hr.append hread)
              (hforget htyvar)
            exact .var rfl hinner
        | lit hv =>
            subst hv
            exact .lit rfl
        | ifThenElse hv hi hτ =>
            subst hv
            rename_i inner s b τ_i_0 τ
            have hread : Read (.ifThenElse s b inner τ_i_0 τ) _ inner :=
              .ifThenElse rfl rfl (.base rfl rfl)
            exact .ifThenElse rfl (ih hΞ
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
            exact ih hΞ (by simp only [Value.tuple.sizeOf_spec] at hsize; omega)
              (Values.WellFormed.get hwf i hi) (Values.AllValidLifetimes.get hal i hi)
              (hc.read_without_cycle hread (by simp)) (hr.append hread) (hfields i hi)
        | mutBorrow hv hsub hinner =>
            subst hv
            exact .mutBorrow rfl
        | deadMutBorrow hv hbc =>
            rename_i β τ_p_0 τ_p τ_c_0 τ_c ov
            subst hv
            cases ov with
            | none => exact .deadMutBorrowNone rfl
            | some w =>
                have hread : Read (.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c (some w)) _ w :=
                  .deadMutBorrow rfl rfl (.base rfl rfl)
                have hinner := ih hΞ (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2 (hc.read_without_cycle hread (by simp))
                  (hr.append hread) hwf.2.2.2.2.2.2.2.1
                exact .deadMutBorrowSome rfl hinner
        | mutLoan hv hbc =>
            subst hv
            exact ((bcForgettable_mutLoanLatest_inv hEnv.declsWf hwf.2.2.2.1 hwf.2.2.2.2
              hbc).1.not_live hal.2.1).elim
        | cyclicMutLoan hv hbc =>
            subst hv
            obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hread, hpre⟩ := hc.1 (Read.base rfl rfl)
            have hlen := hpre.length_le
            simp at hlen
        | cyclicMutBorrow hv hsub hbc =>
            subst hv
            exact .cyclicMutBorrow rfl
        | pinnedMutBorrow hv hsub hbc =>
            subst hv
            exact .pinnedMutBorrow rfl
        | virtualMutLoan hv hbc hinner =>
            subst hv
            exact ((bcForgettable_mutLoanLatest_inv hEnv.declsWf hwf.2.2.2.2.2.1
              hwf.2.2.2.2.2.2 hbc).1.not_live hal.2.1).elim
        | fakeMutLoan hv hdead hforget =>
            rename_i v_inner β
            subst hv
            have hread : Read (.fakeMutLoan β v_inner) _ v_inner :=
              .fakeMutLoan rfl rfl (.base rfl rfl)
            have hinner := ih (v := v_inner) hΞ
              (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
              hwf hal.2 (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
            exact .fakeMutLoan rfl hinner
        | shrLoan hv hguard hforget =>
            rename_i v_inner vis ℓ β
            subst hv
            have hdead : BC.LftDead Ξ β := by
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
              | some β => exact (hdead.not_live (BC.LftValid_some.mp hal.1)).elim
            have hreadEmpty : EnvRead Ω π (.shrLoan vis ℓ none v_inner) := by
              simpa only [hβ] using hr
            have hno : Ω.NoSharedBorrowFor ℓ := by
              intro π_b α₀ τ₀ α τ hb
              exact hEnv.no_sharedBorrow_for_emptyLoan hreadEmpty hb
            have hwi : v_inner.WellFormed D Δ Ξ ∅ true := by
              refine hwf.2.to_empty_alpha (fun γ hγ => ?_) (fun η hη => hΞ η (hr.hidden_subset η hη))
              cases vis with
              | true =>
                  rcases Finset.mem_insert.mp hγ with rfl | hγ
                  · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead
                  · simp at hγ
              | false => simp at hγ
            have hread : Read (.shrLoan vis ℓ β v_inner) _ v_inner :=
              .shrLoan rfl rfl (.base rfl rfl)
            have hinner := ih hΞ (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
              hwi hal.2 (hc.read_without_cycle hread (by simp)) (hr.append hread)
              (hforget.of_shrLoan_alpha hguard (fun η hη => hΞ η (hr.hidden_subset η hη)))
            exact .shrLoan rfl hno hinner
        | shrBorrow hv =>
            subst hv
            exact .shrBorrow rfl
        | deadShrBorrow hv =>
            rename_i β τ₀ τ ov
            subst hv
            cases ov with
            | none => exact .deadShrBorrowNone rfl
            | some w =>
                have hread : Read (.deadShrBorrow β τ₀ τ (some w)) _ w :=
                  .deadShrBorrow rfl rfl (.base rfl rfl)
                have hinner := ih hΞ (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.2.2.2.2 hal.2.2.2 (hc.read_without_cycle hread (by simp))
                  (hr.append hread) hwf.2.2.2.2.1
                exact .deadShrBorrowSome rfl hinner
        | box hv => exact .box hv
        | adt hv hd hα hτ hn hlen hclause hΓh hfields =>
            rename_i Τ T_d n cons αs τs vs ηs ζ φ Γ_h
            subst hv
            cases ηs with
            | cons η ηs =>
                have hηΞ : ∀ x ∈ η :: ηs, x ∈ Ξ.live := fun x hx =>
                  hΞ x (hr.hidden_subset x (by simp only [Value.hidden, List.mem_append, List.mem_cons] at hx ⊢; tauto))
                obtain ⟨hle, hlive, hfr⟩ := BC.LftCtx.extend_of_live_longer hηΞ
                  (BC.anchorConstraints_longer ζ (η :: ηs))
                subst hΓh
                refine .adt rfl ?_
                intro w hw
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                have hread : Read (.adt Τ n cons αs τs vs (η :: ηs) ζ φ) _ vs[i] :=
                  .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
                have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
                have hwfi := Value.WellFormed.mono hEnv.declsWf hle hfr (by intro h; cases h)
                  (Values.WellFormed.get hwf.adt_values i hi)
                  (fun η _ hl => (hlive η).mpr hl)
                exact ih (fun x hx => (hlive x).mpr (hΞ x hx))
                  (by simp only [Value.adt.sizeOf_spec] at hsize; omega) hwfi
                  ((hal.read hread).monoLive (fun α h => (hlive α).mpr h))
                  (hc.read_without_cycle hread (by simp)) (hr.append hread) (hfields i hi)
            | nil =>
            rw [show (ζ.toList.flatMap fun ζ => ([] : List Lifetime).map
                fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = [] by
              cases ζ with
              | none => rfl
              | some _ => rfl, BC.LftCtx.extend_nil_nil] at hΓh
            subst hΓh
            refine .adt rfl ?_
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hread : Read (.adt Τ n cons αs τs vs [] ζ φ) _ vs[i] :=
              .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact ih hΞ (by simp only [Value.adt.sizeOf_spec] at hsize; omega)
              (Values.WellFormed.get hwf.adt_values i hi) (hal.read hread)
              (hc.read_without_cycle hread (by simp)) (hr.append hread) (hfields i hi)
        | variants hv hfields _ =>
            rename_i Τ n τs vs V _
            subst hv
            refine .variants rfl ?_
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hread : Read (.variants Τ n τs vs V) _ vs[i] :=
              .fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact ih hΞ (by simp only [Value.variants.sizeOf_spec] at hsize; omega)
              (Values.WellFormed.get hwf.2.2 i hi) (hal.read hread)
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
                have hinner := ih hΞ (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwi hal (hc.read_without_cycle hread (by simp)) (hr.append hread) hforget
                exact .botSome rfl hinner
  exact key (sizeOf v + 1) (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).2 (Or.inr hη))
    (Nat.lt_succ_self _) hwf (Value.AllValidLifetimes.hctx_iff.mpr hal) hc hr hf'

/-- `Forgettable.overwritable_of_wellFormed_hctx` from forgettability in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Forgettable.overwritable_of_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {v : Value} {π : Path} {allowDead : Bool}
    (hf' : Forgettable D Δ (Γ.extend Ω.hidden []) ∅ false v)
    (hEnv : Env.WellFormedAndLive D Δ Γ Ω)
    (hwf : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead)
    (hal : v.AllValidLifetimes (Γ.extend Ω.hidden [])) (hc : v.ClosedCycles)
    (hr : EnvRead Ω π v) : Overwritable Ω v :=
  Forgettable.overwritable_of_wellFormed_hctx
    (hf'.mono (Env.extend_le_hctx Γ Ω) fun η _ hη => Env.extend_live_subset_hctx Γ Ω η hη)
    hEnv hwf hal hc hr

/-- `Env.SimInvariant.overwritable_held_place` from forgettability in `Env.hctx`. -/
theorem Env.SimInvariant.overwritable_held_place_hctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {held : List Value}
    {p : BC.Place} {v : Value} {π : Path}
    (h : Env.SimInvariant D Δ Γ held Ω) (hp : Place Γ Ω p .mut v π)
    (hf : Forgettable D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ false v) :
    Overwritable (Env.consAnonList held Ω) v := by
  have hp' := place_mut_lift (held := held) hp
  have hwf := h.core.wellFormedAndLive
  obtain ⟨hw, ha⟩ := hwf.mutable_place_wf h.closedCycles hp'
  exact hf.overwritable_of_wellFormed_hctx hwf hw ha (hp'.closedCycles h.closedCycles)
    (place_envRead hp')

theorem Env.SimInvariant.overwritable_held_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {held : List Value}
    {p : BC.Place} {v : Value} {π : Path}
    (h : Env.SimInvariant D Δ Γ held Ω) (hp : Place Γ Ω p .mut v π)
    (hf : Forgettable D Δ (Γ.extend (Env.consAnonList held Ω).hidden []) ∅ false v) :
    Overwritable (Env.consAnonList held Ω) v := by
  have hp' := place_mut_lift (held := held) hp
  have hwf := h.core.wellFormedAndLive
  obtain ⟨hw, ha⟩ := hwf.mutable_place_wf h.closedCycles hp'
  exact hf.overwritable_of_wellFormed hwf hw ha (hp'.closedCycles h.closedCycles) (place_envRead hp')

theorem Env.SimInvariant.overwritable_box_payload
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {v : Value} {π : Path}
    (h : Env.SimInvariant D Δ Γ [] Ω) (hp : Place Γ Ω p .mut (.box v) π)
    (hf : Forgettable D Δ (Γ.extend Ω.hidden []) ∅ false v) : Overwritable Ω v := by
  have hwf := h.core.wellFormedAndLive
  obtain ⟨hw, ha⟩ := hwf.mutable_place_wf h.closedCycles hp
  have hr : Read (.box v) _ v := .derefBox rfl rfl (.base rfl rfl)
  have hc : Value.ClosedCycles (.box v) := hp.closedCycles h.closedCycles
  exact hf.overwritable_of_wellFormed hwf hw ha
    (hc.read_without_cycle hr (by simp)) ((place_envRead hp).append hr)

/-- `Env.SimInvariant.overwritable_box_payload` with the payload forgettable in `Env.hctx Γ Ω`. -/
theorem Env.SimInvariant.overwritable_box_payload_hctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {v : Value} {π : Path}
    (h : Env.SimInvariant D Δ Γ [] Ω) (hp : Place Γ Ω p .mut (.box v) π)
    (hf : Forgettable D Δ (Env.hctx Γ Ω) ∅ false v) : Overwritable Ω v := by
  have hwf := h.core.wellFormedAndLive
  obtain ⟨hw, ha⟩ := hwf.mutable_place_wf h.closedCycles hp
  have hr : Read (.box v) _ v := .derefBox rfl rfl (.base rfl rfl)
  have hc : Value.ClosedCycles (.box v) := hp.closedCycles h.closedCycles
  exact hf.overwritable_of_wellFormed_hctx hwf hw ha
    (hc.read_without_cycle hr (by simp)) ((place_envRead hp).append hr)

/-- A moveable value whose cycles are closed can be overwritten: moveability
    already demands the absence of shared borrowers for every shared loan it
    crosses, and closed cycles exclude an outer cyclic mutable loan. -/
theorem Moveable.overwritable_of_closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {v : Value} (h : Moveable D Δ Ω v) :
    v.ClosedCycles → Overwritable Ω v := by
  induction h with
  | lit hv => intro _; exact .lit hv
  | fnPtr hv => intro _; exact .fnPtr hv
  | @var _ _ v_inner name hv _ ih =>
      subst hv
      intro hc
      have hread : Read (.var name v_inner) _ v_inner := .var rfl rfl (.base rfl rfl)
      exact .var rfl (ih (hc.read_without_cycle hread (by simp)))
  | @tuple _ _ vs hv _ ih =>
      subst hv
      intro hc
      refine .tuple rfl ?_
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hread : Read (.tuple vs) _ vs[k] :=
        .fieldTuple rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)
      exact ih _ hw (hc.read_without_cycle hread (by simp))
  | @adt _ _ T n cons αs τs vs ηs ζ φ hv _ ih =>
      subst hv
      intro hc
      refine .adt rfl ?_
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hread : Read (.adt T n cons αs τs vs ηs ζ φ) _ vs[k] :=
        .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)
      exact ih _ hw (hc.read_without_cycle hread (by simp))
  | @variants _ _ T n τs vs V hv _ ih =>
      subst hv
      intro hc
      refine .variants rfl ?_
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hread : Read (.variants T n τs vs V) _ vs[k] :=
        .fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)
      exact ih _ hw (hc.read_without_cycle hread (by simp))
  | mutBorrow hv => intro _; exact .mutBorrow hv
  | @deadMutBorrow _ _ α τ_p_0 τ_p τ_c_0 τ_c ov hv _ ih =>
      subst hv
      intro hc
      cases ov with
      | none => exact .deadMutBorrowNone rfl
      | some w =>
          have hread : Read (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some w)) _ w :=
            .deadMutBorrow rfl rfl (.base rfl rfl)
          exact .deadMutBorrowSome rfl (ih w rfl (hc.read_without_cycle hread (by simp)))
  | cyclicMutBorrow hv => intro _; exact .cyclicMutBorrow hv
  | pinnedMutBorrow hv => intro _; exact .pinnedMutBorrow hv
  | shrBorrow hv => intro _; exact .shrBorrow hv
  | @deadShrBorrow _ _ α τ₀ τ ov hv _ ih =>
      subst hv
      intro hc
      cases ov with
      | none => exact .deadShrBorrowNone rfl
      | some w =>
          have hread : Read (.deadShrBorrow α τ₀ τ (some w)) _ w :=
            .deadShrBorrow rfl rfl (.base rfl rfl)
          exact .deadShrBorrowSome rfl (ih w rfl (hc.read_without_cycle hread (by simp)))
  | resBorrow hv => intro _; exact .resBorrow hv
  | @activatedResBorrow _ _ v_b α β τ_p τ_f hv _ ih =>
      subst hv
      intro hc
      have hread : Read (.activatedResBorrow α τ_p β τ_f v_b) _ v_b :=
        .activatedResBorrow rfl rfl (.base rfl rfl)
      exact .activatedResBorrow rfl (ih (hc.read_without_cycle hread (by simp)))
  | cyclicResBorrow hv => intro _; exact .cyclicResBorrow hv
  | @activatedResLoan _ _ v_l α β τ_p τ_c τ_f hv _ ih =>
      subst hv
      intro hc
      have hread : Read (.activatedResLoan α τ_p τ_c β τ_f v_l) _ v_l :=
        .activatedResLoan rfl rfl (.base rfl rfl)
      exact .activatedResLoan rfl (ih (hc.read_without_cycle hread (by simp)))
  | box hv => intro _; exact .box hv
  | @bot _ _ ov τ hv _ ih =>
      subst hv
      intro hc
      cases ov with
      | none => exact .botNone rfl
      | some w =>
          have hread : Read (.bot (some w) τ) _ w := .bot rfl rfl (.base rfl rfl)
          exact .botSome rfl (ih w rfl (hc.read_without_cycle hread (by simp)))
  | @fakeMutLoan _ _ v_inner α hv _ _ ih =>
      subst hv
      intro hc
      have hread : Read (.fakeMutLoan α v_inner) _ v_inner :=
        .fakeMutLoan rfl rfl (.base rfl rfl)
      exact .fakeMutLoan rfl (ih (hc.read_without_cycle hread (by simp)))
  | cyclicMutLoan hv =>
      subst hv
      intro hc
      obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hread, hpre⟩ := hc.1 (Read.base rfl rfl)
      have hlen := hpre.length_le
      simp at hlen
  | @shrLoan _ _ v_inner vis ℓ α hv _ hno _ ih =>
      subst hv
      intro hc
      have hread : Read (.shrLoan vis ℓ α v_inner) _ v_inner :=
        .shrLoan rfl rfl (.base rfl rfl)
      exact .shrLoan rfl hno (ih (hc.read_without_cycle hread (by simp)))
  | @ifThenElse _ _ v_inner s b τ_i_0 τ hv _ ih =>
      subst hv
      intro hc
      have hread : Read (.ifThenElse s b v_inner τ_i_0 τ) _ v_inner :=
        .ifThenElse rfl rfl (.base rfl rfl)
      exact .ifThenElse rfl (ih (hc.read_without_cycle hread (by simp)))

/-- Evaluating a move only succeeds on a moveable value. -/
theorem EvalOp.moveable_of_move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (h : EvalOp D Δ Γ Ω (.move p) v Ω') : Moveable D Δ Ω v := by
  cases h with
  | move _ _ hmv _ _ => exact hmv
  | copy hop => cases hop
  | lit hop => cases hop
  | literalValue hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

/-- Moving the value of binding `i` out into a held anonymous binding, leaving a value without
    hidden lifetimes behind, keeps the hidden lifetimes of the environment. -/
theorem Env.mem_hidden_moveHeld {Ω : Env} {i : Nat} {out w : Value}
    (hl : Ω.lookup i = some out) (hw : w.hidden = []) :
    ∀ a, a ∈ Ω.hidden ↔ a ∈ (Env.consAnonList [out] (Ω.update i w)).hidden := by
  intro a
  rw [Env.hidden_consAnonList, List.flatMap_singleton, List.mem_append]
  constructor
  · intro ha
    rcases Env.mem_hidden_update_rev (w := w) hl a ha with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Env.mem_hidden_of_lookup hl a h
    · rcases Env.mem_hidden_update a h with h | h
      · exact h
      · simp [hw] at h

/-- Moving the value of binding `i` out into a held anonymous binding, leaving a value without
    hidden lifetimes behind, keeps the anchor pairs of the environment. -/
theorem Env.mem_anchors_moveHeld {Ω : Env} {i : Nat} {out w : Value}
    (hl : Ω.lookup i = some out) (hw : w.hidden = []) :
    ∀ p, p ∈ Ω.anchors ↔ p ∈ (Env.consAnonList [out] (Ω.update i w)).anchors := by
  intro p
  have h := (Env.anchors_update_perm (v' := w) hl).mem_iff (a := p)
  rw [Value.anchorList_eq_nil_of_hidden hw, List.append_nil, List.mem_append] at h
  rw [Env.anchors_consAnonList, List.flatMap_singleton, List.mem_append, ← h, or_comm]

/-- At a function return, every binding of the callee frame can be overwritten
    just before the output is moved out: the output binding holds the moved
    value (moveable), and every other binding is unchanged by the move, so it
    is forgettable after the move in `Env.hctx Γ Ω` (`return_frame_cleanup_held`) and,
    being well formed and live, overwritable. -/
theorem Env.SimInvariant.curFrame_overwritable_of_move
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {out w : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hlook : Ω.lookup i = some out)
    (hmv : Moveable D Δ Ω out)
    (hd : ∀ bv ∈ (Ω.update i w).curFrame.bindings,
      Forgettable D Δ (Env.hctx Γ Ω) ∅ false bv.2) :
    ∀ bv ∈ Ω.curFrame.bindings, Overwritable Ω bv.2 := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  intro bv hbv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hbv
  have hgetk : Ω.bindings[k]? = some Ω.curFrame.bindings[k] := by
    rw [← Env.curFrame_bindings_getElem? hk, List.getElem?_eq_getElem hk]
  have hlookk : Ω.lookup k = some Ω.curFrame.bindings[k].2 := by
    simp [Env.lookup, hgetk]
  by_cases hki : k = i
  · subst hki
    have he := Option.some.inj (hlookk.symm.trans hlook)
    rw [he]
    exact hmv.overwritable_of_closedCycles (hclosed.root hlook)
  · have hmem : Ω.curFrame.bindings[k] ∈ (Ω.update i w).curFrame.bindings := by
      cases hget : Ω.curFrame.bindings[i]? with
      | none =>
          rw [Env.curFrame_bindings_update_of_none Ω i w hget]
          exact List.getElem_mem hk
      | some p =>
          rw [Env.curFrame_bindings_update Ω i w (b := p.1) (w := p.2) hget]
          have hk' : k < (Ω.curFrame.bindings.set i (p.1, w)).length := by simpa using hk
          have hset : (Ω.curFrame.bindings.set i (p.1, w))[k] = Ω.curFrame.bindings[k] :=
            List.getElem_set_ne (Ne.symm hki) hk'
          rw [← hset]
          exact List.getElem_mem hk'
    have hread : EnvRead Ω ⟨k, []⟩ Ω.curFrame.bindings[k].2 := .base hlookk (.base rfl rfl)
    have hf' : Forgettable D Δ (Env.hctx Γ Ω) ∅ false Ω.curFrame.bindings[k].2 :=
      hd _ hmem
    exact hf'.overwritable_of_wellFormed_hctx hwf
      (hwf.bindingsWf _ (List.mem_of_getElem? hgetk)) (hwf.allLive_read hread)
      (hclosed.root hlookk) hread

end BorrowCheck.LLBCA

end
