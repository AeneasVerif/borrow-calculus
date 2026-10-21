module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForget
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetBackPol

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A hidden mutable loan's arbitrary functional image can be forgotten once
    its wrapper is rebuilt at the dead current lifetime. -/
private theorem forgettableOfHiddenMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .mutLoan false ℓ α₀ α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : ForgettableGhostPol D Δ Γ ε Α inside τ) :
    ForgettablePol D Δ Γ ε Α inside v := by
  subst hτ
  subst hv
  exact .mutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))

/-- The analogous reconstruction for a hidden cyclic mutable loan. -/
private theorem forgettableOfHiddenCyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .cyclicMutLoan false ℓ Α_c α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : ForgettableGhostPol D Δ Γ ε Α inside τ) :
    ForgettablePol D Δ Γ ε Α inside v := by
  subst hτ
  subst hv
  exact .cyclicMutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.1 rfl)))

private theorem forgettableConditionalParts {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
    {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.ifThenElse s τ₀ τ₁)) :
    ForgettableMixed D Δ Γ G ε Α inside τ₀ ∧ ForgettableMixed D Δ Γ G ε Α inside τ₁ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | var he | lit he | tuple he | box he | mutBorrow he | shrBorrow he | mutLoan he
  | shrLoan he | resBorrow he | resLoan he | adt he | cons he | struct he | bot he
  | symbolic he | fnPtr he => cases he

/-- `ForgettableMixed.of_subtype` at `ε ∈ {∘, ±Γ_b}`. -/
theorem ForgettableMixed.of_subtypeCP {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    (hε : ε = .circ ∨ ε = .pm Γ_b) {Α : BC.LftSet} {inside : Bool} {a b : BC.Value}
    (hwa : a.WellFormedL D Δ.toBC) (hca : a.Closed)
    (h : SubtypeMixed D Δ Γ G ε Α a b) (hb : ForgettableMixed D Δ Γ G ε Α inside b) :
    ForgettableMixed D Δ Γ G ε Α inside a := by
  rcases hε with rfl | rfl
  · exact ForgettableMixed.of_subtype hD hwa hca h hb
  · exact ForgettableMixed.of_subtypePol hD (BC.PullPol.pm _) hwa hca h hb

set_option maxHeartbeats 400000 in
/-- Mixed forgettability (`⊢_ghost`) of the exact functional image of a well-formed value
    implies LLBCα forgettability, at `ε ∈ {∘, ±Γ}` (RC-16a: the facts of `wf_value` are read at
    `±Γ`). -/
theorem transportForgettableBackwardPol {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ε : Polarity} (hε : ε = .circ ∨ ε = .pm Γ)
    {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : ForgettableGhostPol D Δ Γ ε Α inside τ) :
    ForgettablePol D Δ Γ ε Α inside v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v τ Α inside with
  | h n ih =>
      subst τ
      cases v with
      | lit q lv => exact .lit rfl
      | fnPtr f τs τ_fn => exact .fnPtr rfl
      | ifThenElse s b inner τ_i_0 τ =>
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hforget
              have hp := forgettableConditionalParts hforget
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1 rfl hp.2 rfl) hp.1
          | true =>
              simp only [Value.toBC, ↓reduceIte] at hforget
              have hp := forgettableConditionalParts hforget
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1 rfl hp.1 rfl) hp.2
      | var name inner =>
          simp only [Value.toBC] at hforget
          cases hforget
          case var hconstraint he =>
              cases BC.Value.var.inj he
              exact .var rfl hconstraint
          case lit | tuple | box | mutBorrow | shrBorrow | mutLoan
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | tuple vs =>
          simp only [Value.toBC] at hforget
          cases hforget
          case tuple hfields he =>
              cases BC.Value.tuple.inj he
              refine .tuple rfl (fun i hi => ?_)
              apply ih (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf i hi)
                (Values.AllValidLifetimes.get hval i hi) rfl ?_ rfl
              · have hlt := Value.getElem_size_lt vs i hi
                omega
              · have hi' : i < (vs.map Value.toBC).length := by
                  simpa only [List.length_map] using hi
                exact (List.getElem_map Value.toBC (h := hi')) ▸ hfields i hi'
          case lit | var | box | mutBorrow | shrBorrow | mutLoan
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenMutLoan hwf rfl rfl hforget
          | true =>
              simp only [Value.toBC] at hforget
              exact .mutLoan rfl hforget
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC] at hforget
          cases hforget
          case mutBorrow hsub hinner he =>
              obtain ⟨hl, rfl, rfl⟩ := BC.Value.mutBorrow.inj he
              simp only [BC.LftVar.monadLift_inj] at hl
              subst hl
              refine .mutBorrow rfl hsub ?_
              -- at `inside = true` the index is inert: run the IH at the content's WF index
              have hc := ih (sizeOf inner) (by
                simp only [Value.mutBorrow.sizeOf_spec] at hsize
                omega) hwf.2.2.2.1 hval.2.2.2.2 rfl (hinner.change_alpha (fun _ _ => Or.inl rfl)) rfl
              exact hc.change_alpha (fun _ _ => Or.inl rfl)
          case lit | var | tuple | box | shrBorrow | mutLoan
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          exact .deadMutBorrow rfl (by simpa only [Value.toBC] using hforget)
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenCyclicMutLoan hwf rfl rfl hforget
          | true =>
              exact .cyclicMutLoan rfl (by simpa only [Value.toBC] using hforget)
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC] at hforget
          cases hforget
          case mutBorrow hsub hinner he =>
              obtain ⟨hl, rfl, rfl⟩ := BC.Value.mutBorrow.inj he
              simp only [BC.LftVar.monadLift_inj] at hl
              subst hl
              exact .cyclicMutBorrow rfl
                (hsub.transport_pol (BC.Ctx.Le.kill_dead hwf.2.1)
                  (KillSubPol.of_killSub (KillSub.of_le_sub (BC.Ctx.Le.kill_dead hwf.2.1) subset_rfl))
                  (AlphaRetargetIn.refl _ _)
                  (Polarity.TransRel.refl _ _))
                hinner.of_empty_alpha
          case lit | var | tuple | box | shrBorrow | mutLoan
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC] at hforget
          have hwhole := hforget
          cases hforget
          case mutLoan hdead hinner he =>
              obtain ⟨hl, rfl⟩ := BC.Value.mutLoan.inj he
              simp only [BC.LftVar.some_free_eq_monadLift] at hl
              subst hl
              cases inside with
              | true =>
                  exact .virtualMutLoan rfl hwhole (hwf.2.2.2.2.1.ofPm hε).of_empty_alpha
              | false =>
                  have hcurrentDead : BC.LftDead Γ (some α) := by
                    rcases hdead with he | hd
                    · cases he
                    · exact hd
                  have hfixedDead : BC.LftDead Γ (some α₀) :=
                    .leDead hcurrentDead hwf.2.1
                  have hbaseForget : ForgettableGhostPol D Δ Γ ε Α false τ_f :=
                    ForgettableMixed.of_subtypeCP hD hε hwf.2.2.2.2.2.1.toL
                      (BC.Value.WellFormed.closed _ hwf.2.2.2.2.2.1)
                      (hwf.2.2.2.1.baseToLatestPm.ofPm hε) hinner
                  have hkillForget :
                      ForgettableGhostPol D Δ (Γ.kill (some α₀)) ε Α false inner.toBC :=
                    ForgettableMixed.of_subtypeCP hD hε hwf.1.toBC
                      (hwf.1.weak hD).toBC_closed (SubtypeMixed.ofPm hε hwf.2.2.1)
                      (hbaseForget.transport_pol (BC.Ctx.Le.kill_self _ (some α₀))
                        (KillSubPol.of_killSub (KillSub.of_le_dead (BC.Ctx.Le.kill_self _ (some α₀))
                          (GhostsDropDead.kill_self Γ (some α₀)))) (AlphaRetargetIn.refl _ _)
                        (Polarity.TransRel.refl_sub (Γ.ghosts_kill_sub _) _))
                  have hcurrentForget : ForgettableGhostPol D Δ Γ ε Α false inner.toBC :=
                    hkillForget.transport_pol (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                      (KillSubPol.of_killSub (KillSub.of_le_sub
                        (BC.Ctx.Le.kill_dead_reverse hfixedDead) (Γ.ghosts_kill_sub _)))
                      (AlphaRetargetIn.refl _ _)
                      (Polarity.TransRel.refl_sub (LftCtx.ghosts_kill_of_le (subset_refl _)
                        (BC.Ctx.Le.kill_dead_reverse hfixedDead)) _)
                  refine .virtualMutLoan rfl hwhole ?_
                  exact ih (sizeOf inner) (by
                    simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
                    omega) hwf.1 hval.2.2.1 rfl hcurrentForget rfl
          case lit | var | tuple | box | mutBorrow | shrBorrow
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | fakeMutLoan α inner =>
          simp only [Value.toBC] at hforget
          cases hforget
          case mutLoan hdead hinner he =>
              obtain ⟨hl, rfl⟩ := BC.Value.mutLoan.inj he
              simp only [BC.LftVar.monadLift_inj] at hl
              subst hl
              refine .fakeMutLoan rfl hdead ?_
              exact ih (sizeOf inner) (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega) hwf hval.2 rfl hinner rfl
          case lit | var | tuple | box | mutBorrow | shrBorrow
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | shrLoan vis ℓ α inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              refine .shrLoan rfl (by simp) ?_
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 rfl hforget rfl
          | true =>
              simp only [Value.toBC] at hforget
              cases hforget
              case shrLoan hdead hinner he =>
                  obtain ⟨hl, rfl⟩ := BC.Value.shrLoan.inj he
                  simp only [BC.LftVar.monadLift_inj] at hl
                  subst hl
                  refine .shrLoan rfl (fun _ => hdead)
                    (ForgettablePol.change_alpha (Α := insert α Α) ?_ ?_)
                  · exact ih (sizeOf inner) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega) hwf.2 hval.2 rfl
                      (hinner.change_alpha fun β hβ =>
                        Or.inr (Or.inr ⟨β, Finset.subset_insert _ _ hβ, BC.LftLe.refl rfl⟩)) rfl
                  · intro β hβ
                    rcases Finset.mem_insert.mp hβ with rfl | hβ
                    · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead
                    · exact Or.inr (Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩)
              case lit | var | tuple | box | mutBorrow | shrBorrow
                  | mutLoan | bot | adt | struct | cons => contradiction
              case resLoan | resBorrow => contradiction
              case symbolic | ifThenElse | fnPtr => contradiction
      | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
          cases res with
          | false =>
              obtain ⟨hd, ht, hf⟩ := hwf.2.2.2.2.2.2.2.1 rfl
              have hfuture : ForgettableGhostPol D Δ Γ ε Α inside
                  (.mutLoan β (latestFuture τ_f τs)) := by
                cases vis with
                | false =>
                    simp only [Value.toBC] at hforget
                    exact .mutLoan rfl hforget (Or.inr (hwf.2.2.2.2.2.2.2.2.1 rfl))
                | true => simpa only [Value.toBC] using hforget
              exact .resLoan rfl
                ((SubtypeMixed.ofPm hε ht).transport_pol (BC.Ctx.Le.kill_self _ α)
                  (KillSubPol.of_killSub (KillSub.of_le_sub (BC.Ctx.Le.kill_self _ α) subset_rfl))
                  (AlphaRetargetIn.refl _ _)
                  (Polarity.TransRel.refl _ _))
                (hf.ofPm hε) hfuture
          | true =>
              simp only [Value.toBC] at hforget
              cases hforget with
              | symbolic | ifThenElse | fnPtr => contradiction
              | resLoan he hborrow hfuture =>
                  obtain ⟨h₁, rfl, rfl, h₂, rfl⟩ := BC.Value.resLoan.inj he
                  simp only [BC.LftVar.monadLift_inj] at h₁ h₂
                  subst h₁ h₂
                  cases hborrow with
                  | symbolic | ifThenElse | fnPtr => contradiction
                  | mutBorrow he hsub hcurrent =>
                      obtain ⟨h₁, rfl, rfl⟩ := BC.Value.mutBorrow.inj he
                      simp only [BC.LftVar.monadLift_inj] at h₁
                      subst h₁
                      have hc := ih (sizeOf inner) (by
                        simp only [Value.resLoan.sizeOf_spec] at hsize
                        omega) hwf.2.2.2.1 hval.2.2.2.2.1 rfl
                        (hcurrent.change_alpha (fun _ _ => Or.inl rfl)) rfl
                      exact .resLoan rfl hsub (hc.change_alpha (fun _ _ => Or.inl rfl)) hfuture
                  | var | lit | tuple | shrBorrow | mutLoan | shrLoan | resLoan
                  | resBorrow | box | bot | adt | struct | cons => contradiction
              | var | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
              | resBorrow | box | bot | adt | struct | cons => contradiction
      | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f =>
          cases res_b with
          | false => exact .resBorrow rfl (by simpa only [Value.toBC] using hforget)
          | true =>
              simp only [Value.toBC] at hforget
              cases hforget with
              | symbolic | ifThenElse | fnPtr => contradiction
              | resBorrow he hf =>
                  obtain ⟨h₁, rfl, h₂, rfl⟩ := BC.Value.resBorrow.inj he
                  simp only [BC.LftVar.monadLift_inj, BC.LftVar.some_free_eq_monadLift] at h₁ h₂
                  subst h₁ h₂
                  exact .resBorrow rfl hf
              | var | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan
              | box | bot | adt | struct | cons => contradiction
      | activatedResLoan α τ_p τ_c β τ_f inner =>
          simp only [Value.toBC] at hforget
          have hwhole := hforget
          cases hforget with
          | symbolic | ifThenElse | fnPtr => contradiction
          | resLoan he hborrow hfuture =>
              obtain ⟨h₁, rfl, rfl, h₂, rfl⟩ := BC.Value.resLoan.inj he
              simp only [BC.LftVar.monadLift_inj] at h₁ h₂
              subst h₁ h₂
              have hi := ForgettableMixed.of_subtypeCP hD hε hwf.2.2.1.toBC
                (hwf.2.2.1.weak hD).toBC_closed (SubtypeMixed.ofPm hε hwf.2.2.2) hfuture
              exact .activatedResLoan rfl hwhole
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.2.1 hval.2.2.1 rfl hi rfl)
          | var | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
          | resBorrow | box | bot | adt | struct | cons => contradiction
      | activatedResBorrow α τ_p β τ_f inner =>
          simp only [Value.toBC] at hforget
          have hwhole := hforget
          cases hforget with
          | symbolic | ifThenElse | fnPtr => contradiction
          | resBorrow he hf =>
              obtain ⟨h₁, rfl, h₂, rfl⟩ := BC.Value.resBorrow.inj he
              simp only [BC.LftVar.monadLift_inj] at h₁ h₂
              subst h₁ h₂
              have hi := ForgettableMixed.of_subtypeCP hD hε hwf.2.1.toBC
                (hwf.2.1.weak hD).toBC_closed (SubtypeMixed.ofPm hε hwf.2.2) hf
              exact .activatedResBorrow rfl hwhole
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.1 hval.2.2.1 rfl hi rfl)
          | var | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan
          | box | bot | adt | struct | cons => contradiction
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact .cyclicResLoan rfl
                (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))
          | true =>
              simp only [Value.toBC] at hforget
              exact .cyclicResLoan rfl hforget
      | cyclicResBorrow ℓ Α_c β₀ β τ_f τ_p τs =>
          simp only [Value.toBC] at hforget
          exact .cyclicResBorrow rfl hforget
      | box inner =>
          simp only [Value.toBC] at hforget
          cases hforget
          case box hinner he =>
              cases BC.Value.box.inj he
              refine .box rfl ?_
              exact ih (sizeOf inner) (by
                simp only [Value.box.sizeOf_spec] at hsize
                omega) hwf hval rfl hinner rfl
          case lit | var | tuple | mutBorrow | shrBorrow | mutLoan
              | shrLoan | bot | adt | struct | cons => contradiction
          case resLoan | resBorrow => contradiction
          case symbolic | ifThenElse | fnPtr => contradiction
      | adt T m cons αs τs vs =>
          obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hm, hrest⟩ := hwf.1
          have hlenvs : vs.length = (T_d.ctor m).fields.length := by
            simpa only [BC.TypeDecl.fieldTypes, List.length_map] using (hrest _ rfl).1
          have hvs : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hval
            | some _ => exact hval.2.2
          have hlcvs : ∀ k (hk : k < vs.length), vs[k].toBC.Closed := fun k hk =>
            ((Values.WellFormed.get hwf.2.1 k hk).weak hD).toBC_closed
          cases cons with
          | true =>
              simp only [Value.toBC] at hforget
              cases hforget
              case cons hdB hlenτB hmB hlenB hfields he =>
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Value.cons.inj he
                  refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                    (by simp) (fun k hk => ?_)
                  apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hwf.2.1 k hk)
                    (Values.AllValidLifetimes.get hvs k hk) rfl ?_ rfl
                  · have hlt := Values.getElem_sizeOf_lt vs k hk
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega
                  · have hk' : k < (vs.map Value.toBC).length := by
                      simpa only [List.length_map] using hk
                    exact (List.getElem_map Value.toBC (h := hk')) ▸ hfields k hk'
              case lit | var | tuple | box | mutBorrow | shrBorrow
                  | mutLoan | shrLoan | bot | adt | struct => contradiction
              case resLoan | resBorrow => contradiction
              case symbolic | ifThenElse | fnPtr => contradiction
          | false =>
              have hsome : ∃ lfts, αs = some lfts := by
                cases αs with
                | none => simp at hshape
                | some lfts => exact ⟨lfts, rfl⟩
              obtain ⟨lfts, rfl⟩ := hsome
              simp only [Option.getD_some] at hrest
              simp only [Value.toBC] at hforget
              have hwhole := hforget
              cases hforget
              case adt hdB hlenαB hlenτB hlft hbcF hvars he =>
                  obtain ⟨rfl, hl, rfl⟩ := BC.Value.adt.inj he
                  rw [coeLft_eq_map, BC.LftVar.map_ofOpt_inj] at hl
                  subst hl
                  obtain rfl := hdB.unique hd
                  refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                    (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm, coeLft_eq_map lfts ▸ hwhole⟩) (fun k hk => ?_)
                  obtain ⟨hlenf, _, htype⟩ := hrest _ rfl
                  have hsub := htype trivial k hk (hlenf ▸ hk)
                  apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hwf.2.1 k hk)
                    (Values.AllValidLifetimes.get hvs k hk) rfl ?_ rfl
                  · have hlt := Values.getElem_sizeOf_lt vs k hk
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega
                  · refine ForgettableMixed.of_subtypeCP hD hε
                      (Values.WellFormed.get hwf.2.1 k hk).toBC (hlcvs k hk)
                      (SubtypeMixed.ofPm hε hsub) ?_
                    rcases hε with rfl | rfl
                    · exact (BC.TypeDecl.fieldTypes_forgettableMixed hD hd hlenτ
                        (fun _x _hx => (hwf.2.2 _x _hx).toL) (fun τ hτ => (hwf.2.2 τ hτ).closed)
                        hlft hvars m (List.getElem_mem (hlenf ▸ hk))).change_indices.of_empty_alpha
                    · exact (BC.TypeDecl.fieldTypes_forgettableMixedPol hD hd hlenτ
                        (fun _x _hx => (hwf.2.2 _x _hx).toL) (fun τ hτ => (hwf.2.2 τ hτ).closed)
                        hlft hvars (fun j hj hf hg => hbcF j hj (by simp) hf hg) m
                        (List.getElem_mem (hlenf ▸ hk))).change_indices_pol.of_empty_alpha
              case struct hdB hlenαB hlenτB hone hfieldsEq hfields he =>
                  obtain ⟨rfl, hl, rfl⟩ := BC.Value.adt.inj he
                  rw [coeLft_eq_map, BC.LftVar.map_ofOpt_inj] at hl
                  subst hl
                  subst hfieldsEq
                  obtain rfl := hdB.unique hd
                  have hm0 : m = 0 := by omega
                  subst m
                  refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                    (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm, coeLft_eq_map lfts ▸ hwhole⟩) (fun k hk => ?_)
                  obtain ⟨hlenf, _, htype⟩ := hrest _ rfl
                  have hsub := htype trivial k hk (hlenf ▸ hk)
                  apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hwf.2.1 k hk)
                    (Values.AllValidLifetimes.get hvs k hk) rfl ?_ rfl
                  · have hlt := Values.getElem_sizeOf_lt vs k hk
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega
                  · exact ForgettableMixed.of_subtypeCP hD hε
                      (Values.WellFormed.get hwf.2.1 k hk).toBC (hlcvs k hk)
                      (SubtypeMixed.ofPm hε hsub) (hfields k (hlenf ▸ hk))
              case lit | var | tuple | box | mutBorrow | shrBorrow
                  | mutLoan | shrLoan | bot | cons => contradiction
              case resLoan | resBorrow => contradiction
              case symbolic | ifThenElse | fnPtr => contradiction
      | bot inner τ => exact .bot rfl

/-- A value whose conversion is BC-below a type forgettable at `ε ∈ {∘, ±Γ}` is forgettable at
    `ε` (`ForgettableMixed.of_subtypeCP`, then `transportForgettableBackwardPol`). -/
theorem ForgettablePol.of_bcSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ε : Polarity} (hε : ε = .circ ∨ ε = .pm Γ)
    {Α : BC.LftSet} {inside : Bool} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hsub : BC.Subtype D Δ.toBC Γ.toLftCtx Α v.toBC τ)
    (hτ : ForgettableGhostPol D Δ Γ ε Α inside τ) :
    ForgettablePol D Δ Γ ε Α inside v := by
  have hsub' : SubtypeMixed D Δ Γ Γ.ghosts ε Α v.toBC τ := by
    rcases hε with rfl | rfl
    · exact SubtypeMixed.of_bc hsub
    · exact SubtypeMixed.of_bc_le_pm hsub (BC.Ctx.Le.refl _)
  exact transportForgettableBackwardPol hε hD hwf hval rfl
    (ForgettableMixed.of_subtypeCP hD hε hwf.toBC (hwf.weak hD).toBC_closed hsub' hτ)

/-- `transportForgettableBackwardPol` at `∘`. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : ForgettableGhost D Δ Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v :=
  transportForgettableBackwardPol (Or.inl rfl) hD hwf hval hto hforget

end BorrowCheck.LLBCA

end
