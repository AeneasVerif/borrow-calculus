module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.LayoutBoundary
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.OutputFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.InputTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem instantiateValue_id (σ : BC.RenSubst) (τ : BC.Ty) :
    instantiateValueWithSymbolicIds id σ τ = τ.subst σ := by
  revert σ
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ σ : BC.RenSubst, instantiateValueWithSymbolicIds id σ τ = τ.subst σ)
    (motive_2 := fun τs => ∀ σ : BC.RenSubst,
      τs.map (instantiateValueWithSymbolicIds id σ) = τs.map (BC.Ty.subst σ))
    (motive_3 := fun V => ∀ τs, some τs ∈ V → ∀ σ : BC.RenSubst,
      τs.map (instantiateValueWithSymbolicIds id σ) = τs.map (BC.Ty.subst σ))
    (motive_4 := fun τs? => ∀ τs, τs? = some τs → ∀ σ : BC.RenSubst,
      τs.map (instantiateValueWithSymbolicIds id σ) = τs.map (BC.Ty.subst σ))
    (t := τ)
  case lit | bot | symbolic =>
    intros
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst]
  case var =>
    intro a σ
    simpa only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.toSubst_ty,
      BC.RenSubst.applyTy] using
      BC.Ty.substSymbolicIds_id (σ.applyTy a)
  case tuple =>
    intro τs ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih σ]
  case fnPtr =>
    intro n C τs τ ihs ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      BC.RenSubst.coe_shift, ihs σ.shift, ih σ.shift]
  case mutBorrow =>
    intro α τp τc ihp ihc σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ihp σ, ihc σ]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ih σ]
  case resBorrow =>
    intro α τp β τf ihp ihf σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ihp σ, ihf σ]
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ihp σ, ihc σ, ihf σ]
  case box =>
    intro τ ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih σ]
  case adt =>
    intro T αs τs ih σ
    have hmap : αs.map (BC.LftVar.subst (σ : BC.Subst)) =
        αs.map (fun α => α.map (BC.LftVar.rename σ.applyLft)) :=
      List.map_congr_left (fun α _ => BC.RenSubst.lftVar_subst σ α)
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih σ, hmap]
  case cons =>
    intro T c τs υs iht ihv σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ihv σ]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih₀ σ, ih₁ σ]
  case variants =>
    intro T τs V _ ihV σ
    have hinst : instantiateValueWithSymbolicIds id σ (.variants T τs V) =
        .variants T (τs.map (BC.Ty.subst σ))
          (V.map (Option.map (List.map (instantiateValueWithSymbolicIds id σ)))) := by
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [hinst, BC.Ty.subst_variants]
    congr 1
    exact BC.Variants.map_optMap_congr (fun υs hυs => ihV υs hυs σ)
  case nil => intro σ; rfl
  case cons =>
    intro τ τs ih ihs σ
    simp only [List.map_cons, ih σ, ihs σ]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

private theorem lftVar_LC_map_rename {A : List Nat} {f : Lifetime → Lifetime}
    {a : Option BC.LftVar} (ha : BC.LftVar.ClosedIn A a) : BC.LftVar.ClosedIn A (a.map (BC.LftVar.rename f)) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · trivial
  · exact ha


/-- Instantiating with locally closed types preserves `LCv` (closedness outside layout positions). -/
private theorem instantiateValue_LCv (ν : SymbolicId → SymbolicId) (τ : BC.Ty) :
    ∀ (A : List Nat) (σ : BC.RenSubst), (∀ a, (σ.applyTy a).ClosedIn A) → τ.LCv A →
      (instantiateValueWithSymbolicIds ν σ τ).LCv A := by
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (σ : BC.RenSubst), (∀ a, (σ.applyTy a).ClosedIn A) →
      τ.LCv A → (instantiateValueWithSymbolicIds ν σ τ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat) (σ : BC.RenSubst), (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Tys.LCv A τs → BC.Tys.LCv A (τs.map (instantiateValueWithSymbolicIds ν σ)))
    (motive_3 := fun V => ∀ τs, some τs ∈ V → ∀ (A : List Nat) (σ : BC.RenSubst),
      (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Tys.LCv A τs → BC.Tys.LCv A (τs.map (instantiateValueWithSymbolicIds ν σ)))
    (motive_4 := fun τs? => ∀ τs, τs? = some τs → ∀ (A : List Nat) (σ : BC.RenSubst),
      (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Tys.LCv A τs → BC.Tys.LCv A (τs.map (instantiateValueWithSymbolicIds ν σ)))
    (t := τ)
  case lit | symbolic =>
    intros
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
  case var =>
    intro a A σ hσ _
    simp only [instantiateValueWithSymbolicIds]
    exact BC.Ty.ClosedIn.toLCvIn _ A ((hσ a).substSymbolicIds ν)
  case tuple =>
    intro τs ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ih A σ hσ h
  case mutBorrow =>
    intro α τp τc ihp ihc A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ih A σ hσ h.2⟩
  case resBorrow =>
    intro α τp β τf ihp ihf A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1,
      lftVar_LC_map_rename h.2.2.1, ihf A σ hσ h.2.2.2⟩
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2.1,
      lftVar_LC_map_rename h.2.2.2.1, ihf A σ hσ h.2.2.2.2⟩
  case box =>
    intro τ ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ih A σ hσ h
  case bot =>
    intros
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
  case adt =>
    intro T αs τs ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv, List.mem_map]
    refine ⟨?_, ih A σ hσ h.2⟩
    rintro _ ⟨b, hb, rfl⟩
    exact lftVar_LC_map_rename (h.1 b hb)
  case cons =>
    intro T c τs υs _ ihv A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ihv A σ hσ h
  case fnPtr =>
    intro n C τs τ ihs ih A σ hσ h
    have hσ' : ∀ a, (σ.shift.applyTy a).ClosedIn (n :: A) := fun a =>
      BC.Ty.LC_shiftLft (σ.applyTy a) A 0 n (hσ a)
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv, List.mem_map]
    refine ⟨?_, ihs (n :: A) σ.shift hσ' h.2.1, ih (n :: A) σ.shift hσ' h.2.2⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨lftVar_LC_map_rename (h.1 c hc).1, lftVar_LC_map_rename (h.1 c hc).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨ih₀ A σ hσ h.1, ih₁ A σ hσ h.2⟩
  case variants =>
    intro T τs V _ ihV A σ hσ h
    have hinst : instantiateValueWithSymbolicIds ν σ (.variants T τs V) =
        .variants T (τs.map (BC.Ty.subst σ))
          (V.map (Option.map (List.map (instantiateValueWithSymbolicIds ν σ)))) := by
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [hinst]
    simp only [BC.Ty.LCv, BC.Variants.LCv_iff] at h ⊢
    intro υs hυs υ hυ
    obtain ⟨υs?, hmem, hυs?⟩ := List.mem_map.mp hυs
    obtain ⟨υs₀, rfl, rfl⟩ := Option.map_eq_some_iff.mp hυs?
    have h₀ := ihV υs₀ hmem A σ hσ (BC.Tys.LCv_iff.mpr (h υs₀ hmem))
    exact BC.Tys.LCv_iff.mp h₀ υ hυ
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A σ hσ h
    simp only [List.map_cons, BC.Tys.LCv]
    exact ⟨ih A σ hσ h.1, ihs A σ hσ h.2⟩
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

private theorem instantiateEnv_id (σ : BC.RenSubst) (Ω : BC.Env) :
    instantiateEnvWithSymbolicIds id σ Ω = substEnv σ Ω := by
  unfold instantiateEnvWithSymbolicIds substEnv
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateValue_id σ p.2)

private theorem operandWithSymbolicIds_identity (op : BC.Operand) :
    operandWithSymbolicIds id op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbolicIds id op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbolicIds id) = ops)
    (t := op)
  case move | copy | lit => intros; simp only [operandWithSymbolicIds]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbolicIds, ih]
  case cons =>
    intro T c τs ops ih
    simp only [operandWithSymbolicIds, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbolicIds_identity (rv : BC.Rvalue) :
    rvalueWithSymbolicIds id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | cast a τ | binOp op a b | fnPtr op =>
      simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_identity]
  | mutBorrow | shrBorrow | resBorrow => rfl

mutual
private theorem statementWithSymbolicIds_identity (s : BC.Statement) :
    statementWithSymbolicIds id s = s := by
  cases s with
  | assign p rv => simp only [statementWithSymbolicIds, rvalueWithSymbolicIds_identity]
  | abort | free | «return» | «break» | «continue» | nop => rfl
  | call p f αs τs ops =>
      have htypes : BC.Ty.substSymbolicIds id = id := funext BC.Ty.substSymbolicIds_id
      have hops : operandWithSymbolicIds id = id := funext operandWithSymbolicIds_identity
      simp only [statementWithSymbolicIds, htypes, hops, List.map_id]
  | callPtr p op ops =>
      have hops : operandWithSymbolicIds id = id := funext operandWithSymbolicIds_identity
      simp only [statementWithSymbolicIds, hops, List.map_id, id_eq]
  | switch p bs fallback =>
      rw [statementWithSymbolicIds, literalBranchesWithSymbolicIds_identity bs,
        fallbackWithSymbolicIds_identity fallback]
  | «match» p bs => rw [statementWithSymbolicIds, constructorBranchesWithSymbolicIds_identity bs]
  | loop b => rw [statementWithSymbolicIds, blockWithSymbolicIds_identity b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbolicIds_identity (b : BC.Block) :
    blockWithSymbolicIds id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbolicIds, statementWithSymbolicIds_identity s, blockWithSymbolicIds_identity b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbolicIds_identity (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchesWithSymbolicIds id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchesWithSymbolicIds]
      congr
      funext k h
      exact blockWithSymbolicIds_identity (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbolicIds_identity (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchesWithSymbolicIds id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchesWithSymbolicIds]
      congr
      funext k h
      exact blockWithSymbolicIds_identity (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbolicIds_identity (fallback : Option BC.Block) :
    fallbackWithSymbolicIds id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbolicIds, blockWithSymbolicIds_identity b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

/-- Live lifetimes do not depend on symbol names. -/
private theorem allLiveLifetimes_of_substSymbolicIds (ρ : SymbolicId → SymbolicId) :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, (τ.substSymbolicIds ρ).LiveLifetimes Γ →
      τ.LiveLifetimes Γ :=
  fun τ {Γ} => (allLiveLifetimes_substSymbolicIds ρ Γ τ).mp

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    CallFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym hty hf hc hi hv hbc
  cases n with
  | zero =>
      exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, trivial, trivial, trivial, trivial⟩
  | succ n =>
      have hopid : operandWithSymbolicIds ν = id := funext (operandWithSymbolicIds_eq_self ν)
      simp only [statementWithSymbolicIds, hopid, List.map_id] at hbc
      cases hbc with
      | call he hdecl hlenα hlenτ hmops hminputs0 hσc hαs0 hτs0 hwargs0 hconstraints0
          hmove0 hcopy0 hforget0 hΩs0 hstart0 hυs0 hops0 hargs0 hout0 hacc0 hdrop hcompat hwrite0
          hOut =>
          injection he with hp hf' hα ht' hop
          subst hp
          subst hf'
          subst hα
          subst ht'
          subst hop
          rename_i f_d m τ_out τ_dest π_dest Ω' σc ΩsL υsL
          subst hσc
          have hout : τ_out =
              BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) f_d.output := by
            rw [hout0, BC.Ty.subst_funSubstParams]
          have hminputs : m = f_d.inputs.length := hmops.trans hminputs0
          have hαs : ∀ α ∈ αs, BC.LftLive Γ α := by
            intro α hα
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
            exact hαs0 i hi
          have hτs : ∀ τ ∈ τs.map (BC.Ty.substSymbolicIds ν), BC.Ty.LiveLifetimes Γ τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
            exact hτs0 j hj
          have hwargs : ∀ τ ∈ τs.map (BC.Ty.substSymbolicIds ν), BC.Ty.WellFormed D Δ.toBC τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
            exact hwargs0 j hj
          have hconstraints : ∀ c ∈ f_d.lifetimeConstraints,
              BC.LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer) := by
            intro c hc
            have h := hconstraints0 c hc
            rwa [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft] at h
          have hmove : ∀ j τ, (τs.map (BC.Ty.substSymbolicIds ν))[j]? = some τ →
              f_d.varIsMove j = true → τ.Moveable D Δ.toBC := by
            intro j τ hj hc
            obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
            exact hmove0 j hj' hc
          have hcopy : ∀ j τ, (τs.map (BC.Ty.substSymbolicIds ν))[j]? = some τ →
              f_d.varIsCopy j = true → BC.Copyable D Δ.toBC τ := by
            intro j τ hj hc
            obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
            exact hcopy0 j hj' hc
          have hforget : ∀ j τ, (τs.map (BC.Ty.substSymbolicIds ν))[j]? = some τ →
              f_d.varIsForget j = true → BC.Forgettable D Δ.toBC Γ ∅ false τ := by
            intro j τ hj hc
            obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
            exact hforget0 j hj' hc
          let Ωs : Nat → BC.Env := fun k => (ΩsL[k]?).getD ⟨[]⟩
          let υs : Nat → BC.Ty := fun k => (υsL[k]?).getD (.var "")
          have hΩs : ∀ k (hk : k < ΩsL.length), Ωs k = ΩsL[k] := by
            intro k hk
            simp [Ωs, List.getElem?_eq_getElem hk]
          have hυs : ∀ k (hk : k < υsL.length), υs k = υsL[k] := by
            intro k hk
            simp [υs, List.getElem?_eq_getElem hk]
          have hstart : Ωs 0 = Ω.toBCWithSymbolicIds ν := by
            rw [hΩs 0 (by omega)]
            exact hstart0
          have hops : ∀ k < m, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ (Ωs k) op (υs k) (Ωs (k + 1)) := by
            intro k hk op hget
            obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
            rw [hΩs k (by omega), hΩs (k + 1) (by omega), hυs k (by omega)]
            exact hops0 k hk'
          have hargs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
              BC.Subtype D Δ.toBC Γ ∅ (υs k)
                (BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) τ) := by
            intro k hk x τ hget
            obtain ⟨hk', hkeq⟩ := List.getElem?_eq_some_iff.mp hget
            have h := hargs0 k (by omega)
            rw [BC.Ty.subst_funSubstParams] at h
            rw [hυs k (by omega)]
            simpa only [hkeq] using h
          have hacc : BC.Env.PlaceProj Γ (Ωs m) p BC.Capa.mut τ_dest π_dest := by
            rw [hΩs m (by omega)]
            exact hacc0
          have hwrite : BC.Env.Write (Ωs m) π_dest τ_out Ω' := by
            rw [hΩs m (by omega)]
            exact hwrite0
          clear_value Ωs υs
          have hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ (Ωs k) (operandWithSymbolicIds ν op) (υs k) (Ωs (k + 1)) := by
            simpa only [hmops, operandWithSymbolicIds_eq_self] using hops
          obtain ⟨Ωls, values, hlstart, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace hinj hf (fun c hc' => .assum (hc hc'))
              hty hstart hsteps hi hv
          have hwf := hD.funDecl hdecl
          have hlenτraw : τs.length = f_d.typeVars.length := by
            simpa only [List.length_map] using hlenτ
          have hwargsRaw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := by
            intro τ hτ
            exact wellFormed_of_namespace hinj
              (hwargs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          obtain ⟨σ, hσlft, hσty, hfresh, hfallback, hfull⟩ :=
            exists_freshSubst_full f_d Γ αs τs (Ωls ops.length)
              hwf.1 hwf.2.1 hlenα hlenτraw
          obtain ⟨hresidual, hargInv, hargFrame, hargVars⟩ :=
            hstages ops.length (Nat.le_refl _)
          have hwvalues (k : Nat) (hk : k < ops.length) :
              (values k).WellFormed D Δ Γ ∅ := by
            apply held_value_wellFormed hargInv
            exact List.mem_reverse.mpr
              (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
          have hinputTypesCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            have hmem : (x, τ) ∈ f_d.inputs := List.mem_of_getElem? hget
            have hwτ : τ.WellFormed D f_d.tyVarCtx := by
              apply hwf.typesWf
              exact List.mem_append_left _ (List.mem_map.mpr
                ⟨(x, τ), List.mem_append_left _ hmem, rfl⟩)
            have hsτ : τ.symbolicIds = ∅ := by
              obtain ⟨-, -, -, -, -, -, -, hsymbols, -⟩ := hwf
              exact hsymbols _ (List.mem_append_left _
                (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩))
            apply input_hasType_subst hD hwf hσlft hσty hlenτraw hwargsRaw hget
            apply hasType_of_namespace_layout hD hinj (hwvalues k hk)
              (substFunDecl_wellFormed hD hlenτraw hwargsRaw hwτ)
              (substFunDecl_substSymbolicIds_layout ν hD hlenτraw.symm hwargsRaw hwτ hsτ).symm
            rw [htypes k hk]
            exact hargs k (by simpa only [hmops] using hk) x τ hget
          have hlargsLive : ∀ τ ∈ τs, τ.LiveLifetimes Γ := by
            intro τ hτ
            exact allLiveLifetimes_of_substSymbolicIds ν τ
              (hτs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          have hlargsRaw : ∀ τ ∈ τs, τ.ValidLifetimes Γ :=
            fun τ hτ => (hlargsLive τ hτ).allValid
          have heargsRaw : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ :=
            BC.Tys.LiveLifetimes.endable hwargsRaw hlargsLive
          have hmoveRaw : ∀ j τ, τs[j]? = some τ → f_d.varIsMove j = true →
              τ.Moveable D Δ.toBC := by
            intro j τ hget hclause
            apply (BC.Ty.isMoveable_substSymbolicIds τ ν).mp
            exact hmove j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hcopyRaw : ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true →
              BC.Copyable D Δ.toBC τ := by
            intro j τ hget hclause
            have h := hcopy j _ (by rw [List.getElem?_map, hget]; rfl) hclause
            rwa [BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _
              (hτsym τ (List.mem_of_getElem? hget))] at h
          have hforgetRaw : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
              BC.Forgettable D Δ.toBC Γ ∅ false τ := by
            intro j τ hget hclause
            apply forgettable_of_namespace hD hinj (hwargsRaw τ (List.mem_of_getElem? hget))
            exact hforget j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
          have hcontext := callee_context_morphism hwf hσlft hconstraints hfresh
          have hcontextEq := callee_liftContext_equiv hwf hσlft hαs hcontext
          have hdeclared := declared_types_subst_wellFormed hD hwf hlenτraw hσty hwargsRaw
          have hentrySource : Env.SimInvariant D Δ Γ
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using hargInv
          have hentryVars : ∀ b ∈ (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).bindings,
              ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
            simpa only [hleninputs] using hargVars
          have hentry := callee_entry (f_d := f_d) (σ := σ) hentrySource hdeclared
          have hinputDeclared : ∀ k < f_d.inputs.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ.freeze ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            have hk' : k < ops.length := by omega
            exact (hinputTypesCaller k hk' x τ hget).mono
              (show BC.Ctx.Le Γ Γ.freeze from ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩)
          have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).ValidLifetimes Γ.freeze := by
            intro τ hτ
            exact BC.Ty.ValidLifetimes.monoLive
              (Γ := Γ) (Γ' := Γ.freeze) (fun _ hα => hα)
              (signature_subst_allValid hwf hσlft hσty hαs hlargsRaw
                (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ))
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hΓ₀ : Γ₀.frozen ⊆ Γ.live := fun α hα => Γ.frozenLive (hf hα)
          have htransport := callee_sourceTransport hD hwf hlenτraw.symm hσlft hσty hfallback
            hfresh hfull hwargsRaw hτsym hlargsLive heargsRaw hmoveRaw hcopyRaw hforgetRaw
            hΓ₀
          have hsig : ∀ α ∈ f_d.lifetimes,
              α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
            fun α hα => List.mem_toFinset.mpr hα
          have hi_lift := hi_e.equiv hcontextEq.1 hcontextEq.2
          have hsaved : FrameTransport (Ωls ops.length) Ω_e.outFrames := by
            rw [hf_e]
            exact FrameTransport.refl _
          have hbchk_f : f_d.BorrowChecks D hwf := hbchk.2 f f_d hdecl
          obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk_f
          have hprepared := htransport.entry ν Ω_e protectedSymbols
          have himported : sourceCallerSymbolicIds f_d σ (Ωls ops.length) ⊆
              sourceEntryImportedSymbolicIds f_d σ (Ωls ops.length) Ω_e protectedSymbols := by
            intro symbol hs
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
          have hentryPrepared : Ω_e.toBCWithSymbolicIds ν =
              instantiateEnvWithSymbolicIds ν σ f_d.env := by
            rw [Env.toBCWithSymbolicIds, hentryImage, callee_env_namespace hwf]
          have hbodyFixed : blockWithSymbolicIds ν f_d.body = f_d.body := by
            apply checking_block_fixed
            intro s hs
            have he := callee_source_symbolicIds_empty hwf
            have hm : s ∈ blockSymbolicIds f_d.body ∪ f_d.output.symbolicIds :=
              Finset.mem_union_left _ hs
            rw [he] at hm
            exact (Finset.notMem_empty s hm).elim
          have hbodyPrepared : BC.EvalBlock D f_d.tyVarCtx
              (f_d.lftCtx hwf.validLftCtx) f_d.env (blockWithSymbolicIds ν f_d.body) Out_b := by
            rw [hbodyFixed]
            exact hbodyBC
          obtain ⟨o_b, hbodyLift, hbodyResult⟩ :=
            hLower n (Nat.lt_succ_self _) hinj hinj
              (fun _ _ => rfl) himported Finset.subset_union_left
              (callee_source_symbolicIds_empty hwf) hprepared
              htransport hty hΓ₀ hc hsig
              (fun p hp => (funDecl_env_wellFormed hwf p hp).toV) hi_lift hentryPrepared hv_e hsaved hbodyPrepared
          have hprefix : Reorg D Δ Γ.freeze Ω_e
              (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Ω_e :=
            Reorg.single (.equiv hcontextEq.1 hcontextEq.2 rfl)
          have hbodyExec := hbodyLift.reorg_prefix hprefix
          cases o_b with
          | outOfFuel =>
              exact ⟨.outOfFuel,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs rfl
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inr (by simp only [Outcome.isOutOfFuel])), trivial, trivial, trivial, trivial⟩
          | abort =>
              exact ⟨.abort,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs rfl
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inl (by simp only [Outcome.isAbort])), trivial, trivial, trivial, trivial⟩
          | state r Γ_b Ω_b =>
              classical
              obtain ⟨ρ, hρ, hsim_b, hnamespace_b, hf_b, hv_b⟩ := hbodyResult
              have hi_b := hsim_b.1
              obtain ⟨ν_b, hinj_b, hagree_b, hsource_b⟩ := hnamespace_b
              obtain ⟨Ξ_b, Ω_s, hmem_b, hcontext_b, hlayout_b, hsig_b, hw_s, hprepared_b⟩ :=
                SourceOutcomeWithSymbolicIds.preimage hsource_b fun Ξ Ω hm hu => by
                  obtain ⟨_, _, he, -⟩ := hbodyOut _ hm
                  subst hu
                  cases he
              obtain ⟨Ξ, Ω', he, hbottoms, houtput, hle⟩ := hbodyOut _ hmem_b
              cases he
              obtain ⟨τ_s, hlookup_s, hsub_s⟩ := houtput
              have hwτ_s := lookupVar_wellFormed hw_s hlookup_s
              have houtputSymbols : f_d.output.symbolicIds = ∅ := by
                obtain ⟨-, -, -, -, -, -, -, hsymbols, -⟩ := hwf
                exact hsymbols _ (List.mem_append_right _ (List.mem_singleton_self _))
              have houtputFixed : f_d.output.substSymbolicIds ρ = f_d.output := by
                calc
                  f_d.output.substSymbolicIds ρ = f_d.output.substSymbolicIds id :=
                    BC.Ty.substSymbolicIds_congr _ (by simp [houtputSymbols])
                  _ = f_d.output := BC.Ty.substSymbolicIds_id _
              have hwout_s : f_d.output.WellFormed D f_d.tyVarCtx := by
                exact hwf.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _))
              have hsub_ρ := hsub_s.substSymbolicIds_of_compatRec hD
                (fun hw hl => hw.compat_substSymbolicIds hl ρ) hwτ_s.toL hwτ_s.1
                (BC.Ty.WellFormed.closed _ hwout_s)
              rw [houtputFixed] at hsub_ρ
              have houtputNS : instantiateValueWithSymbolicIds ν σ f_d.output =
                  (f_d.output.subst σ).substSymbolicIds ν :=
                instantiate_source_value_namespace σ ν ν (fun _ _ => rfl)
                  f_d.output hwout_s.toL houtputSymbols
              have hsub_inst : BC.Subtype D Δ.toBC Γ_b ∅
                  (instantiateValueWithSymbolicIds ν σ (τ_s.substSymbolicIds ρ))
                  ((f_d.output.subst σ).substSymbolicIds ν) := by
                rw [hcontext_b, ← houtputNS]
                exact callee_subtype_namespace ν hinj hD hwf hlenτraw hσlft hσty hfresh
                  (fun α ha => Ξ_b.frozenLive (hsig_b α ha))
                  hwargsRaw hlargsRaw hforgetRaw
                  (hwτ_s.substSymbolicIds ρ) hwout_s hsub_ρ
              have hlookup_inst :
                  (instantiateEnvWithSymbolicIds ν σ (Ω_s.substSymbolicIds ρ)).lookupVar BC.outVar =
                    some (instantiateValueWithSymbolicIds ν σ (τ_s.substSymbolicIds ρ)) := by
                rw [instantiate_lookupVar, lookupVar_substSymbolicIds, hlookup_s]
                rfl
              obtain ⟨τ_actual, hlookup_actual, hlayout_out⟩ :=
                layout_lookupVar hlayout_b hlookup_inst
              have hw_actual := lookupVar_wellFormed
                (actual_source_wellFormed hi_b ν_b) hlookup_actual
              have hσLC : ∀ a, (σ.applyTy a).ClosedIn [] := by
                intro a
                by_cases ha : a ∈ f_d.typeVars
                · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
                  exact BC.Ty.WellFormed.closed _
                    (hwargsRaw _ (List.mem_of_getElem? (hσty j a hj)))
                · rw [hfallback a ha]
                  simp [BC.Ty.ClosedIn]
              have hsub_actual : BC.Subtype D Δ.toBC Γ_b ∅ τ_actual
                  ((f_d.output.subst σ).substSymbolicIds ν) :=
                .trans (hlayout_out.symm.subtypeV hD Δ.toBC Γ_b ∅
                  (callee_instantiate_wellFormedV ν hinj hD hwf hlenτraw hσty hwargsRaw
                    (hwτ_s.substSymbolicIds ρ))
                  hw_actual).2 hsub_inst
              have hsupport : (f_d.output.subst σ).symbolicIds ⊆
                  sourceEntryImportedSymbolicIds f_d σ (Ωls ops.length) Ω_e protectedSymbols ∪
                    (blockSymbolicIds f_d.body ∪ f_d.output.symbolicIds) := by
                intro symbol hs
                exact Finset.mem_union_left _
                  (himported (declared_subst_symbolicIds (Ωls ops.length) hfallback houtputSymbols hs))
              obtain ⟨τ_raw, hlookup_raw, hsub_raw⟩ :=
                return_bound_pullback_namespace hD hi_b hinj_b hagree_b hsupport
                  (BC.Ty.WellFormed.closed _
                    (callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s))
                  hlookup_actual hsub_actual
              obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
              have hid : χ ∘ ν = id := funext hχ
              have houtputLayout : BC.Ty.LayoutEquivalent D
                  ((f_d.output.subst σ).substSymbolicIds ν) τ_out := by
                rw [hout]
                exact ((subst_layoutEquivalent_substFunDecl_of_signature hD hwf hσlft hσty
                  hlenτraw hwargsRaw (List.mem_append_right _
                    (List.mem_singleton_self _))).1.substSymbolicIds ν).trans
                  (substFunDecl_substSymbolicIds_layout ν hD hlenτraw.symm hwargsRaw
                    hwout_s houtputSymbols)
              have hrawLayout := houtputLayout.substSymbolicIds χ
              simp only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] at hrawLayout
              have hwraw := callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s
              have hwdesired := layout_wellFormed hD hrawLayout hwraw.toL
                (BC.Ty.WellFormed.closed _ hwraw)
              have hsub_desired : BC.Subtype D Δ.toBC Γ_b ∅ τ_raw (τ_out.substSymbolicIds χ) :=
                .trans hsub_raw (hrawLayout.subtypeRecCS hD .regular Δ.toBC Γ_b ∅
                  (BC.Ty.WellFormed.closed _ hwraw)
                  ((hrawLayout.closed_iff hD).mp (BC.Ty.WellFormed.closed _ hwraw)) hwraw.toL
                  hwdesired).1
              have hvalid_out : (f_d.output.subst σ).ValidLifetimes Γ_b := by
                rw [hcontext_b]
                exact BC.Ty.ValidLifetimes.monoLive
                  (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inl ha))
                  (signature_subst_allValid hwf hσlft hσty hαs hlargsRaw
                    (fun τ hτ => (hwargsRaw τ hτ).closed)
                    (List.mem_append_right _ (List.mem_singleton_self _)))
              have hmove_out : (f_d.output.subst σ).Moveable D Δ.toBC := by
                obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmove_s⟩ := hwf
                exact callee_moveable_subst hσty hmoveRaw hmove_s
              have hvalid_desired := (hrawLayout.allValidLifetimes Γ_b).mp hvalid_out
              have hmove_desired := (hrawLayout.isMoveable Δ.toBC).mp hmove_out
              obtain ⟨i_o, j_o, old_out, v_out, Ω_w, Ω_r,
                hget_out, hplace_out, hwiden_out, htype_out, hwrite_out,
                hmove_out_rt, hi_r, himage_r, hframes_r, hv_r, hi_w, hlook_w, hΩ_r⟩ :=
                widen_move_named_root_framed hi_b hv_b hlookup_raw hsub_desired
                  hvalid_desired hmove_desired
              have hreturned : v_out.toBCWithSymbolicIds ν = τ_out := by
                rw [Value.toBCWithSymbolicIds, htype_out]
                exact namespace_image_of_layout hχ houtputLayout
              have hbottoms_raw : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
                  ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ') := by
                intro x τ hmem
                obtain ⟨τ', hl⟩ := hbottoms x τ hmem
                exact return_bottom_lookup_namespace hlayout_b hl
              obtain ⟨hd_r, hi_pop, hpop_image, hpop_values, hpop_scope⟩ :=
                return_frame_cleanup_held hwf hentrySubtype hbodyExec hwrite_out
                  hmove_out_rt hi_r hbottoms_raw hget_out himage_r
              have hover_frame : ∀ bv ∈ Ω_w.curFrame.bindings, Overwritable Ω_w bv.2 :=
                hi_w.curFrame_overwritable_of_move hlook_w hmove_out_rt.moveable_of_move
                  (by rw [← hΩ_r]; exact hd_r)
              have hle_b : Γ_b.Le Γ.freeze := by
                rw [hcontext_b]
                have hlift := liftContext_le hσlft hfresh
                  (fun α ha => (f_d.lftCtx hwf.validLftCtx).frozenLive (hsig α ha)) hle
                exact ⟨fun α ha => hcontextEq.2.1 α (hlift.1 α ha),
                  fun α ha => hcontextEq.2.2.1 α (hlift.2.1 α ha),
                  fun α β hab => hcontextEq.2.2.2 α β (hlift.2.2 α β hab)⟩
              have hcon_b : ∀ c ∈ Γ.constraints,
                  BC.LftLe Γ_b (some c.shorter) (some c.longer) := by
                rw [hcontext_b]
                exact fun c hc => liftContext_caller_constraint hc
              have hframe_r : FrameTransport (Ωls ops.length) Ω_r.outFrames := by
                rw [hframes_r]
                exact hsaved.trans hf_b
              obtain ⟨hi_return, hreturn_image, hreturn_frame, hv_return⟩ :=
                restore_call_return_framed hle_b hcon_b hf
                  hi.core.wellFormedAndLive.tyVarsWf
                  hv_r hframe_r hargInv.core.outerFrozen hi_r hd_r
              have hcaller_image : Ω_r.popFrame.toBCWithSymbolicIds ν = Ωs m := by
                rw [Env.toBCWithSymbolicIds, hreturn_image]
                simpa only [Env.toBCWithSymbolicIds, hmops] using hresidual
              have hacc_return : BC.Env.PlaceProj Γ (Ω_r.popFrame.toBCWithSymbolicIds ν)
                  p .mut τ_dest π_dest := by
                rw [hcaller_image]
                exact hacc
              have hwrite_return : BC.Env.Write (Ω_r.popFrame.toBCWithSymbolicIds ν)
                  π_dest τ_out Ω' := by
                rw [hcaller_image]
                exact hwrite
              have hmoved : v_out.toBC.Moveable D Δ.toBC := by
                rw [htype_out]
                exact hmove_desired
              obtain ⟨v_dest, π_runtime, Ω_dest, hplace_dest, hforget_dest,
                hcompat_dest, hwrite_dest, hi_final, himage_final, hframes_final, hv_final⟩ :=
                store_held_result_namespace hinj hi_return hv_return hreturned hmoved
                  hacc_return hdrop hcompat hwrite_return
              have hover_dest := hi_return.overwritable_held_place hplace_dest hforget_dest
              have hmember : BC.Outcome.state .unit Γ
                  ((Ω_dest.pushAnon v_dest).toBCWithSymbolicIds ν) ∈ Out := by
                rw [himage_final, hOut]
                exact Set.mem_singleton _
              refine ⟨.state .unit Γ (Ω_dest.pushAnon v_dest),
                .callBodyReturn (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs rfl hσlft hσty hlstart
                  hchain hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  hle_b hplace_out hwiden_out hwrite_out hover_frame hmove_out_rt hd_r rfl
                  hplace_dest hcompat_dest hforget_dest hover_dest hwrite_dest rfl rfl,
                ⟨hi_final, ν, hinj, hmember⟩,
                ⟨ν, hinj, fun _ _ => rfl, hmember⟩, ⟨?_, hv_final⟩, ?_⟩
              · rw [hframes_final]
                simpa only [hargFrame] using hreturn_frame
              · have hargsCaller : CallerTransport Ω (Ωls ops.length) := by
                  rw [← hlstart]
                  exact CallerTransport.of_chain (fun k hk =>
                    EvalOp.callerTransport (hchain k hk ops[k] (List.getElem?_eq_getElem hk)))
                have hout_mem : (BC.Binder.anon, v_out) ∈
                    (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                  rw [Env.bindings_consAnonList]
                  exact List.mem_append_left _ (by simp)
                have hPv : CallOutputValue D Δ Γ ν f αs τs v_out := by
                  refine ⟨held_value_wellFormed hi_return (List.mem_singleton_self _),
                    hi_return.core.wellFormedAndLive.allLive _ hout_mem, ?_⟩
                  intro f_d' hdecl'
                  obtain rfl := hdecl.unique hdecl'
                  rw [hreturned, hout]
                intro x u' hmem
                exact OutcomeCallerFrame.of_return_mem hargsCaller hframe_r hwrite_dest hPv hmem
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he
      | loop he | callPtr he =>
          cases he

end BorrowCheck.LLBCA.Call
