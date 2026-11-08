module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem moveable_subst {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {σ : BC.RenSubst}
    (hvars : ∀ a, BC.TyVarMove Δ a → (σ.applyTy a).isMoveable D Δ') :
    ∀ {v : BC.Value}, v.isMoveable D Δ → (v.subst σ).isMoveable D Δ' := by
  intro v h
  induction h with
  | lit hv => subst hv; simp only [BC.Value.subst]; exact .lit rfl
  | var hv ha =>
      subst hv
      simpa only [BC.Value.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using hvars _ ha
  | symbolic hv => subst hv; simp only [BC.Value.subst]; exact .symbolic rfl
  | mutBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .shrBorrow rfl
  | resBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .resBorrow rfl
  | box hv => subst hv; simp only [BC.Value.subst]; exact .box rfl
  | bot hv => subst hv; simp only [BC.Value.subst]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [BC.Value.subst]; exact .fnPtr rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [BC.Value.subst]
      exact .ifThenElse rfl ih₀ ih₁
  | tuple hv _ ih =>
      subst hv
      simp only [BC.Value.subst]
      refine .tuple rfl fun i hi => ?_
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv _ ih =>
      subst hv
      simp only [BC.Value.subst]
      refine .cons rfl fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | adt hv hd hm hlen _ ih =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adt rfl hd hm (by simpa only [List.length_map] using hlen) fun j hj hC => ?_
      have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using ih j hj' hC
  | @mutLoan _ α τ hv hα _ ih =>
      subst hv
      cases α with
      | none =>
          simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
          exact .mutLoan (α := none) rfl rfl ih
      | some a => cases hα
  | @shrLoan _ α τ hv hα _ ih =>
      subst hv
      cases α with
      | none =>
          simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
          exact .shrLoan (α := none) rfl rfl ih
      | some a => cases hα
  | @resLoan _ α β τ_p τ_c τ_f hv hα hβ _ ih =>
      subst hv
      cases α with
      | none =>
          cases β with
          | none =>
              simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
              exact .resLoan (α := none) (β := none) rfl rfl rfl ih
          | some b => cases hβ
      | some a => cases hα

theorem callee_moveable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Value} {v : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ)
    (h : v.isMoveable D f_d.tyVarCtx) : (v.subst σ).isMoveable D Δ := by
  apply moveable_subst ?_ h
  intro a ha
  simp only [BC.TyVarMove, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hc, he⟩ | ⟨i, hi, hf, he⟩
  · injection he with hn hc
    have hget := hσ i _ (List.getElem?_eq_getElem hi)
    rw [← hn] at hget
    exact hargs i _ hget hm
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap

theorem copyable_subst {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {σ : BC.RenSubst}
    (hvars : ∀ a, BC.TyVarCopy Δ a → BC.Copyable D Δ' (σ.applyTy a)) :
    ∀ {v : BC.Value}, BC.Copyable D Δ v → BC.Copyable D Δ' (v.subst σ) := by
  intro v h
  induction h with
  | lit hv => subst hv; simp only [BC.Value.subst]; exact .lit rfl
  | var hv ha =>
      subst hv
      simpa only [BC.Value.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using hvars _ ha
  | shrBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some]
      exact .shrBorrow rfl
  | tuple hv _ ih =>
      subst hv
      simp only [BC.Value.subst]
      refine .tuple rfl fun i hi => ?_
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | shrLoan hv _ ih =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | symbolic hv => subst hv; simp only [BC.Value.subst]; exact .symbolic rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [BC.Value.subst]
      exact .ifThenElse rfl ih₀ ih₁
  | fnPtr hv => subst hv; simp only [BC.Value.subst]; exact .fnPtr rfl
  | @adt _ T T_d C αs τs hv hd hC hlen _ ih =>
      subst hv
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adt (αs := αs.map σ.lft) (τs := τs.map (BC.Value.subst σ)) ?_ hd hC
        (by simpa only [List.length_map] using hlen) fun j hj hCj => ?_
      · simp only [List.map_map, Function.comp_def, Option.map_some]
      · have hj' := hj
        simp only [List.length_map] at hj'
        simpa only [List.getElem_map] using ih j hj' hCj
  | cons hv _ ih =>
      subst hv
      simp only [BC.Value.subst]
      refine .cons rfl fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)

/-- A copy-selected type variable of a callee is instantiated by a type argument
whose copy clause is set. -/
private theorem callee_copy_selected {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {τs : List BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    {a : String} (ha : BC.TyVarCopy f_d.tyVarCtx a) :
    ∃ j, τs[j]? = some (σ.applyTy a) ∧ f_d.copyClause j = true := by
  simp only [BC.TyVarCopy, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hc, he⟩ | ⟨i, hi, hf, he⟩
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap
  · injection he with hn _
    have hget := hσ i _ (List.getElem?_eq_getElem hi)
    rw [← hn] at hget
    exact ⟨i, hget, hc⟩
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap

/-- A callee's copyability, instantiated at the call's type arguments: the
copy-selected arguments are copyable (the copy-clause premise of `Eval-Call`). -/
theorem callee_copyable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {τs : List BC.Value} {v : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.copyClause j = true → BC.Copyable D Δ τ)
    (h : BC.Copyable D f_d.tyVarCtx v) :
    BC.Copyable D Δ (v.subst σ) := by
  refine copyable_subst (fun a ha => ?_) h
  obtain ⟨j, hj, hc⟩ := callee_copy_selected hσ ha
  exact hargs j _ hj hc

private theorem copy_wellFormed_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {v v' : BC.Value} (h : BC.Copy D Δ v v') :
    v.WellFormedV D Δ → v'.WellFormedV D Δ ∧ BC.Compat D v v' := by
  induction h with
  | lit hv ho | symbolic hv ho | var hv ho hc | shrBorrow hv ho | fnPtr hv ho =>
      subst hv; subst ho
      exact fun hw => ⟨hw, .refl⟩
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      intro hw
      have hw := BC.Value.WellFormedV.ifThenElse_iff.mp hw
      obtain ⟨hw₀, hc₀⟩ := ih₀ hw.2.1
      obtain ⟨hw₁, hc₁⟩ := ih₁ hw.2.2
      refine ⟨BC.Value.WellFormedV.ifThenElse_iff.mpr
        ⟨hc₀.symm.trans (hw.1.trans hc₁), hw₀, hw₁⟩, ?_⟩
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl)
          (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm
  | tuple hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw
      have hw := BC.Value.WellFormedV.tuple_iff.mp hw
      constructor
      · refine BC.Value.WellFormedV.tuple_iff.mpr ?_
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (ih i (by omega) (hw _ (List.getElem_mem (by omega)))).1
      · exact .tuple rfl rfl hlen
          (fun i hi => (ih i hi (hw _ (List.getElem_mem hi))).2)
  | shrLoan hv hs ih =>
      subst hv
      intro hw
      obtain ⟨hw', hc⟩ := ih (BC.Value.WellFormedV.shrLoan_iff.mp hw).1
      exact ⟨hw', .shrLoan rfl hc⟩
  | adt hv ho _ _ _ _ =>
      subst hv; subst ho
      exact fun hw => ⟨hw, .refl⟩
  | @cons _ _ T n τs υs υs' hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenf, hcompat⟩, hυs⟩ :=
        BC.Value.WellFormedV.cons_iff.mp hw
      have hresults := fun k (hk : k < υs.length) => ih k hk (hυs _ (List.getElem_mem hk))
      have hcompat' : ∀ k (hk : k < (T_d.fieldTypes n
          (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < υs'.length),
          BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
            υs'[k] := by
        intro k hk hk'
        exact (hcompat k hk (by omega)).trans (hresults k (by omega)).2
      refine ⟨BC.Value.WellFormedV.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, hn, by omega,
        hcompat'⟩, ?_⟩, ?_⟩
      · intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (hresults i (by omega)).1
      · have hfold : ∀ (ws : List BC.Value) (hlw : ws.length = (T_d.fieldTypes n
            (List.replicate T_d.lifetimes.length none) τs).length),
            (∀ k (hk : k < (T_d.fieldTypes n
              (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < ws.length),
              BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
                ws[k]) →
            BC.Compat D (.cons T n τs ws)
              (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) := by
          intro ws hlw hws
          exact .consAdtOld rfl rfl hd (by simp) rfl (fun j _ => .refl) hn rfl hlw
            (fun k hk => (hws k (by omega) hk).symm) hlenτ.symm
        exact (hfold υs (by omega) hcompat).trans (hfold υs' (by omega) hcompat').symm

theorem copy_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {v v' : BC.Value} (h : BC.Copy D Δ v v') :
    v.WellFormedV D Δ → v'.WellFormedV D Δ :=
  fun hw => (copy_wellFormed_compat h hw).1

/-- A copy is a subtype of its source, in every context, enclosing shared-loan set and
    mode: `Copy-SharedLoan` strips a shared loan, which `Subtype-SharedLoan-Right` adds
    back; every other rule keeps the type or proceeds componentwise. -/
theorem copy_subtypeM {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v v' : BC.Value}
    (h : BC.Copy D Δ v v') :
    ∀ (Δ' : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet) (m : BC.SubtypeMode),
      BC.SubtypeM D Δ' Γ Α m v' v := by
  induction h with
  | lit hv ho =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .refl
  | var hv ho hc =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .refl
  | shrBorrow hv ho =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .refl
  | tuple hv ho hlen hs ih =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .tuple rfl rfl hlen.symm fun i hi => ih i (by omega) Δ' Γ Α m
  | shrLoan hv hs ih =>
      subst hv
      intro Δ' Γ Α m
      exact .shrLoanRightOld rfl rfl (ih Δ' Γ _ m)
  | symbolic hv ho =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .refl
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .ifThenElse rfl rfl (ih₀ Δ' Γ Α m) (ih₁ Δ' Γ Α m)
  | fnPtr hv ho =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .refl
  | adt hv ho hd hC hlen hargs =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .refl
  | cons hv ho hlen hs ih =>
      subst hv; subst ho
      intro Δ' Γ Α m
      exact .cons rfl rfl rfl (fun j _ => .refl) hlen.symm
        fun k hk => ih k (by omega) Δ' Γ Α m

/-- Every copyable type has a copy. -/
theorem Copyable.exists_copy {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : BC.Copyable D Δ τ) : ∃ τ', BC.Copy D Δ τ τ' := by
  induction h with
  | lit hv =>
      subst hv
      exact ⟨_, .lit rfl rfl⟩
  | var hv hc =>
      subst hv
      exact ⟨_, .var rfl rfl hc⟩
  | shrBorrow hv =>
      subst hv
      exact ⟨_, .shrBorrow rfl rfl⟩
  | @tuple _ τs hv hs ih =>
      subst hv
      classical
      let τs' : List BC.Value := List.ofFn fun i : Fin τs.length => (ih i.val i.isLt).choose
      exact ⟨.tuple τs', .tuple rfl rfl (by simp [τs']) fun i hi => by
        simpa [τs'] using (ih i hi).choose_spec⟩
  | shrLoan hv hs ih =>
      subst hv
      obtain ⟨τ', hτ'⟩ := ih
      exact ⟨τ', .shrLoan rfl hτ'⟩
  | symbolic hv =>
      subst hv
      exact ⟨_, .symbolic rfl rfl⟩
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      obtain ⟨τ'₀, h'₀⟩ := ih₀
      obtain ⟨τ'₁, h'₁⟩ := ih₁
      exact ⟨_, .ifThenElse rfl rfl h'₀ h'₁⟩
  | fnPtr hv =>
      subst hv
      exact ⟨_, .fnPtr rfl rfl⟩
  | adt hv hd hC hlen hargs =>
      subst hv
      exact ⟨_, .adt rfl rfl hd hC hlen hargs⟩
  | @cons _ T n τs υs hv hs ih =>
      subst hv
      classical
      let υs' : List BC.Value := List.ofFn fun i : Fin υs.length => (ih i.val i.isLt).choose
      exact ⟨.cons T n τs υs', .cons rfl rfl (by simp [υs']) fun i hi => by
        simpa [υs'] using (ih i hi).choose_spec⟩

/-- `CopyApprox D Δ Γ τ_a τ_i`: the value `τ_a` is `τ_i` in which some components were
    replaced by a copy of themselves. This proof-only relation relates the result of an
    instantiated operand to the instantiation of the generic result: a callee copying a
    value of a copy-selected type variable `a` gets `a`, while the instantiated copy of
    `σ(a)` is `copy(σ(a))`, which may have lost shared loans. A copied component is
    valid in `Γ`, so that the loans re-added by subtyping are valid. -/
inductive CopyApprox (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.Value → BC.Value → Prop where
  | refl {τ_a τ_i : BC.Value} : τ_a = τ_i → CopyApprox D Δ Γ τ_a τ_i
  | copy {τ_a τ_i : BC.Value} :
      BC.Copy D Δ τ_i τ_a → τ_i.AllValidLifetimes Γ → CopyApprox D Δ Γ τ_a τ_i
  | tuple {τ_a τ_i : BC.Value} {τs_a τs_i : List BC.Value} :
      τ_a = .tuple τs_a → τ_i = .tuple τs_i →
      (hlen : τs_a.length = τs_i.length) →
      (∀ k (hk : k < τs_a.length), CopyApprox D Δ Γ τs_a[k] τs_i[k]) →
      CopyApprox D Δ Γ τ_a τ_i
  | box {τ_a τ_i υ_a υ_i : BC.Value} :
      τ_a = .box υ_a → τ_i = .box υ_i → CopyApprox D Δ Γ υ_a υ_i →
      CopyApprox D Δ Γ τ_a τ_i
  | cons {τ_a τ_i : BC.Value} {T : String} {n : Nat} {τs υs_a υs_i : List BC.Value} :
      τ_a = .cons T n τs υs_a → τ_i = .cons T n τs υs_i →
      (hlen : υs_a.length = υs_i.length) →
      (∀ k (hk : k < υs_a.length), CopyApprox D Δ Γ υs_a[k] υs_i[k]) →
      CopyApprox D Δ Γ τ_a τ_i
  | ifThenElse {τ_a τ_i τ₀_a τ₁_a τ₀_i τ₁_i : BC.Value} {s : SymbolId} :
      τ_a = .ifThenElse s τ₀_a τ₁_a → τ_i = .ifThenElse s τ₀_i τ₁_i →
      CopyApprox D Δ Γ τ₀_a τ₀_i → CopyApprox D Δ Γ τ₁_a τ₁_i →
      CopyApprox D Δ Γ τ_a τ_i

theorem CopyApprox.subtypeM {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Value} (h : CopyApprox D Δ Γ τ_a τ_i) :
    ∀ (Δ' : BC.TyVarCtx) (Γ' : BC.LftCtx) (Α : BC.LftSet) (m : BC.SubtypeMode),
      BC.SubtypeM D Δ' Γ' Α m τ_a τ_i := by
  induction h with
  | refl he =>
      subst he
      intro Δ' Γ' Α m
      exact .refl
  | copy hc hv =>
      intro Δ' Γ' Α m
      exact copy_subtypeM hc Δ' Γ' Α m
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      intro Δ' Γ' Α m
      exact .tuple rfl rfl hlen fun k hk => ih k hk Δ' Γ' Α m
  | box ha hi hs ih =>
      subst ha; subst hi
      intro Δ' Γ' Α m
      exact .box rfl rfl (ih Δ' Γ' Α m)
  | cons ha hi hlen hs ih =>
      subst ha; subst hi
      intro Δ' Γ' Α m
      exact .cons rfl rfl rfl (fun j _ => .refl) hlen fun k hk => ih k hk Δ' Γ' Α m
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      intro Δ' Γ' Α m
      exact .ifThenElse rfl rfl (ih₀ Δ' Γ' Α m) (ih₁ Δ' Γ' Α m)

/-- Validity transfers from an approximation to the approximated value: the copied
    components are valid by construction. -/
theorem CopyApprox.allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Value} (h : CopyApprox D Δ Γ τ_a τ_i) :
    τ_a.AllValidLifetimes Γ → τ_i.AllValidLifetimes Γ := by
  induction h with
  | refl he =>
      subst he
      exact id
  | copy hc hv =>
      exact fun _ => hv
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      rw [BC.Value.AllValidLifetimes_tuple] at hw ⊢
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      exact ih k (by omega) (hw _ (List.getElem_mem _))
  | box ha hi hs ih =>
      subst ha; subst hi
      intro hw
      exact BC.Value.AllValidLifetimes_box.mpr (ih (BC.Value.AllValidLifetimes_box.mp hw))
  | cons ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      rw [BC.Value.AllValidLifetimes_cons] at hw ⊢
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      exact ih k (by omega) (hw _ (List.getElem_mem _))
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      intro hw
      have hw' := BC.Value.AllValidLifetimes_ifThenElse.mp hw
      exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨ih₀ hw'.1, ih₁ hw'.2⟩

/-- A literal type is only approximated by itself (its copy is itself). -/
theorem CopyApprox.eq_lit {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a : BC.Value} {l : BC.Literal.Ty} (h : CopyApprox D Δ Γ τ_a (.lit l)) :
    τ_a = .lit l := by
  cases h with
  | refl he => exact he
  | copy hc hv =>
      cases hc with
      | lit hv ho =>
          cases hv
          exact ho
      | var hv | shrBorrow hv | tuple hv | shrLoan hv | symbolic hv | ifThenElse hv
      | fnPtr hv | adt hv | cons hv => cases hv
  | tuple ha hi | box ha hi | cons ha hi | ifThenElse ha hi => cases hi

/-- A function-pointer type is only approximated by itself (its copy is itself). -/
theorem CopyApprox.eq_fnPtr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a : BC.Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ : BC.Value} (h : CopyApprox D Δ Γ τ_a (.fnPtr n C τs τ)) :
    τ_a = .fnPtr n C τs τ := by
  cases h with
  | refl he => exact he
  | copy hc hv =>
      cases hc with
      | fnPtr hv ho =>
          cases hv
          exact ho
      | lit hv | var hv | shrBorrow hv | tuple hv | shrLoan hv | symbolic hv
      | ifThenElse hv | adt hv | cons hv => cases hv
  | tuple ha hi | box ha hi | cons ha hi | ifThenElse ha hi => cases hi

/-- The copy judgement under a substitution whose copy-selected type variables are
    instantiated by copyable types valid in `Γ`: the instantiated copy exists and
    approximates the instantiation of the generic copy (`Copy-Var` gives `a`, while
    `σ(a)` is copied to `copy(σ(a))`). -/
theorem copy_subst_approx {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.RenSubst}
    (hvars : ∀ a, BC.TyVarCopy Δ a → BC.Copyable D Δ' (σ.applyTy a))
    (hvalid : ∀ a, BC.TyVarCopy Δ a → (σ.applyTy a).AllValidLifetimes Γ) :
    ∀ {v v' : BC.Value}, BC.Copy D Δ v v' →
      ∃ v_a, BC.Copy D Δ' (v.subst σ) v_a ∧ CopyApprox D Δ' Γ v_a (v'.subst σ) := by
  intro v v' h
  induction h with
  | lit hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact ⟨_, .lit rfl rfl, .refl rfl⟩
  | @var _ _ name hv ho hc =>
      subst hv; subst ho
      have he : (BC.Value.var name).subst σ = σ.applyTy name := by
        simp only [BC.Value.subst, BC.RenSubst.toSubst_ty]
      rw [he]
      obtain ⟨τ', hτ'⟩ := Copyable.exists_copy (hvars _ hc)
      exact ⟨τ', hτ', .copy hτ' (hvalid _ hc)⟩
  | shrBorrow hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some]
      exact ⟨_, .shrBorrow rfl rfl, .refl rfl⟩
  | @tuple _ _ τs τs' hv ho hlen hs ih =>
      subst hv; subst ho
      classical
      let τs_a : List BC.Value :=
        List.ofFn fun i : Fin τs.length => (ih i.val i.isLt).choose
      simp only [BC.Value.subst]
      refine ⟨.tuple τs_a, .tuple rfl rfl (by simp [τs_a]) fun i hi => ?_,
        .tuple rfl rfl (by simp [τs_a, hlen]) fun k hk => ?_⟩
      · have hi' : i < τs.length := by simpa using hi
        simpa [τs_a] using (ih i hi').choose_spec.1
      · have hk' : k < τs.length := by simpa [τs_a] using hk
        simpa [τs_a] using (ih k hk').choose_spec.2
  | shrLoan hv hs ih =>
      subst hv
      obtain ⟨v_a, hc, ha⟩ := ih
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact ⟨v_a, .shrLoan rfl hc, ha⟩
  | symbolic hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact ⟨_, .symbolic rfl rfl, .refl rfl⟩
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      obtain ⟨v₀, hc₀, ha₀⟩ := ih₀
      obtain ⟨v₁, hc₁, ha₁⟩ := ih₁
      simp only [BC.Value.subst]
      exact ⟨_, .ifThenElse rfl rfl hc₀ hc₁, .ifThenElse rfl rfl ha₀ ha₁⟩
  | fnPtr hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact ⟨_, .fnPtr rfl rfl, .refl rfl⟩
  | @adt _ _ T T_d C αs τs hv ho hd hC hlen hargs =>
      subst hv; subst ho
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      have hαs : ((αs.map Option.some).map (Option.map σ.lft)).map BC.LftVar.ofOpt =
          ((αs.map σ.lft).map Option.some).map BC.LftVar.ofOpt := by
        simp only [List.map_map, Function.comp_def, Option.map_some]
      rw [hαs]
      refine ⟨_, .adt rfl rfl hd hC (by simpa only [List.length_map] using hlen)
        fun j hj hCj => ?_, .refl rfl⟩
      have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using copyable_subst hvars (hargs j hj' hCj)
  | @cons _ _ T n τs υs υs' hv ho hlen hs ih =>
      subst hv; subst ho
      classical
      let υs_a : List BC.Value :=
        List.ofFn fun i : Fin υs.length => (ih i.val i.isLt).choose
      simp only [BC.Value.subst]
      refine ⟨.cons T n (τs.map (BC.Value.subst σ)) υs_a,
        .cons rfl rfl (by simp [υs_a]) fun i hi => ?_,
        .cons rfl rfl (by simp [υs_a, hlen]) fun k hk => ?_⟩
      · have hi' : i < υs.length := by simpa using hi
        simpa [υs_a] using (ih i hi').choose_spec.1
      · have hk' : k < υs.length := by simpa [υs_a] using hk
        simpa [υs_a] using (ih k hk').choose_spec.2

/-- An approximation of a well-formed value is well formed and compatible with it. -/
theorem CopyApprox.wellFormed_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Value} (h : CopyApprox D Δ Γ τ_a τ_i) :
    τ_i.WellFormedV D Δ → τ_a.WellFormedV D Δ ∧ BC.Compat D τ_i τ_a := by
  induction h with
  | refl he =>
      subst he
      exact fun hw => ⟨hw, .refl⟩
  | copy hc hv =>
      exact copy_wellFormed_compat hc
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      have hw := BC.Value.WellFormedV.tuple_iff.mp hw
      constructor
      · refine BC.Value.WellFormedV.tuple_iff.mpr ?_
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (ih k hk (hw _ (List.getElem_mem (by omega)))).1
      · exact .tuple rfl rfl hlen.symm
          (fun k hk => (ih k (by omega) (hw _ (List.getElem_mem hk))).2)
  | box ha hi hs ih =>
      subst ha; subst hi
      intro hw
      obtain ⟨hw', hc⟩ := ih (BC.Value.WellFormedV.box_iff.mp hw)
      exact ⟨BC.Value.WellFormedV.box_iff.mpr hw', .box rfl rfl hc⟩
  | @cons _ _ T n τs υs_a υs_i ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenf, hcompat⟩, hυs⟩ :=
        BC.Value.WellFormedV.cons_iff.mp hw
      have hresults := fun k (hk : k < υs_a.length) =>
        ih k hk (hυs _ (List.getElem_mem (by omega)))
      have hcompat' : ∀ k (hk : k < (T_d.fieldTypes n
          (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < υs_a.length),
          BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
            υs_a[k] := by
        intro k hk hk'
        exact (hcompat k hk (by omega)).trans (hresults k hk').2
      refine ⟨BC.Value.WellFormedV.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, hn, by omega,
        hcompat'⟩, ?_⟩, ?_⟩
      · intro w hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
        exact (hresults k hk).1
      · have hfold : ∀ (ws : List BC.Value) (hlw : ws.length = (T_d.fieldTypes n
            (List.replicate T_d.lifetimes.length none) τs).length),
            (∀ k (hk : k < (T_d.fieldTypes n
              (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < ws.length),
              BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
                ws[k]) →
            BC.Compat D (.cons T n τs ws)
              (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) := by
          intro ws hlw hws
          exact .consAdtOld rfl rfl hd (by simp) rfl (fun j _ => .refl) hn rfl hlw
            (fun k hk => (hws k (by omega) hk).symm) hlenτ.symm
        exact (hfold υs_i (by omega) hcompat).trans (hfold υs_a (by omega) hcompat').symm
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      intro hw
      have hw := BC.Value.WellFormedV.ifThenElse_iff.mp hw
      obtain ⟨hw₀, hc₀⟩ := ih₀ hw.2.1
      obtain ⟨hw₁, hc₁⟩ := ih₁ hw.2.2
      refine ⟨BC.Value.WellFormedV.ifThenElse_iff.mpr
        ⟨hc₀.symm.trans (hw.1.trans hc₁), hw₀, hw₁⟩, ?_⟩
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl)
          (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm

/-- A callee's copy judgement, instantiated at the call's type arguments: the
copy-selected arguments are copyable (the copy-clause premise of `Eval-Call`) and valid,
so the instantiated copy exists and approximates the instantiated generic copy. -/
theorem callee_copy_subst_approx {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Value} {v v' : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.copyClause j = true → BC.Copyable D Δ τ)
    (hvalid : ∀ j τ, τs[j]? = some τ → f_d.copyClause j = true → τ.AllValidLifetimes Γ)
    (h : BC.Copy D f_d.tyVarCtx v v') :
    ∃ v_a, BC.Copy D Δ (v.subst σ) v_a ∧ CopyApprox D Δ Γ v_a (v'.subst σ) := by
  refine copy_subst_approx (fun a ha => ?_) (fun a ha => ?_) h
  · obtain ⟨j, hj, hc⟩ := callee_copy_selected hσ ha
    exact hargs j _ hj hc
  · obtain ⟨j, hj, hc⟩ := callee_copy_selected hσ ha
    exact hvalid j _ hj hc

private theorem forall_mem_set_of {β : Type} {P : β → Prop} {l : List β} {i : Nat}
    {a b : β} (h : ∀ x ∈ l.set i a, P x) (hab : P a → P b) : ∀ x ∈ l.set i b, P x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < l.length := by simpa only [List.length_set] using hj
  by_cases he : i = j
  · subst j
    simp only [List.getElem_set_self]
    apply hab
    have hm : (l.set i a)[i]'(by simpa only [List.length_set] using hj') ∈ l.set i a :=
      List.getElem_mem _
    simpa only [List.getElem_set_self] using h _ hm
  · have hm : (l.set i a)[j]'(by simpa only [List.length_set] using hj') ∈ l.set i a :=
      List.getElem_mem _
    have hp := h _ hm
    simp only [List.getElem_set_ne he] at hp ⊢
    exact hp

/-- Writing a subtype at a path gives a subtype of the written value (every rule involved
    is covariant in the written component), and validity transfers from the subtype to
    the supertype as soon as it transfers for the written component. -/
theorem write_subtype_new {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v new out new' : BC.Value} {P : BC.PathElems} (hw : BC.Write v P new out)
    (hn : ∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m new' new)
    (hval : new'.AllValidLifetimes Γ → new.AllValidLifetimes Γ) :
    ∃ out', BC.Write v P new' out' ∧
      (∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m out' out) ∧
      (out'.AllValidLifetimes Γ → out.AllValidLifetimes Γ) := by
  induction hw with
  | base hp ho =>
      subst ho
      exact ⟨_, .baseOld hp rfl, hn, hval⟩
  | derefBox hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .derefBox hv hp rfl hw', fun Α m => .box rfl rfl (hs Α m), fun h => ?_⟩
      exact BC.Value.AllValidLifetimes_box.mpr (hv' (BC.Value.AllValidLifetimes_box.mp h))
  | derefMutBorrow hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .derefMutBorrow hv hp rfl hw',
        fun Α m => .mutBorrow rfl rfl (.refl) (.refl) (hs _ m), fun h => ?_⟩
      obtain ⟨hα, hp', hc⟩ := BC.Value.AllValidLifetimes_mutBorrow.mp h
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨hα, hp', hv' hc⟩
  | derefShrBorrow hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .derefShrBorrow hv hp rfl hw',
        fun Α m => .shrBorrow rfl rfl (.refl) (hs _ _), fun h => ?_⟩
      obtain ⟨hα, hc⟩ := BC.Value.AllValidLifetimes_shrBorrow.mp h
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨hα, hv' hc⟩
  | mutLoan hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .mutLoan hv hp rfl hw',
        fun Α m => .mutLoan rfl rfl (.refl) (hs Α m), fun h => ?_⟩
      obtain ⟨hα, hc⟩ := BC.Value.AllValidLifetimes_mutLoan.mp h
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨hα, hv' hc⟩
  | shrLoan hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .shrLoan hv hp rfl hw',
        fun Α m => .shrLoan rfl rfl (.refl) (hs _ m), fun h => ?_⟩
      obtain ⟨hα, hc⟩ := BC.Value.AllValidLifetimes_shrLoan.mp h
      exact BC.Value.AllValidLifetimes_shrLoan.mpr ⟨hα, hv' hc⟩
  | resLoan hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .resLoan hv hp rfl hw',
        fun Α m => .resLoan rfl rfl (.refl) (.refl) (.refl) (hs _ m) (.refl),
        fun h => ?_⟩
      obtain ⟨hα, hβ, hp', hc, hf⟩ := BC.Value.AllValidLifetimes_resLoan.mp h
      exact BC.Value.AllValidLifetimes_resLoan.mpr ⟨hα, hβ, hp', hv' hc, hf⟩
  | @fieldTuple _ _ _ τ τ' τs i _ _ hv hg hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .fieldTupleOld hv hg hp rfl hw',
        fun Α m => .tuple rfl rfl (by simp only [List.length_set]) fun k hk => ?_,
        fun h => ?_⟩
      · by_cases he : i = k
        · subst k
          simp only [List.getElem_set_self]
          exact hs Α m
        · simp only [List.getElem_set_ne he]
          exact .refl
      · rw [BC.Value.AllValidLifetimes_tuple] at h ⊢
        exact forall_mem_set_of h hv'
  | @fieldCons _ _ _ υ_f υ' T n τs υs f _ _ hv hg hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .fieldConsOld hv hg hp rfl hw',
        fun Α m => .cons rfl rfl rfl (fun j _ => .refl) (by simp only [List.length_set])
          fun k hk => ?_,
        fun h => ?_⟩
      · by_cases he : f = k
        · subst k
          simp only [List.getElem_set_self]
          exact hs Α m
        · simp only [List.getElem_set_ne he]
          exact .refl
      · rw [BC.Value.AllValidLifetimes_cons] at h ⊢
        exact forall_mem_set_of h hv'

/-- Environment form of `write_subtype_new`. -/
theorem envWrite_subtype_new {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω_n : BC.Env} {π : BC.Path} {new new' : BC.Value} (hw : BC.EnvWrite Ω π new Ω_n)
    (hn : ∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m new' new)
    (hval : new'.AllValidLifetimes Γ → new.AllValidLifetimes Γ) :
    ∃ Ω', BC.EnvWrite Ω π new' Ω' ∧ BC.EnvSubtype D Δ Γ Ω' Ω_n ∧
      (BC.Env.AllValidLifetimes Γ Ω' → BC.Env.AllValidLifetimes Γ Ω_n) := by
  cases hw with
  | @base τ τ_n hl hwrite ho =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := write_subtype_new hwrite hn hval
      refine ⟨_, .baseOld hl hw' rfl, ?_, ?_⟩
      · rw [BC.EnvSubtype.iff_forall₂]
        unfold BC.Env.update
        cases hg : Ω.bindings[π.pos]? with
        | none =>
            apply List.forall₂_same.mpr
            intro p hp
            exact ⟨rfl, .refl⟩
        | some b =>
            obtain ⟨x, w⟩ := b
            simp only
            apply List.forall₂_of_length_eq_of_get
            · simp only [List.length_set]
            · intro j hj hj'
              simp only [List.get_eq_getElem]
              by_cases he : π.pos = j
              · subst j
                simp only [List.getElem_set_self]
                exact ⟨trivial, hs ∅ .regular⟩
              · simp only [List.getElem_set_ne he]
                exact ⟨trivial, .refl⟩
      · intro h'
        have h : ∀ p ∈ (Ω.update π.pos out').bindings, p.2.AllValidLifetimes Γ :=
          fun p hp => h' p.1 p.2 hp
        suffices hs : ∀ p ∈ (Ω.update π.pos τ_n).bindings, p.2.AllValidLifetimes Γ from
          fun x τ hp => hs (x, τ) hp
        unfold BC.Env.update at h ⊢
        cases hg : Ω.bindings[π.pos]? with
        | none =>
            simp only [hg] at h ⊢
            exact h
        | some b =>
            obtain ⟨x, w⟩ := b
            simp only [hg] at h ⊢
            exact forall_mem_set_of (P := fun p : String × BC.Value => p.2.AllValidLifetimes Γ)
              h hv'

end BorrowCheck.LLBCA.Call

end
