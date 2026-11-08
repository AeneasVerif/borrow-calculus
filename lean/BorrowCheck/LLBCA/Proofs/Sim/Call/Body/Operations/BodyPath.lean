module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem substEnv_lookup (σ : BC.Subst) (Ω : BC.Env) (i : Nat) :
    (substEnv σ Ω).lookup i = (Ω.lookup i).map (BC.Value.subst σ) := by
  simp only [substEnv, BC.Env.lookup, List.getElem?_map, Option.map_map, Function.comp_def]

theorem substEnv_findVarPos (σ : BC.Subst) (Ω : BC.Env) (x : String) :
    (substEnv σ Ω).findVarPos x = Ω.findVarPos x := by
  simp only [substEnv, BC.Env.findVarPos, List.findIdx?_map, Function.comp_def]

theorem substEnv_update (σ : BC.Subst) (Ω : BC.Env) (i : Nat) (τ : BC.Value) :
    substEnv σ (Ω.update i τ) = (substEnv σ Ω).update i (τ.subst σ) := by
  cases h : Ω.bindings[i]? with
  | none => simp [substEnv, BC.Env.update, List.getElem?_map, h]
  | some p =>
      obtain ⟨x, υ⟩ := p
      simp [substEnv, BC.Env.update, List.getElem?_map, h, List.map_set]

private theorem lftVar_subst_bind (σ : BC.Subst) (α : Option Lifetime) :
    BC.LftVar.subst σ (α >>= fun a => pure (BC.LftVar.free a)) =
      (α.bind σ.lft) >>= fun a => pure (BC.LftVar.free a) := by
  cases α with
  | none => rfl
  | some a =>
      cases h : σ.lft a with
      | none => simp [BC.LftVar.subst, h, BC.LftVar.ofOpt]
      | some b => simp [BC.LftVar.subst, h, BC.LftVar.ofOpt]

theorem read_subst {σ : BC.Subst} {τ τ' : BC.Value} {Pi : BC.PathElems}
    (h : BC.Read τ Pi τ') : BC.Read (τ.subst σ) Pi (τ'.subst σ) := by
  induction h with
  | base hp he => subst hp; subst he; exact .baseOld rfl rfl
  | derefBox hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst]
      exact .derefBox rfl rfl ih
  | derefMutBorrow hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .derefMutBorrow rfl rfl ih
  | derefShrBorrow hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .derefShrBorrow rfl rfl ih
  | mutLoan hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .shrLoan rfl rfl ih
  | resLoan hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .resLoan rfl rfl ih
  | fieldTuple hv hg hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst]
      exact .fieldTupleOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl ih
  | fieldCons hv hg hp hs ih =>
      subst hv; subst hp
      simp only [BC.Value.subst]
      exact .fieldConsOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl ih

theorem write_subst {σ : BC.Subst} {τ τ_n τ' : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write τ Pi τ_n τ') :
    BC.Write (τ.subst σ) Pi (τ_n.subst σ) (τ'.subst σ) := by
  induction h with
  | base hp he => subst hp; subst he; exact .baseOld rfl rfl
  | derefBox hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst]
      exact .derefBox rfl rfl rfl ih
  | derefMutBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .derefMutBorrow rfl rfl rfl ih
  | derefShrBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .derefShrBorrow rfl rfl rfl ih
  | mutLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .mutLoan rfl rfl rfl ih
  | shrLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .shrLoan rfl rfl rfl ih
  | resLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, lftVar_subst_bind]
      exact .resLoan rfl rfl rfl ih
  | fieldTuple hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, List.map_set]
      exact .fieldTupleOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.subst, List.map_set]
      exact .fieldConsOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih

theorem envRead_subst {σ : BC.Subst} {Ω : BC.Env} {π : BC.Path} {τ : BC.Value}
    (h : BC.EnvRead Ω π τ) : BC.EnvRead (substEnv σ Ω) π (τ.subst σ) := by
  cases h with
  | base hl hr =>
      refine .baseOld ?_ (read_subst hr)
      rw [substEnv_lookup, hl]
      rfl

theorem envWrite_subst {σ : BC.Subst} {Ω Ω' : BC.Env} {π : BC.Path} {τ : BC.Value}
    (h : BC.EnvWrite Ω π τ Ω') :
    BC.EnvWrite (substEnv σ Ω) π (τ.subst σ) (substEnv σ Ω') := by
  cases h with
  | base hl hw he =>
      refine .baseOld ?_ (write_subst hw) ?_
      · rw [substEnv_lookup, hl]
        rfl
      · rw [he, substEnv_update]

def substCapa (σ : BC.RenSubst) : BC.Capa → BC.Capa
  | .mut => .mut
  | .immut => .immut
  | .noShrDeref => .noShrDeref
  | .deref α => .deref (σ.applyLft α)

private theorem substCapa_ne_mut {σ : BC.RenSubst} {k : BC.Capa} (hk : k ≠ .mut) :
    substCapa σ k ≠ .mut := by
  cases k with
  | «mut» => exact (hk rfl).elim
  | immut => simp [substCapa]
  | noShrDeref => simp [substCapa]
  | deref α => simp [substCapa]

theorem access_subst {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    {τ τ' : BC.Value} {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (h : BC.Access Ξ τ P k τ' Pi) :
    BC.Access Γ (τ.subst σ) P (substCapa σ k) (τ'.subst σ) Pi := by
  have hL : σ.lft = σ.applyLft := by rfl
  induction h with
  | base hp he hPi =>
      subst hp; subst he; subst hPi
      exact .baseOld rfl rfl rfl
  | derefBox hv hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst]
      exact .derefBox rfl rfl rfl ih
  | derefMutBorrow hv hp hPi hk hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some, hL]
      refine .derefMutBorrowOld rfl rfl rfl ?_ ih
      rcases hk with rfl | rfl | rfl | ⟨β, rfl, hβ⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨σ.applyLft β, rfl, hm.le hβ⟩))
  | derefSharedBorrow hv hp hPi hk hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some, hL]
      refine .derefSharedBorrowOld rfl rfl rfl ?_ ih
      rcases hk with rfl | ⟨β, rfl, hβ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨σ.applyLft β, rfl, hm.le hβ⟩
  | enterMutableLoan hv hd hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, hL, BC.LftVar.map_rename_bind]
      exact .enterMutableLoanOld rfl (hm.dead hd) rfl rfl ih
  | enterSharedLoan hv hk hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .enterSharedLoanOld rfl (substCapa_ne_mut hk) rfl rfl ih
  | @enterReservedLoan v target p c f α β ps P ps' Pi k hv hl hk hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst, BC.RenSubst.lftVar_subst_eq, hL, BC.LftVar.map_rename_bind]
      refine .enterReservedLoanOld rfl ?_ ?_ rfl rfl ih
      · cases α with
        | none => exact hl.elim
        | some a => exact hlive a hl
      · rcases hk with rfl | rfl | rfl | ⟨γ, rfl, hγ⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr ⟨σ.applyLft γ, rfl, hm.le hγ⟩))
  | fieldTuple hv hg hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst]
      exact .fieldTupleOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih
  | fieldCons hv hg hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Value.subst]
      exact .fieldConsOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih

theorem envAccess_subst {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (h : BC.EnvAccess Ξ Ω p k τ π) :
    BC.EnvAccess Γ (substEnv σ Ω) p (substCapa σ k) (τ.subst σ) π := by
  cases h with
  | base hf hl ha hπ =>
      refine .baseOld ?_ ?_ (access_subst hm hlive ha) hπ
      · rwa [substEnv_findVarPos]
      · rw [substEnv_lookup, hl]
        rfl

theorem envAccess_subst_lift {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (h : BC.EnvAccess Ξ Ω p k τ π) :
    BC.EnvAccess (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) p
      (substCapa σ k) (τ.subst σ) π :=
  envAccess_subst hm
    (fun α hα => (liftContext_live Γ Ξ σ.applyLft _).mpr (Or.inr ⟨α, hα, rfl⟩)) h

end BorrowCheck.LLBCA.Call

end
