module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem substEnv_lookup (σ : BC.Subst) (Ω : BC.Env) (i : Nat) :
    (substEnv σ Ω).lookup i = (Ω.lookup i).map (BC.Ty.subst σ) := by
  simp only [substEnv, BC.Env.lookup, List.getElem?_map, Option.map_map, Function.comp_def]

theorem substEnv_findVarPos (σ : BC.Subst) (Ω : BC.Env) (x : String) :
    (substEnv σ Ω).pos x = Ω.pos x := by
  simp only [substEnv, BC.Env.pos, List.findIdx?_map, Function.comp_def]

theorem substEnv_update (σ : BC.Subst) (Ω : BC.Env) (i : Nat) (τ : BC.Ty) :
    substEnv σ (Ω.update i τ) = (substEnv σ Ω).update i (τ.subst σ) := by
  cases h : Ω.bindings[i]? with
  | none => simp [substEnv, BC.Env.update, List.getElem?_map, h]
  | some p =>
      obtain ⟨x, υ⟩ := p
      simp [substEnv, BC.Env.update, List.getElem?_map, h, List.map_set]

private theorem lftVar_subst_bind (σ : BC.Subst) (α : Option Lifetime) :
    BC.LftVar.subst σ (α >>= fun a => pure (BC.LftVar.free a)) =
      (α.bind σ.lftVars) >>= fun a => pure (BC.LftVar.free a) := by
  cases α with
  | none => rfl
  | some a =>
      cases h : σ.lftVars a with
      | none => simp [BC.LftVar.subst, h, BC.LftVar.ofOpt]
      | some b => simp [BC.LftVar.subst, h, BC.LftVar.ofOpt]

theorem read_subst {σ : BC.Subst} {τ τ' : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Read τ Pi τ') : BC.Ty.Read (τ.subst σ) Pi (τ'.subst σ) := by
  induction h with
  | empty hp he => subst hp; subst he; exact .emptyOld rfl rfl
  | derefBox hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst]
      exact .derefBox rfl rfl ih
  | mutBorrow hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .mutBorrow rfl rfl ih
  | shrBorrow hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .shrLoan rfl rfl ih
  | resLoan hv hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .resLoan rfl rfl ih
  | fieldTuple hv hg hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst]
      exact .fieldTupleOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl ih
  | fieldCons hv hg hp hs ih =>
      subst hv; subst hp
      simp only [BC.Ty.subst]
      exact .fieldConsOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl ih

theorem write_subst {σ : BC.Subst} {τ τ_n τ' : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write τ Pi τ_n τ') :
    BC.Ty.Write (τ.subst σ) Pi (τ_n.subst σ) (τ'.subst σ) := by
  induction h with
  | empty hp he => subst hp; subst he; exact .emptyOld rfl rfl
  | derefBox hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst]
      exact .derefBox rfl rfl rfl ih
  | mutBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .mutBorrow rfl rfl rfl ih
  | shrBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .shrBorrow rfl rfl rfl ih
  | mutLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .mutLoan rfl rfl rfl ih
  | shrLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .shrLoan rfl rfl rfl ih
  | resLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, lftVar_subst_bind]
      exact .resLoan rfl rfl rfl ih
  | fieldTuple hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, List.map_set]
      exact .fieldTupleOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.subst, List.map_set]
      exact .fieldConsOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih

theorem envRead_subst {σ : BC.Subst} {Ω : BC.Env} {π : BC.Path} {τ : BC.Ty}
    (h : BC.Env.Read Ω π τ) : BC.Env.Read (substEnv σ Ω) π (τ.subst σ) := by
  cases h with
  | base hl hr =>
      refine .baseOld ?_ (read_subst hr)
      rw [substEnv_lookup, hl]
      rfl

theorem envWrite_subst {σ : BC.Subst} {Ω Ω' : BC.Env} {π : BC.Path} {τ : BC.Ty}
    (h : BC.Env.Write Ω π τ Ω') :
    BC.Env.Write (substEnv σ Ω) π (τ.subst σ) (substEnv σ Ω') := by
  cases h with
  | base hl hw he =>
      refine .baseOld ?_ (write_subst hw) ?_
      · rw [substEnv_lookup, hl]
        rfl
      · rw [he, substEnv_update]

def substCapa (σ : BC.RenSubst) : BC.Capa → BC.Capa
  | .mut => .mut
  | .immut => .immut
  | .noDerefShr => .noDerefShr
  | .deref α => .deref (σ.applyLft α)

private theorem substCapa_ne_mut {σ : BC.RenSubst} {k : BC.Capa} (hk : k ≠ .mut) :
    substCapa σ k ≠ .mut := by
  cases k with
  | «mut» => exact (hk rfl).elim
  | immut => simp [substCapa]
  | noDerefShr => simp [substCapa]
  | deref α => simp [substCapa]

theorem access_subst {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    {τ τ' : BC.Ty} {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (h : BC.Ty.PlaceProj Ξ τ P k τ' Pi) :
    BC.Ty.PlaceProj Γ (τ.subst σ) P (substCapa σ k) (τ'.subst σ) Pi := by
  have hL : σ.lft = σ.applyLft := by rfl
  induction h with
  | base hp he hPi =>
      subst hp; subst he; subst hPi
      exact .baseOld rfl rfl rfl
  | derefBox hv hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst]
      exact .derefBox rfl rfl rfl ih
  | derefMutBorrow hv hp hPi hk hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some, hL]
      refine .derefMutBorrowOld rfl rfl rfl ?_ ih
      rcases hk with rfl | rfl | rfl | ⟨β, rfl, hβ⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨σ.applyLft β, rfl, hm.le hβ⟩))
  | derefShrBorrow hv hp hPi hk hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some, hL]
      refine .derefShrBorrowOld rfl rfl rfl ?_ ih
      rcases hk with rfl | ⟨β, rfl, hβ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨σ.applyLft β, rfl, hm.le hβ⟩
  | enterMutLoan hv hd hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, hL, BC.LftVar.map_rename_bind]
      exact .enterMutLoanOld rfl (hm.dead hd) rfl rfl ih
  | enterShrLoan hv hk hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .enterShrLoanOld rfl (substCapa_ne_mut hk) rfl rfl ih
  | @enterResLoan v target p c f α β ps P ps' Pi k hv hl hk hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, hL, BC.LftVar.map_rename_bind]
      refine .enterResLoanOld rfl ?_ ?_ rfl rfl ih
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
      simp only [BC.Ty.subst]
      exact .fieldTupleOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih
  | fieldCons hv hg hp hPi hs ih =>
      subst hv; subst hp; subst hPi
      simp only [BC.Ty.subst]
      exact .fieldConsOld rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih

theorem envAccess_subst {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (h : BC.Env.PlaceProj Ξ Ω p k τ π) :
    BC.Env.PlaceProj Γ (substEnv σ Ω) p (substCapa σ k) (τ.subst σ) π := by
  cases h with
  | base hf hl ha hπ =>
      refine .baseOld ?_ ?_ (access_subst hm hlive ha) hπ
      · rwa [substEnv_findVarPos]
      · rw [substEnv_lookup, hl]
        rfl

theorem envAccess_subst_lift {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (h : BC.Env.PlaceProj Ξ Ω p k τ π) :
    BC.Env.PlaceProj (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) p
      (substCapa σ k) (τ.subst σ) π :=
  envAccess_subst hm
    (fun α hα => (liftContext_live Γ Ξ σ.applyLft _).mpr (Or.inr ⟨α, hα, rfl⟩)) h

end BorrowCheck.LLBCA.Call

end
