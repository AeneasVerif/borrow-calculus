
end BorrowCheck.BC.Tactics.Frag

/-! The rules of the fragment's place judgement with their former equation premises (`…Old`), as BC's solver
    searches them (`BorrowCheck.BC.Proofs.Legacy`). -/

namespace BorrowCheck.BC

private theorem capa_mem_iff' {k : Capa} :
    k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ↔ k = .mut ∨ k = .immut ∨ k = .noDerefShr := by
  simp

theorem Ty.PlaceProjF.baseOld {D : DeclCtx} {Γ : LftCtx} {τ τ' : Ty} {ps : List Proj} {ps' : PathElems}
    {k : Capa} (hp : ps = []) (he : τ' = τ) (hp' : ps' = []) : Ty.PlaceProjF D Γ τ ps k τ' ps' := by
  subst he
  exact .base hp hp'

theorem Ty.PlaceProjF.derefMutBorrowOld {D : DeclCtx} {Γ : LftCtx} {v τ' : Ty} {α : Lifetime}
    {τ_p τ_c : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P) (hp' : ps' = PathElem.deref :: Pi)
    (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ha : Ty.PlaceProjF D Γ τ_c P k τ' Pi) : Ty.PlaceProjF D Γ v ps k τ' ps' := by
  refine .derefMutBorrow he hp hp' ha ?_
  rcases hk with hk | hk | hk | hk
  · exact Or.inl (capa_mem_iff'.mpr (Or.inl hk))
  · exact Or.inl (capa_mem_iff'.mpr (Or.inr (Or.inl hk)))
  · exact Or.inl (capa_mem_iff'.mpr (Or.inr (Or.inr hk)))
  · exact Or.inr hk

theorem Ty.PlaceProjF.derefShrBorrowOld {D : DeclCtx} {Γ : LftCtx} {v τ' τ : Ty} {α : Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P) (hp' : ps' = PathElem.deref :: Pi)
    (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ha : Ty.PlaceProjF D Γ τ P k τ' Pi) : Ty.PlaceProjF D Γ v ps k τ' ps' :=
  .derefShrBorrow he hp hp' ha hk

theorem Ty.PlaceProjF.enterMutLoanOld {D : DeclCtx} {Γ : LftCtx} {v τ' τ : Ty} {α : Option Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .mutLoan α τ)
    (hd : LftDead Γ α) (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi)
    (ha : Ty.PlaceProjF D Γ τ P k τ' Pi) : Ty.PlaceProjF D Γ v ps k τ' ps' := by
  subst hp
  exact .enterMutLoan he hp' hd ha

theorem Ty.PlaceProjF.enterShrLoanOld {D : DeclCtx} {Γ : LftCtx} {v τ' τ : Ty} {ρ : Option Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .shrLoan ρ τ)
    (hk : k ≠ .mut) (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi)
    (ha : Ty.PlaceProjF D Γ τ P k τ' Pi) (hn : k ≠ .noDerefShr) :
    Ty.PlaceProjF D Γ v ps k τ' ps' := by
  subst hp
  exact .enterShrLoan he hp' hk ha hn

theorem Ty.PlaceProjF.enterResLoanOld {D : DeclCtx} {Γ : LftCtx} {v τ' τ_p τ_c τ_f : Ty}
    {α β : Option Lifetime} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveOpt Γ α)
    (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨ ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
    (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProjF D Γ τ_c P k τ' Pi) :
    Ty.PlaceProjF D Γ v ps k τ' ps' := by
  subst hp
  refine .enterResLoan he hp' hl ?_ ha
  rcases hk with hk | hk | hk | hk
  · exact Or.inl (capa_mem_iff'.mpr (Or.inl hk))
  · exact Or.inl (capa_mem_iff'.mpr (Or.inr (Or.inl hk)))
  · exact Or.inl (capa_mem_iff'.mpr (Or.inr (Or.inr hk)))
  · exact Or.inr hk

theorem Ty.PlaceProjF.fieldTupleOld {D : DeclCtx} {Γ : LftCtx} {v τ τ' : Ty} {τs : List Ty} {i : Nat}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .tuple τs)
    (hl : τs[i]? = some τ) (hp : ps = Proj.tupleField i :: P)
    (hp' : ps' = PathElem.field i :: Pi) (ha : Ty.PlaceProjF D Γ τ P k τ' Pi) :
    Ty.PlaceProjF D Γ v ps k τ' ps' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp hp' hi ha

theorem Ty.PlaceProjF.fieldConsOld {D : DeclCtx} {Γ : LftCtx} {v τ' τ_f : Ty} {T : String} {n : Nat}
    {τs τs_f : List Ty} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
    (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
    (ha : Ty.PlaceProjF D Γ τ_f P k τ' Pi) : Ty.PlaceProjF D Γ v ps k τ' ps' := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp hp' hf ha

theorem Env.PlaceProjF.baseOld {D : DeclCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Ty}
    {π : Path} {i : Nat} {τ : Ty} {Pi : PathElems}
    (hf : Ω.pos p.var = some i) (hl : Ω.lookup i = some τ)
    (ha : Ty.PlaceProjF D Γ τ p.projs k τ' Pi) (hπ : π = ⟨i, Pi⟩) : Env.PlaceProjF D Γ Ω p k τ' π :=
  .base rfl hπ hf hl ha

theorem Ty.FirmTy.adtOld {D : DeclCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl} {αs' : List (Option LftVar)}
    {τs : List Ty} (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
    (hα : T_d.lifetimes.length ≤ αs'.length) (hF : D.FirmDecls)
    (hl : ∀ α ∈ αs', ∃ β, α = some (.free β) ∧ LftLive Γ β) (hτs : ∀ τ ∈ τs, Ty.FirmTy D Γ τ) :
    Ty.FirmTy D Γ (.adt T αs' τs) := by
  have e : αs' = (αs'.map LftVar.toFree?).map LftVar.ofOpt := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id αs']
    apply List.map_congr_left
    intro a ha
    obtain ⟨β, rfl, -⟩ := hl a ha
    rfl
  rw [e]
  refine .adt hT hτ (by simpa using hα) hF (fun α hα' => ?_) hτs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hα'
  obtain ⟨β, rfl, hβ⟩ := hl a ha
  exact ⟨β, rfl, hβ⟩

end BorrowCheck.BC

namespace BorrowCheck.BC.Tactics.Frag
