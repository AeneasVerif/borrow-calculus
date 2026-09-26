module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem matchAdt_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    {branches : List (Nat × BC.Block)} {Ωs : Nat → BC.Env} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormed D f_d.tyVarCtx)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T αs τs) π)
    (hd : D.HasTypeDecl T T_d)
    (hbounds : ∀ br ∈ branches, br.1 < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, ∃ br ∈ branches, br.1 = n)
    (hwrites : ∀ (k : Nat) (br : Nat × BC.Block), branches[k]? = some br →
      BC.EnvWrite Ω π (.cons T br.1 τs (T_d.fieldTypes br.1 αs τs)) (Ωs k))
    (hbranches : ∀ (k : Nat) (br : Nat × BC.Block), branches[k]? = some br →
      (∀ q ∈ (Ωs k).bindings, q.2.WellFormed D f_d.tyVarCtx) →
      ∃ Out_k, BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ωs k))
        (BC.Block.subst σ br.2) Out_k ∧
        ∀ o ∈ Out_k, SourceOutcome D f_d Γ σ Out o) :
    ∃ Out', BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (.match p (BC.Statement.substCtorBranches σ branches)) Out' ∧
      ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  classical
  have hL : σ.lft = σ.applyLft := by rfl
  have hwadt := envAccess_wellFormed hw ha
  have hparams : T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length := by
    obtain ⟨⟨U_d, hu, hl, ht⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hwadt
    have he := hu.unique hd
    subst U_d
    exact ⟨hl, ht⟩
  have hlen := hparams.2
  have hstates : ∀ (k : Nat) (br : Nat × BC.Block), branches[k]? = some br →
      ∀ q ∈ (Ωs k).bindings, q.2.WellFormed D f_d.tyVarCtx := by
    intro k br hb
    apply envWrite_wellFormed hD (hwrites k br hb) (envAccess_read ha) hw
    exact .consAdt rfl rfl hd hparams.1.symm rfl (fun j hj => .refl rfl)
      (hbounds br (List.mem_of_getElem? hb)) rfl rfl (fun _ _ => .refl rfl)
  have hchoices : ∀ k : Nat, ∃ C : Set BC.Outcome,
      (∀ br : Nat × BC.Block, branches[k]? = some br →
        BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ωs k))
          (BC.Block.subst σ br.2) C) ∧
      ∀ o ∈ C, SourceOutcome D f_d Γ σ Out o := by
    intro k
    cases hk : branches[k]? with
    | none =>
        refine ⟨∅, ?_, ?_⟩
        · intro br hb
          cases hb
        · intro o ho
          cases ho
    | some br =>
        obtain ⟨C, he, hw⟩ := hbranches k br hk (hstates k br hk)
        refine ⟨C, ?_, hw⟩
        intro br' hb
        have hb' := Option.some.inj hb
        subst br'
        exact he
  choose outs hevals hwitnesses using hchoices
  have ha' := envAccess_subst_lift hm ha
  simp only [substCapa, BC.Value.subst, hL] at ha'
  refine ⟨{o | ∃ k, o ∈ outs k}, ?_, ?_⟩
  · refine .matchAdt (Ωs := fun k => substEnv σ (Ωs k)) (outs := outs)
      rfl ha' hd ?_ ?_ ?_ ?_ ?_
    · intro br hb
      rw [substCtorBranches_eq_map] at hb
      obtain ⟨br₀, hbr₀, rfl⟩ := List.mem_map.mp hb
      exact hbounds br₀ hbr₀
    · intro n hn
      obtain ⟨br, hb, he⟩ := hcover n hn
      refine ⟨(br.1, BC.Block.subst σ br.2), ?_, he⟩
      rw [substCtorBranches_eq_map]
      exact List.mem_map.mpr ⟨br, hb, rfl⟩
    · intro k br hb
      rw [substCtorBranches_eq_map, List.getElem?_map] at hb
      obtain ⟨br₀, hbr₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hwrite := envWrite_subst (σ := σ) (hwrites k br₀ hbr₀)
      simp only [BC.Value.subst] at hwrite
      rwa [fieldTypes_subst hD hd (Nat.le_of_eq hlen)] at hwrite
    · intro k br hb
      rw [substCtorBranches_eq_map, List.getElem?_map] at hb
      obtain ⟨br₀, hbr₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact hevals k br₀ hbr₀
    · intro k br hb o ho
      exact ⟨k, ho⟩
  · intro o ho
    obtain ⟨k, hk⟩ := ho
    exact hwitnesses k o hk

end BorrowCheck.LLBCA.Call

end
