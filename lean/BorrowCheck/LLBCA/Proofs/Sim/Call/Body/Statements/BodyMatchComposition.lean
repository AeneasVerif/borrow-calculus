module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem matchAdt_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    {branches : BC.PartialMap Nat BC.Block} {Ωs : Nat → BC.Env} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D f_d.tyVarCtx)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hex : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b → T_d.ctorExists k = [])
    (hwrites : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      BC.EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs [])) (Ωs k))
    (hbranches : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      (∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D f_d.tyVarCtx) →
      ∃ Out_k, BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ωs k))
        (BC.Block.subst σ b) Out_k ∧
        ∀ o ∈ Out_k, SourceOutcome D f_d Γ σ Out o) :
    ∃ Out', BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (.match p (BC.Statement.substCtorBranches σ branches)) Out' ∧
      ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  classical
  have hL : σ.lft = σ.applyLft := by rfl
  have hwadt := envAccess_wellFormed hw ha
  obtain ⟨⟨U_d, hu, hl, hlen⟩, -⟩ := BC.Value.WellFormedV.adt_iff.mp hwadt
  have he := hu.unique hd
  subst U_d
  have hstates : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      ∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D f_d.tyVarCtx := by
    intro k b hb
    have hk := hbounds k (BC.PartialMap.mem_of_getElem? hb)
    exact envWrite_wellFormed hD (hwrites k b hb) (envAccess_read ha) hw
      (.consAdt rfl rfl hd (by simpa using hl.symm) rfl (fun j hj => .refl rfl) hk
        (by simp [BC.TypeDecl.emptyExistsArgs, hex k b hb]) rfl (fun _ _ => .refl rfl))
  have hchoices : ∀ k : Nat, ∃ C : Set BC.Outcome,
      (∀ b : BC.Block, branches[k]? = some b →
        BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ωs k))
          (BC.Block.subst σ b) C) ∧
      ∀ o ∈ C, SourceOutcome D f_d Γ σ Out o := by
    intro k
    cases hk : branches[k]? with
    | none =>
        refine ⟨∅, ?_, ?_⟩
        · intro br hb
          cases hb
        · intro o ho
          cases ho
    | some b =>
        obtain ⟨C, he, hw⟩ := hbranches k b hk (hstates k b hk)
        refine ⟨C, ?_, hw⟩
        intro b' hb
        have hb' := Option.some.inj hb
        subst b'
        exact he
  choose outs hevals hwitnesses using hchoices
  have ha' := envAccess_subst_lift hm ha
  simp only [substCapa, BC.Value.subst, hL, BC.LftVar.map_map_ofOpt_rename] at ha'
  refine ⟨{o | ∃ k, o ∈ outs k}, ?_, ?_⟩
  have hext : (liftContext Γ Ξ σ.applyLft).extend [] [] = liftContext Γ Ξ σ.applyLft := by
    cases liftContext Γ Ξ σ.applyLft
    simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  · refine .matchAdt (Ωs := fun k => substEnv σ (Ωs k)) (outs := outs) (γs := fun _ => [])
      (Γs := fun _ => liftContext Γ Ξ σ.applyLft)
      rfl ha' hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [substCtorBranches_eq_map] at hk
      exact hbounds k (BC.PartialMap.mem_map.mp hk)
    · intro n hn
      rw [substCtorBranches_eq_map]
      exact BC.PartialMap.mem_map.mpr (hcover n hn)
    · intro k b hb
      rw [substCtorBranches_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := BC.PartialMap.exists_of_getElem?_map hb
      simp [BC.Fresh, hex k b₀ hb₀]
    · intro k b hb
      exact hext.symm
    · intro k b hb hne
      rw [substCtorBranches_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := BC.PartialMap.exists_of_getElem?_map hb
      exact absurd (hex k b₀ hb₀) hne
    · intro k b hb
      rw [substCtorBranches_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := BC.PartialMap.exists_of_getElem?_map hb
      have hwrite := envWrite_subst (σ := σ) (hwrites k b₀ hb₀)
      simp only [BC.Value.subst] at hwrite
      rwa [fieldTypes_subst hD hd (Nat.le_of_eq hlen)] at hwrite
    · intro k b hb
      rw [substCtorBranches_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := BC.PartialMap.exists_of_getElem?_map hb
      exact hevals k b₀ hb₀
    · intro k b hb o ho
      exact ⟨k, ho⟩
  · intro o ho
    obtain ⟨k, hk⟩ := ho
    exact hwitnesses k o hk

end BorrowCheck.LLBCA.Call

end
