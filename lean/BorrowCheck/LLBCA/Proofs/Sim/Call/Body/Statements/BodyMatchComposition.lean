module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem matchAdt_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ : BC.LftCtx} {σ : BC.RenSubst} {Ω : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option BC.Lifetime)} {τs : List BC.Ty}
    {branches : BC.PartialMap Nat BC.Block} {Ωs : Nat → BC.Env} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D f_d.tyVarCtx)
    (ha : BC.Env.PlaceProj Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hnoex : ∀ k ∈ branches, T_d.ctorExists k = [])
    (hwrites : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      BC.Env.Write Ω π (.cons T k τs (T_d.fieldTypes k αs τs)) (Ωs k))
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
  obtain ⟨⟨U_d, hu, hl, hlen⟩, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hwadt
  have he := hu.unique hd
  subst U_d
  have hstates : ∀ (k : Nat) (b : BC.Block), branches[k]? = some b →
      ∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D f_d.tyVarCtx := by
    intro k b hb
    have hk := hbounds k (BC.PartialMap.mem_of_getElem? hb)
    exact envWrite_wellFormed hD (hwrites k b hb) (envAccess_read ha) hw
      (.consAdtOld rfl rfl hd (by simpa using hl.symm) rfl (fun j hj => .refl) hk
        rfl rfl (fun _ _ => .refl) hlen.symm)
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
  simp only [substCapa, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, hL,
    BC.LftVar.map_map_ofOpt_rename] at ha'
  refine ⟨{o | ∃ k, o ∈ outs k}, ?_, ?_⟩
  · refine .matchAdt (γs := fun _ => []) (Γs := fun _ => liftContext Γ Ξ σ.applyLft)
      (Ωs := fun k _ => substEnv σ (Ωs k)) (Outs := fun k _ => outs k)
      rfl ha' hd ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) ?_ ?_ ?_
    · intro k hk
      rw [substCtorBranches_eq_map] at hk
      exact hbounds k (BC.PartialMap.mem_map.mp hk)
    · intro n hn
      rw [substCtorBranches_eq_map]
      exact BC.PartialMap.mem_map.mpr (hcover n hn)
    · intro k hk
      rw [substCtorBranches_eq_map] at hk
      rw [hnoex k (BC.PartialMap.mem_map.mp hk)]
      exact ⟨rfl, List.nodup_nil, by simp⟩
    · intro k hk
      exact (BC.LftCtx.extend_nil_nil _).symm
    · intro k hk hne
      rw [substCtorBranches_eq_map] at hk
      exact absurd (hnoex k (BC.PartialMap.mem_map.mp hk)) hne
    · intro k hk
      rw [substCtorBranches_eq_map] at hk
      have hk₀ := BC.PartialMap.mem_map.mp hk
      have hwrite := envWrite_subst (σ := σ)
        (hwrites k (branches[k]'hk₀) (BC.PartialMap.getElem?_eq_some_iff.2 ⟨hk₀, rfl⟩))
      simp only [BC.Ty.subst] at hwrite
      rw [fieldTypes_subst hD hd (Nat.le_of_eq hlen),
        ← BC.TypeDecl.fieldTypes_of_ctorExists_nil (hnoex k hk₀) _ _ []] at hwrite
      exact hwrite
    · intro k hk
      obtain ⟨bl, hbl⟩ : ∃ bl, (BC.Statement.substCtorBranches σ branches)[k]'hk = bl :=
        ⟨_, rfl⟩
      have hb : (BC.Statement.substCtorBranches σ branches)[k]? = some bl := by
        rw [← hbl]
        exact BC.PartialMap.getElem?_eq_some_iff.2 ⟨hk, rfl⟩
      rw [hbl]
      rw [substCtorBranches_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := BC.PartialMap.exists_of_getElem?_map hb
      exact hevals k b₀ hb₀
    · intro k _ o ho
      exact ⟨k, ho⟩
  · intro o ho
    obtain ⟨k, hk⟩ := ho
    exact hwitnesses k o hk

end BorrowCheck.LLBCA.Call

end
