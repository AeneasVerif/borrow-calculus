module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHidden
public import BorrowCheck.LLBCA.EnlargeCyclicSets

/-!
# `Env.PmbAnchorsHidden`: leaves and Reorg-EnlargeCyclicSets

Proof-only. Moved from `Reorg/PmbAnchorsHiddenSteps.lean` and `Reorg/PmbAnchorsHiddenRename.lean`
(names unchanged), low in the import DAG so that the producer
`EnlargeCyclicSets.preserves_simInvariant_hctx` can use them (`reports/bc3-w2-ki-reorg.md`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Leaves -/

/-- A value with no child that is not a pinned mutable borrow has the value-level form. -/
theorem Value.PmbAnchorsHiddenG.of_leaf {G : Lifetime → Prop} {K : BC.LftCtx} {v : Value}
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, v ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch : ∀ e, v.childAt e = none) : Value.PmbAnchorsHiddenG G K v := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr _
  cases Q with
  | nil => exact absurd (Read.det (Read.base rfl rfl) hr) (hroot ℓ α₀ β τ_p_0 τ_p τ_c u)
  | cons e Q =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hch e] at hc
      cases hc

/-- `Value.PmbAnchorsHiddenG.of_leaf` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.of_leaf {K : BC.LftCtx} {v : Value}
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, v ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch : ∀ e, v.childAt e = none) : Value.PmbAnchorsHidden K v :=
  Value.PmbAnchorsHiddenG.of_leaf hroot hch

/-! ### Cyclic-set enlargement -/

/-- A node with the children of the overwritten one, not a pinned mutable borrow, has the value-level
    form when the overwritten one has. -/
theorem Value.PmbAnchorsHiddenG.of_sameChildren {G : Lifetime → Prop} {K : BC.LftCtx}
    {old nt : Value}
    (hch : ∀ e, nt.childAt e = old.childAt e)
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (h : Value.PmbAnchorsHiddenG G K old) : Value.PmbAnchorsHiddenG G K nt := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  cases Q with
  | nil => exact absurd (Read.det (Read.base rfl rfl) hr) (hroot ℓ α₀ β τ_p_0 τ_p τ_c u)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact h (e :: Q) ℓ α₀ β τ_p_0 τ_p τ_c u (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hrc⟩)
        hα

/-- `Value.PmbAnchorsHiddenG.of_sameChildren` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.of_sameChildren {K : BC.LftCtx} {old nt : Value}
    (hch : ∀ e, nt.childAt e = old.childAt e)
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (h : Value.PmbAnchorsHidden K old) : Value.PmbAnchorsHidden K nt :=
  Value.PmbAnchorsHiddenG.of_sameChildren hch hroot h

/-- `EnvWrite.hidden_perm` (`EndLifetimes/Core/HiddenEnd.lean`), restated low in the import DAG. -/
private theorem EnvWrite.hidden_perm_low {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    (Ω'.hidden ++ old.hidden).Perm (Ω.hidden ++ new.hidden) := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          have h := Env.hidden_swap_perm hl hinner hwv
          exact (List.perm_append_comm.trans h).trans List.perm_append_comm

/-- **Reorg-EnlargeCyclicSets keeps `Env.PmbAnchorsHiddenGIn`** in a fixed context, for every
    guard: it rewrites the stored sets of a cyclic pair, keeping their contents. -/
theorem Env.PmbAnchorsHiddenGIn.enlargeCyclicSetsG {G : Lifetime → Prop} {K Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.PmbAnchorsHiddenGIn G K Ω) (he : EnlargeCyclicSets Γ Ω Ω') :
    Env.PmbAnchorsHiddenGIn G K Ω' := by
  induction he with
  | refl => exact h
  | tail _ hstep ih =>
      cases hstep with
      | mutable hrb hrl _ _ hw₁ hw₂ =>
          have h₁ := ih.envWrite hw₁ hrb ((ih.envRead hrb).of_sameChildren (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
              (by intros; simp))
            (fun _ => by simp only [Value.AnchorsDead]; exact id)
          obtain ⟨old, hro⟩ := hw₂.pmb_envRead_source
          exact h₁.envWrite hw₂ hro (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
            (fun e => by cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
            (fun _ _ => trivial)
      | reserved hrl hrb _ _ hw₁ hw₂ =>
          have h₁ := ih.envWrite hw₁ hrl ((ih.envRead hrl).of_sameChildren (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
              (by intros; simp))
            (fun _ => by simp only [Value.AnchorsDead]; exact id)
          obtain ⟨old, hro⟩ := hw₂.pmb_envRead_source
          exact h₁.envWrite hw₂ hro (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
            (fun e => by cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
            (fun _ _ => trivial)

/-- **Reorg-EnlargeCyclicSets keeps `Env.PmbAnchorsHidden`**: it rewrites the stored sets of a
    cyclic pair, keeping their contents. -/
theorem Env.PmbAnchorsHidden.enlargeCyclicSets {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PmbAnchorsHidden Γ' Ω) (he : EnlargeCyclicSets Γ Ω Ω') :
    Env.PmbAnchorsHidden Γ' Ω' := by
  induction he with
  | refl => exact h
  | tail _ hstep ih =>
      cases hstep with
      | mutable hrb hrl _ _ hw₁ hw₂ =>
          have hW₁ := hw₁.hctx_eq (Γ := Γ') hrb (by simp [Value.folds])
          have h₁ := ih.envWrite hw₁ hrb (by rw [hW₁])
            ((Env.PmbAnchorsHiddenIn.envRead (Env.pmbAnchorsHidden_iff_in.mp ih) hrb).of_sameChildren (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
              (by intros; simp))
            (fun _ => by simp only [Value.AnchorsDead]; exact id)
          obtain ⟨old, hro⟩ := hw₂.pmb_envRead_source
          have hp := hw₂.hidden_perm_low hro
          simp only [Value.hidden, List.append_nil] at hp
          refine h₁.envWrite hw₂ hro ?_ (Value.PmbAnchorsHidden.of_leaf (by intros; simp)
            (fun e => by cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
            (fun _ _ => trivial)
          intro x hx
          rw [Env.hctx_live] at hx ⊢
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (hp.mem_iff.mp (List.mem_append_left _ (List.mem_toFinset.mp hx))))
      | reserved hrl hrb _ _ hw₁ hw₂ =>
          have hW₁ := hw₁.hctx_eq (Γ := Γ') hrl (by simp [Value.folds])
          have h₁ := ih.envWrite hw₁ hrl (by rw [hW₁])
            ((Env.PmbAnchorsHiddenIn.envRead (Env.pmbAnchorsHidden_iff_in.mp ih) hrl).of_sameChildren (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
              (by intros; simp))
            (fun _ => by simp only [Value.AnchorsDead]; exact id)
          obtain ⟨old, hro⟩ := hw₂.pmb_envRead_source
          have hp := hw₂.hidden_perm_low hro
          simp only [Value.hidden, List.append_nil] at hp
          refine h₁.envWrite hw₂ hro ?_ (Value.PmbAnchorsHidden.of_leaf (by intros; simp)
            (fun e => by cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
            (fun _ _ => trivial)
          intro x hx
          rw [Env.hctx_live] at hx ⊢
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (hp.mem_iff.mp (List.mem_append_left _ (List.mem_toFinset.mp hx))))

end BorrowCheck.LLBCA

end
