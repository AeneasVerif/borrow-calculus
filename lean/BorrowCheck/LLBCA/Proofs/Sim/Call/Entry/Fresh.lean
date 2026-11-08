module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.FullLifetimes
public import Mathlib.Data.Finset.Lattice.Fold
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open scoped Classical

private def renameAway (F : Finset Lifetime) (β : Lifetime) : Lifetime :=
  ⟨β.name ++ String.ofList (List.replicate (F.sup (fun α => α.name.length) + 1) '#')⟩

private theorem renameAway_injective (F : Finset Lifetime) :
    Function.Injective (renameAway F) := by
  intro β γ h
  cases β with
  | mk b =>
      cases γ with
      | mk c =>
          have hnames := congrArg BC.Lifetime.name h
          exact congrArg BC.Lifetime.mk ((String.append_left_inj _).mp hnames)

private theorem renameAway_not_mem (F : Finset Lifetime) (β : Lifetime) :
    renameAway F β ∉ F := by
  intro h
  have hbound := Finset.le_sup (f := fun α : Lifetime => α.name.length) h
  simp only [renameAway, String.length_append, String.length_ofList,
    List.length_replicate] at hbound
  omega

private def extend {A B : Type} [DecidableEq A]
    (keys : List A) (args : List B) (fallback : A → B) (a : A) : B :=
  if a ∈ keys then (args[keys.idxOf a]?).getD (fallback a) else fallback a

private theorem extend_get {A B : Type} [DecidableEq A]
    {keys : List A} {args : List B} (fallback : A → B)
    (hnodup : keys.Nodup) (hlen : args.length = keys.length)
    {i : Nat} {a : A} (hget : keys[i]? = some a) :
    args[i]? = some (extend keys args fallback a) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  have hj : i < args.length := by omega
  simp only [extend, if_pos (List.getElem_mem hi), hnodup.idxOf_getElem i hi]
  rw [List.getElem?_eq_getElem hj]
  rfl

/-- The actual fresh construction also fixes unbound type variables. -/
theorem exists_freshSubst_with_type_fallback (f_d : BC.FunDecl) (Γ : BC.LftCtx)
    (αs : List Lifetime) (τs : List BC.Value) (Ω : Env)
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length) :
    ∃ σ : BC.RenSubst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      SubstFresh σ.applyLft f_d Γ αs τs Ω ∧
      (∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) := by
  let F := Γ.live ∪ αs.toFinset ∪ τs.toFinset.biUnion BC.Value.lifetimes ∪
    Ω.lifetimeSet
  let σ : BC.RenSubst :=
    ⟨extend f_d.lifetimes αs (renameAway F), extend f_d.typeVars τs BC.Value.var⟩
  refine ⟨σ, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i α hget
    exact extend_get _ hnα hlenα hget
  · intro j a hget
    exact extend_get _ hnτ hlenτ hget
  · intro β β' hβ hβ' heq
    apply renameAway_injective F
    simpa only [σ, BC.RenSubst.applyLft, extend, if_neg hβ, if_neg hβ'] using heq
  · intro β hβ
    have havoid := renameAway_not_mem F β
    have hmap : σ.applyLft β = renameAway F β := by
      simp [σ, BC.RenSubst.applyLft, extend, hβ]
    rw [hmap]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact havoid (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    · intro h
      exact havoid (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h))))
    · intro τ hτ h
      exact havoid (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨τ, List.mem_toFinset.mpr hτ, h⟩)))
    · intro h
      exact havoid (Finset.mem_union_right _ h)
  · intro a ha
    simp [σ, BC.RenSubst.applyTy, extend, ha]

/-- `exists_freshSubst_with_type_fallback`, with off-signature images also fresh for
    the lifetimes of the layout annotations of the type arguments and of `Ω`
    (`SubstFreshFull`). -/
theorem exists_freshSubst_full (f_d : BC.FunDecl) (Γ : BC.LftCtx)
    (αs : List Lifetime) (τs : List BC.Value) (Ω : Env)
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length) :
    ∃ σ : BC.RenSubst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      SubstFresh σ.applyLft f_d Γ αs τs Ω ∧
      (∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) ∧
      SubstFreshFull σ f_d τs Ω := by
  let F := Γ.live ∪ αs.toFinset ∪ τs.toFinset.biUnion BC.Value.lifetimes ∪
    Ω.lifetimeSet ∪ (τs.toFinset.biUnion BC.Value.fullLifetimes ∪ Ω.fullLifetimeSet)
  let σ : BC.RenSubst :=
    ⟨extend f_d.lifetimes αs (renameAway F), extend f_d.typeVars τs BC.Value.var⟩
  have hmap : ∀ β, β ∉ f_d.lifetimes → σ.applyLft β = renameAway F β := by
    intro β hβ
    simp [σ, BC.RenSubst.applyLft, extend, hβ]
  have havoid : ∀ β, β ∉ f_d.lifetimes → ∀ x ∈ F, σ.applyLft β ≠ x := by
    intro β hβ x hx he
    rw [hmap β hβ] at he
    exact renameAway_not_mem F β (he ▸ hx)
  refine ⟨σ, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i α hget
    exact extend_get _ hnα hlenα hget
  · intro j a hget
    exact extend_get _ hnτ hlenτ hget
  · intro β β' hβ hβ' heq
    apply renameAway_injective F
    simpa only [σ, BC.RenSubst.applyLft, extend, if_neg hβ, if_neg hβ'] using heq
  · intro β hβ
    refine ⟨fun h => havoid β hβ _ ?_ rfl, fun h => havoid β hβ _ ?_ rfl,
      fun τ hτ h => havoid β hβ _ ?_ rfl, fun h => havoid β hβ _ ?_ rfl⟩
    · simp only [F, Finset.mem_union]
      exact .inl (.inl (.inl (.inl h)))
    · simp only [F, Finset.mem_union, List.mem_toFinset]
      exact .inl (.inl (.inl (.inr h)))
    · simp only [F, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
      exact .inl (.inl (.inr ⟨τ, hτ, h⟩))
    · simp only [F, Finset.mem_union]
      exact .inl (.inr h)
  · intro a ha
    simp [σ, BC.RenSubst.applyTy, extend, ha]
  · intro β hβ
    refine ⟨fun τ hτ h => havoid β hβ _ ?_ rfl, fun h => havoid β hβ _ ?_ rfl⟩
    · simp only [F, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
      exact .inr (.inl ⟨τ, hτ, h⟩)
    · simp only [F, Finset.mem_union]
      exact .inr (.inr h)

/-- Signature equations and exact call-site freshness coexist even when actual
    lifetime arguments repeat. Only names outside the signature are injected. -/
theorem exists_freshSubst (f_d : BC.FunDecl) (Γ : BC.LftCtx)
    (αs : List Lifetime) (τs : List BC.Value) (Ω : Env)
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length) :
    ∃ σ : BC.RenSubst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      SubstFresh σ.applyLft f_d Γ αs τs Ω := by
  obtain ⟨σ, hl, ht, hf, _⟩ :=
    exists_freshSubst_with_type_fallback f_d Γ αs τs Ω hnα hnτ hlenα hlenτ
  exact ⟨σ, hl, ht, hf⟩

end BorrowCheck.LLBCA.Call

end
