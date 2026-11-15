module

public import BorrowCheck.LLBCA.EvalStatement
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open scoped Classical

/-- The lifetimes into which a callee renames the lifetimes it hides (route R1 of
    `reports/report-reveal.md`, Checkpoint 14): those whose name does not start with `#`.
    The instantiations chosen at Eval-Call send the lifetimes off the signature to names
    starting with `#` (`exists_freshSubst_with_type_fallback`), so they avoid this pool. -/
def hidePool : Set Lifetime := {ℓ | ℓ.name.toList.head? ≠ some '#'}

private def renameAway (F : Finset Lifetime) (β : Lifetime) : Lifetime :=
  ⟨"#" ++ β.name ++ String.ofList (List.replicate (F.sup (fun α => α.name.length) + 1) '#')⟩

private theorem renameAway_injective (F : Finset Lifetime) :
    Function.Injective (renameAway F) := by
  intro β γ h
  cases β with
  | mk b =>
      cases γ with
      | mk c =>
          have hnames := congrArg (fun ℓ => ℓ.name.toList) h
          simp only [renameAway, String.toList_append, List.append_cancel_right_eq,
            List.append_cancel_left_eq] at hnames
          exact congrArg BC.Lifetime.mk (String.toList_inj.mp hnames)

private theorem renameAway_not_mem_pool (F : Finset Lifetime) (β : Lifetime) :
    renameAway F β ∉ hidePool := by
  simp [hidePool, renameAway, String.toList_append]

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
theorem exists_freshSubst_with_type_fallback (f_d : BC.FunDecl) (Γ : LftCtx)
    (αs : List Lifetime) (τs : List BC.Value) (Ω : Env)
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length) :
    ∃ σ : BC.Subst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      SubstFresh σ f_d Γ αs τs Ω ∧
      (∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) ∧
      (∀ β, β ∉ f_d.lifetimes → σ.applyLft β ∉ hidePool) := by
  let F := Γ.live ∪ αs.toFinset ∪ τs.toFinset.biUnion BC.Value.allLifetimes ∪
    Ω.lifetimeSet
  let σ : BC.Subst :=
    ⟨extend f_d.lifetimes αs (renameAway F), extend f_d.typeVars τs BC.Value.var⟩
  refine ⟨σ, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i α hget
    exact extend_get _ hnα hlenα hget
  · intro j a hget
    exact extend_get _ hnτ hlenτ hget
  · intro β β' hβ hβ' heq
    apply renameAway_injective F
    simpa only [σ, BC.Subst.applyLft, extend, if_neg hβ, if_neg hβ'] using heq
  · intro β hβ
    have havoid := renameAway_not_mem F β
    have hmap : σ.applyLft β = renameAway F β := by
      simp [σ, BC.Subst.applyLft, extend, hβ]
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
    simp [σ, BC.Subst.applyTy, extend, ha]
  · intro β hβ
    have hmap : σ.applyLft β = renameAway F β := by
      simp [σ, BC.Subst.applyLft, extend, hβ]
    rw [hmap]
    exact renameAway_not_mem_pool F β

/-- Signature equations and exact call-site freshness coexist even when actual
    lifetime arguments repeat. Only names outside the signature are injected. -/
theorem exists_freshSubst (f_d : BC.FunDecl) (Γ : LftCtx)
    (αs : List Lifetime) (τs : List BC.Value) (Ω : Env)
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length) :
    ∃ σ : BC.Subst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      SubstFresh σ f_d Γ αs τs Ω := by
  obtain ⟨σ, hl, ht, hf, -⟩ :=
    exists_freshSubst_with_type_fallback f_d Γ αs τs Ω hnα hnτ hlenα hlenτ
  exact ⟨σ, hl, ht, hf⟩

end BorrowCheck.LLBCA.Call

end
