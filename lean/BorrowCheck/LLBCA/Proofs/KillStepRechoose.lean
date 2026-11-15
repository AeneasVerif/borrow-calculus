module

public import BorrowCheck.LLBCA.Proofs.GhostStep
public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SubtypingRename

@[expose] public section

/-!
# Re-choosing the fresh set of a kill-step

The fresh set `V` of the kill-step of Forgettable-MutableBorrow / -ReservedLoan (`KillStep`,
design G) can be renamed away from any finite set of lifetimes, keeping the content binders
`H ∖ V`, when the hidden lists of the content are live in `Γ` and do not contain the killed
lifetime.
-/

namespace BorrowCheck.LLBCA

open scoped Classical

@[simp] theorem mem_optionalLifetimeSet {x : Lifetime} {α : Option Lifetime} :
    x ∈ optionalLifetimeSet α ↔ α = some x := by
  cases α with
  | none => simp [optionalLifetimeSet]
  | some a => simp [optionalLifetimeSet, eq_comm]

private theorem latestFuture_allLifetimes_subset (τ_f : BC.Value) (τs : List BC.Value) :
    (latestFuture τ_f τs).allLifetimes ⊆
      τ_f.allLifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
  induction τs generalizing τ_f with
  | nil => exact Finset.subset_union_left
  | cons τ τs ih =>
      intro x hx
      have h := ih τ hx
      simp only [Finset.mem_union, mem_foldl_union, Finset.notMem_empty, false_or,
        List.mem_cons] at h ⊢
      rcases h with h | ⟨τ', hτ', h⟩
      · exact Or.inr ⟨τ, Or.inl rfl, h⟩
      · exact Or.inr ⟨τ', Or.inr hτ', h⟩

/-- The lifetimes of the BC view of a value are lifetimes of the value. -/
theorem Value.toBC_allLifetimes_subset (v : Value) : v.toBC.allLifetimes ⊆ v.allLifetimes := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro x hx
      cases v with
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hl := @latestFuture_allLifetimes_subset τ_f τs x
          cases vis
          case false =>
            simp [Value.toBC, Value.allLifetimes] at hx hl ⊢
            grind
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
            grind
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          have hl := @latestFuture_allLifetimes_subset τ_f τs x
          cases vis
          case false =>
            simp [Value.toBC, Value.allLifetimes] at hx hl ⊢
            grind
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
            grind
      | virtualMutLoan α₀ α c τ_f τs =>
          have hl := @latestFuture_allLifetimes_subset τ_f τs x
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
          grind
      | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
          have hc := ih (sizeOf c) (by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega) c rfl
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | fakeMutLoan α c =>
          have hc := ih (sizeOf c) (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega) c rfl
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | box c =>
          have hc := ih (sizeOf c) (by simp only [Value.box.sizeOf_spec] at hsize; omega) c rfl
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | lit q lv =>
          rcases q with _ | ⟨s, _ | _⟩
          case none =>
            simp [Value.toBC, BC.Value.allLifetimes] at hx
          case some.false =>
            simp [Value.toBC, BC.Value.allLifetimes] at hx
          case some.true =>
            simp [Value.toBC, BC.Value.allLifetimes] at hx
      | var name c =>
          simp [Value.toBC, BC.Value.allLifetimes] at hx
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c =>
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | deadShrBorrow α τ₀ τ =>
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | activatedResBorrow α τ_p β τ_f c =>
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | activatedResLoan α τ_p τ_c β τ_f c =>
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
          grind
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp [Value.toBC, Value.allLifetimes] at hx ⊢
          grind
      | bot c τ =>
          cases c
          case none =>
            simpa [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] using hx
          case some c =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
            exact Or.inl hx
      | shrLoan vis ℓ α c =>
          have hc := ih (sizeOf c) (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega) c rfl
          cases vis
          case false =>
            simp [Value.toBC, Value.allLifetimes] at hx ⊢
            exact Or.inr (hc hx)
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
            grind
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          have hl := @latestFuture_allLifetimes_subset τ_p τs x
          cases res
          case false =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
            grind
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
            grind
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          have hl := @latestFuture_allLifetimes_subset τ_p τs x
          simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
          grind
      | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
          have hl := @latestFuture_allLifetimes_subset τ_f τs x
          have hc := ih (sizeOf c) (by simp only [Value.resLoan.sizeOf_spec] at hsize; omega) c rfl
          cases res
          case false =>
            cases vis
            case false =>
              simp [Value.toBC, Value.allLifetimes] at hx hl ⊢
              grind
            case true =>
              simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
              grind
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
            grind
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c =>
          have hl := @latestFuture_allLifetimes_subset τ_f τs x
          cases vis
          case false =>
            simp [Value.toBC, Value.allLifetimes] at hx hl ⊢
            grind
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx hl ⊢
            grind
      | ifThenElse s b c τ_i_0 τ =>
          have hc := ih (sizeOf c) (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) c rfl
          cases b
          case false =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
            grind
          case true =>
            simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes] at hx ⊢
            grind
      | tuple vs =>
          simp only [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes, mem_foldl_union,
            Finset.notMem_empty, false_or, List.mem_map] at hx ⊢
          obtain ⟨_, ⟨c, hc, rfl⟩, hx⟩ := hx
          have hlt := List.sizeOf_lt_of_mem hc
          simp only [Value.tuple.sizeOf_spec] at hsize
          exact ⟨c, hc, ih (sizeOf c) (by omega) c rfl hx⟩
      | adt T k cons αs τs vs ηs τ_h_0 =>
          cases cons
          case true =>
            simp only [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes, mem_foldl_union,
              Finset.notMem_empty, false_or, List.mem_map, Finset.mem_union] at hx ⊢
            rcases hx with hx | ⟨_, ⟨c, hc, rfl⟩, hx⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
            · have hlt := List.sizeOf_lt_of_mem hc
              simp only [Value.adt.sizeOf_spec] at hsize
              exact Or.inl (Or.inl (Or.inr ⟨c, hc, ih (sizeOf c) (by omega) c rfl hx⟩))
          case false =>
            cases αs
            case none =>
              simp only [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes, mem_foldl_union,
                Finset.mem_union] at hx ⊢
              simp at hx
              grind
            case some αs =>
              simp [Value.toBC, BC.Value.allLifetimes, Value.allLifetimes, mem_foldl_union] at hx ⊢
              grind

private theorem Option.map_eq_self_of_fix {σ : Lifetime → Lifetime} {α : Option Lifetime}
    (h : ∀ x, α = some x → σ x = x) : α.map σ = α := by
  cases α with
  | none => rfl
  | some a => simp [h a rfl]

/-- A ghost view stays a ghost view after a renaming fixing the lifetimes of the value: the
    compatible types of its ghost holders are renamed, the rest is fixed. -/
theorem GhostView.substLifetimes_of_fix {D : BC.DeclCtx} {σ : Lifetime → Lifetime} {v : Value}
    {κ : BC.Value} (h : GhostView D v κ) (hσ : ∀ x ∈ v.allLifetimes, σ x = x) :
    GhostView D v (κ.substLifetimes σ) := by
  induction h with
  | refl ht =>
      subst ht
      refine .refl (BC.Value.substLifetimes_eq_self fun x hx => ?_)
      exact hσ x (Value.toBC_allLifetimes_subset _ hx)
  | box hs ht _ ih =>
      subst hs ht
      exact .box rfl (by simp only [BC.Value.substLifetimes]) (ih fun x hx => hσ x (by simpa [Value.allLifetimes] using hx))
  | @deadMutBorrow _ _ α τ_p_0 τ_p τ_c_0 τ_c τ'_c hs ht hc =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hp : τ_p.substLifetimes σ = τ_p := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hcc : τ_c.substLifetimes σ = τ_c := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .deadMutBorrow rfl ?_ (hcc ▸ BC.Compat.substLifetimes σ hc)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα, hp]
  | @cyclicMutBorrow _ _ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ'_c v_c hs ht hc =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hp : τ_p.substLifetimes σ = τ_p := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hcc : τ_c.substLifetimes σ = τ_c := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .cyclicMutBorrow rfl ?_ (hcc ▸ BC.Compat.substLifetimes σ hc)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα, hp]
  | @activatedResLoan _ _ α β τ_p τ_c τ'_c τ_f v_l hs ht hc =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hβ : β.map σ = β := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hp : τ_p.substLifetimes σ = τ_p := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hf : τ_f.substLifetimes σ = τ_f := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hcc : τ_c.substLifetimes σ = τ_c := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .activatedResLoan rfl ?_ (hcc ▸ BC.Compat.substLifetimes σ hc)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα, hβ, hp, hf]
  | @ifThenElseTrue _ _ s c τ_i_0 τ τ' τ_v hs ht _ hc ih =>
      subst hs ht
      have hτ : τ.substLifetimes σ = τ := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .ifThenElseTrue (τ' := τ'.substLifetimes σ) rfl (by simp only [BC.Value.substLifetimes]) (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx])) ?_
      exact hτ ▸ BC.Compat.substLifetimes σ hc
  | @ifThenElseFalse _ _ s c τ_i_0 τ τ' τ_v hs ht _ hc ih =>
      subst hs ht
      have hτ : τ.substLifetimes σ = τ := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .ifThenElseFalse (τ' := τ'.substLifetimes σ) rfl (by simp only [BC.Value.substLifetimes]) (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx])) ?_
      exact hτ ▸ BC.Compat.substLifetimes σ hc
  | @mutBorrow _ _ ℓ α₀ α τ_p_0 τ_p τ_c v_c hs ht _ ih =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hp : τ_p.substLifetimes σ = τ_p := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .mutBorrow rfl ?_ (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx]))
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα, hp]
  | @resLoan _ _ ℓ α₀ β₀ α β vis τ_p τ_c τ_f τs v_c hs ht _ ih =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hβ : β.map σ = β := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hp : τ_p.substLifetimes σ = τ_p := BC.Value.substLifetimes_eq_self fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      have hf : (latestFuture τ_f τs).substLifetimes σ = latestFuture τ_f τs :=
        BC.Value.substLifetimes_eq_self fun x hx => hσ x (by
          have := latestFuture_allLifetimes_subset τ_f τs hx
          simp only [Finset.mem_union] at this
          simp [Value.allLifetimes, this])
      refine .resLoan rfl ?_ (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx]))
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα, hβ, hp, hf]
  | @fakeMutLoan _ _ α c τ hs ht _ ih =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .fakeMutLoan rfl ?_ (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx]))
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα]
  | @shrLoan _ _ ℓ α c τ hs ht _ ih =>
      subst hs ht
      have hα : α.map σ = α := Option.map_eq_self_of_fix fun x hx => hσ x (by simp [Value.allLifetimes, hx])
      refine .shrLoan rfl ?_ (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx]))
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt,
        hα]
  | @shrLoanHidden _ _ ℓ α c τ hs ht _ ih =>
      subst hs ht
      exact .shrLoanHidden rfl rfl (ih fun x hx => hσ x (by simp [Value.allLifetimes, hx]))
  | @tuple _ _ vs τs hs ht hlen _ ih =>
      subst hs ht
      refine .tuple (τs := τs.map (BC.Value.substLifetimes σ)) rfl
        (by simp only [BC.Value.substLifetimes]) (by simpa using hlen) fun i hi => ?_
      simp only [List.getElem_map]
      exact ih i hi fun x hx => hσ x (by
        simp only [Value.allLifetimes, mem_foldl_union, Finset.notMem_empty, false_or]
        exact ⟨_, List.getElem_mem hi, hx⟩)
  | @adt _ _ T k αs? τs υs ηs τ_h_0? κs hs ht hlen _ ih =>
      subst hs ht
      have hτs : τs.map (BC.Value.substLifetimes σ) = τs := by
        conv => rhs; rw [← List.map_id τs]
        refine List.map_congr_left fun τ hτ => BC.Value.substLifetimes_eq_self fun x hx => hσ x ?_
        simp only [Value.allLifetimes, Finset.mem_union, mem_foldl_union, Finset.notMem_empty,
          false_or]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨τ, hτ, hx⟩)))
      refine .adt (κs := κs.map (BC.Value.substLifetimes σ)) rfl ?_ (by simpa using hlen)
        fun i hi => ?_
      · simp only [BC.Value.substLifetimes]
        rw [hτs]
      · simp only [List.getElem_map]
        exact ih i hi fun x hx => hσ x (by
          simp only [Value.allLifetimes, Finset.mem_union, mem_foldl_union, Finset.notMem_empty,
            false_or]
          exact Or.inl (Or.inl (Or.inr ⟨_, List.getElem_mem hi, hx⟩)))

/-- The hidden lists of a value are lifetimes of the value. -/
theorem Value.hiddenLists_subset_allLifetimes (v : Value) : v.hiddenLists ⊆ v.allLifetimes := by
  intro η hη
  obtain ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  exact Read.allLifetimes_subset hr (by simp [Value.allLifetimes, hm])

/-- `local_vis` only constrains the members of the hidden lists. -/
theorem Value.LocalVis.of_subset_lists {H H' : Finset Lifetime} {v : Value}
    (h : Value.LocalVis H v) (hH : ∀ η ∈ H', η ∉ H → η ∉ v.hiddenLists) :
    Value.LocalVis H' v := by
  intro η hη Pi w T n cons αs? τs υs ηs τ_h_0? hr hm hw
  by_cases hηH : η ∈ H
  · exact h η hηH Pi w T n cons αs? τs υs ηs τ_h_0? hr hm hw
  · exact absurd (Value.mem_hiddenLists.mpr ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩)
      (hH η hη hηH)

/-- The members of the hidden lists other than the killed lifetime and the members of the
    fresh set are unconstrained in the A1 kill-step context, when the lists are live in `Γ`
    and the fresh set avoids `Γ` and the killed lifetime. -/
theorem LftCtx.killStepCtx_unconstrained_of_ne {Γ : LftCtx} {v_c : Value} {β : Option Lifetime}
    {W : Finset Lifetime} (hlive : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live)
    (hW : ∀ w ∈ W, w ∉ Γ.toLftCtx.lifetimes ∧ β ≠ some w) :
    ∀ z ∈ v_c.hiddenLists ∪ W, β ≠ some z →
      ((((Γ.dropConstraints v_c.hiddenLists).addLiveSet W).toLftCtx).kill β).Unconstrained z := by
  intro z hz hβz
  rcases Finset.mem_union.mp hz with hzl | hzW
  · refine BC.LftCtx.Unconstrained.kill
      (.of_ne (Finset.mem_union_left _ (hlive z hzl)) fun c hc => ?_) hβz
    exact fun h => (Finset.mem_filter.mp hc).2.1 (h ▸ hzl)
  · refine BC.LftCtx.Unconstrained.kill (.of_ne (Finset.mem_union_right _ hzW) fun c hc h => ?_)
      (hW z hzW).2
    refine (hW z hzW).1 ?_
    rw [← h]
    simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
      Finset.mem_image]
    exact Or.inr (Or.inl ⟨c, (Finset.mem_filter.mp hc).1, rfl⟩)

/-- The members of the hidden lists and of the fresh set are unconstrained in the A1
    kill-step context, when the lists are live in `Γ`, do not contain the killed lifetime,
    and the fresh set avoids `Γ` and the killed lifetime. -/
theorem LftCtx.killStepCtx_unconstrained {Γ : LftCtx} {v_c : Value} {β : Option Lifetime}
    {W : Finset Lifetime} (hlive : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live)
    (hnl : Value.NotInHiddenLists β v_c)
    (hW : ∀ w ∈ W, w ∉ Γ.toLftCtx.lifetimes ∧ β ≠ some w) :
    ∀ z ∈ v_c.hiddenLists ∪ W,
      ((((Γ.dropConstraints v_c.hiddenLists).addLiveSet W).toLftCtx).kill β).Unconstrained z := by
  intro z hz
  refine LftCtx.killStepCtx_unconstrained_of_ne hlive hW z hz ?_
  rcases Finset.mem_union.mp hz with hzl | hzW
  · exact hnl.ne hzl
  · exact (hW z hzW).2

/-- The members of the hide set of a kill-step are unconstrained in its A1 context, for any
    fresh set `W` avoiding `Γ` and the killed lifetime that contains the fresh members of `H`. -/
theorem KillStep.unconstrained_of_mem_H {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {β : Option Lifetime} {v_c : Value} {τ_p : BC.Value} {H V W : Finset Lifetime}
    (hlive : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live)
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) (hk : KillStep D Δ Γ β v_c τ_p H V)
    (hW : ∀ w ∈ W, w ∉ Γ.toLftCtx.lifetimes ∧ β ≠ some w) {z : Lifetime} (hz : z ∈ H)
    (hzW : z ∈ v_c.hiddenLists ∪ W) :
    ((((Γ.dropConstraints v_c.hiddenLists).addLiveSet W).toLftCtx).kill β).Unconstrained z :=
  LftCtx.killStepCtx_unconstrained_of_ne hlive hW z hzW (KillStep.ne_of_mem_H hnl hk z hz)

/-- One swap of the fresh set of a kill-step: a member `x` of `V` is replaced by a lifetime
    `y` fresh for everything. -/
theorem KillStep.swap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {β : Option Lifetime}
    {v_c : Value} {τ_p : BC.Value} {H V : Finset Lifetime} {x y : Lifetime}
    (hlive : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live)
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) (hk : KillStep D Δ Γ β v_c τ_p H V)
    (hx : x ∈ V)
    (hy : y ∉ Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
      optionalLifetimeSet β ∪ V ∪ H) :
    H.image ⇑(Equiv.swap x y) \ V.image ⇑(Equiv.swap x y) = H \ V ∧
      KillStep D Δ Γ β v_c τ_p (H.image ⇑(Equiv.swap x y)) (V.image ⇑(Equiv.swap x y)) := by
  have hβH := KillStep.ne_of_mem_H hnl hk
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk
  set σ : Lifetime → Lifetime := ⇑(Equiv.swap x y) with hσdef
  have hxV : x ∉ Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
      optionalLifetimeSet β := fun hm => by
    have : x ∈ V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet β) := Finset.mem_inter.mpr ⟨hx, hm⟩
    rw [hV] at this
    exact Finset.notMem_empty x this
  simp only [Finset.mem_union, not_or] at hxV hy
  obtain ⟨⟨⟨hxΓ, hxv⟩, hxp⟩, hxβ⟩ := hxV
  obtain ⟨⟨⟨⟨⟨hyΓ, hyv⟩, hyp⟩, hyβ⟩, hyV⟩, hyH⟩ := hy
  have hxy : x ≠ y := fun h => hyV (h ▸ hx)
  have hσx : σ x = y := Equiv.swap_apply_left x y
  have hσo : ∀ z, z ≠ x → z ≠ y → σ z = z := fun z hzx hzy => Equiv.swap_apply_of_ne_of_ne hzx hzy
  have hinj : Function.Injective σ := (Equiv.swap x y).injective
  have hσΓ : ∀ z ∈ Γ.toLftCtx.lifetimes, σ z = z := fun z hz =>
    hσo z (fun h => hxΓ (h ▸ hz)) (fun h => hyΓ (h ▸ hz))
  have hσv : ∀ z ∈ v_c.allLifetimes, σ z = z := fun z hz =>
    hσo z (fun h => hxv (h ▸ hz)) (fun h => hyv (h ▸ hz))
  have hσp : ∀ z ∈ τ_p.allLifetimes, σ z = z := fun z hz =>
    hσo z (fun h => hxp (h ▸ hz)) (fun h => hyp (h ▸ hz))
  have hσβ : β.map σ = β := Option.map_eq_self_of_fix fun z hz => by
    subst hz
    exact hσo z (fun h => hxβ (by simp [h])) (fun h => hyβ (by simp [h]))
  have hσσ : ∀ z, σ (σ z) = z := fun z => Equiv.swap_apply_self x y z
  have hlists := Value.hiddenLists_subset_allLifetimes v_c
  have hVfresh : ∀ w ∈ V, w ∉ Γ.toLftCtx.lifetimes ∧ w ∉ v_c.allLifetimes ∧
      w ∉ τ_p.allLifetimes ∧ β ≠ some w := fun w hw => by
    have hn : w ∉ Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet β := fun hm => by
      have : w ∈ V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
          optionalLifetimeSet β) := Finset.mem_inter.mpr ⟨hw, hm⟩
      rw [hV] at this
      exact Finset.notMem_empty w this
    simp only [Finset.mem_union, not_or, mem_optionalLifetimeSet] at hn
    exact ⟨hn.1.1.1, hn.1.1.2, hn.1.2, fun h => hn.2 h⟩
  have hV'fresh : ∀ w ∈ V.image σ, w ∉ Γ.toLftCtx.lifetimes ∧ w ∉ v_c.allLifetimes ∧
      w ∉ τ_p.allLifetimes ∧ β ≠ some w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    by_cases hux : u = x
    · subst hux
      rw [hσx]
      exact ⟨hyΓ, hyv, hyp, fun h => hyβ (by simp [h])⟩
    · rw [hσo u hux (fun h => hyV (h ▸ hu))]
      exact hVfresh u hu
  have hunc : ∀ W : Finset Lifetime, (∀ w ∈ W, w ∉ Γ.toLftCtx.lifetimes ∧ β ≠ some w) →
      ∀ z ∈ v_c.hiddenLists ∪ W, β ≠ some z →
        ((((Γ.dropConstraints v_c.hiddenLists).addLiveSet W).toLftCtx).kill β).Unconstrained z :=
    fun W hW => LftCtx.killStepCtx_unconstrained_of_ne hlive hW
  have hm : BC.LftMorph (Option.map σ)
      ((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).toLftCtx
      ((Γ.dropConstraints v_c.hiddenLists).addLiveSet (V.image σ)).toLftCtx := by
    refine ⟨fun k hk => ?_, fun z hz => ?_, rfl, ⟨{x, y}, fun z hz => ?_⟩⟩
    · have hk' : k ∈ Γ.toLftCtx.constraints := (Finset.mem_filter.mp hk).1
      have hs : k.shorter ∈ Γ.toLftCtx.lifetimes := by
        simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
          Finset.mem_image]
        exact Or.inr (Or.inl ⟨k, hk', rfl⟩)
      have hl : k.longer ∈ Γ.toLftCtx.lifetimes := by
        simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
          Finset.mem_image]
        exact Or.inr (Or.inr ⟨k, hk', rfl⟩)
      simp only [Option.map_some, hσΓ _ hs, hσΓ _ hl]
      exact .assum hk
    · refine .mem fun hm => hz ?_
      rcases Finset.mem_union.mp hm with h | h
      · have h' := hσΓ _ (by
          simp only [BC.LftCtx.lifetimes, Finset.mem_union]
          exact Or.inl (Or.inl h))
        rw [hσσ] at h'
        exact Finset.mem_union_left _ (by rw [h']; exact h)
      · obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp h
        exact Finset.mem_union_right _ (hinj hwz ▸ hw)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      refine ⟨by simp [hσo z hz.1 hz.2], fun a ha => ?_⟩
      rcases a with _ | a
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        rw [← hσσ a, ha, hσo z hz.1 hz.2]
  have hmk := hm.kill β
  rw [hσβ] at hmk
  rw [LftCtx.toLftCtx_kill] at hpre hsub
  have hpre' := hpre.collapse hmk
  rw [Finset.image_empty] at hpre'
  have hM : BC.ExtMorph σ
      ⟨((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).toLftCtx.kill β, H, ∅, ∅⟩
      ⟨((Γ.dropConstraints v_c.hiddenLists).addLiveSet (V.image σ)).toLftCtx.kill β,
        H.image σ, ∅, ∅⟩ := by
    refine ⟨hmk, fun z hz => absurd hz (Finset.notMem_empty _), fun z hz => ?_,
      fun z hz => absurd hz (Finset.notMem_empty _), fun z hz => Finset.mem_image_of_mem σ hz,
      fun z hz => absurd hz (Finset.notMem_empty _), fun a _ b _ h => hinj h, fun z hz _ => ?_,
      fun z hz => ?_⟩
    · obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
      exact Or.inl (hinj hwz ▸ hw)
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hz
      have hz' := hHl hz
      rcases Finset.mem_union.mp hz' with hzl | hzV
      · rw [hσv z (hlists hzl)]
        exact hunc (V.image σ) (fun w hw => ⟨(hV'fresh w hw).1, (hV'fresh w hw).2.2.2⟩) z
          (Finset.mem_union_left _ hzl) (hβH z hz)
      · exact hunc (V.image σ) (fun w hw => ⟨(hV'fresh w hw).1, (hV'fresh w hw).2.2.2⟩) (σ z)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem σ hzV))
          (hV'fresh _ (Finset.mem_image_of_mem σ hzV)).2.2.2
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hz
      have hu := hunc V (fun w hw => ⟨(hVfresh w hw).1, (hVfresh w hw).2.2.2⟩) z (hHl hz)
        (hβH z hz)
      simp only [BC.ExtLftCtx.lifetimes, BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl hu.1))
  have hsub' := hsub.collapses hM (Α' := ∅) (fun b hb => absurd hb (Finset.notMem_empty b))
  rw [BC.Value.substLifetimes_eq_self hσp] at hsub'
  refine ⟨?_, ?_, ?_, ?_, κ_c.substLifetimes σ, τ_c.substLifetimes σ,
    hgv.substLifetimes_of_fix hσv, ?_, ?_⟩
  · rw [← Finset.image_sdiff _ _ hinj]
    conv_rhs => rw [← Finset.image_id (s := H \ V)]
    refine Finset.image_congr fun z hz => ?_
    obtain ⟨hzH, hzV⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp (hHl hzH) with hzl | hzV'
    · exact hσv z (hlists hzl)
    · exact absurd hzV' hzV
  · refine Finset.subset_empty.mp fun w hw => ?_
    obtain ⟨hwV, hw⟩ := Finset.mem_inter.mp hw
    obtain ⟨h1, h2, h3, h4⟩ := hV'fresh w hwV
    simp only [Finset.mem_union, mem_optionalLifetimeSet] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · exact absurd hw h1
    · exact absurd hw h2
    · exact absurd hw h3
    · exact absurd hw h4
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp (hHl hw) with hwl | hwV
    · rw [hσv w (hlists hwl)]
      exact Finset.mem_union_left _ hwl
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hwV)
  · refine hloc.of_subset_lists fun η hη hηH hηl => hηH ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hη
    have hfix := hσv _ (hlists hηl)
    rw [hσσ] at hfix
    rw [← hfix]
    exact hw
  · rw [LftCtx.toLftCtx_kill]
    exact hpre'
  · rw [LftCtx.toLftCtx_kill]
    exact hsub'

/-- **Re-choice of the fresh set of a kill-step.** The fresh set `V` can be renamed away from
    any finite set `S`, keeping the content binders `H ∖ V`, when the hidden lists of the
    content are live in `Γ` and do not contain the killed lifetime. -/
theorem KillStep.rechoose {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {β : Option Lifetime}
    {v_c : Value} {τ_p : BC.Value} {H V : Finset Lifetime}
    (hlive : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live)
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) (hk : KillStep D Δ Γ β v_c τ_p H V)
    (S : Finset Lifetime) :
    ∃ V' H', V' ∩ S = ∅ ∧ H' \ V' = H \ V ∧ KillStep D Δ Γ β v_c τ_p H' V' := by
  induction hn : (V ∩ S).card generalizing H V with
  | zero => exact ⟨V, H, Finset.card_eq_zero.mp hn, rfl, hk⟩
  | succ n ih =>
      obtain ⟨x, hx⟩ : (V ∩ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
        (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪ optionalLifetimeSet β ∪
          V ∪ H ∪ S)
      have hyS : y ∉ S := fun h => hy (Finset.mem_union_right _ h)
      have hy' : y ∉ Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
          optionalLifetimeSet β ∪ V ∪ H := fun h => hy (Finset.mem_union_left _ h)
      have hxV := (Finset.mem_inter.mp hx).1
      obtain ⟨hHV, hk'⟩ := KillStep.swap hlive hnl hk hxV hy'
      have hyV : y ∉ V := fun h => hy' (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hset : V.image ⇑(Equiv.swap x y) ∩ S = (V ∩ S).erase x := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hzS⟩
          by_cases hwx : w = x
          · subst hwx
            rw [Equiv.swap_apply_left] at hzS
            exact absurd hzS hyS
          · have hwy : w ≠ y := fun h => hyV (h ▸ hw)
            rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at hzS ⊢
            exact ⟨hwx, hw, hzS⟩
        · rintro ⟨hzx, hzV, hzS⟩
          have hzy : z ≠ y := fun h => hyV (h ▸ hzV)
          exact ⟨⟨z, hzV, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩, hzS⟩
      have hcard : (V.image ⇑(Equiv.swap x y) ∩ S).card = n := by
        rw [hset, Finset.card_erase_of_mem hx, hn]
        rfl
      obtain ⟨V', H', h1, h2, h3⟩ := ih (fun h => hnl (hHV ▸ h)) hk' hcard
      exact ⟨V', H', h1, h2.trans hHV, h3⟩

/-- An ordering of `Ξ` ending outside `L`, with the members of `L` unconstrained in `Ξ`,
    either starts at a dead lifetime or holds without the constraints touching `L`, with
    additional live lifetimes `W`. -/
theorem LftLe.dropConstraints {Ξ : LftCtx} {L W : Finset Lifetime} {a b : Option Lifetime}
    (hU : ∀ η ∈ L, (Ξ.toLftCtx).Unconstrained η) (hle : BC.LftLe Ξ.toLftCtx a b)
    (hb : ∀ η ∈ L, b ≠ some η) :
    BC.LftDead Ξ.toLftCtx a ∨ BC.LftLe ((Ξ.dropConstraints L).addLiveSet W).toLftCtx a b := by
  induction hle with
  | refl heq => exact Or.inr (.refl heq)
  | @assum s l hc =>
      refine Or.inr (.assum (Finset.mem_filter.mpr ⟨hc, fun hs => ?_, fun hl => hb l hl rfl⟩))
      exact hb s hs (congrArg some ((hU s hs).2 _ hc rfl))
  | @trans a m b h₁ h₂ ih₁ ih₂ =>
      have hm : ∀ η ∈ L, m ≠ some η := by
        rintro η hη rfl
        exact hb η hη ((hU η hη).le_eq h₂)
      rcases ih₂ hb with hd | h₂'
      · exact Or.inl (BC.LftDead.leDead hd h₁)
      · rcases ih₁ hm with hd | h₁'
        · exact Or.inl hd
        · exact Or.inr (.trans h₁' h₂')
  | deadLe hd => exact Or.inl hd

/-- The kill-step depends on `Γ` only through its BC lifetime context. -/
theorem KillStep.congr_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {β : Option Lifetime}
    {v_c : Value} {τ_p : BC.Value} {H V : Finset Lifetime} (h : Γ.toLftCtx = Γ'.toLftCtx)
    (hk : KillStep D Δ Γ β v_c τ_p H V) : KillStep D Δ Γ' β v_c τ_p H V := by
  have hctx : (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β).toLftCtx =
      (((Γ'.dropConstraints v_c.hiddenLists).addLiveSet V).kill β).toLftCtx := by
    rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
    congr 1
    cases Γ
    cases Γ'
    simp only at h
    subst h
    rfl
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk
  refine ⟨h ▸ hV, hHl, hloc, κ_c, τ_c, hgv, ?_, ?_⟩
  · rw [← hctx]
    exact hpre
  · rw [← hctx]
    exact hsub

/-- **The kill-step along a weakening** `Γ ≤ Γ'` in which the hidden lists of the content are
    unconstrained: the fresh set `V` is re-chosen for `Γ'`, keeping the content binders. -/
theorem KillStep.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {β : Option Lifetime}
    {v_c : Value} {τ_p : BC.Value} {H V : Finset Lifetime}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hU : v_c.ListsUnconstrained Γ'.toLftCtx)
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) (hk : KillStep D Δ Γ β v_c τ_p H V) :
    ∃ V' H', H' \ V' = H \ V ∧ KillStep D Δ Γ' β v_c τ_p H' V' := by
  have hlive : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live := fun η hη => by
    by_contra hn
    exact (BC.LftDead.some_iff.mp (hΓΓ'.2 η hn)) (hU η hη).1
  have hlive' : ∀ η ∈ v_c.hiddenLists, η ∈ Γ'.toLftCtx.live := fun η hη => (hU η hη).1
  obtain ⟨V', H', hV'S, hHV, hk'⟩ := hk.rechoose hlive hnl Γ'.toLftCtx.lifetimes
  refine ⟨V', H', hHV, ?_⟩
  have hβH := KillStep.ne_of_mem_H (fun h => hnl (hHV ▸ h)) hk'
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk'
  have hfresh : ∀ w ∈ V', w ∉ Γ.toLftCtx.lifetimes ∧ w ∉ Γ'.toLftCtx.lifetimes ∧
      w ∉ v_c.allLifetimes ∧ w ∉ τ_p.allLifetimes ∧ β ≠ some w := fun w hw => by
    have hn : w ∉ Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet β := fun hm => by
      have : w ∈ V' ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
          optionalLifetimeSet β) := Finset.mem_inter.mpr ⟨hw, hm⟩
      rw [hV] at this
      exact Finset.notMem_empty w this
    have hn' : w ∉ Γ'.toLftCtx.lifetimes := fun hm => by
      have : w ∈ V' ∩ Γ'.toLftCtx.lifetimes := Finset.mem_inter.mpr ⟨hw, hm⟩
      rw [hV'S] at this
      exact Finset.notMem_empty w this
    simp only [Finset.mem_union, not_or, mem_optionalLifetimeSet] at hn
    exact ⟨hn.1.1.1, hn', hn.1.1.2, hn.1.2, fun h => hn.2 h⟩
  have hle : BC.Ctx.Le ((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').toLftCtx
      ((Γ'.dropConstraints v_c.hiddenLists).addLiveSet V').toLftCtx := by
    refine ⟨fun c hc => ?_, fun z hz => .mem fun hm => hz ?_⟩
    · have hc' := (Finset.mem_filter.mp hc)
      have hs : c.shorter ∈ Γ.toLftCtx.lifetimes := by
        simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
          Finset.mem_image]
        exact Or.inr (Or.inl ⟨c, hc'.1, rfl⟩)
      rcases LftLe.dropConstraints (W := V') (fun η hη => hU η hη) (hΓΓ'.1 c hc'.1)
          (fun η hη h => hc'.2.2 (Option.some.inj h ▸ hη)) with hd | h
      · refine .deadLe (.mem fun hm => ?_)
        rcases Finset.mem_union.mp hm with hm | hm
        · exact (BC.LftDead.some_iff.mp hd) hm
        · exact (hfresh _ hm).1 hs
      · exact h
    · rcases Finset.mem_union.mp hm with hm | hm
      · by_contra hn
        exact (BC.LftDead.some_iff.mp (hΓΓ'.2 z fun hl => hn (Finset.mem_union_left _ hl))) hm
      · exact Finset.mem_union_right _ hm
  have hW : ∀ w ∈ V', w ∉ Γ.toLftCtx.lifetimes ∧ β ≠ some w :=
    fun w hw => ⟨(hfresh w hw).1, (hfresh w hw).2.2.2.2⟩
  have hW' : ∀ w ∈ V', w ∉ Γ'.toLftCtx.lifetimes ∧ β ≠ some w :=
    fun w hw => ⟨(hfresh w hw).2.1, (hfresh w hw).2.2.2.2⟩
  rw [LftCtx.toLftCtx_kill] at hpre hsub
  refine ⟨?_, hHl, hloc, κ_c, τ_c, hgv, ?_, ?_⟩
  · refine Finset.subset_empty.mp fun w hw => ?_
    obtain ⟨hwV, hw⟩ := Finset.mem_inter.mp hw
    obtain ⟨_, h2, h3, h4, h5⟩ := hfresh w hwV
    simp only [Finset.mem_union, mem_optionalLifetimeSet] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · exact absurd hw h2
    · exact absurd hw h3
    · exact absurd hw h4
    · exact absurd hw h5
  · rw [LftCtx.toLftCtx_kill]
    exact BC.Subtype.mono (hle.kill β) hpre
  · rw [LftCtx.toLftCtx_kill]
    refine ExtSubtype.mono_of (hle.kill β) (fun z hz => ?_) (fun z hz _ => ?_) hsub
    · rw [Finset.union_empty] at hz
      have hu := LftCtx.killStepCtx_unconstrained_of_ne hlive hW z (hHl hz) (hβH z hz)
      simp only [BC.LftCtx.lifetimes, Finset.mem_union, Finset.union_empty]
      exact Or.inl (Or.inl hu.1)
    · rw [Finset.union_empty] at hz
      exact LftCtx.killStepCtx_unconstrained_of_ne hlive' hW' z (hHl hz) (hβH z hz)

end BorrowCheck.LLBCA

end
