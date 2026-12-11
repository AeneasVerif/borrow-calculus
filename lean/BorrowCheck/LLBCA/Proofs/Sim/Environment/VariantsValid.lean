module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VisibleChild

@[expose] public section

/-! # The validity of the other variants in the restricted context (Q5)

`Value.VariantsValid Γ v` (`LLBCA/EvalRvalue.lean`) is the premise of `Op-Copy`, `Reorg-Subtype`
and the loop, call and match rules: the other variants of every set of variants at a visible
position of `v` have valid lifetimes in the restricted context `Γ`. This module derives it from
the facts the simulation maintains: validity in the hidden extension `Γ^Ω` together with the
absence of hidden lifetimes from the BC view (`hidden_wf`, conjunct 3). Proof-only. -/

namespace BorrowCheck.LLBCA

/-- The lifetimes of the other variants of a set of variants are lifetimes of its list of
    variants. -/
theorem BC.Ty.lifetimes_variants_set_none_subset {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {n : Nat} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆ (BC.Ty.variants T τs V).lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  exact BC.Ty.mem_lifetimes_variants.mpr
    ⟨υs, (List.mem_or_eq_of_mem_set hυs).resolve_right (by simp), υ, hυ, hx⟩

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view. -/
theorem Value.lifetimes_variants_set_none_subset_toBC {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

/-- `VariantsValid` from the validity in the hidden extension and the absence of hidden
    lifetimes from the BC view. -/
theorem Value.VariantsValid.of_hctx {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (hal : v.AllValidLifetimes (Env.hctx Γ Ω))
    (hh : ∀ a ∈ v.toBC.lifetimes, a ∉ Ω.hidden) : v.VariantsValid Γ := by
  intro P T n τs vs V hvis hr
  have hnode := hal.read hr
  have hV : (BC.Ty.variants T τs V).ValidLifetimes (Env.hctx Γ Ω) := hnode.2
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  intro a ha
  have hlive := hV a (BC.Ty.lifetimes_variants_set_none_subset ha)
  have hnh := hh a (Read.toBC_lifetimes_subset hr hvis
    (Value.lifetimes_variants_set_none_subset_toBC ha))
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · exact absurd (List.mem_toFinset.mp h) hnh

/-- `Env.VariantsValid` from `Env.AllValidLifetimes` and the third conjunct of `hidden_wf`. -/
theorem Env.VariantsValid.of_hidden {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) : Env.VariantsValid Γ Ω := by
  intro x v hv
  refine Value.VariantsValid.of_hctx (Ω := Ω) (hal _ hv) fun a ha hah => ?_
  have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
  rw [h3 x v hv] at hmem
  simp at hmem

/-- `VariantsValid` is monotone in the live lifetimes. -/
theorem Value.VariantsValid.mono_live {Γ Γ' : BC.LftCtx} {v : Value}
    (hl : Γ.live ⊆ Γ'.live) (h : v.VariantsValid Γ) : v.VariantsValid Γ' := by
  intro P T n τs vs V hvis hr
  have hV := h P T n τs vs V hvis hr
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  exact fun a ha => hl (hV a ha)

/-- A value without sets of variants (none reachable by a read) has `VariantsValid`. -/
theorem Value.VariantsValid.of_noVariants {Γ : BC.LftCtx} {v : Value}
    (h : ∀ P T n τs vs V, ¬ Read v P (.variants T n τs vs V)) : v.VariantsValid Γ :=
  fun P T n τs vs V _ hr => (h P T n τs vs V hr).elim

/-- A bottom without content has no set of variants. -/
theorem Value.VariantsValid.botNone {Γ : BC.LftCtx} {τ : BC.Ty} :
    (Value.bot none τ).VariantsValid Γ := by
  refine Value.VariantsValid.of_noVariants fun P T n τs vs V hr => ?_
  cases P with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with | _ => simp [Value.childAt] at hc

/-- A literal has no set of variants. -/
theorem Value.VariantsValid.lit {Γ : BC.LftCtx} {q : Option (SymbolicId × Bool)} {l : Literal} :
    (Value.lit q l).VariantsValid Γ := by
  refine Value.VariantsValid.of_noVariants fun P T n τs vs V hr => ?_
  cases P with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with | _ => simp [Value.childAt] at hc

private theorem Env.mem_bindings_iff_vv {Ω : Env} {b : BC.Binder} {v : Value} :
    (b, v) ∈ Ω.bindings ↔ EnvElem.binding b v ∈ Ω.elems := by
  simp only [Env.bindings, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hb⟩
    cases e with
    | binding b' v' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact he
    | frame => simp at hb
  · intro h
    exact ⟨_, h, rfl⟩

/-- The entry environment of a call: the callee's inputs are the arguments, its locals and
    output are bottoms without content, below the caller's environment. -/
theorem Env.VariantsValid.pushCallFrame_envCall {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {υs : Nat → Value} {Ω : Env} (hυ : ∀ k, (υs k).VariantsValid Γ)
    (hΩ : Env.VariantsValid Γ Ω) :
    Env.VariantsValid Γ ((FunDecl.envCall f_d σ υs).pushCallFrame Ω) := by
  intro x v hv
  rw [Env.mem_bindings_iff_vv] at hv
  simp only [Env.pushCallFrame, FunDecl.envCall, List.mem_append, List.mem_reverse,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, EnvElem.binding.injEq,
    reduceCtorEq, false_or] at hv
  rcases hv with ((⟨p, -, -, rfl⟩ | ⟨q, -, -, rfl⟩) | ⟨-, rfl⟩) | hv
  · exact Value.VariantsValid.botNone
  · exact hυ _
  · exact Value.VariantsValid.botNone
  · exact hΩ x v (Env.mem_bindings_iff_vv.mpr hv)

end BorrowCheck.LLBCA

end
