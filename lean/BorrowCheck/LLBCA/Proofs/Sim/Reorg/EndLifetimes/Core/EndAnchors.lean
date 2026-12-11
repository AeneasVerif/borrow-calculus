module

public import BorrowCheck.LLBCA.Proofs.Anchors

@[expose] public section

/-! # P5 for the closing `jend` of `Reorg-EndLifetimes`

The lifetime-ending judgement keeps the hidden lists and replaces every fold anchor `ζ` by
`end_Ξ(ζ)` (EndValue-Adt). Lifted to an environment in `Γ^Ω`, it drops exactly the anchor pairs
whose anchor is dead in `Γ^Ω`, which `Γ^Ω` ignores: `Γ^Ω` is kept
(`Env.EndLifetimes.hctx_eq`). -/

namespace BorrowCheck.LLBCA

theorem Values.folds_map_of_get
    {g : List Lifetime × Option Lifetime → List Lifetime × Option Lifetime} :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), vs'[i].folds = vs[i].folds.map g) →
      Values.folds vs' = (Values.folds vs).map g
  | [], [], _, _ => rfl
  | v :: vs, v' :: vs', hlen, h => by
      have h0 : v'.folds = v.folds.map g := h 0 (by simp) (by simp)
      have ht := Values.folds_map_of_get (vs := vs) (vs' := vs') (by simpa using hlen)
        (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi'))
      simp only [Values.folds, List.map_append, h0, ht]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- The lifetime-ending judgement keeps the hidden lists and ends the fold anchors. -/
theorem Value.EndLifetimes.folds_eq {D : BC.DeclCtx} {Ξ : BC.LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Ξ v v') :
    v'.folds = v.folds.map fun f => (f.1, Ξ.endLft f.2) := by
  induction h with
  | lit hv hv' | mutLoan hv hv' | cyclicMutLoan hv hv' | shrBorrow hv hv' | deadShrBorrowNone hv hv'
  | resBorrow hv hv' | cyclicResBorrow hv hv' | botNone hv hv' | deadMutBorrowNone hv hv'
  | fnPtr hv hv' =>
      subst hv hv'
      rfl
  | var hv hv' _ ih | fakeMutLoan hv hv' _ ih | shrLoan hv hv' _ ih | box hv hv' _ ih
  | activatedResBorrow hv hv' _ _ _ ih | virtualMutLoan hv hv' _ _ _ _ ih
  | ifThenElse hv hv' _ _ _ ih | activatedResLoan hv hv' _ _ _ _ ih | botSome hv hv' _ _ ih
  | mutBorrow hv hv' _ _ _ ih | pinnedMutBorrow hv hv' _ _ _ _ ih
  | cyclicMutBorrow hv hv' _ _ _ _ _ ih | resLoan hv hv' _ _ _ _ _ ih
  | cyclicResLoan hv hv' _ _ _ _ ih | deadMutBorrowSome hv hv' _ _ _ _ _ ih
  | deadShrBorrowSome hv hv' _ _ _ ih =>
      subst hv hv'
      simpa only [Value.folds] using ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.folds]
      exact Values.folds_map_of_get hlen fun i hi _ => ih i hi
  | adt hv hv' _ _ _ _ _ hlenυ _ hζ ih =>
      subst hv hv' hζ
      simp only [Value.folds, List.map_cons]
      rw [Values.folds_map_of_get hlenυ fun k hk _ => ih k hk]
  | cons hv hv' _ _ hlenυ _ ih =>
      subst hv hv'
      simp only [Value.folds, List.map_cons]
      rw [Values.folds_map_of_get hlenυ fun k hk _ => ih k hk]
      simp only [BC.LftCtx.endLft, ite_self]
  | variants hv hv' hlenυ _ _ ih =>
      subst hv hv'
      simp only [Value.folds, List.map_cons]
      rw [Values.folds_map_of_get hlenυ fun k hk _ => ih k hk]
      simp only [BC.LftCtx.endLft, ite_self]

/-- The lift of the lifetime-ending judgement ends the fold anchors of the environment in
    `Γ^Ω`. -/
theorem Env.EndLifetimes.folds_eq {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') :
    Ω'.folds = Ω.folds.map fun f => (f.1, (Env.hctx Γ Ω).endLft f.2) := by
  obtain ⟨-, h⟩ := h
  unfold Env.folds
  generalize Env.hctx Γ Ω = K at h ⊢
  generalize Ω.bindings = bs at h ⊢
  generalize Ω'.bindings = bs' at h ⊢
  induction h with
  | nil => rfl
  | @cons p p' ps ps' hp _ ih =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', v'⟩ := p'
      simp only [List.flatMap_cons, List.map_append]
      rw [hp.2.folds_eq, ih]

/-- The lift of the lifetime-ending judgement keeps the hidden lifetimes. -/
theorem Env.EndLifetimes.mem_hidden {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (x : Lifetime) : x ∈ Ω'.hidden ↔ x ∈ Ω.hidden := by
  rw [Env.hidden_eq_folds, Env.hidden_eq_folds, h.folds_eq, List.flatMap_map]

/-- The lift of the lifetime-ending judgement keeps exactly the anchor pairs whose anchor is live
    in `Γ^Ω`. -/
theorem Env.EndLifetimes.mem_anchors {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {ζ η : Lifetime} :
    (ζ, η) ∈ Ω'.anchors ↔ (ζ, η) ∈ Ω.anchors ∧ ζ ∈ (Env.hctx Γ Ω).live := by
  simp only [Env.anchors, h.folds_eq, List.flatMap_map, List.mem_flatMap, mem_foldAnchors]
  constructor
  · rintro ⟨⟨ηs, ζ'⟩, hf, hζ, hη⟩
    simp only [BC.LftCtx.endLft] at hζ
    split at hζ
    · exact absurd hζ (by simp)
    · rename_i hnd
      subst hζ
      refine ⟨⟨_, hf, rfl, hη⟩, ?_⟩
      by_contra hn
      exact hnd (.dead rfl hn)
  · rintro ⟨⟨⟨ηs, ζ'⟩, hf, hζ, hη⟩, hl⟩
    simp only at hζ
    subst hζ
    refine ⟨_, hf, ?_, hη⟩
    simp only [BC.LftCtx.endLft]
    rw [if_neg]
    intro hd
    exact BC.LftDead.not_live hd hl

/-- **P5 for the closing `jend`.** Its lift in `Γ^Ω` keeps `Γ^Ω`. -/
theorem Env.EndLifetimes.hctx_eq {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  have hh := h.mem_hidden
  have hlive : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx Γ Ω).live :=
    fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hstep : ∀ a b, Env.AnchorStep Ω' a b ↔ Env.AnchorStep Ω a b ∧ a ∈ (Env.hctx Γ Ω).live :=
    fun a b => by simp only [Env.anchorStep_iff, h.mem_anchors]
  have hlast : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω) a b → b ∈ Ω.hidden := by
    intro a b hab
    cases hab with
    | single hs => exact hs.2
    | tail _ hs => exact hs.2
  have hkey : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω) a b →
      a ∈ (Env.hctx Γ Ω).live → Relation.TransGen (Env.AnchorStep Ω') a b := by
    intro a b hab
    induction hab with
    | single hs => exact fun ha => .single ((hstep _ _).mpr ⟨hs, ha⟩)
    | tail hab' hs ih => exact fun ha => .tail (ih ha) ((hstep _ _).mpr ⟨hs, hlive _ (hlast hab')⟩)
  have hreach : Ω'.reach Γ.frozen = Ω.reach Γ.frozen := by
    ext η
    simp only [Env.mem_reach, Env.Reaches]
    constructor
    · rintro ⟨ζ, hζ, hr⟩
      refine ⟨ζ, hζ, ?_⟩
      induction hr with
      | single hs => exact .single ((hstep _ _).mp hs).1
      | tail _ hs ih => exact .tail ih ((hstep _ _).mp hs).1
    · rintro ⟨ζ, hζ, hr⟩
      exact ⟨ζ, hζ, hkey hr (Finset.mem_union_left _ (Γ.frozenLive hζ))⟩
  apply BC.LftCtx.ext
  · change Γ.live ∪ Ω'.hidden.toFinset = Γ.live ∪ Ω.hidden.toFinset
    congr 1
    ext x
    simp only [List.mem_toFinset, hh]
  · change Γ.frozen ∪ Ω'.reach Γ.frozen = Γ.frozen ∪ Ω.reach Γ.frozen
    rw [hreach]
  · change Γ.constraints ∪ Env.hctxAnchors Γ Ω' = Γ.constraints ∪ Env.hctxAnchors Γ Ω
    congr 1
    ext c
    simp only [Env.mem_hctxAnchors, h.mem_anchors, hh, Env.hctx_live, Finset.mem_union,
      List.mem_toFinset]
    tauto

end BorrowCheck.LLBCA

end
