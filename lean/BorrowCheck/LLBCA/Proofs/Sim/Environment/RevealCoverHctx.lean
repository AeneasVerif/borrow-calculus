module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCover
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExt
public import BorrowCheck.LLBCA.Proofs.WfCtxP1

/-!
# `hidden_elsewhere` in `Γ^Ω` (`reports/bc3-hcs-design-v16.md` §5.11)

The stage-5a remainder of the reveal-free inversion, for the context `Γ^Ω` (`Env.hctx`): a hidden
lifetime `a` that ends no constraint of `Γ^Ω` (`hunanch`) heads the reveal-free set
`Ω.upClosure a` (`Env.HiddenWf.revealFree`). Every other member of that set is hidden by an
anchored fold (`Env.mem_upClosure_anchored`), and anchored folds lie below a bottom
(`Value.AnchorsHidden`), so no fold on a forget-free path hides a member of the set
(`Value.foldsAvoidAlong_upClosure`; the hidden lists of `Ω` have no duplicate,
`Env.fold_unique`). The descent of `RevealCover.lean` then gives
`Env.OuterRevealedCovered.hidden_elsewhere_hctx`.

`hrev` of `of_outFrames_reveal` is discharged by `Env.HiddenWf.unanch_of_dead`: a lifetime hidden
by a fold whose anchor is dead in `Γ^Ω` ends no constraint of `Γ^Ω` (§5.11, step (4)).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (HeadCover Cover)

theorem Values.mem_folds_of_getElem {f : List Lifetime × Option Lifetime} :
    ∀ {vs : List Value} {k : Nat} (hk : k < vs.length), f ∈ vs[k].folds →
      f ∈ Values.folds vs
  | _ :: _, 0, _, h => by
      simp only [Values.folds, List.mem_append]
      exact Or.inl h
  | _ :: _, k + 1, hk, h => by
      simp only [Values.folds, List.mem_append]
      exact Or.inr (Values.mem_folds_of_getElem (by simpa using hk) h)

/-- A read value carries no fold that its source does not. -/
theorem Read.folds_subset {w r : Value} {P : PathElems} (h : Read w P r) :
    ∀ f ∈ r.folds, f ∈ w.folds := by
  induction h with
  | base _ hv =>
      subst hv
      exact fun _ h => h
  | fieldTuple hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro f hf
      simp only [Value.folds]
      exact Values.mem_folds_of_getElem hi (hget ▸ ih f hf)
  | fieldAdt hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro f hf
      simp only [Value.folds]
      exact List.mem_cons_of_mem _ (Values.mem_folds_of_getElem hi (hget ▸ ih f hf))
  | var hv _ _ ih | derefBox hv _ _ ih | derefMutBorrow hv _ _ ih | pinnedMutBorrow hv _ _ ih
  | cyclicMutBorrow hv _ _ ih | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih
  | shrLoan hv _ _ ih | activatedResBorrow hv _ _ ih | resLoan hv _ _ ih
  | activatedResLoan hv _ _ ih | cyclicResLoan hv _ _ ih | ifThenElse hv _ _ ih =>
      subst hv
      intro f hf
      simpa only [Value.folds] using ih f hf

/-- The folds of a binding are folds of the environment. -/
theorem Env.mem_folds_of_mem_bindings {Ω : Env} {p : Binder × Value} (hp : p ∈ Ω.bindings)
    {f : List Lifetime × Option Lifetime} (hf : f ∈ p.2.folds) : f ∈ Ω.folds :=
  List.mem_flatMap.mpr ⟨p, hp, hf⟩

/-- A hidden lifetime lies in the hidden list of a single fold: the hidden lists of `Ω` have no
    duplicate (`hidden_wf`). -/
theorem Env.fold_unique {Ω : Env} (hnd : Ω.hidden.Nodup) {f₁ f₂ : List Lifetime × Option Lifetime}
    (h₁ : f₁ ∈ Ω.folds) (h₂ : f₂ ∈ Ω.folds) {a : Lifetime} (ha₁ : a ∈ f₁.1) (ha₂ : a ∈ f₂.1) :
    f₁ = f₂ := by
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint fun f : List Lifetime × Option Lifetime => f.1) :=
    ⟨fun _ _ h => List.disjoint_comm.mp h⟩
  exact List.disjoint_left.mp (hnd.2.forall h₁ h₂ hne) ha₁ ha₂

/-- A member of the up-closure of `a` other than `a` is hidden by an anchored fold. -/
theorem Env.mem_upClosure_anchored {Ω : Env} {a u : Lifetime} (hu : u ∈ Ω.upClosure a)
    (hne : u ≠ a) : ∃ ηs ζ, (ηs, some ζ) ∈ Ω.folds ∧ u ∈ ηs := by
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact absurd rfl hne
  obtain ⟨_, -, hr⟩ := Env.mem_reach.mp hu
  obtain ⟨ζ, hz⟩ : ∃ ζ, Env.AnchorStep Ω ζ u := by
    cases hr with
    | single h => exact ⟨_, h⟩
    | tail _ h => exact ⟨_, h⟩
  obtain ⟨ηs, hf, hη⟩ := Env.mem_anchors.mp hz.1
  exact ⟨ηs, ζ, hf, hη⟩

/-- **No fold on a forget-free path hides a member of the up-closure of `a`** (§5.11, step (3)):
    `a` is not hidden by the source, and every other member is hidden by an anchored fold, which
    lies below a bottom (`Value.AnchorsHidden`) and is the only fold hiding it. -/
theorem Value.foldsAvoidAlong_upClosure {Ω : Env} (hnd : Ω.hidden.Nodup) {a : Lifetime} :
    ∀ (P : PathElems) {x : Value}, (∀ f ∈ x.folds, f ∈ Ω.folds) → x.AnchorsHidden →
      x.ForgetFreeAlong P → a ∉ x.hidden → x.FoldsAvoidAlong (Ω.upClosure a) P
  | [], _, _, _, _, _ => trivial
  | e :: P, x, hfx, hah, hff, ha => by
      refine ⟨fun u hu hm => ?_, fun c hc => ?_⟩
      · by_cases hua : u = a
        · subst hua
          exact ha (Value.foldHidden_subset hm)
        · obtain ⟨ηs, ζ, hf, hη⟩ := Env.mem_upClosure_anchored hu hua
          cases x with
          | adt T n cons αs τs vs ηs' ζ' φ =>
              simp only [Value.AnchorsHidden] at hah
              simp only [Value.foldHidden] at hm
              have hx : (ηs', ζ') ∈ Ω.folds := hfx _ (by simp [Value.folds])
              have he := Env.fold_unique hnd hx hf hm hη
              rw [hah.1] at he
              simp at he
          | _ => simp [Value.foldHidden] at hm
      · have hr₁ : Read x [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
        exact Value.foldsAvoidAlong_upClosure hnd P
          (fun f hf => hfx f (Read.folds_subset hr₁ f hf)) (hah.child hff.1 hc) (hff.2 c hc)
          (fun h => ha (Read.hidden_subset hr₁ a h))

/-- Local well-formedness in `Γ ∪ {hidden(Ω), ∅}` gives local well-formedness in `Γ^Ω`: a
    weakening with the same live lifetimes and more frozen ones. -/
theorem Value.WellFormed.extend_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (h : v.WellFormed D Δ (Γ.extend Ω.hidden []) Α ad) : v.WellFormed D Δ (Env.hctx Γ Ω) Α ad :=
  h.mono hD (Env.extend_le_hctx Γ Ω)
    (by
      rw [BC.LftCtx.extend_nil_frozen, Env.hctx_frozen]
      exact Finset.subset_union_left)
    (fun _ _ hd => BC.LftDead.hctx_iff.mp hd) (fun η _ hl => (Env.hctx_live_iff Γ Ω η).mpr hl)

/-- The local well-formedness of the bindings, in `Γ^Ω`. -/
theorem Env.WellFormed.bindingsWf_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad :=
  fun p hp => (hwf.bindingsWf p hp).hctx_hctx hwf.declsWf

/-- A hidden lifetime that ends no constraint of `Γ^Ω` is not frozen in `Γ^Ω`: it is not frozen
    in `Γ`, and a lifetime of `frz(Γ, Ω)` ends the anchor pair that reaches it. -/
theorem Env.HiddenWf.not_frozen_hctx {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {a : Lifetime} (ha : a ∈ Ω.hidden)
    (hunanch : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a) :
    a ∉ (Env.hctx Γ Ω).frozen := by
  rw [Env.hctx_frozen]
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact hhw.not_live a ha (Γ.frozenLive h)
  · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp h
    obtain ⟨z, hz, hzl⟩ : ∃ z, Env.AnchorStep Ω z a ∧ (z ∈ Γ.live ∨ z ∈ Ω.hidden) := by
      cases hr with
      | single h => exact ⟨ζ, h, .inl (Γ.frozenLive hζ)⟩
      | tail hr' h =>
          exact ⟨_, h, .inr (show Env.Reaches Ω (· ∈ Γ.frozen) _ from ⟨ζ, hζ, hr'⟩).mem_hidden⟩
    exact hunanch { shorter := z, longer := a }
      (Env.mem_hctx_constraints.mpr (.inr ⟨hz.1, hzl⟩)) rfl

/-- **`hrev` for a revealed fold** (§5.11, step (4)): a lifetime hidden by a fold of `Ω` whose
    anchor is dead in `Γ^Ω` ends no constraint of `Γ^Ω`. The constraints of `Γ` relate live
    lifetimes of `Γ`; an anchor pair ending at it comes from the same fold (`Env.fold_unique`), so
    its anchor is the dead one, and pairs with a dead anchor are dropped. -/
theorem Env.HiddenWf.unanch_of_dead {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {ηs : List Lifetime} {ζ : Option Lifetime} (hf : (ηs, ζ) ∈ Ω.folds)
    (hd : BC.LftDead (Env.hctx Γ Ω) ζ) {a : Lifetime} (ha : a ∈ ηs) :
    ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a := by
  intro c hc hca
  have hah : a ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, ha⟩
  rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hp, hs⟩
  · exact hhw.not_live a hah (hca ▸ (Γ.liveValid c hc).2)
  · rw [hca] at hp
    obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp hp
    have he := Env.fold_unique hhw.1 hf hf' ha hη'
    simp only [Prod.mk.injEq] at he
    rw [he.2] at hd
    cases hd with
    | mem hn =>
        rcases hs with hs | hs
        · exact hn (Finset.mem_union_left _ hs)
        · exact hn (Finset.mem_union_right _ (List.mem_toFinset.mpr hs))

/-- **`hidden_elsewhere` in `Γ^Ω`** (§5.11, `Env.OuterRevealedCovered.hidden_elsewhere` with the
    reveal-free set `Ω.upClosure a` in place of `{a}`): below a typed container at a visible path
    of a named outer binding `root`, a node `u` read along a forget-free path, with a hard initial
    lifetime `a` hidden by a binding other than `root` and ending no constraint of `Γ^Ω`, has an
    ancestor-or-self `w` below the container whose BC view is forgettable in `Γ^Ω`. -/
theorem Env.OuterRevealedCovered.hidden_elsewhere_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hcc : Env.ClosedCycles Ω) {x : String} {root : Value} {Q₀ : PathElems} {e : PathElem}
    {R : PathElems} {y c u : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings)
    (hvis : root.VisibleAlong Q₀) (hy : Read root Q₀ y) (hct : y.IsContentContainer)
    (hyc : y.childAt e = some c) (hu : Read c R u) (hfree : root.ForgetFreeAlong (Q₀ ++ e :: R))
    {a : Lifetime} (ha : a ∈ u.hardInitLfts) (hah : a ∈ Ω.hidden) (hroot : a ∉ root.hidden)
    (hunanch : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a) :
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hfreeΞ, hU⟩ := hhw.revealFree hah hunanch
  have hbind := Env.mem_bindings_of_mem_outFrames hmem
  obtain ⟨p, hget⟩ := List.mem_iff_getElem?.mp hbind
  have hrwf := hwf.toWellFormed.bindingsWf_hctx _ hbind
  have hclean : Disjoint (Ω.upClosure a) y.toBC.lifetimes := Finset.disjoint_left.mpr
    fun _ hu' h => by
      have hm := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (hU _ hu'), Read.toBC_lifetimes_subset hy hvis h⟩
      rw [hhw.2.2.1 x root hbind] at hm
      exact Finset.notMem_empty _ hm
  have hy₁ : Read y [e] c := Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩
  have hyff := hfree.right_of_read hy
  have hywf := hrwf.read_at hy
  have hyah := (hhw.2.2.2 _ _ hbind).read_forgetFree (hfree.left_of_append) hy
  have hyhid : a ∉ y.hidden := fun h => hroot (Read.hidden_subset hy a h)
  have havoid := Value.foldsAvoidAlong_upClosure hhw.1 (e :: R)
    (fun f hf => Env.mem_folds_of_mem_bindings hbind (Read.folds_subset hy f hf)) hyah hyff hyhid
  have hHc : HeadCover D Δ.toBC (Env.hctx Γ Ω) (Ω.upClosure a) c.toBC := by
    rcases Value.headCover_child hD hfreeΞ.toUpLive hywf hyah havoid.1 hyff.1 hyc (.clean hclean)
      (HeadCover.unpacked_of_clean hclean) with h | ⟨n, rfl⟩
    · exact h
    · exact absurd hct (by simp [Value.IsContentContainer])
  have hcwf := hywf.read_at hy₁
  have hpath : Read root (Q₀ ++ e :: R) u := hy.append (Read.cons_iff.mpr ⟨c, hyc, hu⟩)
  have hnu := Value.not_unpacked_of_hard hfreeΞ (hrwf.read_at hpath)
    ((hwf.allLive _ hbind).read hpath) ha
    (Env.ClosedCycles.not_cyclicResBorrow_forgetFree hcc hget hpath hfree)
  have hnf : ¬ u.Frozen (Env.hctx Γ Ω) := fun hf =>
    hhw.not_frozen_hctx hah hunanch (Value.hardInitLfts_frozen hf a ha)
  exact Value.reveal_descend hD hfreeΞ.toUpLive hnu hnf R hcwf (hyah.child hyff.1 hyc)
    (havoid.2 c hyc) hHc hu (hyff.2 c hyc)


/-! ### `Env.hctx` forms -/

/-- `Env.HiddenWf.unanch_of_dead` in `Env.hctx Γ Ω` (twin: `Env.HiddenWf.unanch_of_dead`): a
    lifetime hidden by a fold whose anchor is dead ends no constraint of `Env.hctx Γ Ω`. -/
theorem Env.HiddenWf.hctx_unanch_of_dead {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {ηs : List Lifetime} {ζ : Option Lifetime} (hf : (ηs, ζ) ∈ Ω.folds)
    (hd : BC.LftDead (Env.hctx Γ Ω) ζ) {a : Lifetime} (ha : a ∈ ηs) :
    ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a := by
  exact hhw.unanch_of_dead hf hd ha

/-- `Env.HiddenWf.revealFree` in `Env.hctx Γ Ω` (twin: `Env.HiddenWf.revealFree`): a hidden
    lifetime that ends no constraint of `Env.hctx Γ Ω` heads its up-closure, an up-closed live set. -/
theorem Env.HiddenWf.revealFree_hctx {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {a : Lifetime} (ha : a ∈ Ω.hidden)
    (hunanch : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a) :
    (Env.hctx Γ Ω).RevealFree a (Ω.upClosure a) ∧ ∀ u ∈ Ω.upClosure a, u ∈ Ω.hidden := by
  exact hhw.revealFree ha hunanch


/-- **`hidden_elsewhere` in `Env.hctx Γ Ω`** (twin: `Env.OuterRevealedCovered.hidden_elsewhere_hctx`,
    with the same proof): a hidden lifetime `a` that ends no constraint of `Env.hctx Γ Ω` is
    covered below the container, in `Env.hctx Γ Ω`. -/
theorem Env.OuterRevealedCovered.hidden_elsewhere_unanch {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hcc : Env.ClosedCycles Ω) {x : String} {root : Value} {Q₀ : PathElems} {e : PathElem}
    {R : PathElems} {y c u : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings)
    (hvis : root.VisibleAlong Q₀) (hy : Read root Q₀ y) (hct : y.IsContentContainer)
    (hyc : y.childAt e = some c) (hu : Read c R u) (hfree : root.ForgetFreeAlong (Q₀ ++ e :: R))
    {a : Lifetime} (ha : a ∈ u.hardInitLfts) (hah : a ∈ Ω.hidden) (hroot : a ∉ root.hidden)
    (hunanch : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a) :
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hfreeΞ, hU⟩ := hhw.revealFree_hctx hah hunanch
  have hbind := Env.mem_bindings_of_mem_outFrames hmem
  obtain ⟨p, hget⟩ := List.mem_iff_getElem?.mp hbind
  have hrwf := hwf.toWellFormed.bindingsWf _ hbind
  have hclean : Disjoint (Ω.upClosure a) y.toBC.lifetimes := Finset.disjoint_left.mpr
    fun _ hu' h => by
      have hm := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (hU _ hu'), Read.toBC_lifetimes_subset hy hvis h⟩
      rw [hhw.2.2.1 x root hbind] at hm
      exact Finset.notMem_empty _ hm
  have hy₁ : Read y [e] c := Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩
  have hyff := hfree.right_of_read hy
  have hywf := hrwf.read_at hy
  have hyah := (hhw.2.2.2 _ _ hbind).read_forgetFree (hfree.left_of_append) hy
  have hyhid : a ∉ y.hidden := fun h => hroot (Read.hidden_subset hy a h)
  have havoid := Value.foldsAvoidAlong_upClosure hhw.1 (e :: R)
    (fun f hf => Env.mem_folds_of_mem_bindings hbind (Read.folds_subset hy f hf)) hyah hyff hyhid
  have hHc : HeadCover D Δ.toBC (Env.hctx Γ Ω) (Ω.upClosure a) c.toBC := by
    rcases Value.headCover_child hD hfreeΞ.toUpLive hywf hyah havoid.1 hyff.1 hyc (.clean hclean)
      (HeadCover.unpacked_of_clean hclean) with h | ⟨n, rfl⟩
    · exact h
    · exact absurd hct (by simp [Value.IsContentContainer])
  have hcwf := hywf.read_at hy₁
  have hpath : Read root (Q₀ ++ e :: R) u := hy.append (Read.cons_iff.mpr ⟨c, hyc, hu⟩)
  have hnu := Value.not_unpacked_of_hard hfreeΞ (hrwf.read_at hpath)
    (Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp ((hwf.allLive _ hbind).read hpath))) ha
    (Env.ClosedCycles.not_cyclicResBorrow_forgetFree hcc hget hpath hfree)
  have hnf : ¬ u.Frozen (Env.hctx Γ Ω) := fun hf =>
    Env.HiddenWf.not_frozen_hctx hhw hah hunanch (Value.hardInitLfts_frozen hf a ha)
  exact Value.reveal_descend hD hfreeΞ.toUpLive hnu hnf R hcwf (hyah.child hyff.1 hyc)
    (havoid.2 c hyc) hHc hu (hyff.2 c hyc)

/-- **A step that keeps the outer frames and reveals only unanchored hidden lifetimes keeps
    `outer_revealed_covered`** (`Env.hctx` form of
    `Env.OuterRevealedCovered.of_outFrames_reveal`): a dropped or revealed hidden lifetime ends no
    constraint of `Env.hctx Γ Ω` (`hrev`), so `hidden_elsewhere_unanch` covers it in the source;
    the covers move to the target context, a weakening. -/
theorem Env.OuterRevealedCovered.of_outFrames_reveal_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hcc : Env.ClosedCycles Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hrev : ∀ a ∈ Ω.hidden, a ∉ Ω'.hidden → ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω')) :
    Env.OuterRevealedCovered D Δ Γ' Ω' := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  have hmem₀ := hout _ hmem
  by_cases hah : a ∈ Ω.hidden
  · have hroot : a ∉ root.hidden := fun hr =>
      hh (Env.hidden_of_mem_bindings (Env.mem_bindings_of_mem_outFrames hmem) hr)
    obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := Env.OuterRevealedCovered.hidden_elsewhere_unanch
      hwf hhw hcc hmem₀ hvis hy hct hyc hu hfree ha hah hroot (hrev a hah hh)
    exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩
  · obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ :=
      h x root Q₀ e R y c u hmem₀ hvis hy hct hyc hu hfree hmb
        ⟨a, ha, fun hf => hfz (hfrozen hf), hah⟩
    exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩

end BorrowCheck.LLBCA

end
