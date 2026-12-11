module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovKit471
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSpineLow

/-!
# G_vis as a local DEAD-GOOD root (round m491A)

`reports/bc3-wA-m491.md`, P7 of `reports/bc3-wI-m478.md` (G4: the call-return End's non-endable roots).

The walk's crossing-fact uses of DEAD-GOOD (VIS-DEAD in `Env.progress_drOuter_m440B` /
`Env.progress_dr_m440B`, the multi-level `Env.rLiveRes_of_noRD_m479B`) read the binding's BC view as
dead-good (`Env.DeadGoodW_m403I.root_m409B`, at an endable entry root only) and push it down the folded
spine to a fold `K` (`Value.deadGood_pinAlong_m256A`). The trigger cover's G_vis
(`Env.TrigGVis_m471B root Z`: a dead-good node at a VISIBLE prefix of `Z`) is a local root that serves
the same purpose: a visible path never enters a fold's field (`Value.visibleChildAt_fold_m471B`), so the
G_vis node of a path through `K` lies at a prefix of `K`'s position, and of every fold on the folded
spine above `K`.

* `Env.TrigGVis_m471B.of_root_m491A`: a dead-good root is G_vis at every path (the endable case);
* `Value.visPrefix_fold_m491A`: a visible prefix of a path through a fold stops at the fold;
* `Env.TrigGVis_m471B.fold_m491A` / `.prefix_m491A`: G_vis below a fold is G_vis at the fold; G_vis at
  a prefix is G_vis;
* `Env.TrigGVis_m471B.anchorDG_m491A`: G_vis at a path through a fold makes the fold's view dead-good;
* `Value.foldFieldDeadGoodG_m491A`: `Value.foldFieldDeadGood_m409B` from G_vis.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m491A): **the dead clause at one node** — if the type `F` reads, at the
    structural BC path `Pm`, a mutable-borrow type with a dead region, its current is below its
    promise. VIS-DEAD at a crossing `Y` reads nothing more of DEAD-GOOD
    (`Value.visDeadK_m440B`, `Value.visDeadNS_m465A` take it as their premise `hgY`). -/
def BC.Ty.DeadClauseAt_m491A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (F : BC.Ty)
    (Pm : BC.PathElems) : Prop :=
  ∀ (b : Option Lifetime) (p c : BC.Ty),
    BC.Ty.StructAt F Pm (.mutBorrow (BC.LftVar.ofOpt b) p c) → BC.LftDead Γ b →
    BC.Subtype D Δ Γ ∅ c p

/-- A dead-good type has the dead clause at every structural node. -/
theorem BC.Ty.DeadGood_m256A.deadClause_m491A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {F : BC.Ty}
    (h : BC.Ty.DeadGood_m256A D Δ Γ F) (Pm : BC.PathElems) : BC.Ty.DeadClauseAt_m491A D Δ Γ F Pm :=
  fun _ _ _ hm hb => h.apply (BC.Ty.StructAt.gpath_m409B hm) hb

/-- A dead-good root is a G_vis node of every path (the empty visible prefix). -/
theorem Env.TrigGVis_m471B.of_root_m491A {Δ : TyVarCtx} {G : BC.LftCtx} {root : Value}
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC G root.toBC) (P : PathElems) :
    Env.TrigGVis_m471B D Δ G root P :=
  ⟨[], P, root, by simp, Value.visibleAlong_nil root, .base rfl rfl, hg⟩

/-- **A visible prefix of a path through a fold stops at the fold**: if `Qv ++ R₀ = Q₀ ++ L`, `Qv`
    visible and a fold read at `Q₀`, then `Q₀` extends `Qv` (a fold has no visible child). -/
theorem Value.visPrefix_fold_m491A {root : Value} {Qv R₀ Q₀ L : PathElems}
    (hv : root.VisibleAlong Qv) (he : Qv ++ R₀ = Q₀ ++ L) {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hrK : Read root Q₀ (.adt T n false hd τs vs ηs ζ φ)) :
    ∃ Y, Q₀ = Qv ++ Y := by
  rcases List.append_eq_append_iff.mp he with ⟨a', hQ₀, -⟩ | ⟨c', hQv, -⟩
  · exact ⟨a', hQ₀⟩
  · cases c' with
    | nil => exact ⟨[], by simpa using hQv.symm⟩
    | cons e c'' =>
        exfalso
        subst hQv
        obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hrK _).mp hv
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
        rw [Value.visibleChildAt_fold_m471B] at hc
        cases hc

/-- **G_vis below a fold is G_vis at the fold.** -/
theorem Env.TrigGVis_m471B.fold_m491A {Δ : TyVarCtx} {G : BC.LftCtx} {root : Value}
    {Q Z : PathElems} (hg : Env.TrigGVis_m471B D Δ G root (Q ++ Z)) {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ)) :
    Env.TrigGVis_m471B D Δ G root Q := by
  obtain ⟨Qv, R₀, nv, he, hv, hrn, hgn⟩ := hg
  obtain ⟨Y, hY⟩ := Value.visPrefix_fold_m491A hv he.symm hrK
  exact ⟨Qv, Y, nv, hY, hv, hrn, hgn⟩

/-- **G_vis at a prefix is G_vis.** -/
theorem Env.TrigGVis_m471B.prefix_m491A {Δ : TyVarCtx} {G : BC.LftCtx} {root : Value}
    {Z U : PathElems} (hg : Env.TrigGVis_m471B D Δ G root Z) :
    Env.TrigGVis_m471B D Δ G root (Z ++ U) := by
  obtain ⟨Qv, R₀, nv, he, hv, hrn, hgn⟩ := hg
  exact ⟨Qv, R₀ ++ U, nv, by rw [he, List.append_assoc], hv, hrn, hgn⟩

/-- **G_vis at a path through a fold makes the fold's view dead-good** (round m491A): the G_vis node
    lies at a prefix of the fold's position (`Value.visPrefix_fold_m491A`), and dead-goodness goes down
    from it along the folded spine (`Value.deadGood_pinAlong_m256A`, the node well formed, its anchors
    hidden and its hidden lifetimes live as the root's). -/
theorem Env.TrigGVis_m471B.anchorDG_m491A {Δ : TyVarCtx} (hD : D.WellFormed) {Θ : BC.LftCtx}
    {root : Value} {Α : BC.LftSet} {ad : Bool} {Q Q₀ L : PathElems}
    (hg : Env.TrigGVis_m471B D Δ Θ root Q) (hQe : Q = Q₀ ++ L) (hQ₀ : root.FoldedSpineAlong Q₀)
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q₀ (.adt T n false hd τs vs ηs ζ φ))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ) :
    BC.Ty.DeadGood_m256A D Δ.toBC Θ (Value.adt T n false hd τs vs ηs ζ φ).toBC := by
  obtain ⟨Qv, R₀, nv, he, hv, hrn, hgn⟩ := hg
  obtain ⟨Y, rfl⟩ := Value.visPrefix_fold_m491A hv (he.symm.trans hQe) hrK
  obtain ⟨m, hm, hmK⟩ := hrK.split
  obtain rfl := Read.det hm hrn
  obtain ⟨hQv, hY⟩ := (Value.FoldedSpineAlong.append_iff_tuD hrn).mp hQ₀
  have hwfn := Value.WellFormed.read_at_spine hrn hwf hQv
  exact Value.deadGood_pinAlong_m256A hD (Value.FoldedSpineAlong.pinAlong Y hY) hmK hwfn
    (hah.read_visible hv hrn) (fun η hη => hhl η (hrn.hidden_subset η hη)) hgn

/-- **The dead clauses of a fold field's declared type from G_vis** (round m491A;
    `Value.foldFieldDeadGood_m409B` with a G_vis node at a prefix of the fold's position in place of a
    dead-good root). -/
theorem Value.foldFieldDeadGoodG_m491A {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} {root : Value} {Α : BC.LftSet} {ad : Bool} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl} {k : Nat}
    {F : BC.Ty} (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ)
    (hg : Env.TrigGVis_m471B D Δ Θ root Q) (hd : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F) :
    BC.Ty.DeadGood_m256A D Δ.toBC Θ F := by
  have hgK := hg.anchorDG_m491A hD (List.append_nil Q).symm hQ hrK hwf hah hhl
  have hwfK := Value.WellFormed.read_at_spine hrK hwf hQ
  obtain ⟨T_d', hd', -, -, -, -, -, hex, -⟩ := hwfK
  obtain rfl := hd.unique hd'
  obtain ⟨hηl, -, -⟩ := hex rfl
  have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Θ g := by
    intro g hg' hdead
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    cases hdead with
    | dead heq hnl =>
        cases heq
        exact hnl (hhl η (hrK.hidden_subset η (by simp [Value.hidden, hη])))
    | emptyDead heq => cases heq
  simp only [Value.toBC] at hgK
  rw [coe_list_ofOpt_m256A] at hgK
  exact hgK.along (.adt hd (by simpa using hηl) hok hF .nil)

end BorrowCheck.LLBCA

end
