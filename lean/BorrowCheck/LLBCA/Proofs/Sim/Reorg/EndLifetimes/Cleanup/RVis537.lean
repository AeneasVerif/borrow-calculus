module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.GVisDG491
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ResGood504

/-!
# R_vis: the res-good twin of G_vis (round m537A)

`reports/bc3-wA-m537.md` (P5a / P5b; port of m534I's kernel-checked scratch `M534IRVisKitScratch.lean`,
`reports/bc3-wI-m534.md` cp. 4). The trigger cover's second component `Env.TrigRVis_m537` (a res-good
node at a VISIBLE prefix of the path, `Cleanup/TrigCovKit471.lean`) lifts to the fold at a prefix
(`Env.TrigRVis_m537.fold_m537`) and makes the fold's declared field types res-good
(`Value.foldFieldResGoodG_m537`): exactly what E-ROUTE's residue read off an endable entry root
(`ArlEscNRes_m504B.endable_m504B`'s `hG`), now at every root with R_vis above the fold.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- R_vis below a fold is R_vis at the fold (twin of `Env.TrigGVis_m471B.fold_m491A`). -/
theorem Env.TrigRVis_m537.fold_m537 {Δ : TyVarCtx} {G : BC.LftCtx} {root : Value}
    {Q Z : PathElems} (hg : Env.TrigRVis_m537 D Δ G root (Q ++ Z)) {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ)) :
    Env.TrigRVis_m537 D Δ G root Q := by
  obtain ⟨Qv, R₀, nv, he, hv, hrn, hgn⟩ := hg
  obtain ⟨Y, hY⟩ := Value.visPrefix_fold_m491A hv he.symm hrK
  exact ⟨Qv, Y, nv, hY, hv, hrn, hgn⟩

/-- R_vis at a path through a fold makes the fold's view res-good (twin of `anchorDG_m491A`). -/
theorem Env.TrigRVis_m537.anchorRG_m537 {Δ : TyVarCtx} (hD : D.WellFormed) {Θ : BC.LftCtx}
    {root : Value} {Α : BC.LftSet} {ad : Bool} {Q Q₀ L : PathElems}
    (hg : Env.TrigRVis_m537 D Δ Θ root Q) (hQe : Q = Q₀ ++ L) (hQ₀ : root.FoldedSpineAlong Q₀)
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q₀ (.adt T n false hd τs vs ηs ζ φ))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ) :
    BC.Ty.ResGood_m504B D Δ.toBC Θ (Value.adt T n false hd τs vs ηs ζ φ).toBC := by
  obtain ⟨Qv, R₀, nv, he, hv, hrn, hgn⟩ := hg
  obtain ⟨Y, rfl⟩ := Value.visPrefix_fold_m491A hv (he.symm.trans hQe) hrK
  obtain ⟨m, hm, hmK⟩ := hrK.split
  obtain rfl := Read.det hm hrn
  obtain ⟨hQv, hY⟩ := (Value.FoldedSpineAlong.append_iff_tuD hrn).mp hQ₀
  have hwfn := Value.WellFormed.read_at_spine hrn hwf hQv
  exact Value.resGood_pinAlong_m504B hD (Value.FoldedSpineAlong.pinAlong Y hY) hmK hwfn
    (hah.read_visible hv hrn) (fun η hη => hhl η (hrn.hidden_subset η hη)) hgn

/-- **The reserved-loan dead clauses of a fold field's declared type from R_vis** (twin of
    `Value.foldFieldDeadGoodG_m491A`; replaces the endable entry root in
    `ArlEscNRes_m504B.endable_m504B`'s `hG`). -/
theorem Value.foldFieldResGoodG_m537 {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} {root : Value} {Α : BC.LftSet} {ad : Bool} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl} {k : Nat}
    {F : BC.Ty} (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ)
    (hg : Env.TrigRVis_m537 D Δ Θ root Q) (hd : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F) :
    BC.Ty.ResGood_m504B D Δ.toBC Θ F := by
  have hgK := hg.anchorRG_m537 hD (List.append_nil Q).symm hQ hrK hwf hah hhl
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
