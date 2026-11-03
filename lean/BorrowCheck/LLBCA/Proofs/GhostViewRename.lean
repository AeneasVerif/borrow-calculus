module

public import BorrowCheck.LLBCA.Proofs.KillStepRechoose
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.Shapes

@[expose] public section

/-!
# Renaming the ghost positions of a ghost view

A ghost view `ghost_view(v, κ)` is `toBC(v)` up to compatible replacements of the ghost types
of `v`. Renaming the lifetimes of `κ` by `σ` gives a ghost view of `v` only when `σ` fixes the
lifetimes of `v`, layout annotations included (`GhostView.substLifetimes_of_fix`). When `σ`
only fixes the lifetimes of `toBC(v)` outside the layout annotations, the renaming can still be
applied at the ghost positions only: the result is a ghost view of `v` which is
layout-equivalent to `σ(κ)` (`GhostView.renameGhosts`). Proof-only.
-/

namespace BorrowCheck.LLBCA

open scoped Classical

section

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

private theorem closed_substLifetimes (σ : Lifetime → Lifetime) {τ : BC.Value}
    (hc : τ.Closed) : (τ.substLifetimes σ).Closed := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact BC.Value.LC_mapOptLifetimes _ τ hc

private theorem wellFormedL_substLifetimes (hD : D.WellFormed) (σ : Lifetime → Lifetime)
    {τ : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed) :
    (τ.substLifetimes σ).WellFormedL D Δ := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ _ hc).mpr hw

private theorem compat_substLifetimes (hD : D.WellFormed) (σ : Lifetime → Lifetime)
    {τ : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed) :
    BC.Compat D τ (τ.substLifetimes σ) := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact BC.Value.compat_mapOptLifetimesRec hD _ hw hc (BC.Value.LC_mapOptLifetimes _ τ hc)

/-- A renaming fixing the lifetimes of `τ` outside the layout annotations is a layout
    equivalence. -/
private theorem layout_substLifetimes (hD : D.WellFormed) (σ : Lifetime → Lifetime)
    {τ : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hfix : ∀ x ∈ τ.lifetimes, σ x = x) :
    BC.Value.LayoutEquivalent D τ (τ.substLifetimes σ) := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact BC.Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw hc fun x hx => by
    simp only [Option.map_some, hfix x hx]

/-- A well-formed layout variant of a renaming of `τ` is compatible with `τ`. -/
private theorem compat_of_layoutSubst (hD : D.WellFormed) (σ : Lifetime → Lifetime)
    {τ τ' : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed) (hw' : τ'.WellFormedL D Δ)
    (hle : BC.Value.LayoutEquivalent D τ' (τ.substLifetimes σ)) : BC.Compat D τ τ' := by
  have hc' : τ'.Closed := (hle.closed_iff hD).mpr (closed_substLifetimes σ hc)
  refine BC.Compat.ofShapeRec hw hw' hc hc' ?_
  rw [hle.shape_eq, BC.Value.substLifetimes_eq_mapOpt, BC.Value.shape_mapOptLifetimes]

private theorem option_map_fix {σ : Lifetime → Lifetime} {α : Option Lifetime}
    (h : ∀ x, α = some x → σ x = x) : α.map σ = α := by
  cases α with
  | none => rfl
  | some a => simp [h a rfl]

/-- **Ghost-view renaming at the ghost positions.** For a renaming `σ` fixing the lifetimes
    of `toBC(v)` outside the layout annotations, a well-formed closed ghost view `κ` of `v`
    gives a well-formed ghost view `κ'` of `v` layout-equivalent to `σ(κ)`: `κ'` is `κ` with
    its ghost positions renamed by `σ`. -/
theorem GhostView.renameGhosts (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    {κ : BC.Value} (h : GhostView D v κ) (hw : κ.WellFormedL D Δ) (hc : κ.Closed)
    (hfix : ∀ x ∈ v.toBC.lifetimes, σ x = x) :
    ∃ κ', GhostView D v κ' ∧ BC.Value.LayoutEquivalent D κ' (κ.substLifetimes σ) ∧
      κ'.WellFormedL D Δ := by
  revert hw hc hfix
  induction h with
  | refl ht =>
      intro hw hc hfix
      subst ht
      exact ⟨_, .refl rfl, layout_substLifetimes hD σ hw hc hfix, hw⟩
  | box hs ht _ ih =>
      intro hw hc hfix
      subst hs ht
      have hw₁ := BC.Value.WellFormedL.box_iff.mp hw
      obtain ⟨κ₁, hg₁, hl₁, hw₁'⟩ := ih hw₁ (by lcv_close) fun x hx => hfix x (by
        simpa [Value.toBC, BC.Value.lifetimes] using hx)
      refine ⟨.box κ₁, .box rfl rfl hg₁, ?_, BC.Value.WellFormedL.box_iff.mpr hw₁'⟩
      exact .box rfl (by simp only [BC.Value.substLifetimes]) hl₁
  | @deadMutBorrow _ _ α τ_p_0 τ_p τ_c_0 τ_c τ'_c hs ht hcomp =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hpc, hwp, hwc⟩ := BC.Value.WellFormedL.mutBorrow_iff.mp hw
      have hcp : τ_p.Closed := by lcv_close
      have hcc : τ'_c.Closed := by lcv_close
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hfp : ∀ x ∈ τ_p.lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hcσ := compat_substLifetimes hD σ hwc hcc
      refine ⟨.mutBorrow α τ_p (τ'_c.substLifetimes σ), .deadMutBorrow rfl rfl (hcomp.trans hcσ),
        ?_, BC.Value.WellFormedL.mutBorrow_iff.mpr
          ⟨hpc.trans hcσ, hwp, wellFormedL_substLifetimes hD σ hwc hcc⟩⟩
      refine .mutBorrow rfl ?_ (layout_substLifetimes hD σ hwp hcp hfp) (.refl rfl)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα]
  | @cyclicMutBorrow _ _ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ'_c v_c hs ht hcomp =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hpc, hwp, hwc⟩ := BC.Value.WellFormedL.mutBorrow_iff.mp hw
      have hcp : τ_p.Closed := by lcv_close
      have hcc : τ'_c.Closed := by lcv_close
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hfp : ∀ x ∈ τ_p.lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hcσ := compat_substLifetimes hD σ hwc hcc
      refine ⟨.mutBorrow α τ_p (τ'_c.substLifetimes σ),
        .cyclicMutBorrow rfl rfl (hcomp.trans hcσ), ?_, BC.Value.WellFormedL.mutBorrow_iff.mpr
          ⟨hpc.trans hcσ, hwp, wellFormedL_substLifetimes hD σ hwc hcc⟩⟩
      refine .mutBorrow rfl ?_ (layout_substLifetimes hD σ hwp hcp hfp) (.refl rfl)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα]
  | @activatedResLoan _ _ α β τ_p τ_c τ'_c τ_f v_l hs ht hcomp =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw
      have hcp : τ_p.Closed := by lcv_close
      have hcc : τ'_c.Closed := by lcv_close
      have hcf : τ_f.Closed := by lcv_close
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hβ : β.map σ = β := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hfp : ∀ x ∈ τ_p.lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hff : ∀ x ∈ τ_f.lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hcσ := compat_substLifetimes hD σ hwc hcc
      refine ⟨.resLoan α τ_p (τ'_c.substLifetimes σ) β τ_f,
        .activatedResLoan rfl rfl (hcomp.trans hcσ), ?_, BC.Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc.trans hcσ, hpf, hwp, wellFormedL_substLifetimes hD σ hwc hcc, hwf⟩⟩
      refine .resLoan rfl ?_ (layout_substLifetimes hD σ hwp hcp hfp) (.refl rfl)
        (layout_substLifetimes hD σ hwf hcf hff)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα, hβ]
  | @ifThenElseTrue _ _ s c τ_i_0 τ τ' τ_v hs ht _ hcomp ih =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hvc, hwv, hw'⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hw
      have hcv : τ_v.Closed := by lcv_close
      have hc' : τ'.Closed := by lcv_close
      obtain ⟨κ₁, hg₁, hl₁, hw₁⟩ := ih hwv hcv fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hcσ := compat_substLifetimes hD σ hw' hc'
      have h₁ := compat_of_layoutSubst hD σ hwv hcv hw₁ hl₁
      refine ⟨.ifThenElse s κ₁ (τ'.substLifetimes σ),
        .ifThenElseTrue rfl rfl hg₁ (hcomp.trans hcσ), ?_,
        BC.Value.WellFormedL.ifThenElse_iff.mpr
          ⟨(h₁.symm.trans hvc).trans hcσ, hw₁, wellFormedL_substLifetimes hD σ hw' hc'⟩⟩
      exact .ifThenElse rfl (by simp only [BC.Value.substLifetimes]) hl₁ (.refl rfl)
  | @ifThenElseFalse _ _ s c τ_i_0 τ τ' τ_v hs ht _ hcomp ih =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hvc, hw', hwv⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hw
      have hcv : τ_v.Closed := by lcv_close
      have hc' : τ'.Closed := by lcv_close
      obtain ⟨κ₁, hg₁, hl₁, hw₁⟩ := ih hwv hcv fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hcσ := compat_substLifetimes hD σ hw' hc'
      have h₁ := compat_of_layoutSubst hD σ hwv hcv hw₁ hl₁
      refine ⟨.ifThenElse s (τ'.substLifetimes σ) κ₁,
        .ifThenElseFalse rfl rfl hg₁ (hcomp.trans hcσ), ?_,
        BC.Value.WellFormedL.ifThenElse_iff.mpr
          ⟨(hcσ.symm.trans hvc).trans h₁, wellFormedL_substLifetimes hD σ hw' hc', hw₁⟩⟩
      exact .ifThenElse rfl (by simp only [BC.Value.substLifetimes]) (.refl rfl) hl₁
  | @mutBorrow _ _ ℓ α₀ α τ_p_0 τ_p τ_c v_c hs ht _ ih =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hpc, hwp, hwc⟩ := BC.Value.WellFormedL.mutBorrow_iff.mp hw
      have hcp : τ_p.Closed := by lcv_close
      have hcc : τ_c.Closed := by lcv_close
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hfp : ∀ x ∈ τ_p.lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      obtain ⟨κ₁, hg₁, hl₁, hw₁⟩ := ih hwc hcc fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have h₁ := compat_of_layoutSubst hD σ hwc hcc hw₁ hl₁
      refine ⟨.mutBorrow α τ_p κ₁, .mutBorrow rfl rfl hg₁, ?_,
        BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hpc.trans h₁, hwp, hw₁⟩⟩
      refine .mutBorrow rfl ?_ (layout_substLifetimes hD σ hwp hcp hfp) hl₁
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα]
  | @resLoan _ _ ℓ α₀ β₀ α β vis τ_p τ_c τ_f τs v_c hs ht _ ih =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw
      have hcp : τ_p.Closed := by lcv_close
      have hcc : τ_c.Closed := by lcv_close
      have hcf : (latestFuture τ_f τs).Closed := by lcv_close
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hβ : β.map σ = β := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hfp : ∀ x ∈ τ_p.lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have hff : ∀ x ∈ (latestFuture τ_f τs).lifetimes, σ x = x := fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      obtain ⟨κ₁, hg₁, hl₁, hw₁⟩ := ih hwc hcc fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      have h₁ := compat_of_layoutSubst hD σ hwc hcc hw₁ hl₁
      refine ⟨.resLoan α τ_p κ₁ β (latestFuture τ_f τs), .resLoan rfl rfl hg₁, ?_,
        BC.Value.WellFormedL.resLoan_iff.mpr ⟨hpc.trans h₁, hpf, hwp, hw₁, hwf⟩⟩
      refine .resLoan rfl ?_ (layout_substLifetimes hD σ hwp hcp hfp) hl₁
        (layout_substLifetimes hD σ hwf hcf hff)
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα, hβ]
  | @fakeMutLoan _ _ α c τ hs ht _ ih =>
      intro hw hc hfix
      subst hs ht
      have hw₁ := BC.Value.WellFormedL.mutLoan_iff.mp hw
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      obtain ⟨κ₁, hg₁, hl₁, hw₁'⟩ := ih hw₁ (by lcv_close) fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      refine ⟨.mutLoan α κ₁, .fakeMutLoan rfl rfl hg₁, ?_,
        BC.Value.WellFormedL.mutLoan_iff.mpr hw₁'⟩
      refine .mutLoan rfl ?_ hl₁
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα]
  | @shrLoan _ _ ℓ α c τ hs ht _ ih =>
      intro hw hc hfix
      subst hs ht
      have hw₁ := BC.Value.WellFormedL.shrLoan_iff.mp hw
      have hα : α.map σ = α := option_map_fix fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      obtain ⟨κ₁, hg₁, hl₁, hw₁'⟩ := ih hw₁ (by lcv_close) fun x hx => hfix x (by
        simp [Value.toBC, BC.Value.lifetimes, hx])
      refine ⟨.shrLoan α κ₁, .shrLoan rfl rfl hg₁, ?_,
        BC.Value.WellFormedL.shrLoan_iff.mpr hw₁'⟩
      refine .shrLoan rfl ?_ hl₁
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt, hα]
  | @shrLoanHidden _ _ ℓ α c τ hs ht _ ih =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨κ₁, hg₁, hl₁, hw₁⟩ := ih hw hc fun x hx => hfix x (by
        simpa [Value.toBC] using hx)
      exact ⟨κ₁, .shrLoanHidden rfl rfl hg₁, hl₁, hw₁⟩
  | @tuple _ _ vs τs hs ht hlen _ ih =>
      intro hw hc hfix
      subst hs ht
      have hws := BC.Value.WellFormedL.tuple_iff.mp hw
      have hex : ∀ i (hi : i < vs.length), ∃ κ', GhostView D vs[i] κ' ∧
          BC.Value.LayoutEquivalent D κ' ((τs[i]'(hlen ▸ hi)).substLifetimes σ) ∧
          κ'.WellFormedL D Δ := fun i hi =>
        ih i hi (hws _ (List.getElem_mem _)) (by lcv_close) fun x hx => hfix x (by
          simp only [Value.toBC, BC.Value.lifetimes, mem_foldl_union, Finset.notMem_empty,
            false_or, List.mem_map]
          exact ⟨_, ⟨vs[i], List.getElem_mem hi, rfl⟩, hx⟩)
      choose f hf using hex
      refine ⟨.tuple (List.ofFn fun j : Fin vs.length => f j j.2), .tuple rfl rfl (by simp)
        fun i hi => ?_, ?_, ?_⟩
      · simp only [List.getElem_ofFn]
        exact (hf i hi).1
      · refine .tuple (ws := τs.map (BC.Value.substLifetimes σ)) rfl
          (by simp only [BC.Value.substLifetimes]) (by simp [hlen]) fun i hi => ?_
        simp only [List.getElem_ofFn, List.getElem_map]
        simp only [List.length_ofFn] at hi
        exact (hf i hi).2.1
      · refine BC.Value.WellFormedL.tuple_iff.mpr fun κ hκ => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hκ
        simp only [List.getElem_ofFn]
        simp only [List.length_ofFn] at hi
        exact (hf i hi).2.2
  | @adt _ _ T n αs? τs υs ηs τ_h_0? κs hs ht hlen _ ih =>
      intro hw hc hfix
      subst hs ht
      obtain ⟨hwτ, ⟨T_d, hT, hvars, hn, hlenf, hfc⟩, hwκ⟩ := BC.Value.WellFormedL.cons_iff.mp hw
      have hex : ∀ k (hk : k < υs.length), ∃ κ', GhostView D υs[k] κ' ∧
          BC.Value.LayoutEquivalent D κ' ((κs[k]'(hlen ▸ hk)).substLifetimes σ) ∧
          κ'.WellFormedL D Δ := fun k hk =>
        ih k hk (hwκ _ (List.getElem_mem _)) (by lcv_close) fun x hx => hfix x (by
          simp only [Value.toBC, BC.Value.lifetimes, mem_foldl_union, Finset.notMem_empty,
            false_or, List.mem_map]
          exact ⟨_, ⟨υs[k], List.getElem_mem hk, rfl⟩, hx⟩)
      choose f hf using hex
      have hcκ : ∀ k (hk : k < κs.length), (κs[k]).Closed := fun k hk => by lcv_close
      have hcomp : ∀ k (hk : k < υs.length),
          BC.Compat D (κs[k]'(hlen ▸ hk)) (f k hk) := fun k hk =>
        compat_of_layoutSubst hD σ (hwκ _ (List.getElem_mem _)) (hcκ k (hlen ▸ hk))
          (hf k hk).2.2 (hf k hk).2.1
      refine ⟨.cons T n τs (List.ofFn fun j : Fin υs.length => f j j.2),
        .adt rfl rfl (by simp) fun k hk => ?_, ?_, ?_⟩
      · simp only [List.getElem_ofFn]
        exact (hf k hk).1
      · refine .cons (us := τs.map (BC.Value.substLifetimes σ))
          (ws := κs.map (BC.Value.substLifetimes σ)) rfl (by simp only [BC.Value.substLifetimes])
          (by simp) (fun i hi => ?_) (by simp [hlen]) fun k hk => ?_
        · simp only [List.getElem_map]
          exact compat_substLifetimes hD σ (hwτ _ (List.getElem_mem _)) (by lcv_close)
        · simp only [List.getElem_ofFn, List.getElem_map]
          simp only [List.length_ofFn] at hk
          exact (hf k hk).2.1
      · refine BC.Value.WellFormedL.cons_iff.mpr ⟨hwτ, ⟨T_d, hT, hvars, hn, ?_, fun k hk hk' => ?_⟩,
          fun κ hκ => ?_⟩
        · simp only [List.length_ofFn]
          rw [hlenf, hlen]
        · simp only [List.length_ofFn] at hk'
          simp only [List.getElem_ofFn]
          exact (hfc k hk (hlen ▸ hk')).trans (hcomp k hk')
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hκ
          simp only [List.getElem_ofFn]
          simp only [List.length_ofFn] at hk
          exact (hf k hk).2.2

end

end BorrowCheck.LLBCA

end
