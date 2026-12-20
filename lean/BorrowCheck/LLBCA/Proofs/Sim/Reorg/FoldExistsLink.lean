module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldBlockerForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EX

/-!
# The live composed chain through folds with existentials (FoldHide #8, round m220B)

`reports/bc3-wI-m212.md` §4.6 (R8-1), `reports/bc3-wB-m217.md` cp. 3. The live composed chain
`DeadFormsImage.form_live_chainN` stops at a folded value whose constructor has existentials
(`DeadFormsImage.FoldExistsOnPath`): its `FieldGood` targets instantiate a declaration's binders by
the arguments of a non-pending endable ADT type only, and `BC.Ty.substDecl` sends a lifetime the
binders do not bind to `∅`, so a field instance at the fold's hidden existentials is no `FieldGood`
type. This file continues the chain past such folds:

* `FieldGoodX`: the targets. An endable (hidden-free) type, or the instantiation `g.substDecl B β⃗ τ⃗`
  of a node `g` carrying a declaration's forgettability head (`BC.ForgetHead`) through binders `B`
  with the declaration's type variables, at lifetime arguments `β⃗` none of which is dead in `Γ'^Ω`
  (the arguments of a non-pending endable ADT type, then hidden existentials) and type arguments whose
  forget-selected members are again targets. A field of a declared ADT node, or of a fold below one,
  extends `B` by fresh names for the existentials (`withLftsDecl`, as in `EXLive_of_instG_adt`), so
  no substitution has to commute with an existential instantiation.
* The variance part of the hand-over at a fold (m217B's case (ii)) is `fold_adt_fields`, already in
  the tree: the fold's own field types are related to those of the ADT type its BC view is tied to,
  at its hidden existentials (`BC.TypeDecl.fieldTypesExists_subtype`). So an image region is an
  argument of a tied type (a lifetime of `L`) or a hidden existential of a fold on the path.
* `form_live_chainX`: the chain, whose third outcome is a fold on the path hiding a lifetime `r ≤ a`;
  `form_live_fromVisible_link`: from a BC-visible prefix, the third outcome is
  `Env.InsideFoldedHidingChain` (`Env.hctx_lftLe_hidden_chain`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.FoldExLink

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.PinnedFormSteps

/-- The binders of a `FieldGoodX.decl` instance: `B` has the type variables of `T_d` and
    pairwise distinct lifetime names, instantiated by `β⃗` (one per binder), none dead in `Γ'^Ω`. -/
structure BindX (Γ' : LftCtx) (Ω : Env) (T_d B : BC.TypeDecl) (βs : List (Option Lifetime)) :
    Prop where
  htv : B.typeVars = T_d.typeVars
  hnd : (B.lifetimes.map BC.LftBinder.name).Nodup
  hlen : B.lifetimes.length = βs.length
  hβ : ∀ β ∈ βs, ¬ BC.LftDead (Env.hctx Γ' Ω) β

/-- **The targets of the chain past folds with existentials** (round m220B): endable in `Γ'`
    (well formed, hidden-free), or the instantiation through binders `B` (`BindX`) of a node `g`
    carrying the forgettability head of a declaration `T_d` (so its type variables are
    forget-selected, instantiated by targets), well formed, without empty lifetime outside its
    layout annotations, naming only binders of `B`. -/
inductive FieldGoodX (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' : LftCtx) (Ω : Env) : BC.Ty → Prop
  | endable {τ : BC.Ty} : τ.Endable D Δ.toBC Γ' → τ.WellFormed D Δ.toBC →
      (∀ z ∈ Ω.hidden, z ∉ τ.lifetimes) → FieldGoodX D Δ Γ' Ω τ
  | decl {T_d B : BC.TypeDecl} {βs : List (Option Lifetime)} {τs : List BC.Ty} {g : BC.Ty}
      {K : LftCtx} {i : Bool} {Α : BC.LftSet} :
      BindX Γ' Ω T_d B βs →
      (∀ a, BC.TyVarForget T_d.tyVarCtx a →
        FieldGoodX D Δ Γ' Ω ((B.tyArg τs a).getD (.var a))) →
      BC.ForgetHead D T_d.tyVarCtx K i Α g → g.WellFormed D T_d.tyVarCtx →
      g.eraseLayout.noEmptyLifetime → g.lifetimes ⊆ B.boundLifetimes →
      FieldGoodX D Δ Γ' Ω (g.substDecl B (βs.map BC.LftVar.ofOpt) τs)

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}

/-- A `FieldGoodX` type is endable, or a declared node that is no type variable. -/
theorem FieldGoodX.view {τ : BC.Ty} (h : FieldGoodX D Δ Γ' Ω τ) :
    (τ.Endable D Δ.toBC Γ' ∧ τ.WellFormed D Δ.toBC ∧ ∀ z ∈ Ω.hidden, z ∉ τ.lifetimes) ∨
      ∃ (T_d B : BC.TypeDecl) (βs : List (Option Lifetime)) (τs : List BC.Ty) (g : BC.Ty)
        (K : LftCtx) (i : Bool) (Α : BC.LftSet),
        BindX Γ' Ω T_d B βs ∧
        (∀ a, BC.TyVarForget T_d.tyVarCtx a →
          FieldGoodX D Δ Γ' Ω ((B.tyArg τs a).getD (.var a))) ∧
        BC.ForgetHead D T_d.tyVarCtx K i Α g ∧ g.WellFormed D T_d.tyVarCtx ∧
        g.eraseLayout.noEmptyLifetime ∧ g.lifetimes ⊆ B.boundLifetimes ∧ (∀ a, g ≠ .var a) ∧
        τ = g.substDecl B (βs.map BC.LftVar.ofOpt) τs := by
  induction h with
  | endable he hw hf => exact .inl ⟨he, hw, hf⟩
  | @decl T_d B βs τs g K i Α hb hta hfh hgw hne hsub ih =>
      by_cases hv : ∃ a, g = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.substDecl]
        exact ih a hfh
      · exact .inr ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub,
          fun a ha => hv ⟨a, ha⟩, rfl⟩

theorem FieldGoodX.box (hD : D.WellFormed) {τ : BC.Ty} (h : FieldGoodX D Δ Γ' Ω (.box τ)) :
    FieldGoodX D Δ Γ' Ω τ := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.Ty.Endable_box.mp he) (BC.Ty.WellFormed.box_iff.mp hw)
      (fun z hz hl => hf z hz (by simpa only [BC.Ty.lifetimes] using hl))
  · cases g with
    | box g' =>
        simp only [BC.Ty.substDecl, BC.Ty.box.injEq] at heq
        subst heq
        simp only [BC.ForgetHead] at hfh
        have hgw' := BC.Ty.WellFormed.box_iff.mp hgw
        exact .decl hb hta (hfh.forgetHead hD hgw') hgw'
          (by simpa only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] using hne)
          (fun x hx => hsub (by simpa only [BC.Ty.lifetimes] using hx))
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.tuple (hD : D.WellFormed) {τs' : List BC.Ty} {τ : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.tuple τs')) (hmem : τ ∈ τs') : FieldGoodX D Δ Γ' Ω τ := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · refine .endable (BC.Ty.Endable_tuple.mp he _ hmem) (BC.Ty.WellFormed.tuple_iff.mp hw _ hmem)
      (fun z hz hl => hf z hz ?_)
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, hmem, hl⟩)
  · cases g with
    | tuple gs =>
        simp only [BC.Ty.substDecl, BC.Ty.tuple.injEq] at heq
        subst heq
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hmem
        simp only [BC.ForgetHead] at hfh
        have hgw' := BC.Ty.WellFormed.tuple_iff.mp hgw _ hg'
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hb hta ((hfh _ hg').forgetHead hD hgw') hgw' (hne _ (List.mem_map_of_mem hg'))
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes]
        exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨g', hg', hx⟩)
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.cons (hD : D.WellFormed) {T' : String} {m : Nat} {ts υs : List BC.Ty}
    {υ : BC.Ty} (h : FieldGoodX D Δ Γ' Ω (.cons T' m ts υs)) (hmem : υ ∈ υs) :
    FieldGoodX D Δ Γ' Ω υ := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · refine .endable (BC.Ty.Endable_cons.mp he _ hmem)
      ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (fun z hz hl => hf z hz ?_)
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, hmem, hl⟩)
  · cases g with
    | cons U k gs ws =>
        simp only [BC.Ty.substDecl, BC.Ty.cons.injEq] at heq
        obtain ⟨-, -, -, rfl⟩ := heq
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hmem
        simp only [BC.ForgetHead] at hfh
        have hgw' := (BC.Ty.WellFormed.cons_iff.mp hgw).2.2 _ hg'
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hb hta ((hfh _ hg').forgetHead hD hgw') hgw'
          (hne.2 _ (List.mem_map_of_mem hg')) (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes]
        exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨g', hg', hx⟩)
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- The field types of the variants of a `FieldGoodX` set of variants are `FieldGoodX`. -/
theorem FieldGoodX.variants (hD : D.WellFormed) {T' : String} {ts : List BC.Ty}
    {W : List (Option (List BC.Ty))} {υs : List BC.Ty} {υ : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.variants T' ts W)) (hW : some υs ∈ W) (hmem : υ ∈ υs) :
    FieldGoodX D Δ Γ' Ω υ := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨m, hm⟩ := BC.Variants.exists_lookup_of_mem hW
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    refine .endable ?_ ((BC.Ty.WellFormed.variants_inv hw).2 m υs hm k hk)
      (fun z hz hl => hf z hz (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hW, _, hmem, hl⟩))
    cases he with
    | variants h0 hυs =>
        cases h0
        exact hυs m υs hm k hk
    | _ => cases ‹_ = _›
  · cases g with
    | variants U gs Wg =>
        rw [BC.Ty.substDecl_variants, BC.Ty.variants.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        obtain ⟨υs₀, hυs₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hW
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hmem
        obtain ⟨m, hm⟩ := BC.Variants.exists_lookup_of_mem hυs₀
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg'
        simp only [BC.ForgetHead] at hfh
        have hgw' := (BC.Ty.WellFormed.variants_inv hgw).2 m υs₀ hm k hk
        rw [BC.Ty.eraseLayout_variants] at hne
        simp only [BC.Ty.noEmptyLifetime] at hne
        refine .decl hb hta ((hfh _ hυs₀ _ hg').forgetHead hD hgw') hgw'
          (hne.2 _ (BC.Variants.some_mem_map_optMap.mpr ⟨υs₀, hυs₀, rfl⟩) _
            (List.mem_map_of_mem hg'))
          (fun x hx => hsub (BC.Ty.mem_lifetimes_variants.mpr ⟨υs₀, hυs₀, _, hg', hx⟩))
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.mutBorrow(hD : D.WellFormed) {β : Option BC.LftVar} {P C : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.mutBorrow β P C)) : FieldGoodX D Δ Γ' Ω C := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · refine .endable ?_ (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 (fun z hz hl => hf z hz ?_)
    · cases he with
      | mutBorrow heq _ hc =>
          injection heq with _ _ h3
          subst h3
          exact hc
      | _ => cases ‹_ = _›
    · simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hl
  · cases g with
    | mutBorrow β_d p c =>
        simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        have hgw' := (BC.Ty.WellFormed.mutBorrow_iff.mp hgw).2.2.1
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hb hta (hfh.2.forgetHead hD hgw') hgw' hne.2.2 (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.mutLoan {β : Option BC.LftVar} {t : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.mutLoan β t)) : FieldGoodX D Δ Γ' Ω t := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_mutLoan_inner he)
      (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_mutLoan_inner hl))
  · cases g with
    | mutLoan β_d t_d =>
        simp only [BC.Ty.substDecl, BC.Ty.mutLoan.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hb hta hfh.2.2 (BC.Ty.WellFormed.mutLoan_iff.mp hgw).1 hne.2
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.shrLoan {β : Option BC.LftVar} {t : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.shrLoan β t)) : FieldGoodX D Δ Γ' Ω t := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_shrLoan_inner he)
      (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_shrLoan_inner hl))
  · cases g with
    | shrLoan β_d t_d =>
        simp only [BC.Ty.substDecl, BC.Ty.shrLoan.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hb hta hfh.2.2 (BC.Ty.WellFormed.shrLoan_iff.mp hgw).1 hne.2
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.resLoan {a b : Option BC.LftVar} {p c f : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.resLoan a p c b f)) : FieldGoodX D Δ Γ' Ω (.mutLoan b f) := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_resLoan_inner he).2
      (BC.SubtypeInvNodes.wf_resLoan_future hw)
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_resLoan_future hl))
  · cases g with
    | resLoan α_d p_d c_d β_d f_d =>
        simp only [BC.Ty.substDecl, BC.Ty.resLoan.injEq] at heq
        obtain ⟨-, -, -, rfl, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        have hfh' : BC.ForgetHead D T_d.tyVarCtx K i Α (.mutLoan β_d f_d) := by
          simp only [BC.ForgetHead]
          exact hfh.2
        have h' := FieldGoodX.decl (g := .mutLoan β_d f_d) hb hta hfh'
          (BC.SubtypeInvNodes.wf_resLoan_future hgw)
          (by simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩)
          (fun x hx => hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
            rcases hx with hx | hx
            · exact .inl (.inr hx)
            · exact .inr hx))
        simp only [BC.Ty.substDecl] at h'
        exact h'
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.resBorrow {a b : Option BC.LftVar} {p f : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.resBorrow a p b f)) :
    FieldGoodX D Δ Γ' Ω (.mutBorrow b f p) := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_resBorrow_inner he)
      (BC.SubtypeInvNodes.wf_resBorrow_mutBorrow hw)
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_resBorrow_mutBorrow hl))
  · cases g with
    | resBorrow α_d p_d β_d f_d =>
        simp only [BC.Ty.substDecl, BC.Ty.resBorrow.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        have hfh' : BC.ForgetHead D T_d.tyVarCtx K i Α (.mutBorrow β_d f_d p_d) := by
          simp only [BC.ForgetHead]
          exact hfh
        have h' := FieldGoodX.decl (g := .mutBorrow β_d f_d p_d) hb hta hfh'
          (BC.SubtypeInvNodes.wf_resBorrow_mutBorrow hgw)
          (by
            simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime]
            exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩)
          (fun x hx => hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
            rcases hx with (hx | hx) | hx
            · exact .inl (.inr hx)
            · exact .inr hx
            · exact .inl (.inl (.inr hx))))
        simp only [BC.Ty.substDecl] at h'
        exact h'
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.ifThenElse (hD : D.WellFormed) {s : SymbolicId} {t₀ t₁ : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.ifThenElse s t₀ t₁)) :
    FieldGoodX D Δ Γ' Ω t₀ ∧ FieldGoodX D Δ Γ' Ω t₁ := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
    obtain ⟨he₀, he₁⟩ := BC.SubtypeInvNodes.endable_ifThenElse_inner he
    exact ⟨.endable he₀ hw₀
        (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_ifThenElse_left hl)),
      .endable he₁ hw₁
        (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_ifThenElse_right hl))⟩
  · cases g with
    | ifThenElse s_d g₀ g₁ =>
        simp only [BC.Ty.substDecl, BC.Ty.ifThenElse.injEq] at heq
        obtain ⟨-, rfl, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        obtain ⟨-, hgw₀, hgw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hgw
        refine ⟨.decl hb hta (hfh.1.forgetHead hD hgw₀) hgw₀ hne.1 (fun x hx => hsub ?_),
          .decl hb hta (hfh.2.forgetHead hD hgw₁) hgw₁ hne.2 (fun x hx => hsub ?_)⟩
        · simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inl hx
        · simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGoodX.resLoanContent (hD : D.WellFormed) {a b : Option BC.LftVar}
    {p c f : BC.Ty} (h : FieldGoodX D Δ Γ' Ω (.resLoan a p c b f)) : FieldGoodX D Δ Γ' Ω c := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨-, -, -, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
    exact .endable (BC.SubtypeInvNodes.endable_resLoan_inner he).1 hwc
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_resLoan_content hl))
  · cases g with
    | resLoan α_d p_d c_d β_d f_d =>
        simp only [BC.Ty.substDecl, BC.Ty.resLoan.injEq] at heq
        obtain ⟨-, -, rfl, -, -⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        obtain ⟨-, -, -, hgwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hgw
        refine .decl hb hta (hfh.1.2.forgetHead hD hgwc) hgwc hne.2.2.2.1 (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inl (.inr hx))
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- A dead mutable-borrow type of a `FieldGoodX` type has a good header in `Γ'^Ω`: an endable
    one by Endable-MutableBorrow's dead clause, lifted (`Env.hCP_lift_nl`); a declared one has a
    binder argument as its region, none dead. -/
theorem FieldGoodX.dead (hD : D.WellFormed) (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live)
    {β : Option Lifetime} {P C : BC.Ty}
    (h : FieldGoodX D Δ Γ' Ω (.mutBorrow (BC.LftVar.ofOpt β) P C))
    (hβ : BC.LftDead (Env.hctx Γ' Ω) β) : BC.Subtype D Δ.toBC (Env.hctx Γ' Ω) ∅ C P := by
  have hβ' : BC.LftDead Γ' β := by
    cases hβ with
    | emptyDead h => exact .emptyDead h
    | dead hα_eq hn' => exact .dead hα_eq fun hl => hn' (Finset.mem_union_left _ hl)
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_d, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨-, hPw, hCw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hw
    have hCP := (BC.Ty.Endable_mutBorrow.mp he).1 hβ'
    exact Env.hCP_lift_nl hD hX hCw.toL (hCw.closed _) hPw.toL (hPw.closed _)
      (fun z hz hl => hf z hz (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hl))
      (fun z hz hl => hf z hz (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inr hl)))
      (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) hCP
  · exfalso
    cases g with
    | mutBorrow β_d p c =>
        simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at heq
        obtain ⟨hβd, -, -⟩ := heq
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        rcases β_d with _ | ⟨a | b⟩
        · exact hne.1 rfl
        · have ha : a ∈ B.boundLifetimes := hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inl (.inl (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
          simp only [BC.TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at ha
          obtain ⟨bd, hbd, rfl⟩ := ha
          obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hbd
          simp only [BC.TypeDecl.substLftVar] at hβd
          rw [BC.TypeDecl.lftArg_getElem hb.hnd hl] at hβd
          have hlβ : l < βs.length := hb.hlen ▸ hl
          rw [List.getElem?_map, List.getElem?_eq_getElem hlβ] at hβd
          simp only [Option.map_some, Option.getD_some, BC.LftVar.ofOpt_inj] at hβd
          exact hb.hβ _ (List.getElem_mem hlβ) (hβd ▸ hβ)
        · simp only [BC.TypeDecl.substLftVar] at hβd
          cases β with
          | none => simp [BC.LftVar.ofOpt] at hβd
          | some x => simp [BC.LftVar.ofOpt] at hβd
    | var a => exact hv a rfl
    | _ => simp [BC.Ty.substDecl] at heq

/-- A lifetime dead in `Γ'^Ω` is dead in `Γ'`. -/
theorem lftDead_of_hctx {β : Option Lifetime} (hβ : BC.LftDead (Env.hctx Γ' Ω) β) :
    BC.LftDead Γ' β := by
  cases hβ with
  | emptyDead h => exact .emptyDead h
  | dead hα_eq hn' => exact .dead hα_eq fun hl => hn' (Finset.mem_union_left _ hl)

/-- The bound lifetimes and existentials of a constructor are the binders of `ctorBinders`. -/
theorem mem_ctorBinders_bound {T_d : BC.TypeDecl} {n : Nat} {x : Lifetime}
    (h : x ∈ T_d.boundLifetimes ∪ (T_d.ctor n).exists.toFinset) :
    x ∈ (T_d.ctorBinders n).boundLifetimes := by
  simp only [BC.TypeDecl.boundLifetimes, BC.TypeDecl.ctorBinders, List.map_append, List.map_map,
    List.mem_toFinset, List.mem_append, Finset.mem_union] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr (by simpa [BC.TypeDecl.ctorExists, Function.comp_def] using h)

/-- **The field types of an ADT type of `FieldGoodX`**, at any constructor and any non-dead
    existential lifetimes `η⃗`: the type is forgettable in `Γ'^Ω` (pending in `Γ'`:
    Endable-Adt-Pending, moved by `BC.Forgettable.hctx_hidden`), or each instantiated field type
    is `FieldGoodX`. An endable non-pending type gives `decl` nodes through `T_d.ctorBinders n`
    at its arguments followed by `η⃗`; a declared ADT node `U<L₂, τ⃗₂>` gives `decl` nodes of the
    same declaration through its binders extended by fresh names for `U`'s existentials
    (`withLftsDecl`; the capture-avoiding composition of `EXLive_of_instG_adt`). -/
theorem FieldGoodX.adtFields (hD : D.WellFormed) {T : String} {αs₀ : List (Option BC.LftVar)}
    {τs₀ : List BC.Ty} (h : FieldGoodX D Δ Γ' Ω (.adt T αs₀ τs₀)) :
    BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) ∅ false (.adt T αs₀ τs₀) ∨
      ∀ (T_d : BC.TypeDecl) (n k : Nat) (ηs : List Lifetime) (τf : BC.Ty)
        (αs' : List (Option Lifetime)),
        αs₀ = αs'.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d →
        ηs.length = (T_d.ctorExists n).length →
        (∀ η ∈ ηs, ¬ BC.LftDead (Env.hctx Γ' Ω) (some η)) →
        (T_d.fieldTypesExists n αs' τs₀ (ηs.map some))[k]? = some τf →
        FieldGoodX D Δ Γ' Ω τf := by
  rcases h.view with ⟨he, hw, hf⟩ |
      ⟨T_b, B, βs, τs, g, K, i, Α, hb, hta, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨⟨T_d₀, hd₀, hlenα, hlenτ⟩, hτsw, hcl⟩ := BC.Ty.WellFormed.adt_iff.mp hw
    obtain ⟨αs, rfl⟩ : ∃ αs : List (Option Lifetime), αs₀ = αs.map BC.LftVar.ofOpt :=
      ⟨_, (BC.LftVar.map_ofOpt_toFree?_of_closed hcl).symm⟩
    obtain ⟨T_d₁, hd₁, hcase⟩ := BC.Ty.Endable_adt.mp he
    obtain rfl := hd₀.unique hd₁
    by_cases hp : BC.AdtLftPending Γ' αs
    · rw [if_pos hp] at hcase
      exact .inl (BC.Forgettable.hctx_hidden (Ω := Ω) hD hf hw.toL (hw.closed _) hcase)
    rw [if_neg hp] at hcase
    refine .inr fun T_d n k ηs τf αs' hαs hd hlenη hη hτf => ?_
    obtain rfl := hd.unique hd₀
    have hαs' := (List.map_injective_iff.mpr (fun x y h => BC.LftVar.ofOpt_inj.mp h) hαs).symm
    subst hαs'
    have hcons := (hD.typeDecl hd).1
    simp only [List.length_map] at hlenα
    have hτf' := hτf
    simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hτf'
    obtain ⟨f, hf', hfτ⟩ := Option.map_eq_some_iff.mp hτf'
    have hn : n < T_d.constructors.length := by
      by_contra hn
      simp [BC.TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        BC.Constructor.types] at hf'
    have hctor : T_d.ctor n ∈ T_d.constructors := BC.TypeDecl.ctor_mem hn
    have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf'
    have hfw : f.WellFormed D T_d.tyVarCtx := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfmem
      exact (hD.wellFormedCtors hd).types hctor j hj
    have hdecl : BC.Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) ∅ false f :=
      (hD.typeDecl hd).2.2.2.2.2.1.types hn hfmem
    rw [BC.TypeDecl.mapIdx_getD_of_length hlenα.symm] at hfτ
    have hb : BindX Γ' Ω T_d (T_d.ctorBinders n) (αs' ++ ηs.map some) := by
      refine ⟨rfl, BC.TypeDecl.ctorBinders_lifetimes_nodup hcons hn, ?_, fun β hβ => ?_⟩
      · simp [BC.TypeDecl.ctorBinders, hlenα, hlenη]
      · rcases List.mem_append.mp hβ with hβ | hβ
        · intro hd'
          obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hβ
          exact hp ⟨l, hl, lftDead_of_hctx hd'⟩
        · obtain ⟨η, hη', rfl⟩ := List.mem_map.mp hβ
          exact hη η hη'
    have hta : ∀ a, BC.TyVarForget T_d.tyVarCtx a →
        FieldGoodX D Δ Γ' Ω (((T_d.ctorBinders n).tyArg τs₀ a).getD (.var a)) := by
      intro a ha
      have hea := BC.Ty.Endable.tyArg hcons.2.2.2.2.2.1 hlenτ hcase ha
      have ha' := ha
      simp only [BC.TyVarForget, BC.TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha'
      obtain ⟨j, hj, -, heq⟩ := ha'
      simp only [BC.TyVarConstraint.mk.injEq, and_true] at heq
      have hjτ : j < τs₀.length := by omega
      have harg : (T_d.tyArg τs₀ a).getD (.var a) = τs₀[j] := by
        subst heq
        rw [BC.TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj, List.getElem?_eq_getElem hjτ,
          Option.getD_some]
      change FieldGoodX D Δ Γ' Ω ((T_d.tyArg τs₀ a).getD (.var a))
      change ((T_d.tyArg τs₀ a).getD (.var a)).Endable D Δ.toBC Γ' at hea
      rw [harg] at hea ⊢
      refine .endable hea (hτsw _ (List.getElem_mem hjτ)) fun z hz hl => hf z hz ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr
        (.inr ⟨τs₀[j], List.getElem_mem hjτ, hl⟩))
    rw [← hfτ]
    exact .decl hb hta (hdecl.forgetHead hD hfw) hfw
      (BC.Ty.noEmptyLifetime_eraseLayout _ (hcons.2.2.1 _ hctor f hfmem))
      (fun x hx => mem_ctorBinders_bound ((hcons.1 _ hctor f hfmem).1 hx))
  · cases g with
    | adt U L₂ τs₂ =>
        simp only [BC.Ty.substDecl, BC.Ty.adt.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        refine .inr fun U_d n k ηs τf αs' hαs hdU hlenη hη hτf => ?_
        obtain ⟨⟨U_d', hdU', hlenβ, hlenA⟩, hAwf, hβcl⟩ := BC.Ty.WellFormed.adt_iff.mp hgw
        obtain rfl := hdU.unique hdU'
        have hne' := hne
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne'
        obtain ⟨βs', rfl⟩ : ∃ βs' : List (Option Lifetime), L₂ = βs'.map BC.LftVar.ofOpt :=
          ⟨_, (BC.LftVar.map_ofOpt_toFree?_of_closed hβcl).symm⟩
        have hβn : ∀ β ∈ βs', β ≠ none := fun β hβ hβn =>
          hne'.1 _ (List.mem_map_of_mem hβ) (by rw [hβn]; rfl)
        rw [BC.TypeDecl.map_substLftVar_ofOpt] at hαs
        have hαs'' : αs' = βs'.map (fun b => b.bind (B.lftArg βs)) :=
          (List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hαs).symm
        subst hαs''
        have hβB : ∀ x, some x ∈ βs' → x ∈ B.boundLifetimes := fun x hx => hsub (by
          simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
          exact .inl ⟨_, List.mem_map_of_mem hx, by simp [BC.LftVar.toFree?, BC.LftVar.ofOpt]⟩)
        -- fresh existential binders
        classical
        obtain ⟨gs, hlenG, hndG, hfreshG⟩ := BC.Lifetime.exists_fresh_list
          (B.boundLifetimes ∪ (BC.Ty.adt T (βs'.map BC.LftVar.ofOpt) τs₂).fullLifetimes)
          ηs.length
        have hgT : ∀ g ∈ gs, g ∉ B.boundLifetimes := fun g hg h =>
          hfreshG g hg (Finset.mem_union_left _ h)
        have hgf : ∀ g ∈ gs, g ∉ (BC.Ty.adt T (βs'.map BC.LftVar.ofOpt) τs₂).fullLifetimes :=
          fun g hg h => hfreshG g hg (Finset.mem_union_right _ h)
        simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
          List.map_id'] at hfh
        have hkτ := (List.getElem?_eq_some_iff.mp hτf).1
        have hkG : k < (U_d.fieldTypesExists n βs' τs₂ (gs.map some)).length := by
          simpa only [BC.TypeDecl.length_fieldTypesExists] using hkτ
        have hmem := List.getElem_mem hkG
        have hfw := BC.TypeDecl.fieldTypesExists_wellFormed (n := n) (γs := gs.map some) hD hdU
          hgw k hkG
        have hfn : ((U_d.fieldTypesExists n βs' τs₂ (gs.map some))[k]).eraseLayout.noEmptyLifetime := by
          have hk₂ : k < (U_d.fieldTypesExists n βs' (τs₂.map BC.Ty.eraseLayout)
              (gs.map some)).length := by
            simpa only [BC.TypeDecl.length_fieldTypesExists] using hkG
          have h := fieldTypesExists_noEmptyLifetime_eraseLayout (n := n) (γs := gs.map some) hD hdU
            (by simpa using hlenβ) hβn hne'.2 (by simp [hlenG, hlenη]) (fun γ hγ => by
              obtain ⟨g, -, rfl⟩ := List.mem_map.mp hγ
              simp) (List.getElem_mem hk₂)
          have heq : ((U_d.fieldTypesExists n βs' τs₂ (gs.map some))[k]).eraseLayout =
              ((U_d.fieldTypesExists n βs' (τs₂.map BC.Ty.eraseLayout)
                (gs.map some))[k]).eraseLayout := by
            simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
            exact BC.Ty.eraseLayout_substDecl_congr _ _ _ _ _
              (by rw [List.map_map]; exact List.map_congr_left fun v _ =>
                (eraseLayout_eraseLayout_m1w4 v).symm)
          rw [heq]
          exact h
        have hlenα : B.lifetimes.length = βs.length := hb.hlen
        -- the capture-avoiding instantiation
        have heq' : (U_d.fieldTypesExists n (βs'.map fun b => b.bind (B.lftArg βs))
              (τs₂.map (BC.Ty.substDecl B (βs.map BC.LftVar.ofOpt) τs)) (ηs.map some))[k] =
            (U_d.fieldTypesExists n βs' τs₂ (gs.map some))[k].substDecl (withLftsDecl B gs)
              ((βs ++ ηs.map some).map BC.LftVar.ofOpt) τs := by
          have hcomp := BC.TypeDecl.fieldTypesExists_substDecl (T_d := withLftsDecl B gs)
            (αs := βs ++ ηs.map some) (τs := τs) (n := n) (βs := βs') (υs := τs₂)
            (γs := gs.map some) hD hdU (by omega)
          have hβeq : βs'.map (fun b => b.bind ((withLftsDecl B gs).lftArg (βs ++ ηs.map some))) =
              βs'.map (fun b => b.bind (B.lftArg βs)) := by
            refine List.map_congr_left fun b hb' => ?_
            rcases b with _ | x
            · rfl
            · simp only [Option.bind_some]
              exact withLftsDecl_lftArg_old hlenα fun hx => hgT x hx (hβB x hb')
          have hAeq : τs₂.map (BC.Ty.substDecl (withLftsDecl B gs)
                ((βs ++ ηs.map some).map BC.LftVar.ofOpt) τs) =
              τs₂.map (BC.Ty.substDecl B (βs.map BC.LftVar.ofOpt) τs) := by
            refine List.map_congr_left fun A hA =>
              BC.Ty.substDecl_congr_lftArg_on (withLftsDecl_typeVars B gs) A τs fun x hx => ?_
            rw [List.map_append]
            exact withLftsDecl_lftArg_old (by simpa using hlenα) fun hxg => hgf x hxg (by
              simp only [BC.Ty.fullLifetimes]
              exact Finset.mem_union_right _
                (BC.Tys.mem_foldl_fullLifetimes_iff.mpr (.inr ⟨A, hA, hx⟩)))
          have hγeq : (gs.map some).map (fun b => b.bind
                ((withLftsDecl B gs).lftArg (βs ++ ηs.map some))) = ηs.map some := by
            refine List.ext_getElem (by simp [hlenG]) fun l h₁ h₂ => ?_
            simp only [List.getElem_map, Option.bind_some]
            have hl : l < gs.length := by simpa using h₁
            have hlη : l < (ηs.map some).length := by simpa using h₂
            rw [withLftsDecl_lftArg_new hlenα hgT hndG hl hlη, List.getElem_map]
          rw [hβeq, hAeq, hγeq] at hcomp
          have := congrArg (fun l => l[k]?) hcomp
          simp only [List.getElem?_map] at this
          rw [List.getElem?_eq_getElem hkG, List.getElem?_eq_getElem hkτ] at this
          exact (Option.some.inj this).symm
        have hb' : BindX Γ' Ω T_b (withLftsDecl B gs) (βs ++ ηs.map some) := by
          refine ⟨hb.htv, ?_, by simp [withLftsDecl_lifetimes, hlenα, hlenG], fun β hβ => ?_⟩
          · rw [withLftsDecl_lifetimes, List.map_append, List.map_map]
            refine List.nodup_append.mpr ⟨hb.hnd, ?_, fun a ha c hc hac => ?_⟩
            · simpa [Function.comp_def] using hndG
            · subst hac
              simp only [List.mem_map, Function.comp_apply] at hc
              obtain ⟨g, hg, rfl⟩ := hc
              exact hgT _ hg (List.mem_toFinset.mpr ha)
          · rcases List.mem_append.mp hβ with hβ | hβ
            · exact hb.hβ β hβ
            · obtain ⟨η, hη', rfl⟩ := List.mem_map.mp hβ
              exact hη η hη'
        rw [← (List.getElem?_eq_some_iff.mp hτf).2, heq']
        refine .decl hb' (fun a ha => hta a ha) ((hfh U_d hdU n (gs.map some) _ hmem).forgetHead hD hfw)
          hfw hfn fun x hx => ?_
        rw [withLftsDecl_boundLifetimes, Finset.mem_union, List.mem_toFinset]
        by_contra hxn
        rw [not_or] at hxn
        simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] at hx
        refine BC.Ty.not_mem_lifetimes_substDecl _ (fun α hα hxα => ?_) (fun v hv hxv => ?_) hx
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hα
          have hox : o = some x := by
            simpa [BC.LftVar.freeLifetimes, BC.LftVar.toFree?_ofOpt] using hxα
          subst hox
          rcases List.mem_append.mp ho with ho | ho
          · exact hxn.1 (hβB x (BC.TypeDecl.mem_of_mem_mapIdx_getD ho))
          · obtain ⟨g, hg, hgx⟩ := List.mem_map.mp ho
            cases hgx
            exact hxn.2 hg
        · exact hxn.1 (hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨v, hv, hxv⟩))))
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- The instantiated field types of a constructor at the existentials `η⃗` name only lifetimes of
    the ADT type and of `η⃗`. -/
theorem fieldTypesExists_lifetimes_subset {T : String} {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime} {f : BC.Ty}
    (hf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some f) :
    f.lifetimes ⊆ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∪ ηs.toFinset := by
  intro x hx
  rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hf
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hf
  simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
  rcases BC.Ty.mem_substDecl_lifetimes g hx with h | ⟨v, hv, hxv⟩
  · obtain ⟨o, ho, he⟩ := List.mem_map.mp h
    obtain rfl : o = some x := by
      cases o with
      | none => simp [BC.LftVar.ofOpt] at he
      | some y => simp [BC.LftVar.ofOpt] at he; rw [he]
    rcases List.mem_append.mp ho with ho | ho
    · exact .inl (.inl ⟨BC.LftVar.ofOpt (some x),
        List.mem_map_of_mem (BC.TypeDecl.mem_of_mem_mapIdx_getD ho),
        by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩)
    · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp ho
      cases hyx
      exact .inr hy
  · exact .inl (.inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨v, hv, hxv⟩)))

/-- `FieldGoodX` types naming only lifetimes of `X` are closed under the peel's steps. -/
theorem fieldGoodX_peelGood (hD : D.WellFormed) (X : Finset Lifetime) :
    PeelGood D Δ.toBC (Env.hctx Γ' Ω) (fun V => FieldGoodX D Δ Γ' Ω V ∧ V.lifetimes ⊆ X)
      (fun _ => False) where
  box := fun _ h => ⟨h.1.box hD, by simpa only [BC.Ty.lifetimes] using h.2⟩
  tuple := fun _ τ h hm => ⟨h.1.tuple hD hm, fun x hx => h.2 (by
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, hm, hx⟩))⟩
  cons := fun _ _ _ _ υ h hm => ⟨h.1.cons hD hm, fun x hx => h.2 (by
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, hm, hx⟩))⟩
  mutBorrow := fun _ _ _ h => ⟨h.1.mutBorrow hD, fun x hx => h.2 (by
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact .inr hx)⟩
  mutLoan := fun _ _ h => ⟨h.1.mutLoan,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_mutLoan_inner hx)⟩
  shrLoan := fun _ _ h => ⟨h.1.shrLoan,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_shrLoan_inner hx)⟩
  resLoan := fun _ _ _ _ _ h => ⟨h.1.resLoan,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_resLoan_future hx)⟩
  resBorrow := fun _ _ _ _ h => ⟨h.1.resBorrow,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_resBorrow_mutBorrow hx)⟩
  adt := fun _ _ _ h => by
    rcases h.1.adtFields hD with hF | hf
    · exact .inl hF
    · refine .inr (.inr fun T_d n k τf αs' hαs hd hex hτf => ⟨hf T_d n k [] τf αs' hαs hd
        (by simp [hex]) (by simp) (by
          rw [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
          exact hτf), fun x hx => h.2 ?_⟩)
      rw [hαs]
      exact BC.TypeDecl.fieldTypes_lifetimes_subset hτf hx
  variants := fun _ _ _ _ υ h hW hm => ⟨h.1.variants hD hW hm, fun x hx => h.2
    (BC.Ty.mem_lifetimes_variants.mpr ⟨_, hW, υ, hm, hx⟩)⟩

open DeadFormsImage in
/-- **The live mirror with the `…-Right` rules peeled**, over `FieldGoodX` targets naming only
    lifetimes of `X` (`DeadFormsImage.form_of_mirror_live_peel` for the new class). -/
theorem form_of_mirror_live_peelX {Α : BC.LftSet} {σ U : BC.Ty} {X : Finset Lifetime}
    {Q : BC.PathElems} {a : Lifetime} {P₀ C₀ : BC.Ty}
    (hD : D.WellFormed) (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) (hwσ : σ.WellFormed D Δ.toBC)
    (hTF : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) Α σ U)
    (hgU : FieldGoodX D Δ Γ' Ω U ∧ U.lifetimes ⊆ X)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀)) :
    BC.Subtype D Δ.toBC ((Env.hctx Γ' Ω).killOpt (some a)) ∅ C₀ P₀ ∨
      LiveRegion (Env.hctx Γ' Ω) X a := by
  have hwm := hst.wellFormed hwσ
  have hkill : ∀ {Α₀ i₀} {x : BC.Ty} {R : BC.PathElems}, BC.Ty.StructAt x R
      (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀) → x.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α₀ i₀ x →
      BC.Subtype D Δ.toBC ((Env.hctx Γ' Ω).killOpt (some a)) ∅ C₀ P₀ :=
    fun hx hxw hf => by
      have h := BC.Forgettable.structAt_kill hD hx rfl hxw hf
      rw [BC.LftVar.toFree?_ofOpt] at h
      exact h
  have hG := fieldGoodX_peelGood (Δ := Δ) (Γ' := Γ') (Ω := Ω) hD X
  rcases structPath_peelG hG Q hst hwσ hTF hgU with
    ⟨Α', V, hV, hgV⟩ | ⟨Q₁, Q₂, σ₁, rfl, hσ₁, Α₀, i₀, hf⟩ | ⟨-, -, -, -, -, -, -, -, -, hR⟩
  · rcases headInvG hG (σ := .mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀) trivial V hV hgV with
      ⟨Α₀, i₀, hf⟩ | ⟨Α'', V', hV', hgV', hV'h | ⟨T, αs, τs, rfl⟩ | ⟨T, τs, W, rfl⟩⟩
    · exact .inl (hkill .nil hwm hf)
    · rcases mirror_node_live hD hwm (τ := V') (Q := []) .nil
          (fun β P C he hβ => (he ▸ hgV'.1).dead hD hX hβ) hV' with
        h | hli | ⟨Q₁, Q₂, τ₁, hQ, hst₁, hn₁, -⟩
      · exact .inl h
      · exact .inr (hli.region hgV'.2)
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hQ.symm
        cases hst₁
        exact absurd hV'h hn₁
    · exact absurd hV' (by
        intro h
        cases h with
        | refl h0 => cases h0
        | _ => simp_all)
    · exact absurd hV' (by
        intro h
        cases h with
        | refl h0 => cases h0
        | _ => simp_all)
  · obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hst
    cases hσ₂.det hσ₁
    exact .inl (hkill hσ₂' (hσ₁.wellFormed hwσ) hf)
  · exact hR.elim

/-- A strict prefix of `P` reads a folded value of `root` hiding a lifetime satisfying `p`. -/
def FoldHidesOn (root : Value) (P : PathElems) (p : Lifetime → Prop) : Prop :=
  ∃ (Pf : PathElems) (e : PathElem) (S : PathElems) (T : String) (m : Nat)
    (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    P = Pf ++ e :: S ∧ Read root Pf (.adt T m false hdr τs vs ηs ζ φ) ∧ ∃ r ∈ ηs, p r

theorem FoldHidesOn.extend {root : Value} {P : PathElems} {p q : Lifetime → Prop}
    (h : FoldHidesOn root P p) (Q : PathElems) (hpq : ∀ r, p r → q r) :
    FoldHidesOn root (P ++ Q) q := by
  obtain ⟨Pf, e, S, T, m, hdr, τs, vs, ηs, ζ, φ, rfl, hr, r, hr', hp⟩ := h
  exact ⟨Pf, e, S ++ Q, T, m, hdr, τs, vs, ηs, ζ, φ, by simp, hr, r, hr', hpq r hp⟩

/-- A folded value has one hidden lifetime per existential of its constructor. -/
theorem fold_hidden_length {Γ : LftCtx} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings) {Pn : PathElems} {T' : String}
    {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrn : Read root Pn (.adt T' m false hdr τs vs ηs ζ φ)) {T_d : BC.TypeDecl}
    (hd : D.HasTypeDecl T' T_d) : ηs.length = (T_d.ctorExists m).length := by
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hwf.declsWf
  obtain ⟨T_d', hd', -, -, -, -, -, hηs, -, -, -, -, -⟩ := hwn
  obtain rfl := hd.unique hd'
  exact (hηs rfl).1

open DeadFormsImage in
/-- **The live composed chain past folds with existentials** (round m220B; extends
    `DeadFormsImage.form_live_chainN`). As there, a value `c` read at `Pc` in a binding, tied in
    `Γ^Ω` to a target `U`, reads a live plain mutable borrow along `P` (no type-variable payload,
    no forgettability source); here `U` is a `FieldGoodX` type naming only lifetimes of `L` or of
    `E`, every lifetime of `E` being hidden by a fold read at a strict prefix of `Pc`. Then the
    borrow has its kill-step at `a`, or `L` has a live region below `a`, or a fold read at a strict
    prefix of `Pc ++ P` hides a lifetime `r ≤ a`. At a fold (any constructor), the field is tied
    to its own instantiated field type, or (through `fold_adt_fields`, the declaration's variance)
    to that of the ADT type its BC view is tied to, at its hidden existentials, which join `E`. -/
theorem form_live_chainX {Γ : LftCtx} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hall : Env.AllValidLifetimes Γ Ω)
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings) (L : Finset Lifetime)
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ (P : PathElems) {Pc : PathElems} {c : Value} {U : BC.Ty} {Α : BC.LftSet}
      (E : Finset Lifetime), (∀ r ∈ E, FoldHidesOn root Pc (· = r)) →
      Read root Pc c → HasType D Δ (Env.hctx Γ Ω) Α c U →
      FieldGoodX D Δ Γ Ω U ∧ U.lifetimes ⊆ L ∪ E →
      c.AnchorsHidden → (∀ e ∈ P, e ≠ .var) →
      (∀ P₁ e P₂ y d, P = P₁ ++ e :: P₂ → Read c P₁ y → y.forgetSourceAt e ≠ some d) →
      Read c P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨ LiveRegion (Env.hctx Γ Ω) L a ∨
        FoldHidesOn root (Pc ++ P) (fun r => BC.LftLe (Env.hctx Γ Ω) (some r) (some a))
  | P, Pc, c, U, Α, E, hE, hc, htie, hgU, hanc, hnv, hnfs, hr => by
    have hD := hwf.declsWf
    have hG := fieldGoodX_peelGood (Δ := Δ) (Γ' := Γ) (Ω := Ω) hD (L ∪ E)
    have hite : ∀ s t₀ t₁, (FieldGoodX D Δ Γ Ω (.ifThenElse s t₀ t₁) ∧
        (BC.Ty.ifThenElse s t₀ t₁).lifetimes ⊆ L ∪ E) →
        (FieldGoodX D Δ Γ Ω t₀ ∧ t₀.lifetimes ⊆ L ∪ E) ∧
          (FieldGoodX D Δ Γ Ω t₁ ∧ t₁.lifetimes ⊆ L ∪ E) :=
      fun _ _ _ h => ⟨⟨(h.1.ifThenElse hD).1,
          fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_ifThenElse_left hx)⟩,
        ⟨(h.1.ifThenElse hD).2,
          fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_ifThenElse_right hx)⟩⟩
    have hrlc : ∀ a' p c₁ b' f, (FieldGoodX D Δ Γ Ω (.resLoan a' p c₁ b' f) ∧
        (BC.Ty.resLoan a' p c₁ b' f).lifetimes ⊆ L ∪ E) →
        FieldGoodX D Δ Γ Ω c₁ ∧ c₁.lifetimes ⊆ L ∪ E :=
      fun _ _ _ _ _ h => ⟨h.1.resLoanContent hD,
        fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_resLoan_content hx)⟩
    have hX : ∀ z ∈ Ω.hidden, z ∉ Γ.live := hhw.not_live
    have hwfc := (hwf.bindingsWf _ hm).read_at hc hD
    have hσc : c.toBC.Closed := hwfc.toBC_closed
    have hwσ : c.toBC.WellFormed D Δ.toBC := hwfc.toBC.toWF hσc
    have hτc : U.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
    have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie
    rcases read_struct_or_stop hr with hs | ⟨Pa, e, Pb, n, c', hP, hs, hn, hc', hr', hns⟩
    · have hst := Read.structAt_toBC hr hs
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hst
      rcases form_of_mirror_live_peelX hD hX hwσ hTF hgU hst with h | ⟨r, hr₁, hnd, hra⟩
      · exact .inl h
      · rcases Finset.mem_union.mp hr₁ with hrL | hrE
        · exact .inr (.inl ⟨r, hrL, hnd, hra⟩)
        · exact .inr (.inr ((hE r hrE).extend P fun r' h => h ▸ hra))
    · have hrn : Read root (Pc ++ Pa) n := Read.append hc hn
      have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
      have hstn := Read.structAt_toBC hn hs
      have hancn : n.AnchorsHidden := hanc.read_visible (structAlong_visible_e2 hs) hn
      have hrc' : Read root (Pc ++ Pa ++ [e]) c' :=
        Read.append hrn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
      have hrm : Read n (e :: Pb) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        Read.cons_iff.mpr ⟨c', hc', hr'⟩
      have hnvn : ∀ e' ∈ e :: Pb, e' ≠ .var := fun e' he' => hnv e' (by
        rw [hP]
        exact List.mem_append_right _ he')
      have hnvb : ∀ e' ∈ Pb, e' ≠ .var := fun e' he' => hnvn e' (List.mem_cons_of_mem _ he')
      have hfs : ¬ ForgetShape n := fun hf =>
        hnfs Pa e Pb n c' hP hn (forgetShape_source_fbf hf hc')
      have hnfsb : ∀ P₁ e₁ P₂ y d, Pb = P₁ ++ e₁ :: P₂ → Read c' P₁ y →
          y.forgetSourceAt e₁ ≠ some d := fun P₁ e₁ P₂ y d hP₁ hy =>
        hnfs (Pa ++ e :: P₁) e₁ P₂ y d (by rw [hP, hP₁]; simp)
          (Read.append hn (Read.cons_iff.mpr ⟨c', hc', hy⟩))
      have hpath : Pc ++ Pa ++ [e] ++ Pb = Pc ++ P := by simp [hP]
      /- a forgettable BC view at `n`: the kill-step -/
      have hkn : (∃ Α₁ i₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ i₁ n.toBC) →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨
            LiveRegion (Env.hctx Γ Ω) L a ∨
            FoldHidesOn root (Pc ++ P) (fun r => BC.LftLe (Env.hctx Γ Ω) (some r) (some a)) :=
        fun ⟨Α₁, i₁, hf⟩ => .inl (form_of_bcForgettable_kill hwf hall hm hrn hancn hf hnvn hrm)
      have hE₀ : ∀ r ∈ E, FoldHidesOn root (Pc ++ Pa ++ [e]) (· = r) := fun r hr₀ => by
        have h := (hE r hr₀).extend (Pa ++ [e]) fun _ h => h
        simpa only [List.append_assoc] using h
      /- the child tied to a target naming only lifetimes of `L ∪ E'`: recurse -/
      have hrec : ∀ {Α' : BC.LftSet} {V : BC.Ty} (E' : Finset Lifetime),
          (∀ r ∈ E', FoldHidesOn root (Pc ++ Pa ++ [e]) (· = r)) → HasType D Δ (Env.hctx Γ Ω) Α' c' V →
          FieldGoodX D Δ Γ Ω V ∧ V.lifetimes ⊆ L ∪ E' →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨
            LiveRegion (Env.hctx Γ Ω) L a ∨
            FoldHidesOn root (Pc ++ P) (fun r => BC.LftLe (Env.hctx Γ Ω) (some r) (some a)) :=
        fun E' hE' htie' hgV' => by
          rw [← hpath]
          exact form_live_chainX hwf hhw hall hm L Pb E' hE' hrc' htie' hgV'
            (hancn.childAt_e2 hc' (childAt_ne_bot hc' hfs)) hnvb hnfsb hr'
      rcases structPath_peelG hG (PathElems.toBCS Pa) hstn hwσ hTF hgU with
        ⟨Α', V, hV, hgV⟩ | ⟨Q₁, Q₂, σ₁, hQ, hσ₁, Α₀, i₀, hf⟩ | ⟨-, -, -, -, -, -, -, -, -, hR⟩
      · by_cases hps : ∃ τ_c, PinnedStored n c' τ_c
        · /- a PMB/CMB: its content's WF tie to `τ_c`, composed with the current component of
             the node its BC view is tied to -/
          obtain ⟨τ_c, hps⟩ := hps
          obtain ⟨β, τ'_p, hnb⟩ := pinnedStored_toBC hps
          rw [hnb] at hV
          rcases headInvG hG (σ := .mutBorrow β τ'_p τ_c) trivial V hV hgV with
            ⟨Α₁, i₁, hf⟩ | ⟨Α'', V', hV', hgV', hh⟩
          · exact hkn ⟨Α₁, i₁, by rw [hnb]; exact hf⟩
          · obtain ⟨β', P', C, rfl⟩ := subtypeTF_mutBorrow_target hV' hh
            rcases subtypeTF_mutBorrow_cur hV' with ⟨Α₂, hC⟩ | ⟨-, hf⟩
            rotate_left
            · exact hkn ⟨_, _, by rw [hnb]; exact hf⟩
            obtain ⟨Α₁, htie₁⟩ := pinnedStored_tie hps hwn
            exact hrec E hE₀ (BC.Subtype.trans
              (BC.Subtype.mono_alpha htie₁ Finset.subset_union_left)
              (BC.Subtype.mono_alpha hC Finset.subset_union_right)) (hG.mutBorrow _ _ _ hgV')
        · have hev : e ≠ .var := hnvn e List.mem_cons_self
          have hinv := nodeInvG hG hite hrlc V hV hgV
          have hrefl : HasType D Δ (Env.hctx Γ Ω) ∅ c' c'.toBC := .reflOld rfl
          rcases pathNode_cases hc' hns hps hfs hev with ⟨γ, rfl, rfl⟩ | ⟨vis, ℓ', α, rfl, rfl⟩ |
              ⟨ℓ', α₀', α, τ_p₁, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨s, bb, τ_i_0, τ, rfl, rfl⟩ |
              ⟨a', τ_p₁, τ_c₁, β, τ_f, rfl, rfl⟩ | ⟨α, τ'_p, β, τ_f, rfl, rfl⟩ |
              ⟨T', m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩ | ⟨T', m, τs, vs, W, k, rfl, rfl, hk⟩
          · simp only [Value.toBC] at hinv
            rcases hinv.1 _ _ rfl with ht | ⟨hkf, -⟩
            · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
              exact hrec E hE₀ hU₂ hgU₂
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · cases vis with
            | true =>
                simp only [Value.toBC] at hinv
                rcases hinv.2.1 _ _ rfl with ht | ⟨hkf, -⟩
                · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
                  exact hrec E hE₀ hU₂ hgU₂
                · exact hkn (by simpa only [Value.toBC] using hkf)
            | false =>
                simp only [Value.toBC] at hV
                exact hrec E hE₀ hV.toSubtype hgV
          · simp only [Value.toBC] at hinv
            rcases hinv.2.2.2.1 _ _ _ _ _ rfl with ⟨ht | ⟨Α₂, e₂, hce, hfe⟩, -⟩ | ⟨hkf, -⟩
            · obtain ⟨Α₃, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
              exact hrec E hE₀ hU₂ hgU₂
            · /- Subtype-ReservedLoan-Left: the content is below `e₂`, forgettable inside -/
              have hwc'v := (hwf.bindingsWf _ hm).read_at hrc' hD
              have hwc' := hwc'v.toBC.toWF hwc'v.toBC_closed
              have hwnBC := hwn.toBC.toWF hwn.toBC_closed
              simp only [Value.toBC] at hwnBC
              obtain ⟨hcp, -, hwp, -, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwnBC
              have hwm : (BC.Ty.mutBorrow none τ_p₁ e₂).WellFormed D Δ.toBC :=
                BC.Ty.WellFormed.mutBorrow_iff.mpr
                  ⟨.trans hcp (hce.wf_compat hD hwc'), hwp, hce.wf_fwd hD hwc', trivial⟩
              have hh := hfe.forgetHead hD hwm
              simp only [BC.ForgetHead] at hh
              exact .inl (form_of_bcForgettable_kill hwf hall hm hrc'
                (hancn.childAt_e2 hc' (childAt_ne_bot hc' hfs))
                (BC.Forgettable.subtype hce hh.2.change_alpha_inside) hnvb hr')
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · cases bb with
            | true =>
                simp only [Value.toBC, if_true] at hinv
                rcases hinv.2.2.1 _ _ _ rfl with ⟨ht, -⟩ | ⟨hkf, -⟩
                · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
                  exact hrec E hE₀ hU₂ hgU₂
                · exact hkn (by simpa only [Value.toBC, if_true] using hkf)
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, if_false] at hinv
                rcases hinv.2.2.1 _ _ _ rfl with ⟨-, ht⟩ | ⟨hkf, -⟩
                · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
                  exact hrec E hE₀ hU₂ hgU₂
                · exact hkn (by simpa only [Value.toBC, Bool.false_eq_true, if_false] using hkf)
          · -- an activated reserved loan: the content's WF tie, composed
            obtain ⟨-, -, -, htieC⟩ := hwn
            simp only [Value.toBC] at hinv
            rcases hinv.2.2.2.1 _ _ _ _ _ rfl with ⟨-, ht⟩ | ⟨hkf, -⟩
            · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG htieC ht
              exact hrec E hE₀ hU₂ hgU₂
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · -- an activated reserved borrow: the content's WF tie, composed
            obtain ⟨-, -, htieC⟩ := hwn
            simp only [Value.toBC] at hinv
            rcases hinv.2.2.2.2.1 _ _ _ _ rfl with ht | ⟨hkf, -⟩
            · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG htieC ht
              exact hrec E hE₀ hU₂ hgU₂
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · /- a folded value (any constructor): through its own or related field types, at its
               hidden existentials, which join `E` -/
            have hζ : ζ = none := hancn.1
            obtain ⟨αs, θ₀, T_d, τf, Α₁, rfl, hd, hτf, htie₁, -⟩ :=
              fold_ownField_tie hwf hm hrn hζ hk
            have hσ : (Value.adt T' m false (some (αs, θ₀)) τs vs ηs ζ φ).toBC =
                .adt T' (αs.map BC.LftVar.ofOpt) τs := by
              simp only [Value.toBC, adt_args_coe]
            have hlenη := fold_hidden_length hwf hm hrn hd
            have hηnd : ∀ η ∈ ηs, ¬ BC.LftDead (Env.hctx Γ Ω) (some η) := fun η hη =>
              Env.hctx_not_dead_of_hidden
                (List.mem_flatMap.mpr ⟨_, hm, hrn.hidden_subset η (by simp [Value.hidden, hη])⟩)
            have hE' : ∀ r ∈ E ∪ ηs.toFinset, FoldHidesOn root (Pc ++ Pa ++ [.field k]) (· = r) := by
              intro r hr₀
              rcases Finset.mem_union.mp hr₀ with hr₀ | hr₀
              · exact hE₀ r hr₀
              · exact ⟨Pc ++ Pa, .field k, [], T', m, some (αs, θ₀), τs, vs, ηs, ζ, φ, rfl, hrn,
                  r, List.mem_toFinset.mp hr₀, rfl⟩
            have hsubX : ∀ {V f : BC.Ty}, V.lifetimes ⊆ L ∪ E →
                f.lifetimes ⊆ V.lifetimes ∪ ηs.toFinset → f.lifetimes ⊆ L ∪ (E ∪ ηs.toFinset) :=
              fun hV hf x hx => by
                rcases Finset.mem_union.mp (hf hx) with h | h
                · rcases Finset.mem_union.mp (hV h) with h' | h'
                  · exact Finset.mem_union_left _ h'
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h')
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
            rcases hinv.2.2.2.2.2.1 _ _ _ hσ with hGσ | ⟨hkf, -⟩ | ⟨V', Α₃, hσV, hgV', hV'⟩
            · rw [hσ] at hGσ
              rcases hGσ.1.adtFields hD with hFσ | hfg
              · exact hkn ⟨_, _, by rw [hσ]; exact hFσ⟩
              · exact hrec _ hE' htie₁ ⟨hfg T_d m k ηs τf αs rfl hd hlenη hηnd hτf,
                  hsubX hGσ.2 (fieldTypesExists_lifetimes_subset hτf)⟩
            · exact hkn hkf
            · rcases hV' with ⟨αsV, τs', rfl⟩ | ⟨n', τs', υs, rfl⟩ | ⟨τs', W, rfl⟩
              · rcases hgV'.1.adtFields hD with hFV | hfg
                · exact hkn ⟨Α₃, false, .subtype hσV.toSubtype
                    (hFV.mono_alpha (Finset.empty_subset _))⟩
                · rw [hσ] at hσV
                  obtain ⟨αs₂, θ₂, αsF, heq, rfl, hfs'⟩ := fold_adt_fields hwf hm hrn hζ hσ hσV
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
                  obtain ⟨hk₁, rfl⟩ := List.getElem?_eq_some_iff.mp hτf
                  have hk₂ : k < (T_d.fieldTypesExists m αsF τs' (ηs.map some)).length := by
                    simpa only [BC.TypeDecl.length_fieldTypesExists] using hk₁
                  obtain ⟨Α₄, hf'⟩ := hfs' T_d hd k hk₁ hk₂
                  have hτf' : (T_d.fieldTypesExists m αsF τs' (ηs.map some))[k]? =
                      some (T_d.fieldTypesExists m αsF τs' (ηs.map some))[k] := by
                    simp
                  exact hrec _ hE' (BC.Subtype.trans
                      (BC.Subtype.mono_alpha htie₁ Finset.subset_union_left)
                      (BC.Subtype.mono_alpha hf' Finset.subset_union_right))
                    ⟨hfg T_d m k ηs _ αsF rfl hd hlenη hηnd hτf',
                      hsubX hgV'.2 (fieldTypesExists_lifetimes_subset hτf')⟩
              · rw [hσ] at hσV
                obtain ⟨Α₄, U₂, hU₂, hmem⟩ := fold_adtStruct_tie hwf hm hrn hζ hk hσ hσV
                exact hrec E hE₀ hU₂ (hG.cons _ _ _ _ _ hgV' hmem)
              · rw [hσ] at hσV
                obtain ⟨Α₄, U₂, υs', hU₂, hW, hmem⟩ := fold_adtVariants_tie hwf hm hrn hζ hk hσ hσV
                exact hrec E hE₀ hU₂ (hG.variants _ _ _ _ _ hgV' hW hmem)
          · /- a set of variants: the field of its actual constructor `m` (at the position `m` of
               the list of variants of its BC view, `m < |W|` by well-formedness) is tied to a
               field type of a `FieldGoodX` type, or the BC view is forgettable (the kill-step) -/
            have hmW : m < W.length := hwn.variants_lt_length_ksb
            have hσv : (Value.variants T' m τs vs W).toBC =
                .variants T' τs (W.set m (some (vs.map Value.toBC))) := by
              simp only [Value.toBC]
            have hlk : BC.Variants.lookup (W.set m (some (vs.map Value.toBC))) m =
                some (vs.map Value.toBC) := BC.Variants.lookup_set_self hmW
            obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
            have hkm : k < (vs.map Value.toBC).length := by simpa using hkv
            have hmemk : vs[k].toBC ∈ vs.map Value.toBC :=
              List.mem_map_of_mem (List.getElem_mem hkv)
            rcases hinv.2.2.2.2.2.2 _ _ _ hσv with hGσ | ⟨hkf, -⟩ | ⟨V', Α₃, hσV, hgV', hV'⟩
            · rw [hσv] at hGσ
              exact hrec E hE₀ hrefl (hG.variants _ _ _ _ _ hGσ (BC.Variants.lookup_mem hlk) hmemk)
            · exact hkn hkf
            · have hσV' := hσV
              rw [hσv] at hσV'
              rcases hV' with ⟨τs', W', rfl⟩ | ⟨αs', τs', rfl⟩ | ⟨n', τs', υs', rfl⟩
              · obtain ⟨υs', hk', hl', hf⟩ := variants_tie_variants hσV' hlk hkm
                have h := hf.toSubtype
                simp only [List.getElem_map] at h
                exact hrec E hE₀ h (hG.variants _ _ _ _ _ hgV' (BC.Variants.lookup_mem hl')
                  (List.getElem_mem hk'))
              · rcases hgV'.1.adtFields hD with hFV | hfg
                · exact hkn ⟨Α₃, false, .subtype hσV.toSubtype
                    (hFV.mono_alpha (Finset.empty_subset _))⟩
                · obtain ⟨αs₁, T_d, hk', rfl, hd, hex, hf⟩ := variants_tie_adt hσV' hlk hkm
                  have h := hf.toSubtype
                  simp only [List.getElem_map] at h
                  have hτf := List.getElem?_eq_getElem hk'
                  exact hrec E hE₀ h ⟨hfg T_d m k [] _ αs₁ rfl hd (by simp [hex]) (by simp) (by
                      rw [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
                      exact hτf),
                    fun x hx => hgV'.2 (BC.TypeDecl.fieldTypes_lifetimes_subset hτf hx)⟩
              · have hm0 : ∀ T_d, D.HasTypeDecl T' T_d → T_d.constructors.length = 1 → m = 0 :=
                  fun T_d hd hone => by
                    obtain ⟨-, ⟨T_d', hd', hmc, -⟩, -⟩ := hwn
                    obtain rfl := hd.unique hd'
                    omega
                obtain ⟨hk', hf⟩ := variants_tie_cons hσV' hlk hkm hm0
                have h := hf.toSubtype
                simp only [List.getElem_map] at h
                exact hrec E hE₀ h (hG.cons _ _ _ _ _ hgV' (List.getElem_mem hk'))
      · rw [hQ] at hstn
        obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hstn
        cases hσ₂.det hσ₁
        exact hkn (BC.Forgettable.descend hD hσ₂'.forgetAt (hσ₁.wellFormed hwσ) hf)
      · exact hR.elim
  termination_by P => P.length
  decreasing_by
    simp only [hP, List.length_append, List.length_cons]
    omega

open DeadFormsImage in
/-- **The link** (FoldHide #8, round m220B; `reports/bc3-wB-m217.md` cp. 3): the hypotheses of
    `DeadFormsImage.form_live_fromVisible`, with the third outcome `FoldExistsOnPath` replaced by
    `Env.InsideFoldedHidingChain π α₀` and the kill-step at the view `a`. The chain
    `form_live_chainX` starts at `x` tied to its own (endable) BC view; a fold on the path hiding
    `r ≤ a ≤ α₀` hides `α₀` or a lifetime of its anchor chain (`Env.hctx_lftLe_hidden_chain`). -/
theorem form_live_fromVisible_link {Γ' : LftCtx} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ' Ω ad) (hhw : Env.HiddenWf Γ' Ω)
    (hall : Env.AllValidLifetimes Γ' Ω) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC) {π : Path}
    {x₀ : String} {root : Value} (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x₀, root))
    (hcur : ¬ Ω.OutsideCurFrame π) {Q S : PathElems} {e : PathElem} {x c : Value}
    (hπ : π.projs = Q ++ e :: S) (hvis : root.VisibleAlong Q) (hx : Read root Q x)
    (hc : x.childAt e = some c) {ℓ : LoanId} {α₀ a t : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrc : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hhf : Ω.hidden.toFinset ∩ root.toBC.lifetimes = ∅) (hnv : ∀ e' ∈ π.projs, e' ≠ .var)
    (hnfs : ∀ P₁ e₁ P₂ y d, π.projs = P₁ ++ e₁ :: P₂ → Read root P₁ y →
      y.forgetSourceAt e₁ ≠ some d)
    (hchain : ∀ r ∈ Ω.hidden, BC.LftLe (Env.hctx Γ' Ω) (some r) (some a) →
      r = t ∨ r ∈ Ω.chain t) :
    HasType D Δ ((Env.hctx Γ' Ω).killOpt (some a)) ∅ w τ_p ∨
      LiveRegion (Env.hctx Γ' Ω) x.toBC.lifetimes a ∨ Ω.InsideFoldedHidingChain π t := by
  have hD := hwf.declsWf
  have hm : (BC.Binder.named x₀, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwx := (hwf.bindingsWf _ hm).read_at hx hD
  have hxw : x.toBC.WellFormed D Δ.toBC := hwx.toBC.toWF hwx.toBC_closed
  have hxe := endable_of_visible Q root (hE _ _ (mem_toBC_of_named_cur hb hcur)) hvis hx
  have hxh : ∀ z ∈ Ω.hidden, z ∉ x.toBC.lifetimes := fun z hz hzx => by
    have hm' : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, Read.toBC_lifetimes_subset hx hvis hzx⟩
    rw [hhf] at hm'
    exact absurd hm' (Finset.notMem_empty z)
  have hrx : Read x (e :: S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨c, hc, hrc⟩
  rcases form_live_chainX hwf hhw hall hm x.toBC.lifetimes (e :: S) (Α := ∅) ∅
      (fun r hr => absurd hr (Finset.notMem_empty r)) hx (.reflOld rfl)
      ⟨.endable hxe hxw hxh, fun z hz => Finset.mem_union_left _ hz⟩
      ((hhw.2.2.2 _ root hm).read_visible hvis hx)
      (fun e' he' => hnv e' (by rw [hπ]; exact List.mem_append_right _ he'))
      (fun P₁ e₁ P₂ y d hP hy => hnfs (Q ++ P₁) e₁ P₂ y d (by rw [hπ, hP]; simp)
        (Read.append hx hy)) hrx with hk | hreg | hfe
  · exact .inl hk
  · exact .inr (.inl hreg)
  · obtain ⟨Pf, e', S', T, m, hdr, τs, vs, ηs, ζ, φ, hP, hrf, r, hr, hra⟩ := hfe
    have hrh : r ∈ Ω.hidden :=
      List.mem_flatMap.mpr ⟨_, hm, hrf.hidden_subset r (by simp [Value.hidden, hr])⟩
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
    have hπ' : π.projs = Pf ++ e' :: S' := hπ.trans hP
    rcases hchain r hrh hra with rfl | hch
    · exact .inr (.inr ⟨⟨π.pos, Pf⟩, e', S', T, m, hdr, τs, vs, ηs, ζ, φ, rfl, hπ',
        EnvRead.base hl hrf, .inl hr⟩)
    · exact .inr (.inr ⟨⟨π.pos, Pf⟩, e', S', T, m, hdr, τs, vs, ηs, ζ, φ, rfl, hπ',
        EnvRead.base hl hrf, .inr ⟨r, hr, hch⟩⟩)

end BorrowCheck.LLBCA.FoldExLink

end
