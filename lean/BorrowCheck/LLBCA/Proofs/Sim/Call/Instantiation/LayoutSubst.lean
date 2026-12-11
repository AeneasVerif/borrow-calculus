/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.LayoutSubst — layout equivalence is
  preserved by a total substitution with closed instantiations. Proof-only (moved from
  `Source.PreparedStatements`, to be available to the body simulation).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution
public import BorrowCheck.BC.Proofs.EndReopen
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.BC

/-- `LayoutEquivalent.substRec`, for a source whose ADT nodes have their declared
    arities (all its compatibility side conditions are on subterms of the source). -/
private theorem Ty.LayoutEquivalent.substArity
    {D : DeclCtx} {v w : Ty} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) :
    ∀ {σ : RenSubst}, (∀ x, (σ.ty x).ClosedIn []) → v.ArityOk D →
      LayoutEquivalent D (v.subst σ) (w.subst σ) := by
  induction h with
  | refl he =>
      intro σ _ _
      exact .refl (congrArg (Ty.subst σ) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi hσc (Tys.ArityOk.get ha i hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .mutBorrow rfl rfl (ihp hσc ha.1) (ihc hσc ha.2)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .shrBorrow rfl rfl (ih hσc ha)
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .mutLoan rfl rfl (ih hσc ha)
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .shrLoan rfl rfl (ih hσc ha)
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .resBorrow rfl rfl (ihp hσc ha.1) (ihf hσc ha.2)
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .resLoan rfl rfl (ihp hσc ha.1) (ihc hσc ha.2.1) (ihf hσc ha.2.2)
  | box hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .box rfl rfl (ih hσc ha)
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      obtain ⟨_, _, _, hargs⟩ := ha
      simp only [Ty.subst]
      refine .adt rfl rfl hd (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi hσc (Tys.ArityOk.get hargs i hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      obtain ⟨_, _, _, hτs, hυs⟩ := ha
      simp only [Ty.subst]
      refine .cons rfl rfl (by simpa using hlent) ?_ (by simpa using hlen) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map] using
          LLBCA.Call.compat_subst_of_closed hD hσc (Tys.ArityOk.get hτs i hi) (ht i hi)
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map] using ih i hi hσc (Tys.ArityOk.get hυs i hi)
  | bot hv hw hc =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Ty.subst]
      exact .bot rfl rfl (LLBCA.Call.compat_subst_of_closed hD hσc ha hc)
  | variants hv hw hlenτ ht hV hnone hlenυ hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      obtain ⟨_, _, _, hτs, hVa⟩ := ha
      rw [Ty.subst_variants, Ty.subst_variants]
      exact Ty.LayoutEquivalent.variants_map (Ty.subst σ) hlenτ
        (fun i hi => LLBCA.Call.compat_subst_of_closed hD hσc (Tys.ArityOk.get hτs i hi) (ht i hi))
        hV hnone hlenυ
        (fun n υs υs' h h' k hk hk' => ih n υs υs' h h' k hk hk' hσc
          ((Variants.ArityOk_iff.mp hVa υs (Variants.lookup_mem h)).get k hk))
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro σ hσc ha'
      simp only [Ty.subst]
      exact .ifThenElse rfl rfl (iha hσc ha'.1) (ihb hσc ha'.2)
  | @fnPtr _ _ n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro σ hσc ha
      classical
      obtain ⟨ζs, hlenζ, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n C τs' τ').fullLifetimes ∪
          ((Ty.fnPtr n C τs τ).subst σ).fullLifetimes ∪
          ((Ty.fnPtr n C τs' τ').subst σ).fullLifetimes) n
      let σ' : RenSubst := { lft := fun x => if x ∈ ζs then x else σ.lft x, ty := σ.ty }
      have hσ'c : ∀ x, (σ'.ty x).ClosedIn [] := hσc
      have hcomp : ∀ (X : List Ty) (y : Ty), ∀ x, (x ∈ X ∨ x = y) →
          ∀ a ∈ x.fullLifetimes, a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
        intro X y x hx a ha
        simp only [Ty.fullLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx ha))
        · exact Or.inr ha
      have hopen : ∀ x : Ty, (∀ a ∈ x.fullLifetimes, a ∉ ζs) →
          (x.subst σ).open (ζs.map some) = (x.open (ζs.map some)).subst σ' := by
        intro x hx
        have hζ : (ζs.map some).map (·.map σ'.lft) = ζs.map some := by
          simp only [List.map_map]
          exact List.map_congr_left (fun a ha => by simp [σ', ha])
        rw [Ty.subst_openLft hσ'c (ζs.map some) x 0, hζ]
        congr 1
        exact LLBCA.Call.subst_congr (σ := σ) (σ' := σ')
          (fun a ha => by simp [σ', hx a ha]) (fun _ _ => rfl)
      have hfr₀ : ∀ a ∈ (Ty.fnPtr n C τs τ).fullLifetimes, a ∉ ζs := fun a ha haζ =>
        hfr a haζ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
      have hfr₁ : ∀ a ∈ (Ty.fnPtr n C τs' τ').fullLifetimes, a ∉ ζs := fun a ha haζ =>
        hfr a haζ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
      have hfrS := hfr
      have hsh : (σ : Subst).shift = σ := by
        rw [BC.RenSubst.coe_shift, BC.RenSubst.shift_eq_of_LC hσc]
      simp only [Ty.subst, hsh] at hfrS
      simp only [Ty.subst, hsh]
      refine Ty.LayoutEquivalent.fnPtr_fresh (by simpa using hlen) ζs hlenζ hnd
        (fun a haζ hm => ?_) (fun i hi => ?_) ?_
      · simp only [Finset.mem_union] at hm
        rcases hm with hm | hm
        · exact hfrS a haζ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        · exact hfrS a haζ (Finset.mem_union_right _ hm)
      · have hi' : i < τs.length := by simpa using hi
        simp only [List.getElem_map]
        rw [hopen _ (fun a ha => hfr₀ a (hcomp _ _ _ (Or.inl (List.getElem_mem hi')) a ha)),
          hopen _ (fun a ha => hfr₁ a (hcomp _ _ _ (Or.inl (List.getElem_mem (hlen ▸ hi'))) a ha))]
        exact ihs ζs hlenζ i hi' hσ'c ((Ty.ArityOk.openLft_iff _ _ 0).mpr
          (Tys.ArityOk.get ha.1 i hi'))
      · rw [hopen _ (fun a ha => hfr₀ a (hcomp _ _ _ (Or.inr rfl) a ha)),
          hopen _ (fun a ha => hfr₁ a (hcomp _ _ _ (Or.inr rfl) a ha))]
        exact ih ζs hlenζ hσ'c ((Ty.ArityOk.openLft_iff _ _ 0).mpr ha.2)

theorem Ty.LayoutEquivalent.substRec
    {D : DeclCtx} {v w : Ty} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) :
    ∀ {σ : RenSubst} {Δ : TyVarCtx}, (∀ x ∈ Δ.names, (σ.ty x).ClosedIn []) →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      LayoutEquivalent D (v.subst σ) (w.subst σ) := by
  intro σ Δ hσ hv hw
  rw [← LLBCA.Call.subst_restrictSubst (σ := σ) (N := Δ.names) (LLBCA.Call.typeVars_mem_names hv),
    ← LLBCA.Call.subst_restrictSubst (σ := σ) (N := Δ.names) (LLBCA.Call.typeVars_mem_names hw)]
  exact h.substArity hD (LLBCA.Call.restrictSubst_closed hσ) hv.arityOk

theorem Ty.LayoutEquivalent.subst
    {D : DeclCtx} {v w : Ty} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) (σ : RenSubst) {Δ : TyVarCtx}
    (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    LayoutEquivalent D (v.subst σ) (w.subst σ) :=
  h.substRec hD hσc hv.toL hw.toL

end BorrowCheck.BC

end
