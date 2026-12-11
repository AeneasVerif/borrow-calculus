module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.FullLifetimes

/-!
# Renamings agreeing outside the layout annotations

Two lifetime renamings agreeing on the lifetimes of a type outside its layout annotations give
layout-equivalent types. (Moved from `UnfoldSubtype.lean` so that `Rvalue.lean` can use it.)
-/

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem optRename_agree {f g : Lifetime → Lifetime} {x : Option BC.LftVar}
    (h : ∀ a ∈ BC.LftVar.freeLifetimes x, f a = g a) :
    x.map (BC.LftVar.rename f) = x.map (BC.LftVar.rename g) := by
  rcases x with _ | ⟨a⟩ | ⟨b⟩
  · rfl
  · simp only [Option.map_some, BC.LftVar.rename,
      h a (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])]
  · rfl

private theorem mem_lifetimes_foldl {τs : List BC.Ty} {τ : BC.Ty} (hτ : τ ∈ τs)
    {a : Lifetime} (ha : a ∈ τ.lifetimes) :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  mem_foldl_union_lifetimes.mpr (.inr ⟨τ, hτ, ha⟩)

private theorem compat_substLifetimes_agree {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Ty}
    (h : τ.WellFormedLayout D Δ) (f g : Lifetime → Lifetime) :
    BC.Compat D (τ.substLifetimes f) (τ.substLifetimes g) :=
  BC.Compat.trans (BC.Compat.symm (h.compat_substLifetimes f)) (h.compat_substLifetimes g)

/-- **Two renamings agreeing on the lifetimes of a type outside its layout annotations give
    layout-equivalent types.** -/
theorem BC.Ty.layoutEquivalent_substLifetimes_agree {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} : ∀ (N : Nat) (τ : BC.Ty), τ.size < N → τ.WellFormedLayout D Δ →
      ∀ f g : Lifetime → Lifetime, (∀ a ∈ τ.lifetimes, f a = g a) →
      BC.Ty.LayoutEquivalent D (τ.substLifetimes f) (τ.substLifetimes g)
  | 0, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | N + 1, τ, hs, hw, f, g, hfg => by
      have ih := BC.Ty.layoutEquivalent_substLifetimes_agree hD (Δ := Δ) N
      cases hw with
      | lit hv =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          exact .refl rfl
      | var hv _ =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          exact .refl rfl
      | symbolic hv =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          exact .refl rfl
      | tuple hv hτs =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          refine .tuple rfl rfl (by simp) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          have hm := List.getElem_mem hi
          have hsz := BC.Tys.size_getElem_lt hi
          simp only [BC.Ty.size] at hs
          exact ih _ (by omega) (hτs _ hm) f g fun a ha =>
            hfg a (by simpa only [BC.Ty.lifetimes] using mem_lifetimes_foldl hm ha)
      | @adt _ T αs τs T_d hv hT _ _ hτs =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          have hα : (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename f)) =
              (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename g)) := by
            apply List.map_congr_left
            intro x hx
            apply optRename_agree
            intro a ha
            apply hfg a
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            left
            simp only [List.mem_toFinset, List.mem_flatMap]
            exact ⟨x, hx, by simpa [BC.LftVar.freeLifetimes] using ha⟩
          rw [hα]
          refine .adt rfl rfl hT (by simp) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          have hm := List.getElem_mem hi
          have hsz := BC.Tys.size_getElem_lt hi
          simp only [BC.Ty.size] at hs
          exact ih _ (by omega) (hτs _ hm) f g fun a ha => hfg a (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inr (mem_lifetimes_foldl hm ha))
      | variants hv hτs _ _ _ _ _ hυs =>
          subst hv
          rw [BC.Ty.substLifetimes_variants, BC.Ty.substLifetimes_variants]
          simp only [BC.Ty.size] at hs
          refine .variants rfl rfl (by simp) (fun i hi => ?_) (by simp) (fun m => ?_)
            (fun m υs υs' h h' => ?_) (fun m υs υs' h h' k hk hk' => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact compat_substLifetimes_agree (hτs _ (List.getElem_mem hi)) f g
          · simp only [BC.Variants.lookup_map_optMap, Option.map_eq_none_iff]
          · rw [BC.Variants.lookup_map_optMap] at h h'
            obtain ⟨μs, hμ, rfl⟩ := Option.map_eq_some_iff.mp h
            rw [hμ] at h'
            cases h'
            simp only [List.length_map]
          · rw [BC.Variants.lookup_map_optMap] at h h'
            obtain ⟨μs, hμ, rfl⟩ := Option.map_eq_some_iff.mp h
            rw [hμ] at h'
            cases h'
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            have hm := BC.Variants.lookup_mem hμ
            have hsz := BC.Tys.size_getElem_lt hk
            have hsz' := BC.Variants.size_lt_of_mem hm
            exact ih _ (by omega) (hυs _ hm _ (List.getElem_mem hk)) f g fun a ha => hfg a
              (BC.Ty.mem_lifetimes_variants.mpr ⟨μs, hm, _, List.getElem_mem hk, ha⟩)
      | cons hv hτs _ _ _ _ _ hυs =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp) (fun i hi => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact compat_substLifetimes_agree (hτs _ (List.getElem_mem hi)) f g
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            have hm := List.getElem_mem hi
            have hsz := BC.Tys.size_getElem_lt hi
            simp only [BC.Ty.size] at hs
            exact ih _ (by omega) (hυs _ hm) f g fun a ha =>
              hfg a (by simpa only [BC.Ty.lifetimes] using mem_lifetimes_foldl hm ha)
      | box hv h =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          exact .box rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (by
            simpa only [BC.Ty.lifetimes] using ha))
      | mutBorrow hv _ hp hc =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl (.inl ha))]
          exact .mutBorrow rfl rfl (ih _ (by omega) hp f g fun a ha => hfg a (.inl (.inr ha)))
            (ih _ (by omega) hc f g fun a ha => hfg a (.inr ha))
      | shrBorrow hv h =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl ha)]
          exact .shrBorrow rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (.inr ha))
      | mutLoan hv h =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl ha)]
          exact .mutLoan rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (.inr ha))
      | shrLoan hv h =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl ha)]
          exact .shrLoan rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (.inr ha))
      | resBorrow hv _ hp hf =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl (.inl (.inl ha))),
            optRename_agree fun a ha => hfg a (.inl (.inr ha))]
          exact .resBorrow rfl rfl
            (ih _ (by omega) hp f g fun a ha => hfg a (.inl (.inl (.inr ha))))
            (ih _ (by omega) hf f g fun a ha => hfg a (.inr ha))
      | resLoan hv _ _ hp hc hf =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl (.inl (.inl (.inl ha)))),
            optRename_agree fun a ha => hfg a (.inl (.inr ha))]
          exact .resLoan rfl rfl
            (ih _ (by omega) hp f g fun a ha => hfg a (.inl (.inl (.inl (.inr ha)))))
            (ih _ (by omega) hc f g fun a ha => hfg a (.inl (.inl (.inr ha))))
            (ih _ (by omega) hf f g fun a ha => hfg a (.inr ha))
      | bot hv h =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          exact .bot rfl rfl (compat_substLifetimes_agree h f g)
      | ifThenElse hv _ h₀ h₁ =>
          subst hv
          simp only [BC.Ty.substLifetimes]
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          exact .ifThenElse rfl rfl (ih _ (by omega) h₀ f g fun a ha => hfg a (.inl ha))
            (ih _ (by omega) h₁ f g fun a ha => hfg a (.inr ha))
      | @fnPtr _ n C τs τ₀ βs hv hlenβ hC hτs hτ =>
          subst hv
          have hwfn : (BC.Ty.fnPtr n C τs τ₀).WellFormedLayout D Δ :=
            .fnPtr rfl hlenβ hC hτs hτ
          simp only [BC.Ty.size] at hs
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hfg
          have hCeq : C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename f),
                c.longer.map (BC.LftVar.rename f)⟩ : BC.LftVarConstraint)) =
              C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename g),
                c.longer.map (BC.LftVar.rename g)⟩ : BC.LftVarConstraint)) := by
            apply List.map_congr_left
            intro c hc
            have hsub : BC.LftVar.freeLifetimes c.shorter ∪ BC.LftVar.freeLifetimes c.longer ⊆
                BC.LftVarConstraint.lifetimes C := by
              intro a ha
              unfold BC.LftVarConstraint.lifetimes
              simp only [Finset.union_assoc]
              exact (BorrowCheck.mem_foldl_union _ C ∅ a).mpr (.inr ⟨c, hc, ha⟩)
            rw [optRename_agree fun a ha =>
                hfg a (.inl (.inl (hsub (Finset.mem_union_left _ ha)))),
              optRename_agree fun a ha =>
                hfg a (.inl (.inl (hsub (Finset.mem_union_right _ ha))))]
          simp only [BC.Ty.substLifetimes]
          rw [hCeq]
          set C' := C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename g),
            c.longer.map (BC.LftVar.rename g)⟩ : BC.LftVarConstraint)) with hC'
          obtain ⟨ζs, hlenζ, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
            ((BC.Ty.fnPtr n C τs τ₀).fullLifetimes ∪
              ((BC.Ty.fnPtr n C' (τs.map (BC.Ty.substLifetimes f))
                (τ₀.substLifetimes f)).fullLifetimes ∪
              (BC.Ty.fnPtr n C' (τs.map (BC.Ty.substLifetimes g))
                (τ₀.substLifetimes g)).fullLifetimes)) n
          have hcomp : ∀ x, (x ∈ τs ∨ x = τ₀) → ∀ a ∈ x.fullLifetimes,
              a ∈ (BC.Ty.fnPtr n C τs τ₀).fullLifetimes := by
            intro x hx a ha
            obtain ⟨-, hlτs, hlτ⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
              (τs := τs) (τ := τ₀)
            rcases hx with hx | rfl
            · exact hlτs x hx a ha
            · exact hlτ a ha
          have hopen : ∀ (h : Lifetime → Lifetime) (x : BC.Ty),
              (∀ a ∈ x.fullLifetimes, a ∉ ζs) →
              (x.substLifetimes h).open (ζs.map some) =
                (x.open (ζs.map some)).substLifetimes
                  (fun a => if a ∈ ζs then a else h a) := by
            intro h x hx
            rw [BC.Ty.substLifetimes_openBody]
            have hmap : ζs.map (fun a => if a ∈ ζs then a else h a) = ζs := by
              conv_rhs => rw [← List.map_id ζs]
              exact List.map_congr_left fun a ha => by simp [ha]
            rw [hmap, BC.Ty.substLifetimes_congr (f := fun a => if a ∈ ζs then a else h a)
              (g := h) x
              (fun a ha => by simp [hx a ha])]
          obtain ⟨-, hτsζ, hτζ⟩ := BC.Ty.WellFormedLayout.fnPtr_at hD hwfn hlenζ
          have hcase : ∀ x, (x ∈ τs ∨ x = τ₀) → x.size < N →
              (x.open (ζs.map some)).WellFormedLayout D Δ →
              BC.Ty.LayoutEquivalent D ((x.substLifetimes f).open (ζs.map some))
                ((x.substLifetimes g).open (ζs.map some)) := by
            intro x hxm hsz hwx
            have hxζ : ∀ a ∈ x.fullLifetimes, a ∉ ζs := fun a ha hz =>
              hfr a hz (Finset.mem_union_left _ (hcomp x hxm a ha))
            rw [hopen f x hxζ, hopen g x hxζ]
            refine ih _ (by rw [BC.Ty.size_openBody]; exact hsz) hwx _ _ (fun a ha => ?_)
            by_cases hz : a ∈ ζs
            · simp [hz]
            · rcases ((BC.Ty.mem_lifetimes_openLft ζs x 0 a).2 ha) with ha | ha
              · have hfa : f a = g a := by
                  rcases hxm with hxm | rfl
                  · exact hfg a (.inl (.inr (mem_lifetimes_foldl hxm ha)))
                  · exact hfg a (.inr ha)
                simp [hz, hfa]
              · exact absurd ha hz
          refine BC.Ty.LayoutEquivalent.fnPtr_fresh (by simp) ζs hlenζ hnd
            (fun a hz hm => hfr a hz (Finset.mem_union_right _ hm)) (fun i hi => ?_) ?_
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            have hm := List.getElem_mem hi
            have hsz := BC.Tys.size_lt_of_mem hm
            exact hcase _ (.inl hm) (by omega) (hτsζ _ hm)
          · exact hcase _ (.inr rfl) (by omega) hτζ

end BorrowCheck.LLBCA

end
