/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverLayout — `uread` up to layout
  annotations (`reports/p19-restate.md`, Checkpoint 25, Finding L). A lifetime map that fixes
  the lifetimes of a type outside its layout annotations maps it to a layout-equivalent type,
  and `uread` reads layout-equivalent types in layout-equivalent types.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubstDecl
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- A lifetime map fixing `∅`, moving finitely many lifetimes and fixing the lifetimes of a
    closed well-formed type outside its layout annotations maps it to a layout-equivalent
    type. -/
theorem SelfCover.layoutEquivalent_mapOpt (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} (hg0 : g none = none) (S : Finset Lifetime)
    (hS : ∀ a, a ∉ S → g (some a) = some a) :
    ∀ x : BC.Value, x.Closed → x.WellFormedL D Δ → (∀ a ∈ x.lifetimes, g (some a) = some a) →
      BC.Value.LayoutEquivalent D (x.mapOptLifetimes g) x := by
  have hcompat : ∀ t : BC.Value, t.Closed → t.WellFormedL D Δ →
      BC.Compat D (t.mapOptLifetimes g) t := fun t hc hw =>
    BC.Compat.ofShapeRec ((BC.Value.WellFormedL.mapOptLifetimes_iff hD t g hc).mpr hw) hw
      ((BC.Value.closedIn_mapOptLifetimes_iff g t).mpr hc) hc (BC.Value.shape_mapOptLifetimes g t)
  have hlft : ∀ α : Option BC.LftVar, (∀ a ∈ BC.LftVar.freeLifetimes α, g (some a) = some a) →
      BC.LftVar.mapFree g α = α := fun α h => BC.LftVar.mapFree_eq_self hg0 h
  intro x
  induction x using BC.Value.induct_open with
  | lit l => exact fun _ _ _ => .refl (by simp only [BC.Value.mapOptLifetimes])
  | var a => exact fun _ _ _ => .refl (by simp only [BC.Value.mapOptLifetimes])
  | symbolic s l => exact fun _ _ _ => .refl (by simp only [BC.Value.mapOptLifetimes])
  | mutBorrow α p c ihp ihc =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      rw [hlft α fun a ha => hfix a (.inl (.inl ha))]
      exact .mutBorrow rfl rfl (ihp hc.2.1 hw.2.1 fun a ha => hfix a (.inl (.inr ha)))
        (ihc hc.2.2 hw.2.2 fun a ha => hfix a (.inr ha))
  | mutLoan α τ ih =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      rw [hlft α fun a ha => hfix a (.inl ha)]
      exact .mutLoan rfl rfl (ih hc.2 hw fun a ha => hfix a (.inr ha))
  | shrBorrow α τ ih =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.shrBorrow_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      rw [hlft α fun a ha => hfix a (.inl ha)]
      exact .shrBorrow rfl rfl (ih hc.2 hw fun a ha => hfix a (.inr ha))
  | shrLoan α τ ih =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      rw [hlft α fun a ha => hfix a (.inl ha)]
      exact .shrLoan rfl rfl (ih hc.2 hw fun a ha => hfix a (.inr ha))
  | resBorrow α p β f ihp ihf =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      rw [hlft α fun a ha => hfix a (.inl (.inl (.inl ha))),
        hlft β fun a ha => hfix a (.inl (.inr ha))]
      exact .resBorrow rfl rfl (ihp hc.2.1 hw.2.1 fun a ha => hfix a (.inl (.inl (.inr ha))))
        (ihf hc.2.2.2 hw.2.2 fun a ha => hfix a (.inr ha))
  | resLoan α p c β f ihp ihc ihf =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.resLoan_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      rw [hlft α fun a ha => hfix a (.inl (.inl (.inl (.inl ha)))),
        hlft β fun a ha => hfix a (.inl (.inr ha))]
      exact .resLoan rfl rfl
        (ihp hc.2.1 hw.2.2.1 fun a ha => hfix a (.inl (.inl (.inl (.inr ha)))))
        (ihc hc.2.2.1 hw.2.2.2.1 fun a ha => hfix a (.inl (.inl (.inr ha))))
        (ihf hc.2.2.2.2 hw.2.2.2.2 fun a ha => hfix a (.inr ha))
  | box τ ih =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.box_iff] at hw
      simp only [BC.Value.lifetimes] at hfix
      simp only [BC.Value.mapOptLifetimes]
      exact .box rfl rfl (ih hc hw hfix)
  | tuple τs ih =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      simp only [BC.Value.WellFormedL.tuple_iff] at hw
      simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff] at hfix
      simp only [BC.Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simp) fun i hi => ?_
      have hi' : i < τs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      exact ih _ hm (hc _ hm) (hw _ hm) fun a ha => hfix a (.inr ⟨_, hm, ha⟩)
  | adt T αs τs ih =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      simp only [BC.Value.WellFormedL.adt_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union, BC.Values.mem_foldl_lifetimes_iff] at hfix
      obtain ⟨⟨T_d, hd, -, -⟩, hwτ⟩ := hw
      simp only [BC.Value.mapOptLifetimes]
      have hαs : αs.map (BC.LftVar.mapFree g) = αs := by
        refine (List.map_congr_left fun α hα => hlft α fun a ha => hfix a (.inl ?_)).trans
          (List.map_id αs)
        simp only [BC.LftVar.freeLifetimes, List.mem_toFinset] at ha
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, ha⟩
      rw [hαs]
      refine .adt rfl rfl hd (by simp) fun i hi => ?_
      have hi' : i < τs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      exact ih _ hm (hc.2 _ hm) (hwτ _ hm) fun a ha => hfix a (.inr (.inr ⟨_, hm, ha⟩))
  | cons T n τs υs ihτ ihυ =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      simp only [BC.Value.WellFormedL.cons_iff] at hw
      simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff] at hfix
      simp only [BC.Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp) fun i hi => ?_
      · have hi' : i < τs.length := by simpa using hi
        have hm := List.getElem_mem hi'
        simp only [List.getElem_map]
        exact hcompat _ (hc.1 _ hm) (hw.1 _ hm)
      · have hi' : i < υs.length := by simpa using hi
        have hm := List.getElem_mem hi'
        simp only [List.getElem_map]
        exact ihυ _ hm (hc.2 _ hm) (hw.2.2 _ hm) fun a ha => hfix a (.inr ⟨_, hm, ha⟩)
  | bot τ ih =>
      intro hc hw _
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.bot_iff] at hw
      simp only [BC.Value.mapOptLifetimes]
      exact .bot rfl rfl (hcompat τ hc hw)
  | fnPtr n C τs τ _ _ ihopen =>
      intro hc hw hfix
      have hwo := hw.fnPtr_open hD hc
      have hc' := hc
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc'
      simp only [BC.Value.lifetimes, Finset.mem_union, BC.Values.mem_foldl_lifetimes_iff] at hfix
      have hC : BC.LftVarConstraint.mapFree g C = C := by
        rw [BC.LftVarConstraint.mapFree_congr (g := fun a => a) hg0 C
          fun a ha => hfix a (.inl (.inl ha)), BC.LftVarConstraint.mapFree_id]
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
        (S ∪ ((BC.Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes ∪
          (BC.Value.fnPtr n C τs τ).allLifetimes) n
      have hηS : ∀ η ∈ ηs, η ∉ S := fun η hη h =>
        hfr η hη (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hηmap : (ηs.map some).map g = ηs.map some := by
        rw [List.map_map]
        exact List.map_congr_left fun η hη => hS η (hηS η hη)
      have hopen : ∀ y : BC.Value, (∀ a ∈ y.lifetimes, g (some a) = some a) →
          y.ClosedIn [n] → (y.openBody (ηs.map some)).WellFormedL D Δ →
          (∀ a ∈ (y.openLft 0 (ηs.map some)).lifetimes, g (some a) = some a) ∧
            BC.Value.Closed (y.openLft 0 (ηs.map some)) ∧
            (y.mapOptLifetimes g).openBody (ηs.map some) =
              (y.openLft 0 (ηs.map some)).mapOptLifetimes g := by
        intro y hy hyc _
        refine ⟨fun a ha => ?_, BC.Value.LC_openBody (by simp [hlenη]) hyc, ?_⟩
        · rcases ((BC.Value.mem_lifetimes_openLft ηs y 0 a).2 ha) with h | h
          · exact hy a h
          · exact hS a (hηS a h)
        · rw [BC.Value.openBody, BC.Value.mapOptLifetimes_openLft, hηmap]
      simp only [BC.Value.mapOptLifetimes]
      rw [hC]
      refine BC.Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
        (fun a ha h => hfr a ha (by
          rcases Finset.mem_union.mp h with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
              simpa only [BC.Value.mapOptLifetimes, hC] using h))
          · exact Finset.mem_union_right _ h)) (fun i hi => ?_) ?_
      · have hi' : i < τs.length := by simpa using hi
        have hm := List.getElem_mem hi'
        obtain ⟨hfx, hcl, heq⟩ := hopen τs[i] (fun a ha => hfix a (.inl (.inr (.inr ⟨_, hm, ha⟩))))
          (hc'.2.1 _ hm) ((hwo (ηs.map some) (by simp [hlenη])).2.1 _ hm)
        simp only [List.getElem_map]
        rw [heq, BC.Value.openBody]
        exact (ihopen 0 (ηs.map some)).1 _ hm hcl
          ((hwo (ηs.map some) (by simp [hlenη])).2.1 _ hm) hfx
      · obtain ⟨hfx, hcl, heq⟩ := hopen τ (fun a ha => hfix a (.inr ha)) hc'.2.2
          (hwo (ηs.map some) (by simp [hlenη])).2.2
        rw [heq, BC.Value.openBody]
        exact (ihopen 0 (ηs.map some)).2 hcl (hwo (ηs.map some) (by simp [hlenη])).2.2 hfx
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hc hw hfix
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hw
      simp only [BC.Value.lifetimes, Finset.mem_union] at hfix
      simp only [BC.Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl (ih₀ hc.1 hw.2.1 fun a ha => hfix a (.inl ha))
        (ih₁ hc.2 hw.2.2 fun a ha => hfix a (.inr ha))

end BorrowCheck.LLBCA

end
