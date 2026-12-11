module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.LayoutSkeleton
public import BorrowCheck.BC.Proofs.Rename

/-! # BC views up to layout annotations

`FrameTransport` compares the BC views of the named bindings of the frames below the current one
through their skeletons (`BC.Ty.skel`, the view without its layout annotations): a renaming of
the lifetimes fixing the lifetimes that BC sees, such as the normalization of a reveal
(`reveal_normalize`), keeps the skeleton, and so do the free lifetimes and the symbols.
Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

private theorem foldl_union_skel {β : Type} [DecidableEq β] (f : BC.Ty → Finset β)
    (g : BC.Ty → Finset β) {τs : List BC.Ty} (ih : ∀ τ ∈ τs, f (BC.Ty.skel τ) = g τ) :
    ∀ acc : Finset β, (τs.map BC.Ty.skel).foldl (fun acc τ => acc ∪ f τ) acc =
      τs.foldl (fun acc τ => acc ∪ g τ) acc := by
  induction τs with
  | nil => intro acc; rfl
  | cons τ τs ihs =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, ih τ (List.mem_cons_self ..)]
      exact ihs (fun τ hτ => ih τ (List.mem_cons_of_mem _ hτ)) _

/-- The skeleton has no layout annotation: all its lifetimes are free lifetimes of the view. -/
theorem BC.Ty.allLifetimes_skel (τ : BC.Ty) :
    (BC.Ty.skel τ).fullLifetimes = τ.lifetimes := by
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit | var | symbolic =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes]
  | bot =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, List.foldl_nil]
  | tuple τs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, foldl_union_skel _ _ ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, iha, ihb]
  | adt T αs τs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, foldl_union_skel _ _ ih]
  | cons T n ts υs _ ihυ =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, foldl_union_skel _ _ ihυ, List.foldl_nil,
        Finset.empty_union]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.fullLifetimes,
        BorrowCheck.BC.Ty.lifetimes, foldl_union_skel _ _ ihs, ih]
  | variants T τs V _ ihV =>
      rw [BC.Ty.skel_variants]
      ext α
      rw [BorrowCheck.BC.Ty.mem_fullLifetimes_variants, BorrowCheck.BC.Ty.mem_lifetimes_variants]
      constructor
      · rintro (h | ⟨υs, hυs, υ, hυ, hα⟩)
        · simp at h
        · obtain ⟨o, ho, he⟩ := List.mem_map.mp hυs
          obtain ⟨ws, rfl, rfl⟩ := Option.map_eq_some_iff.mp he
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
          exact ⟨ws, ho, w, hw, (ihV ws ho w hw) ▸ hα⟩
      · rintro ⟨ws, hws, w, hw, hα⟩
        exact Or.inr ⟨ws.map BC.Ty.skel, List.mem_map.mpr ⟨some ws, hws, rfl⟩, BC.Ty.skel w,
          List.mem_map_of_mem hw, (ihV ws hws w hw).symm ▸ hα⟩

/-- The symbols only depend on the skeleton. -/
theorem BC.Ty.symbols_skel (τ : BC.Ty) : (BC.Ty.skel τ).symbolicIds = τ.symbolicIds := by
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit | var | symbolic | bot => simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds]
  | tuple τs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, foldl_union_skel _ _ ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, iha, ihb]
  | adt T αs τs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, foldl_union_skel _ _ ih]
  | cons T n ts υs _ ihυ =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, foldl_union_skel _ _ ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.symbolicIds, foldl_union_skel _ _ ihs, ih]
  | variants T τs V _ ihV =>
      rw [BC.Ty.skel_variants]
      ext s
      rw [BorrowCheck.BC.Ty.mem_symbolicIds_variants, BorrowCheck.BC.Ty.mem_symbolicIds_variants]
      constructor
      · rintro ⟨υs, hυs, υ, hυ, hs⟩
        obtain ⟨o, ho, he⟩ := List.mem_map.mp hυs
        obtain ⟨ws, rfl, rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
        exact ⟨ws, ho, w, hw, (ihV ws ho w hw) ▸ hs⟩
      · rintro ⟨ws, hws, w, hw, hs⟩
        exact ⟨ws.map BC.Ty.skel, List.mem_map.mpr ⟨some ws, hws, rfl⟩, BC.Ty.skel w,
          List.mem_map_of_mem hw, (ihV ws hws w hw).symm ▸ hs⟩

private theorem map_skel_substLifetimes (ρ : Lifetime → Lifetime) {τs : List BC.Ty}
    (ih : ∀ τ ∈ τs, BC.Ty.skel (τ.substLifetimes ρ) = (BC.Ty.skel τ).substLifetimes ρ) :
    (τs.map (BorrowCheck.BC.Ty.substLifetimes ρ)).map BC.Ty.skel =
      (τs.map BC.Ty.skel).map (BorrowCheck.BC.Ty.substLifetimes ρ) := by
  simp only [List.map_map]
  exact List.map_congr_left ih

/-- The skeleton commutes with renaming the free lifetimes. -/
theorem BC.Ty.skel_substLifetimes (ρ : Lifetime → Lifetime) (τ : BC.Ty) :
    BC.Ty.skel (τ.substLifetimes ρ) = (BC.Ty.skel τ).substLifetimes ρ := by
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit | var | symbolic | bot =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes, List.map_nil]
  | tuple τs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes,
        map_skel_substLifetimes ρ ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes, iha, ihb]
  | adt T αs τs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes,
        map_skel_substLifetimes ρ ih]
  | cons T n ts υs _ ihυ =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes,
        map_skel_substLifetimes ρ ihυ, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.substLifetimes,
        map_skel_substLifetimes ρ ihs, ih]
  | variants T τs V _ ihV =>
      rw [BorrowCheck.BC.Ty.substLifetimes_variants, BC.Ty.skel_variants, BC.Ty.skel_variants,
        BorrowCheck.BC.Ty.substLifetimes_variants]
      simp only [List.map_nil, List.map_map, BorrowCheck.BC.Ty.variants.injEq, true_and]
      apply List.map_congr_left
      intro o ho
      cases o with
      | none => rfl
      | some ws =>
          simp only [Function.comp_apply, Option.map_some, List.map_map, Option.some.injEq]
          exact List.map_congr_left (fun w hw => ihV ws ho w hw)

/-- A renaming fixing the free lifetimes of a view keeps its skeleton: it only renames the
    lifetimes of its layout annotations. -/
theorem BC.Ty.skel_substLifetimes_of_fix {ρ : Lifetime → Lifetime} {τ : BC.Ty}
    (h : ∀ a ∈ τ.lifetimes, ρ a = a) :
    BC.Ty.skel (τ.substLifetimes ρ) = BC.Ty.skel τ := by
  rw [BC.Ty.skel_substLifetimes]
  exact BorrowCheck.BC.Ty.substLifetimes_eq_self
    (fun a ha => h a (BC.Ty.allLifetimes_skel τ ▸ ha))

/-- Views with the same skeleton have the same symbols. -/
theorem BC.Ty.symbols_eq_of_skel {τ τ' : BC.Ty}
    (h : BC.Ty.skel τ' = BC.Ty.skel τ) : τ'.symbolicIds = τ.symbolicIds := by
  rw [← BC.Ty.symbols_skel τ', h, BC.Ty.symbols_skel]

/-- Views with the same skeleton have the same free lifetimes. -/
theorem BC.Ty.lifetimes_eq_of_skel {τ τ' : BC.Ty}
    (h : BC.Ty.skel τ' = BC.Ty.skel τ) : τ'.lifetimes = τ.lifetimes := by
  rw [← BC.Ty.lifetimes_skel τ', h, BC.Ty.lifetimes_skel]

end BorrowCheck.LLBCA

end
