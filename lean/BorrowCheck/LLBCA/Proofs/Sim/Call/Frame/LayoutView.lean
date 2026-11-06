module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.LayoutSkeleton
public import BorrowCheck.BC.Proofs.Rename

/-! # BC views up to layout annotations

`FrameTransport` compares the BC views of the named bindings of the frames below the current one
through their skeletons (`BC.Value.skel`, the view without its layout annotations): a renaming of
the lifetimes fixing the lifetimes that BC sees, such as the normalization of a reveal
(`reveal_normalize`), keeps the skeleton, and so do the free lifetimes and the symbols.
Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

private theorem foldl_union_skel {β : Type} [DecidableEq β] (f : BC.Value → Finset β)
    (g : BC.Value → Finset β) {τs : List BC.Value} (ih : ∀ τ ∈ τs, f (BC.Value.skel τ) = g τ) :
    ∀ acc : Finset β, (τs.map BC.Value.skel).foldl (fun acc τ => acc ∪ f τ) acc =
      τs.foldl (fun acc τ => acc ∪ g τ) acc := by
  induction τs with
  | nil => intro acc; rfl
  | cons τ τs ihs =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, ih τ (List.mem_cons_self ..)]
      exact ihs (fun τ hτ => ih τ (List.mem_cons_of_mem _ hτ)) _

/-- The skeleton has no layout annotation: all its lifetimes are free lifetimes of the view. -/
theorem BC.Value.allLifetimes_skel (τ : BC.Value) :
    (BC.Value.skel τ).allLifetimes = τ.lifetimes := by
  induction τ using BorrowCheck.BC.Value.induct with
  | lit | var | symbolic =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes]
  | bot =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, List.foldl_nil]
  | tuple τs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, foldl_union_skel _ _ ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, iha, ihb]
  | adt T αs τs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, foldl_union_skel _ _ ih]
  | cons T n ts υs _ ihυ =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, foldl_union_skel _ _ ihυ, List.foldl_nil,
        Finset.empty_union]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.Value.lifetimes, foldl_union_skel _ _ ihs, ih]

/-- The symbols only depend on the skeleton. -/
theorem BC.Value.symbols_skel (τ : BC.Value) : (BC.Value.skel τ).symbols = τ.symbols := by
  induction τ using BorrowCheck.BC.Value.induct with
  | lit | var | symbolic | bot => simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols]
  | tuple τs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, foldl_union_skel _ _ ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, iha, ihb]
  | adt T αs τs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, foldl_union_skel _ _ ih]
  | cons T n ts υs _ ihυ =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, foldl_union_skel _ _ ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.symbols, foldl_union_skel _ _ ihs, ih]

private theorem map_skel_substLifetimes (ρ : Lifetime → Lifetime) {τs : List BC.Value}
    (ih : ∀ τ ∈ τs, BC.Value.skel (τ.substLifetimes ρ) = (BC.Value.skel τ).substLifetimes ρ) :
    (τs.map (BorrowCheck.BC.Value.substLifetimes ρ)).map BC.Value.skel =
      (τs.map BC.Value.skel).map (BorrowCheck.BC.Value.substLifetimes ρ) := by
  simp only [List.map_map]
  exact List.map_congr_left ih

/-- The skeleton commutes with renaming the free lifetimes. -/
theorem BC.Value.skel_substLifetimes (ρ : Lifetime → Lifetime) (τ : BC.Value) :
    BC.Value.skel (τ.substLifetimes ρ) = (BC.Value.skel τ).substLifetimes ρ := by
  induction τ using BorrowCheck.BC.Value.induct with
  | lit | var | symbolic | bot =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes, List.map_nil]
  | tuple τs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes,
        map_skel_substLifetimes ρ ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes, iha, ihb]
  | adt T αs τs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes,
        map_skel_substLifetimes ρ ih]
  | cons T n ts υs _ ihυ =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes,
        map_skel_substLifetimes ρ ihυ, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.substLifetimes,
        map_skel_substLifetimes ρ ihs, ih]

/-- A renaming fixing the free lifetimes of a view keeps its skeleton: it only renames the
    lifetimes of its layout annotations. -/
theorem BC.Value.skel_substLifetimes_of_fix {ρ : Lifetime → Lifetime} {τ : BC.Value}
    (h : ∀ a ∈ τ.lifetimes, ρ a = a) :
    BC.Value.skel (τ.substLifetimes ρ) = BC.Value.skel τ := by
  rw [BC.Value.skel_substLifetimes]
  exact BorrowCheck.BC.Value.substLifetimes_eq_self
    (fun a ha => h a (BC.Value.allLifetimes_skel τ ▸ ha))

/-- Views with the same skeleton have the same symbols. -/
theorem BC.Value.symbols_eq_of_skel {τ τ' : BC.Value}
    (h : BC.Value.skel τ' = BC.Value.skel τ) : τ'.symbols = τ.symbols := by
  rw [← BC.Value.symbols_skel τ', h, BC.Value.symbols_skel]

/-- Views with the same skeleton have the same free lifetimes. -/
theorem BC.Value.lifetimes_eq_of_skel {τ τ' : BC.Value}
    (h : BC.Value.skel τ' = BC.Value.skel τ) : τ'.lifetimes = τ.lifetimes := by
  rw [← BC.Value.lifetimes_skel τ', h, BC.Value.lifetimes_skel]

end BorrowCheck.LLBCA

end
