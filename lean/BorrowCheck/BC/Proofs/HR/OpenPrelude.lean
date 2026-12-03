/-
  BorrowCheck.BC.Proofs.HR.OpenPrelude — lemmas about lifetime maps, shifting
  and bound lifetimes, kept upstream of `BC.Proofs.Variance`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-- Mapping the free part of a lifetime commutes with shifting its bound part. -/
theorem LftVar.mapFree_map_shift (g : Option Lifetime → Option Lifetime) (c : Nat)
    (a : Option LftVar) :
    LftVar.mapFree g (a.map (LftVar.shift c)) = (LftVar.mapFree g a).map (LftVar.shift c) := by
  rcases a with _ | (a | ⟨d, i⟩)
  · exact (LftVar.map_shift_ofOpt c _).symm
  · exact (LftVar.map_shift_ofOpt c _).symm
  · by_cases h : c ≤ d
    · simp [LftVar.shift, h, LftVar.mapFree]
    · simp [LftVar.shift, h, LftVar.mapFree]

/-- A lifetime map commutes with shifting. -/
theorem Ty.mapOptLifetimes_shiftLft (g : Option Lifetime → Option Lifetime)
    (τ : Ty) : ∀ c, (τ.shiftLft c).mapOptLifetimes g =
      (τ.mapOptLifetimes g).shiftLft c := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).mapOptLifetimes g =
      (τ.mapOptLifetimes g).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Ty.shiftLft c)).map (Ty.mapOptLifetimes g) =
      (τs.map (Ty.mapOptLifetimes g)).map (Ty.shiftLft c))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ c, (υs.map (Ty.shiftLft c)).map
                            (Ty.mapOptLifetimes g) =
      (υs.map (Ty.mapOptLifetimes g)).map (Ty.shiftLft c))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ c, (υs.map (Ty.shiftLft c)).map
                              (Ty.mapOptLifetimes g) =
      (υs.map (Ty.mapOptLifetimes g)).map (Ty.shiftLft c))
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp only [Ty.shiftLft, Ty.mapOptLifetimes]
  case tuple =>
    intro τs ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ihp, ihq, LftVar.mapFree_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ih, LftVar.mapFree_map_shift]
  case box =>
    intro τ ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ih]
  case bot =>
    intro τ ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ihp, ihf, LftVar.mapFree_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ihp, ihq, ihf,
      LftVar.mapFree_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ih, List.map_map,
      Function.comp_def, LftVar.mapFree_map_shift]
  case cons =>
    intro T n τs υs ihτ ihυ c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ihτ, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ihs, ih, LftVarConstraint.shift,
      LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Ty.shiftLft, Ty.mapOptLifetimes, ih₀, ih₁]
  case variants =>
    intro T τs V ih ihV c
    rw [Ty.shiftLft_variants, Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants,
      Ty.shiftLft_variants, ih c, Variants.map_optMap_comm fun υs hυs => ihV υs hυs c]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

theorem Ty.WellFormedL.cons_transport {D : DeclCtx} {δ : TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List Ty} (hD : D.WellFormed)
    (hw : (Ty.cons T n ts vs).WellFormedL D δ)
    (hc : (Ty.cons T n ts vs).Closed)
    (hh : List.Forall₂ (Compat D) ts ts')
    (hv : List.Forall₂ (Compat D) vs vs') :
    (Ty.cons T n ts' vs').WellFormedL D δ := by
  obtain ⟨hargs, ⟨T_d, hd, ht, hn, hlen, hfields⟩, hvalues⟩ :=
    Ty.WellFormedL.cons_iff.mp hw
  have hcts : ∀ t ∈ ts, t.Closed := Tys.LC_iff.mp hc.1
  have hcvs : ∀ t ∈ vs, t.Closed := Tys.LC_iff.mp hc.2
  have hargs' : ∀ t ∈ ts', t.WellFormedLayout D δ := by
    intro t hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ts.length := by simpa only [hh.length_eq] using hi
    exact ((hh.get hi' hi).wellFormedLayout_iff hD).mp
      ((hargs _ (List.getElem_mem hi')).toLayout (hcts _ (List.getElem_mem hi')))
  have hlen' : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length =
      vs'.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hlen.trans hv.length_eq
  apply Ty.WellFormedL.cons_iff.mpr
  refine ⟨fun t ht => (hargs' t ht).toL, ⟨T_d, hd, ht.trans hh.length_eq, hn, hlen', ?_⟩, ?_⟩
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [hv.length_eq] using hi'
    have hif : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := by omega
    have ht := TypeDecl.fieldTypes_compat_of_args hD hd ht hh.length_eq
      (fun t ht => (hargs t ht).toLayout (hcts t ht)) hargs'
      (fun j hj => hh.get hj (by rw [← hh.length_eq]; exact hj)) i hif hi
    exact ht.symm.trans ((hfields i hif hiv).trans (hv.get hiv hi'))
  · intro v hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have hi₀ : i < vs.length := by simpa only [hv.length_eq] using hi
    exact (Compat.wellFormedL_iff hD (hv.get hi₀ hi) (hcvs _ (List.getElem_mem hi₀))).mp
      (hvalues _ (List.getElem_mem hi₀))

/-- A lifetime map preserves compatibility, for closed types (compatibility only
    relates free lifetimes). -/
theorem Ty.compat_mapOptLifetimesRec {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Ty}
    (hw : τ.WellFormedL D δ) (hc : τ.Closed) (hc' : (τ.mapOptLifetimes σ).Closed) :
    Compat D τ (τ.mapOptLifetimes σ) :=
  Compat.ofShapeRec hw ((Ty.WellFormedL.mapOptLifetimes_iff hD τ σ hc).mpr hw) hc hc'
    (Ty.shape_mapOptLifetimes σ τ).symm

end BorrowCheck.BC

end
