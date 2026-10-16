/-
  BorrowCheck.BC.Proofs.HR.OpenPrelude — the lemmas about lifetime maps, shifting
  and bound lifetimes that `HR/Open.lean` needs, kept upstream of
  `BC.Proofs.Variance` so that the variance-soundness proof can open
  function-pointer binders (`subtypeBlock_openK`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-- Only a bound lifetime itself or a dead lifetime is below a bound lifetime. -/
theorem LftLe.bound_right {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) :
    ∀ {b : BoundLft}, β = some (.bound b) → α = some (.bound b) ∨ LftDead Γ α := by
  induction h with
  | refl heq => exact fun hb => .inl (heq.trans hb)
  | assum => exact fun hb => by cases hb
  | trans _ _ ih₁ ih₂ =>
      intro b hb
      rcases ih₂ hb with hmid | hdead
      · exact ih₁ hmid
      · rename_i h₁ _
        exact .inr (hdead.leDead h₁)
  | deadLe hd => exact fun _ => .inr hd

/-- A bound lifetime is only below itself. -/
theorem LftLe.bound_left {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) :
    ∀ {b : BoundLft}, α = some (.bound b) → β = some (.bound b) := by
  induction h with
  | refl heq => exact fun hb => heq ▸ hb
  | assum => exact fun hb => by cases hb
  | trans _ _ ih₁ ih₂ => exact fun hb => ih₂ (ih₁ hb)
  | deadLe hd =>
      intro b hb
      subst hb
      cases hd

/-- Shifting does not change a lifetime without bound part. -/
@[simp] theorem LftVar.ofOpt_map_shift (c : Nat) (a : Option Lifetime) :
    (LftVar.ofOpt a).map (LftVar.shift c) = LftVar.ofOpt a := by
  rcases a with _ | a
  · rfl
  · rfl

/-- Mapping the free part of a lifetime commutes with shifting its bound part. -/
theorem LftVar.mapFree_map_shift (g : Option Lifetime → Option Lifetime) (c : Nat)
    (a : Option LftVar) :
    LftVar.mapFree g (a.map (LftVar.shift c)) = (LftVar.mapFree g a).map (LftVar.shift c) := by
  rcases a with _ | (a | ⟨d, i⟩)
  · exact (LftVar.ofOpt_map_shift c _).symm
  · exact (LftVar.ofOpt_map_shift c _).symm
  · by_cases h : c ≤ d
    · simp [LftVar.shift, h, LftVar.mapFree]
    · simp [LftVar.shift, h, LftVar.mapFree]

/-- A lifetime map commutes with shifting. -/
theorem Value.mapOptLifetimes_shiftLft (g : Option Lifetime → Option Lifetime)
    (τ : Value) : ∀ c, (τ.shiftLft c).mapOptLifetimes g =
      (τ.mapOptLifetimes g).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).mapOptLifetimes g =
      (τ.mapOptLifetimes g).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Value.shiftLft c)).map (Value.mapOptLifetimes g) =
      (τs.map (Value.mapOptLifetimes g)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp only [Value.shiftLft, Value.mapOptLifetimes]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihp, ihq, LftVar.mapFree_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih, LftVar.mapFree_map_shift]
  case box =>
    intro τ ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih]
  case bot =>
    intro τ ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihp, ihf, LftVar.mapFree_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihp, ihq, ihf,
      LftVar.mapFree_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih, List.map_map,
      Function.comp_def, LftVar.mapFree_map_shift]
  case cons =>
    intro T n τs υs ihτ ihυ c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihτ, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihs, ih, LftVarConstraint.shift,
      LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih₀, ih₁]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]

theorem Value.WellFormedL.cons_transport {D : DeclCtx} {δ : TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List Value} (hD : D.WellFormed)
    (hw : (Value.cons T n ts vs).WellFormedL D δ)
    (hh : List.Forall₂ (Compat D) ts ts')
    (hv : List.Forall₂ (Compat D) vs vs') :
    (Value.cons T n ts' vs').WellFormedL D δ := by
  obtain ⟨hargs, ⟨T_d, hd, ht, hn, hlen, hfields⟩, hvalues⟩ :=
    Value.WellFormedL.cons_iff.mp hw
  have hargs' : ∀ t ∈ ts', t.WellFormedL D δ := by
    intro t hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ts.length := by simpa only [hh.length_eq] using hi
    exact ((hh.get hi' hi).wellFormedL_iff hD).mp (hargs _ (List.getElem_mem hi'))
  have hheader : (Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormedL D δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht⟩, hargs⟩
  have hheader' : (Value.adt T (List.replicate T_d.lifetimes.length none) ts').WellFormedL D δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht.trans hh.length_eq⟩, hargs'⟩
  have hshape : ts.map Value.shape = ts'.map Value.shape := by
    apply List.ext_getElem
    · simpa only [List.length_map] using hh.length_eq
    · intro i hi hi'
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hh.get (by simpa only [List.length_map] using hi)
          (by simpa only [List.length_map] using hi')).toShape
  have hlen' : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length =
      vs'.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hlen.trans hv.length_eq
  apply Value.WellFormedL.cons_iff.mpr
  refine ⟨hargs', ⟨T_d, hd, ht.trans hh.length_eq, hn, hlen', ?_⟩, ?_⟩
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [hv.length_eq] using hi'
    have hif : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := by omega
    have ht := TypeDecl.fieldTypes_compatRec hD hd hheader hheader' hshape i hif hi
    exact ht.symm.trans ((hfields i hif hiv).trans (hv.get hiv hi'))
  · intro v hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have hi₀ : i < vs.length := by simpa only [hv.length_eq] using hi
    exact (Compat.wellFormedL_iff hD (hv.get hi₀ hi)).mp
      (hvalues _ (List.getElem_mem hi₀))

/-- A lifetime map preserves compatibility. -/
theorem Value.compat_mapOptLifetimesRec {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormedL D δ) : Compat D τ (τ.mapOptLifetimes σ) :=
  Compat.ofShapeRec hw ((Value.WellFormedL.mapOptLifetimes_iff hD τ σ).mpr hw)
    (Value.shape_mapOptLifetimes σ τ).symm

end BorrowCheck.BC

end
