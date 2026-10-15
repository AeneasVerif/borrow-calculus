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

/-- Lifetime maps do not change shapes. -/
theorem Value.shape_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).shape = τ.shape := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.shape]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, Value.shape, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.shape, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.shape, ihc]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.shape, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ihτ)
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.shape, ih₀]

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

theorem Value.WellFormedRec.cons_transport {D : DeclCtx} {δ : TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List Value} (hD : D.WellFormed)
    (hw : (Value.cons T n ts vs).WellFormedRec D δ)
    (hh : List.Forall₂ (Compat D) ts ts')
    (hv : List.Forall₂ (Compat D) vs vs') :
    (Value.cons T n ts' vs').WellFormedRec D δ := by
  obtain ⟨hargs, ⟨T_d, hd, ht, hn, hlen, hfields⟩, hvalues⟩ :=
    Value.WellFormedRec.cons_iff.mp hw
  have hargs' : ∀ t ∈ ts', t.WellFormedRec D δ := by
    intro t hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ts.length := by simpa only [hh.length_eq] using hi
    exact ((hh.get hi' hi).wellFormedRec_iff hD).mp (hargs _ (List.getElem_mem hi'))
  have hheader : (Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormedRec D δ :=
    Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht⟩, hargs⟩
  have hheader' : (Value.adt T (List.replicate T_d.lifetimes.length none) ts').WellFormedRec D δ :=
    Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht.trans hh.length_eq⟩, hargs'⟩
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
  apply Value.WellFormedRec.cons_iff.mpr
  refine ⟨hargs', ⟨T_d, hd, ht.trans hh.length_eq, hn, hlen', ?_⟩, ?_⟩
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [hv.length_eq] using hi'
    have hif : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := by omega
    have ht := TypeDecl.fieldTypes_compatRec hD hd hheader hheader' hshape i hif hi
    exact ht.symm.trans ((hfields i hif hiv).trans (hv.get hiv hi'))
  · intro v hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have hi₀ : i < vs.length := by simpa only [hv.length_eq] using hi
    exact (Compat.wellFormedRec_iff hD (hv.get hi₀ hi)).mp
      (hvalues _ (List.getElem_mem hi₀))

/-- A lifetime map preserves compatibility. -/
theorem Value.compat_mapOptLifetimesRec {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormedRec D δ) : Compat D τ (τ.mapOptLifetimes σ) := by
  induction τ using Value.induct with
  | lit l => exact .refl (by simp [Value.mapOptLifetimes])
  | symbolic s l => exact .refl (by simp [Value.mapOptLifetimes])
  | fnPtr m C ts t ihs ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro i hi
      simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi) (hw.1 _ (List.getElem_mem hi))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      have hw := Value.WellFormedRec.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      simp only [Value.mapOptLifetimes]
      exact (Compat.ifThenElse rfl h₀ (hw.1.symm.trans h₀)).trans
        (Compat.ifThenElse rfl (.refl rfl)
          (h₁.symm.trans (hw.1.symm.trans h₀))).symm
  | var a => exact .refl (by simp [Value.mapOptLifetimes])
  | tuple ts ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hpc, hp, hc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      simp only [Value.mapOptLifetimes]
      exact (Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih hw)
  | adt T αs ts ih =>
      have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
      simp only [Value.mapOptLifetimes]
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      obtain ⟨hargs, hfields, hvalues⟩ := Value.WellFormedRec.cons_iff.mp hw
      have hheader : List.Forall₂ (Compat D) ts (ts.map (Value.mapOptLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          iht _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
      have hv : List.Forall₂ (Compat D) vs (vs.map (Value.mapOptLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi) (hvalues _ (List.getElem_mem hi))
      have hw' := Value.WellFormedRec.cons_transport hD hw hheader hv
      have hshape : (Value.cons T n ts vs).shape =
          (Value.cons T n
            (ts.map (Value.mapOptLifetimes σ)) (vs.map (Value.mapOptLifetimes σ))).shape := by
        simp only [Value.shape]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          have hit : i < ts.length := by simpa only [List.length_map] using hi
          simpa only [List.getElem_map] using
            (iht _ (List.getElem_mem hit) (hargs _ (List.getElem_mem hit))).toShape
      simpa only [Value.mapOptLifetimes] using Compat.ofShapeRec hw hw' hshape
  | bot τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.bot rfl (ih hw)).trans (Compat.bot rfl (.refl rfl)).symm

end BorrowCheck.BC

end
