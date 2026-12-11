module

public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem compat_view {D : BC.DeclCtx} {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h


private theorem weak_future {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ t : BC.Ty} {ts : List BC.Ty}
    (hτ : τ.WellFormed D Δ.toBC)
    (hs : ∀ u ∈ ts, u.WellFormed D Δ.toBC ∧ BC.Compat D τ u)
    (ht : t ∈ τ :: ts) : t.WellFormed D Δ.toBC ∧ BC.Compat D (latestFuture τ ts) t := by
  have hlast := (weak_latestFuture hτ.toL (fun u hu => ⟨(hs u hu).1.toL, (hs u hu).2⟩)).2
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨hτ, hlast.symm⟩
  · exact ⟨(hs t ht).1, hlast.symm.trans (hs t ht).2⟩

private theorem weak_adt_fold {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {Td : BC.TypeDecl} {tag : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {αs : List (Option Lifetime)}
    {ts : List BC.Ty} {vs : List Value}
    (h : (Value.adt T tag cons αs? ts vs ηs ζ φ).WeakWellFormed D Δ)
    (hd : D.HasTypeDecl T Td) (ha : αs.length = Td.lifetimes.length) :
    BC.Compat D (Value.adt T tag cons αs? ts vs ηs ζ φ).toBC (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  have hbc := h.toBC
  have hcl := h.toBC_closed
  obtain ⟨⟨Td', hd', hshape, hα, ht, hn, hfields⟩, hvs, hargs⟩ := h
  cases hd'.unique hd
  have hfoldCl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).Closed := by
    refine ⟨fun α hα => ?_, BC.Tys.LC_iff.mpr fun τ hτ => (hargs τ hτ).closed⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    exact BC.LftVar.closedIn_ofOpt [] a
  apply BC.Compat.ofShapeRec hbc
    (BC.Ty.WellFormedL.adt_iff.mpr
      ⟨⟨Td, hd, by simpa only [List.length_map] using ha.symm, ht.symm⟩,
        (fun _x _hx => (hargs _x _hx).toL)⟩) hcl hfoldCl
  cases cons with
  | false =>
      cases αs? with
      | none => cases hshape.mpr rfl
      | some p =>
          obtain ⟨_, _⟩ := p
          simp only [Value.toBC, BC.Ty.shape]
  | true => simp [Value.toBC, BC.Ty.shape]

/-- A set of variants whose actual variant `n` is compatible, field by field, with
    the fields of a weakly well-formed constructor view at shape-equal arguments, and
    whose other variants are compatible with the declared fields, is compatible with
    the folded ADT. -/
private theorem variants_target_compat {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs τs' : List BC.Ty}
    {V' : List (Option (List BC.Ty))} {μs : List BC.Ty} {vs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hh : (BC.Ty.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hh' : (BC.Ty.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs').WellFormedL D Δ)
    (hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape)
    (hcl : ∀ t ∈ τs, t.Closed) (hcl' : ∀ t ∈ τs', t.Closed)
    (hτlen' : τs'.length = T_d.typeVars.length) (hV' : V'.length = T_d.constructors.length)
    (hlk : BC.Variants.lookup V' n = some μs)
    (hlenf : vs.length = (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
    (hcompatf : ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length),
      CompatType D vs[k] (T_d.fieldTypes n T_d.emptyLftArgs τs)[k])
    (hlen : vs.length = μs.length)
    (hμ : ∀ k (hk : k < vs.length) (hk' : k < μs.length), BC.Compat D vs[k].toBC μs[k])
    (hlenm : ∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
      μs'.length = (T_d.ctor m).fields.length)
    (hcm : ∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
        BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l])
          μs'[l]) :
    BC.Compat D (.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs') (.variants T τs' V') := by
  refine (BC.Compat.variantsAdt rfl rfl hd (by simp [BC.TypeDecl.emptyLftArgs]) rfl hτlen'
    (fun _ _ => .refl) hV' rfl (fun m υs hm => ?_)
    (fun m υs hm k hk hk' => ?_)).symm
  · by_cases hmn : m = n
    · subst hmn
      rw [hlk] at hm
      cases hm
      rw [← hlen, hlenf, BC.TypeDecl.length_fieldTypes]
    · exact hlenm m υs ⟨hmn, hm⟩
  · by_cases hmn : m = n
    · subst hmn
      rw [hlk] at hm
      cases hm
      have hkv : k < vs.length := by omega
      have hkf : k < (T_d.fieldTypes m T_d.emptyLftArgs τs).length := by
        rw [BC.TypeDecl.length_fieldTypes]; exact hk'
      have hkf' : k < (T_d.fieldTypes m T_d.emptyLftArgs τs').length := by
        rw [BC.TypeDecl.length_fieldTypes]; exact hk'
      have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hh hh' hshapes hcl hcl' k hkf hkf'
      simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] at hfield
      have hc := (hμ k hkv hk).symm.trans (compat_view (hcompatf k hkv hkf))
      simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] at hc
      exact hc.trans hfield
    · exact (hcm m υs ⟨hmn, hm⟩ k hk hk').symm

theorem SharedSubtypeVT.toBC_compat_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : BC.Compat D v.toBC τ := by
  induction h with
  | lit hv ht hs =>
      subst hv; subst ht
      exact (Value.literal_toBC_compat D _ _).trans (hs.toCompatRec hD (by simp))
  | fnPtr hv _ hs =>
      subst hv
      obtain ⟨-, -, -, -, -, -, hc₀, hw₀⟩ := hw
      simp only [Value.toBC]
      exact hc₀.symm.trans (hs.toCompatRec hD hw₀.toL)
  | symbolicElim hv ht hs ih =>
      rename_i Γ source target s vis lv lt
      subst hv; subst ht
      have hc := ih trivial
      simp only [Value.toBC] at hc ⊢
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true =>
          simp only [Value.toBC]
          exact .symbolic rfl hc
  | symbolicSubtype hv ht hs ih =>
      rename_i Γ source target s vis lv lt
      subst hv; subst ht
      have hc := ih trivial
      simp only [Value.toBC] at hc ⊢
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hc.trans (BC.Compat.symbolic rfl (.refl)).symm
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.symbolic rfl hc).trans
            (BC.Compat.symbolic rfl (.refl)).symm
  | ifThenElseTrue hv ht hi hpin ih =>
      subst hv; subst ht
      have hc := ih hw.1
      have hcOther := hw.2.2.2.1.symm.trans (hpin.toCompatRec hD hw.2.2.2.2.toL)
      have hwo := (hpin.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      apply BC.Compat.ofShapeRec hw.toBC
        (BC.Ty.WellFormedL.ifThenElse_iff.mpr
          ⟨hc.symm.trans (hw.2.2.1.trans hcOther),
            (hc.wellFormedL_iff hD).mp hw.1.toBC, hwo⟩) hw.toBC_closed
        ⟨(BC.Compat.closed_iff hD hc).mp hw.1.toBC_closed,
          (BC.Compat.closed_iff hD hcOther).mp hw.2.1.closed⟩
      simpa only [Value.toBC, if_true, BC.Ty.shape] using hc.toShape
  | ifThenElseFalse hv ht hpin hi ih =>
      subst hv; subst ht
      have hc := ih hw.1
      have hcOther := hw.2.2.2.1.symm.trans (hpin.toCompatRec hD hw.2.2.2.2.toL)
      have hwo := (hpin.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      apply BC.Compat.ofShapeRec hw.toBC
        (BC.Ty.WellFormedL.ifThenElse_iff.mpr
          ⟨hcOther.symm.trans (hw.2.2.1.symm.trans hc), hwo,
            (hc.wellFormedL_iff hD).mp hw.1.toBC⟩) hw.toBC_closed
        ⟨(BC.Compat.closed_iff hD hcOther).mp hw.2.1.closed,
          (BC.Compat.closed_iff hD hc).mp hw.1.toBC_closed⟩
      simpa only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.shape] using hcOther.toShape
  | var hv ht hc =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .refl
  | tuple hv ht hlen hs ih =>
      rename_i Γ v τ vs ts
      subst hv; subst ht
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hiv (hw.get (List.getElem?_eq_getElem hiv))
  | mutBorrow hv ht hl hp hs ih =>
      subst hv; subst ht
      obtain ⟨hcv, hwv, hwp, hpin, hwpin⟩ := hw
      have hwview := (hp.wellFormedL_iff hD).mpr hwpin.toL
      have hcp := hpin.trans (hp.toCompatRec hD hwview).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp (ih hwv)
  | cyclicMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | pinnedMutBorrow hv ht hl hp hs ih =>
      subst hv; subst ht
      obtain ⟨-, hcv, hwv, -, -, hcp, hwp₀⟩ := hw
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcv.symm.trans (ih hwv))
  | deadMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw.deadMutBorrow_base
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | shrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.1.symm.trans (hs.toCompatRec hD hw.2.1.toL))
  | deadShrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      obtain ⟨-, hc₀, hw₀⟩ := hw.deadShrBorrow_base
      exact .shrBorrow rfl rfl (hc₀.symm.trans (hs.toCompatRec hD hw₀.toL))
  | mutLoan hv hl hm hs =>
      rename_i Γ v τ vis ℓ α₀ α β base view ts
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.1 hw.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Ty.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some α) rfl hc'
  | cyclicMutLoan hv hm hs =>
      rename_i Γ v τ vis ℓ A α β base view ts
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.1 hw.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Ty.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true => simpa only [Value.toBC] using BC.Compat.mutLoan (α := α) rfl hc'
  | virtualMutLoan hv hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.2.1 hw.2.2.2 hm
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl ((BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Ty.WellFormedL.mutLoan_iff.mpr ht.toL)))
  | fakeMutLoan hv ht hl hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .mutLoan rfl (BC.Compat.mutLoan rfl (ih hw).symm).symm
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      have hc := (weak_latestFuture hw.2.2.1.toL (fun _x _hx => ⟨(hw.2.2.2 _x _hx).1.toL, (hw.2.2.2 _x _hx).2⟩)).2
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl (hc.symm.trans ((compat_view hw.2.1).symm.trans (ih hw.1)))
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .mutLoan rfl (ih hw)
  | shrLoan hv ht hs ih =>
      rename_i Γ v τ vis ℓ α β body target
      subst hv; subst ht
      have hc := (BC.Compat.shrLoan (α := β) rfl (ih hw).symm).symm
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true => simpa only [Value.toBC] using BC.Compat.shrLoan (α := α) rfl hc
  | box hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .box rfl rfl (ih hw)
  | botBot hv ht hc =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .bot rfl (BC.Compat.bot rfl hc.symm).symm
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .bot rfl ((compat_view hw.1).symm.trans (ih hw.2.1))
  | deadMutBorrowEnter hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact (compat_view hw.2.2.2.2.2.2.2.1).symm.trans (ih hw.2.2.2.2.2.2.2.2)
  | deadShrBorrowEnter hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact (compat_view hw.2.2.2.1).symm.trans (ih hw.2.2.2.2)
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      exact compat_view hc
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      exact compat_view hc
  | adt hv ht hd hα hlenτ hc hm hf hlen hs ih =>
      subst hv; subst ht
      exact (weak_adt_fold hw hd hα).trans (.adt rfl rfl rfl hlenτ hc)
  | @folded _ _ τ' θ₀ T n αs τs υs ηs ζ φ hv hne hs =>
      subst hv
      -- the shared core of a hidden or anchored fold is its pinned initial header `θ₀`
      have hcore := Value.WeakWellFormed.sharedCore_compat hw
      have hsc : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).sharedCore D = θ₀ := by
        cases ηs with
        | cons η ηs => exact Value.sharedCore_adt_hidden _ _ _ _ _ _ _ _ _ _ _
        | nil =>
            cases ζ with
            | some ζ => exact Value.sharedCore_adt_anchor _ _ _ _ _ _ _ _ _
            | none => exact absurd rfl (hne.resolve_left (fun h => h rfl))
      rw [hsc] at hcore
      obtain ⟨⟨Td, hd, -, ha, -⟩, -, -⟩ := hw
      have hθ := (ha αs θ₀ rfl).2.2.1
      exact hcore.symm.trans (hs.toCompatRec hD hθ.toL hθ.closed)
  | cons hv ht hlenτ hc hlen hs ih =>
      subst hv; subst ht
      rename_i Γ T n cons αs ts ts' vs fs φ
      have hwhole := hw
      obtain ⟨⟨Td, hd, hshape, ha, ht, hm, -, hf⟩, hvs, hh⟩ := hw
      have hα : ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).length =
          Td.lifetimes.length := by
        cases αs with
        | none => simp
        | some p =>
            obtain ⟨as, θ⟩ := p
            exact (ha as θ rfl).1
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      refine (weak_adt_fold hwhole hd ?_).trans (BC.Compat.symm (.consAdtOld rfl rfl hd ?_
        hlenτ.symm (fun j hj => (hc j (by omega)).symm) hm rfl (hlen.symm.trans hlenf) ?_ ht))
      · simpa using hα
      · simpa using hα
      intro i hi
      have hiv : i < _ := lt_of_lt_of_eq hi hlen.symm
      exact (ih i hiv (hvs.get (List.getElem?_eq_getElem hiv))).symm.trans
        (compat_view (hfields i hiv (lt_of_lt_of_eq hiv hlenf)))
  | variants hv ht hd hlenτ hc hV' hlk hlen hs hσ hlenm hcm ih =>
      rename_i Γ T T_d n τs τs' vs V V' μs σ
      subst hv; subst ht; subst hσ
      have hwL := hw.toBC
      obtain ⟨-, ⟨Td, hd₀, -, hVwf, hf⟩, hvs⟩ := hw
      obtain rfl := hd.unique hd₀
      obtain ⟨hlenf, hcompatf⟩ := hf _ rfl
      obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
      obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
      obtain rfl := hd.unique hd'
      have hargs' : ∀ t ∈ τs', BC.Ty.WellFormed D Δ.toBC t := by
        intro t hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hc i (by omega)).wf_fwd hD (hVwf.variants_inv.1 _ (List.getElem_mem (by omega)))
      have hh' : (BC.Ty.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs').WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, by simp [BC.TypeDecl.emptyLftArgs], by omega⟩, fun t h => (hargs' t h).toL⟩
      have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
        apply List.ext_getElem
        · simpa only [List.length_map] using hlenτ
        · intro j hj hj'
          simpa only [List.getElem_map] using (hc j (by simpa using hj)).toShape
      simp only [Value.toBC] at hwL ⊢
      exact (BC.Compat.variants_fold hwL hd).trans ((BC.Compat.adt rfl rfl rfl hlenτ hc).trans
        (variants_target_compat hD hd hh hh' hshapes hcl (fun t h => (hargs' t h).closed)
          (by omega) hV' hlk hlenf hcompatf hlen
          (fun k hk _ => ih k hk (hvs.get (List.getElem?_eq_getElem hk))) hlenm hcm))
  | consVariants hv ht hd hlenτ hc hV' hlk hlen hs hσ hlenm hcm ih =>
      rename_i Γ T T_d n cons αs ts ts' vs V' μs σ φ
      subst hv; subst ht; subst hσ
      have hwhole := hw
      obtain ⟨⟨Td, hd₀, hshape, ha, htl, -, -, hf⟩, hvs, hargs⟩ := hw
      obtain rfl := hd.unique hd₀
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      have hargs' : ∀ t ∈ ts', BC.Ty.WellFormed D Δ.toBC t := by
        intro t hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hc i (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
      have hα : ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)).length =
          T_d.lifetimes.length := by
        cases αs with
        | none => simp
        | some hdr => exact (ha hdr.1 hdr.2 rfl).1
      have hh : (BC.Ty.adt T (((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)).map
          BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, by simpa using hα.symm, htl.symm⟩, fun t h => (hargs t h).toL⟩
      have hh' : (BC.Ty.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) ts').WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, by simp [BC.TypeDecl.emptyLftArgs], by omega⟩, fun t h => (hargs' t h).toL⟩
      have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
        apply List.ext_getElem
        · simpa only [List.length_map] using hlenτ
        · intro j hj hj'
          simpa only [List.getElem_map] using (hc j (by simpa using hj)).toShape
      have hcl : ∀ t ∈ ts, t.Closed := fun t h => (hargs t h).closed
      have hcl' : ∀ t ∈ ts', t.Closed := fun t h => (hargs' t h).closed
      have hμ : ∀ k (hk : k < vs.length) (hk' : k < μs.length), BC.Compat D vs[k].toBC μs[k] :=
        fun k hk _ => ih k hk (hvs.get (List.getElem?_eq_getElem hk))
      refine (weak_adt_fold hwhole hd (αs := T_d.emptyLftArgs)
        (by simp [BC.TypeDecl.emptyLftArgs])).trans
        ((BC.Compat.adt rfl rfl rfl hlenτ hc).trans ?_)
      refine (BC.Compat.variantsAdt rfl rfl hd (by simp [BC.TypeDecl.emptyLftArgs]) rfl
        (by omega) (fun _ _ => .refl) hV' rfl (fun m υs hm => ?_)
        (fun m υs hm k hk hk' => ?_)).symm
      · by_cases hmn : m = n
        · subst hmn
          rw [hlk] at hm
          cases hm
          rw [← hlen, hlenf, BC.TypeDecl.length_fieldTypes]
        · exact hlenm m υs ⟨hmn, hm⟩
      · by_cases hmn : m = n
        · subst hmn
          rw [hlk] at hm
          cases hm
          have hkv : k < vs.length := by omega
          have hkf : k < (T_d.fieldTypes m ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none))
              ts).length := by
            rw [BC.TypeDecl.length_fieldTypes]; exact hk'
          have hkf' : k < (T_d.fieldTypes m T_d.emptyLftArgs ts').length := by
            rw [BC.TypeDecl.length_fieldTypes]; exact hk'
          have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hh hh' hshapes hcl hcl' k hkf hkf'
          simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] at hfield
          have hc' := (hμ k hkv hk).symm.trans (compat_view (hfields k hkv hkf))
          simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] at hc'
          exact hc'.trans hfield
        · exact (hcm m υs ⟨hmn, hm⟩ k hk hk').symm
  | variantsAdt hv ht hd hα hlenτ hc hm hσ hlen hs ih =>
      subst hv; subst ht
      have hwL := hw.toBC
      obtain ⟨-, ⟨Td, hd₀, -, -, -⟩, -⟩ := hw
      obtain rfl := hd.unique hd₀
      simp only [Value.toBC] at hwL ⊢
      exact (BC.Compat.variants_fold hwL hd).trans
        (BC.Compat.adt rfl rfl (by simp [BC.TypeDecl.emptyLftArgs, hα]) hlenτ hc)
  | variantsCons hv ht hlenτ hc hlen hs ih =>
      rename_i Γ T n τs τs' V vs μs
      subst hv; subst ht
      have hwL := hw.toBC
      obtain ⟨-, ⟨T_d, hd, hm, hVwf, hf⟩, hvs⟩ := hw
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
      obtain rfl := hd.unique hd'
      simp only [Value.toBC] at hwL ⊢
      refine (BC.Compat.variants_fold hwL hd).trans (BC.Compat.symm (.consAdt rfl rfl hd
        (by simp [BC.TypeDecl.emptyLftArgs]) hlenτ.symm (by omega)
        (fun j hj => (hc j (by omega)).symm) hm rfl ?_ ?_))
      · rw [← hlen, hlenf, BC.TypeDecl.length_fieldTypes]
      · intro k hk
        have hkv : k < vs.length := by omega
        have hkf : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by omega
        have hc' := (ih k hkv (hvs.get (List.getElem?_eq_getElem hkv))).symm.trans
          (compat_view (hfields k hkv hkf))
        simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] using hc'
  | bot ht hc =>
      subst ht
      exact (BC.Compat.bot rfl (compat_view hc).symm).symm
  | shrLoanLeft hv hs ih =>
      rename_i Γ v τ vis ℓ α body
      subst hv
      cases vis with
      | false => simpa only [Value.toBC] using ih hw
      | true => simpa only [Value.toBC] using BC.Compat.shrLoan (α := α) rfl (ih hw)
  | mutLoanRight ht hs ih =>
      subst ht
      exact (BC.Compat.mutLoan rfl (ih hw).symm).symm
  | shrLoanRight ht hs ih =>
      subst ht
      exact (BC.Compat.shrLoan rfl (ih hw).symm).symm
  | resBorrow hv hle hge hm hc hs =>
      rename_i Γ v τ p f₀ f f' view ts res ℓ α₀ α β₀ α' β β'
      subst hv
      obtain ⟨hpf, hp, hwf, hfpin, hwfpin, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hbase := (weak_latestFuture hp.toL (fun _x _hx => ⟨(hts _x _hx).1.toL, (hts _x _hx).2⟩)).2
      have hwf' := (hc.wellFormedL_iff hD).mpr hwfpin.toL
      have hf := hfpin.trans (hc.toCompatRec hD hwf').symm
      have hfv := (hbase.symm.trans hpf).trans hf
      have hviewf := hlatest.symm.trans hfv
      have hwr : (BC.Ty.resBorrow α' view β' f').WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.resBorrow_iff.mpr ⟨hviewf, hview.toL, hwf'⟩
      cases res with
      | false =>
          simp only [Value.toBC]
          exact (BC.Compat.mutBorrow rfl rfl hf hlatest).trans
            ((BC.Compat.resBorrow rfl (.refl)).symm.trans (hs.toCompatRec hD hwr))
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.resBorrow (α := some _) rfl
            (.mutBorrow rfl rfl hf hlatest)).trans
            ((BC.Compat.resBorrow rfl (.refl)).symm.trans (hs.toCompatRec hD hwr))
  | cyclicResBorrow hv ht hge hm hc hs =>
      subst hv; subst ht
      obtain ⟨hfp, hwf, hfpin, hwfpin, hp, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hf := hfpin.trans (hc.toCompatRec hD ((hc.wellFormedL_iff hD).mpr hwfpin.toL)).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hf (hlatest.trans (hs.toCompatRec hD hview.toL))
  | activatedResBorrow hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact (BC.Compat.resBorrow rfl ((compat_view hw.2.2).symm.trans (ih hw.2.1))).trans
        (BC.Compat.resBorrow rfl (.refl)).symm
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .resBorrow rfl ((compat_view hw.2.2).symm.trans (ih hw.2.1))
  | resBorrowRight ht hs ih =>
      subst ht
      exact (ih hw).trans (BC.Compat.resBorrow rfl (.refl)).symm
  | resLoan hv hl hβ hp hs hm hsub ih =>
      rename_i Γ v τ vc outp outc f view ts res vis ℓ α₀ β₀ α α' β β'
      subst hv
      obtain ⟨hwc, hcp, hpf, hwp, hwf, hts⟩ := hw
      have hcur := ih hwc
      obtain ⟨hwview, hlatest⟩ := weak_future hwf hts hm
      have hbase := (weak_latestFuture hwf.toL (fun _x _hx => ⟨(hts _x _hx).1.toL, (hts _x _hx).2⟩)).2
      have hcf := (compat_view hcp).trans hpf
      have hcv := hcf.trans (hbase.trans hlatest)
      have hpc' := hp.symm.trans ((compat_view hcp).symm.trans hcur)
      have hcf' := hcur.symm.trans hcv
      have hwr : (BC.Ty.resLoan α' outp outc β' view).WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.resLoan_iff.mpr
        ⟨hpc', hpc'.trans hcf', (hp.wellFormedL_iff hD).mp hwp.toL,
          (hcur.wellFormedL_iff hD).mp hwc.toBC, hwview.toL⟩
      have htarget := (BC.Compat.resLoan rfl hpc' hcf' hcur.symm).symm.trans
        (hsub.toCompatRec hD hwr)
      cases res with
      | false =>
          cases vis with
          | false =>
              simpa only [Value.toBC] using (hbase.symm.trans hcf.symm).trans htarget
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl ((hbase.symm.trans hcf.symm).trans htarget)
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl (compat_view hcp).symm (hcf.trans hbase) htarget
  | @cyclicResLoan Γ v vc τ base view ts vis ℓ A β₀ β β' hv hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.1 hw.2.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Ty.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some β) rfl hc'
  | activatedResLoan hv ht hd hp hs hbody ih =>
      subst hv; subst ht
      obtain ⟨hmeta, hwv, hview⟩ := hw
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hmeta.toL
      have hcur := hs.toCompatRec hD hwc
      have hbody := (compat_view hview).symm.trans (ih hwv)
      have hfuture := hbody.mutLoan_left.symm.mutLoan_left.symm
      have hpc' := hp.symm.trans (hpc.trans hcur)
      have hcf' := hcur.symm.trans ((hpc.symm.trans hpf).trans hfuture)
      simp only [Value.toBC]
      exact (BC.Compat.resLoan rfl hpc (hpc.symm.trans hpf) hcur).trans
        (BC.Compat.resLoan rfl hpc' hcf' (.refl)).symm
  | activatedResLoanSkip hv hs ih =>
      subst hv
      obtain ⟨hmeta, hwv, hview⟩ := hw
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hmeta.toL
      have hcf := hpc.symm.trans hpf
      simp only [Value.toBC]
      exact .resLoan rfl hpc hcf
        ((BC.Compat.mutLoan rfl hcf.symm).symm.trans
          ((compat_view hview).symm.trans (ih hwv)))
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      subst ht
      exact (ih hw).trans
        (BC.Compat.resLoan rfl hpc hcf (BC.Compat.mutLoan rfl hcf.symm).symm).symm

/-- The view chosen by `SharedSubtypeVT` from a weakly well-formed value is well formed:
    it is compatible with the (closed, well-formed) BC image of the value
    (`toBC_compat_weak`), and compatibility preserves closedness. -/
theorem SharedSubtypeVT.wellFormed_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : τ.WellFormed D Δ.toBC :=
  (h.toBC_compat_weak hD hw).wf_fwd hD hw.toBCWF

/-- The shared core of a weakly well-formed value is well formed. -/
theorem Value.WeakWellFormed.sharedCore_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) (hD : D.WellFormed) : (v.sharedCore D).WellFormed D Δ.toBC :=
  h.sharedCore_compat.wf_bwd hD h.toBCWF

end BorrowCheck.LLBCA

end
