module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA

open private bcCopy_wf_shape from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

private theorem compat_view {D : BC.DeclCtx} {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h

private theorem adt_toBC_shape {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {ts : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n cons αs ts vs ηs ζ φ).toBC.shape = .adt T (ts.map BC.Ty.shape) := by
  cases cons with
  | true => simp only [Value.toBC, BC.Ty.shape]
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨as, θ⟩ := hdr
          simp only [Value.toBC, BC.Ty.shape]

theorem SharedSubtypeVT.compatible_from_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {v : Value} {w : LLBC.Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γwf)
    (hw : v.WeakWellFormed D Δ) (hs : SharedSubtypeVT D Δ Γ v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨μ, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨μ, hl, hc.trans (Call.compat_layout hD hw.toBC.arityOk (hs.toBC_compat_weak hD hw))⟩

/-- The BC view of a weakly well-formed ADT value is compatible with the
    folded type at its type arguments and empty lifetime arguments. -/
private theorem adt_view_compat_header {D : BC.DeclCtx} {T : String} {T_d : BC.TypeDecl}
    {n : Nat} {c : Bool} {αs? : Option LLBCA.AdtHeader} {τs : List BC.Ty}
    {vs : List Value}
    (hd : D.HasTypeDecl T T_d) (hshape : c = true ↔ αs? = none)
    (hα : ∀ αs θ, αs? = some (αs, θ) → αs.length = T_d.lifetimes.length)
    (hn : n < T_d.constructors.length) (harity : τs.length = T_d.typeVars.length)
    (hf : ∀ τf, T_d.fieldTypes n
        ((αs?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs = τf →
      vs.length = τf.length ∧
        ∀ k (hk : k < vs.length) (hk' : k < τf.length), CompatType D vs[k] τf[k]) :
    BC.Compat D (Value.adt T n c αs? τs vs ηs ζ φ).toBC
      (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) := by
  cases c with
  | false =>
      cases αs? with
      | none => exact absurd (hshape.mpr rfl) (by simp)
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          simp only [Value.toBC]
          rw [coe_list_ofOpt]
          exact .adt rfl rfl (by rw [hα αs θ₀ rfl, List.length_replicate]) rfl
            (fun j hj => .refl)
  | true =>
      obtain rfl := hshape.mp rfl
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      simp only [Option.map_none, Option.getD_none] at hlenf hfields
      simp only [Value.toBC]
      exact .consAdtOld rfl rfl hd List.length_replicate rfl (fun j hj => .refl) hn rfl
        (by simpa only [List.length_map] using hlenf)
        (fun k hk => by
          have hk₀ : k < vs.length := by simpa only [List.length_map] using hk
          simpa only [List.getElem_map] using compat_view (hfields k hk₀ (by omega)))
        harity

theorem Copy.weak_preserves_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  induction h with
  | @literalValue source target q q' lit transparent transparent' vis vis' s hv hv' htags =>
      subst hv; subst hv'
      refine ⟨trivial, ?_⟩
      exact (Value.literal_toBC_compat D q ⟨transparent, lit⟩).trans
        (Value.literal_toBC_compat D q' ⟨transparent', lit⟩).symm
  | symbolicElim hv hv' hc ih =>
      rename_i source target s vis lv lv'
      subst hv; subst hv'
      obtain ⟨hw', hc'⟩ := ih trivial
      refine ⟨hw', ?_⟩
      simp only [Value.toBC] at hc' ⊢
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact .symbolic rfl hc'
  | ifThenElseSkip hv hc ih =>
      rename_i source child target s b other₀ other
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.1
      refine ⟨hw', ?_⟩
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl (hw.2.2.1.symm.trans hc') hc'
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl hc' (hw.2.2.1.symm.trans hc')
  | @ifThenElse source target child child' s b other₀ other other'
      hv hv' hi hcOther hvalid ih =>
      subst hv; subst hv'
      obtain ⟨hwChild, hcChild⟩ := ih hw.1
      have hwOther := hcOther.wf_fwd hD hw.2.1
      have hnew : (Value.ifThenElse s b child' other' other').WeakWellFormed D Δ :=
        ⟨hwChild, hwOther, hcChild.symm.trans (hw.2.2.1.trans hcOther), .refl, hwOther⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hw.toBC hnew.toBC hw.toBC_closed hnew.toBC_closed ?_⟩
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.shape] using hcOther.toShape
      | true =>
          simpa only [Value.toBC, if_true, BC.Ty.shape] using hcChild.toShape
  | lit hv hv' =>
      subst hv; subst hv'
      exact ⟨trivial, .refl⟩
  | fnPtr hv hv' hshape hsub hvalid =>
      subst hv; subst hv'
      obtain ⟨hτs, -, f_d, hf, ⟨n₀, κs₀, hc⟩, hlτ, hc₀, hw₀⟩ := hw
      have hc' := hsub.toCompatRec hD hw₀.toL
      refine ⟨⟨hτs, ?_, f_d, hf, ⟨n₀, κs₀, hc.1, (hc.2.trans hc₀.symm).trans hc'⟩, hlτ, hc', hw₀⟩, ?_⟩
      · exact hsub.wf_fwd hD hw₀
      · simpa only [Value.toBC] using hc₀.symm.trans hc'
  | var hv hv' hcopy hc ih =>
      subst hv; subst hv'
      obtain ⟨τ, hl, ht, hcompat, hiw⟩ := hw
      obtain ⟨hw', hc'⟩ := ih hiw
      refine ⟨⟨τ, hl, ht, ?_, hw'⟩, ?_⟩
      · exact hc'.symm.trans (compat_view hcompat)
      · simp only [Value.toBC]
        exact .refl
  | shrBorrow hv hv' hs hl =>
      subst hv; subst hv'
      rename_i _ _ _ _ _ _ τ'
      have hτ : BC.Ty.WellFormed D Δ.toBC τ' := by
        exact hs.wf_fwd hD hw.2.1
      refine ⟨⟨.refl, hτ, hτ⟩, ?_⟩
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.1.symm.trans (hs.toCompatRec hD hw.2.1.toL))
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      subst hv; subst hv'
      simp only [Value.WeakWellFormed] at hw
      constructor
      · apply Values.WeakWellFormed.of_mem
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have hi' : i < vs.length := by omega
        exact (ih i hi' (hw.get (List.getElem?_eq_getElem hi'))).1
      · simp only [Value.toBC]
        refine .tuple rfl rfl (by simpa using hlen) ?_
        intro i hi
        have hi' : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (ih i hi' (hw.get (List.getElem?_eq_getElem hi'))).2
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' φ φ' hv hv' hlen hc hd hshape' _ hφ
      hlenτ hcompat hfold ih =>
      subst hv; subst hv'
      obtain ⟨⟨Td, hdTd, hshape, hα, ht, hn, -, hf⟩, hvs, hargs⟩ := hw
      obtain rfl := hd.unique hdTd
      have hih : ∀ k (hk : k < vs.length),
          (vs'[k]'(hlen ▸ hk)).WeakWellFormed D Δ ∧
            BC.Compat D vs[k].toBC (vs'[k]'(hlen ▸ hk)).toBC :=
        fun k hk => ih k hk (hvs.get (List.getElem?_eq_getElem hk))
      have hτsWf' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (hcompat j (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
      -- a folded copy is pinned at its own header (Copy-Adt)
      have hα' : ∀ αs θ, αs'? = some (αs, θ) → αs.length = T_d.lifetimes.length ∧
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = T_d.lifetimes.length ∧ τs₀.length = T_d.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ ∧
          BC.Compat D θ (.adt T (αs.map BC.LftVar.ofOpt) τs') := by
        intro αs θ hαs
        have hc' : cons' = false := by
          cases cons' with
          | false => rfl
          | true => simp [hshape'.mp rfl] at hαs
        obtain ⟨αs₀, hαs₀, hlenα₀, -⟩ := hfold hc'
        rw [hαs] at hαs₀
        simp only [Option.some.injEq, Prod.mk.injEq] at hαs₀
        obtain ⟨rfl, rfl⟩ := hαs₀
        exact ⟨hlenα₀, ⟨αs, τs', rfl, hlenα₀, hlenτ ▸ ht⟩,
          LLBCA.adtHeader_wellFormed hd hlenα₀ (hlenτ ▸ ht) hτsWf', .reflOld rfl⟩
      have hgetD : ∀ {αs? : Option LLBCA.AdtHeader},
          (∀ αs θ, αs? = some (αs, θ) → αs.length = T_d.lifetimes.length) →
          ((αs?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)).length =
            T_d.lifetimes.length := by
        intro αs? h
        cases αs? with
        | none => simp
        | some p =>
            obtain ⟨αs, θ⟩ := p
            exact h αs θ rfl
      have hadtWf : ∀ {αs? : Option LLBCA.AdtHeader} {τs₀ : List BC.Ty},
          (∀ αs θ, αs? = some (αs, θ) → αs.length = T_d.lifetimes.length) →
          τs₀.length = T_d.typeVars.length →
          (∀ τ ∈ τs₀, BC.Ty.WellFormed D Δ.toBC τ) →
          (BC.Ty.adt T (((αs?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)).map
            BC.LftVar.ofOpt) τs₀).WellFormed D Δ.toBC := by
        intro αs? τs₀ h hlen₀ hwf₀
        refine BC.Ty.WellFormed.adt_iff.mpr
          ⟨⟨T_d, hd, by rw [List.length_map, hgetD h], hlen₀.symm⟩, hwf₀, ?_⟩
        intro α hα₀
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα₀
        cases a with
        | none => trivial
        | some a => trivial
      have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
        apply List.ext_getElem (by simp [hlenτ])
        intro j hj hj'
        simp only [List.getElem_map]
        exact (hcompat j (by simpa using hj)).toShape
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      have hfields' : ∀ k (hk : k < vs'.length) (hk' : k < (T_d.fieldTypes n
          ((αs'?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs').length),
          CompatType D vs'[k] (T_d.fieldTypes n
            ((αs'?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs')[k] := by
        intro k hk hk'
        have hk₀ : k < vs.length := by omega
        have hkf : k < (T_d.fieldTypes n
            ((αs?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs).length := by
          simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk' ⊢
          exact hk'
        exact (hih k hk₀).2.symm.trans ((compat_view (hfields k hk₀ hkf)).trans
          (BC.TypeDecl.fieldTypes_compat hD hd (hadtWf (fun a t h => (hα a t h).1) ht hargs)
            (hadtWf (fun a t h => (hα' a t h).1) (hlenτ ▸ ht) hτsWf') hshapes k hkf hk'))
      have hfieldsLen : vs'.length = (T_d.fieldTypes n
          ((αs'?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs').length := by
        rw [← hlen, hlenf]
        simp only [BC.TypeDecl.fieldTypes, List.length_map]
      have hwf' : (Value.adt T n cons' αs'? τs' vs' [] none φ').WeakWellFormed D Δ := by
        refine ⟨⟨T_d, hd, hshape', hα', hlenτ ▸ ht, hn,
          fun h => ⟨rfl, rfl, by rw [hφ, h]; simp⟩, ?_⟩, ?_, hτsWf'⟩
        · intro αs₀ τf hτf
          subst hτf
          exact ⟨hfieldsLen, hfields'⟩
        · apply Values.WeakWellFormed.of_mem
          intro u hu
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact (hih i (by omega)).1
      refine ⟨hwf', ?_⟩
      have hsrc := adt_view_compat_header (vs := vs) (ηs := []) (ζ := none) (φ := φ) hd hshape
        (fun a t h => (hα a t h).1) hn ht (fun τf hτf => by
        subst hτf
        exact ⟨hlenf, hfields⟩)
      have htgt := adt_view_compat_header (vs := vs') (ηs := []) (ζ := none) (φ := φ') hd hshape'
        (fun a t h => (hα' a t h).1) hn (hlenτ ▸ ht) (fun τf hτf => by
        subst hτf
        exact ⟨hfieldsLen, hfields'⟩)
      exact hsrc.trans ((BC.Compat.adt rfl rfl rfl hlenτ hcompat).trans htgt.symm)
  | @adtVariants v v' T T_d n cons αs? τs τs' vs vs' V' σ φ hv hv' hlen hc hd _ hlenτ
      hcompat hV'len hlookupNone hσ hlens hcompats hvalid ih =>
      subst hv; subst hv'; subst hσ
      have hsrc := hw
      obtain ⟨⟨Td, hdTd, -, hα, ht, hn, -, hf⟩, hvs, hargs⟩ := hw
      obtain rfl := hd.unique hdTd
      have hih : ∀ k (hk : k < vs.length),
          (vs'[k]'(hlen ▸ hk)).WeakWellFormed D Δ ∧
            BC.Compat D vs[k].toBC (vs'[k]'(hlen ▸ hk)).toBC :=
        fun k hk => ih k hk (hvs.get (List.getElem?_eq_getElem hk))
      have hτsWf' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (hcompat j (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
      have hlenvars : T_d.typeVars.length = τs'.length := by omega
      have hVwf₀ : (BC.Ty.variants T τs' V').WellFormed D Δ.toBC := by
        refine .variants rfl (fun j hj => hτsWf' _ (List.getElem_mem hj)) hd hlenvars
          hV'len.symm rfl (fun m μs hm => (hlens m μs hm).symm) hcompats ?_
        intro m μs hm l hl
        have hl' : l < (T_d.ctor m).fields.length := hlens m μs hm ▸ hl
        have hkf : l < (T_d.fieldTypes m T_d.emptyLftArgs τs').length := by
          simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types] using hl'
        have hW := BC.TypeDecl.fieldTypes_wellFormed_of_args hD hd hlenvars hτsWf' l hkf
        rw [BC.TypeDecl.getElem_fieldTypes hkf] at hW
        exact (hcompats m μs hm l hl hl').wf_fwd hD hW
      have hVwf : (BC.Ty.variants T τs'
          (V'.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs')))).WellFormed D Δ.toBC :=
        hVwf₀.variants_set_decl hD hd hn
      obtain ⟨hh', hcl'⟩ := hVwf.variants_header hd
      have hh : (BC.Ty.adt T (((αs?.map Prod.fst).getD
          (List.replicate T_d.lifetimes.length none)).map
          BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC := by
        refine BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, ?_, ht.symm⟩, fun t h => (hargs t h).toL⟩
        cases αs? with
        | none => simp
        | some hdr =>
            obtain ⟨αs, θ⟩ := hdr
            simpa using (hα αs θ rfl).1.symm
      have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
        apply List.ext_getElem (by simp [hlenτ])
        intro j hj hj'
        simp only [List.getElem_map]
        exact (hcompat j (by simpa using hj)).toShape
      have hn' : (Value.variants T n τs' vs' V').WeakWellFormed D Δ := by
        refine ⟨hlookupNone, ⟨T_d, hd, hn, hVwf, fun τf he => ?_⟩, ?_⟩
        · subst τf
          exact Values.fields_retarget hD hd hh hh' hshapes (fun t h => (hargs t h).closed) hcl'
            (hf _ rfl) hlen (fun i hi _ => (hih i hi).2)
        · apply Values.WeakWellFormed.of_mem
          intro u hu
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact (hih i (by omega)).1
      refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
      rw [adt_toBC_shape, Value.variants_toBC_shape]
      exact congrArg (BC.Shape.adt T) hshapes
  | variantsSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := hw.variants_cons
      obtain ⟨hw'', hc''⟩ := ih hw'
      exact ⟨hw'', hc'.trans hc''⟩
  | @shrLoan v v' inner vis ℓ α hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨hw', hc'⟩ := ih hw
      refine ⟨hw', ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl hc'
  | virtualMutLoanSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.1
      have hbase := compat_view hw.2.1
      have hlast := (weak_latestFuture hw.2.2.1.toL (fun _x _hx => ⟨(hw.2.2.2 _x _hx).1.toL, (hw.2.2.2 _x _hx).2⟩)).2
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl (hlast.symm.trans (hbase.symm.trans hc'))
  | fakeMutLoanSkip hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨hw', hc'⟩ := ih hw
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .mutLoan rfl hc'
  | activatedResBorrowSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.2.1
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .resBorrow rfl ((compat_view hw.2.2).symm.trans hc')
  | activatedResLoanSkip hv hc ih =>
      subst hv
      obtain ⟨hmeta, hwv, hview⟩ := hw
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hmeta.toL
      obtain ⟨hw', hc'⟩ := ih hwv
      have hcf := hpc.symm.trans hpf
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .resLoan rfl hpc hcf
        ((BC.Compat.mutLoan rfl hcf.symm).symm.trans ((compat_view hview).symm.trans hc'))
  | botSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.2.1
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .bot rfl ((compat_view hw.1).symm.trans hc')
  | deadMutBorrowSkip hv hc ih =>
      subst hv
      obtain ⟨-, -, -, -, -, -, -, hct, hwi⟩ := hw
      obtain ⟨hw', hc'⟩ := ih hwi
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact (compat_view hct).symm.trans hc'
  | deadShrBorrowSkip hv hc ih =>
      subst hv
      obtain ⟨-, -, -, hct, hwi⟩ := hw
      obtain ⟨hw', hc'⟩ := ih hwi
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact (compat_view hct).symm.trans hc'

end BorrowCheck.LLBCA

end
