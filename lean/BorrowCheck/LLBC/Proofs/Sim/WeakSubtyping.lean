module

public import BorrowCheck.LLBC.Proofs.Sim.WeakValues
public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem subtype_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v')
    (hw : v.WeakWellFormed D Δ) (hw' : v'.WeakWellFormed D Δ) :
    BC.Compat D v.toBC v'.toBC :=
  BC.Compat.ofShape hw.toBC hw'.toBC h.toBC_shape

private theorem sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (h : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormed D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := (h.1.wellFormed_iff hD).mp hw
      have hc := h.1.toCompat hD hw
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hu, hcu⟩ := ih h.2 ht u hu
        exact ⟨hu, hc.trans hcu⟩

theorem Value.WeakWellFormed.subtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (h : Subtype D Δ Γ Α Λ v v') : v'.WeakWellFormed D Δ := by
  revert hw
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ v v' _ => v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Α Λ v v' he hw
    subst v'
    exact hw
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hw
    exact ih₁ (ih₀ hw)
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β tp tp' vc vc' hv hv' hα hpromise hsub ih hw
    subst v; subst v'
    have hwp := (hpromise.wellFormed_iff hD).mpr hw.2.2
    have hwc := ih hw.2.1
    exact ⟨(subtype_weak_compat hsub hw.2.1 hwc).symm.trans
      (hw.1.trans (hpromise.toCompat hD hwp).symm), hwc, hwp⟩
  case cyclicMutBorrow =>
    intro Α Λ v v' ℓ α β tp tc tp' tc' vc hv hv' hα hp hc hw
    subst v; subst v'
    have hwp := (hp.wellFormed_iff hD).mpr hw.2.2.2.1
    have hwc := (hc.wellFormed_iff hD).mp hw.2.2.2.2
    have hcp := hp.toCompat hD hwp
    have hcc := hc.toCompat hD hw.2.2.2.2
    exact ⟨hcp.trans (hw.1.trans hcc), hw.2.1.trans hcc, hw.2.2.1, hwp, hwc⟩
  case deadMutBorrow =>
    intro Α Λ v v' α β tp tp' tc tc' ov hv hv' hα hp hc hw
    subst v; subst v'
    cases ov with
    | none =>
        have hwp := (hp.wellFormed_iff hD).mpr hw.2.1
        have hwc := (hc.wellFormed_iff hD).mp hw.2.2
        exact ⟨(hp.toCompat hD hwp).trans (hw.1.trans (hc.toCompat hD hw.2.2)), hwp, hwc⟩
    | some vc =>
        have hwp := (hp.wellFormed_iff hD).mpr hw.2.2.2.1
        have hwc := (hc.wellFormed_iff hD).mp hw.2.2.2.2
        have hcp := hp.toCompat hD hwp
        have hcc := hc.toCompat hD hw.2.2.2.2
        exact ⟨hcp.trans (hw.1.trans hcc),
          hw.2.1.trans (.mutBorrow rfl rfl hcp.symm hcc), hw.2.2.1, hwp, hwc⟩
  case shrBorrow =>
    intro Α Λ v v' ℓ P α₀ τ₀ α β τ τ' hv hv' hα hc hw
    subst v; subst v'
    exact ⟨hw.1.trans (hc.toCompat hD hw.2.2), hw.2.1,
      (hc.wellFormed_compat hD).1.mp hw.2.2⟩
  case deadShrBorrow =>
    intro Α Λ v v' α β τ τ' ov hv hv' hα hc hw
    subst v; subst v'
    cases ov with
    | none => exact (hc.wellFormed_compat hD).1.mp hw
    | some vc =>
        exact ⟨hw.1.trans (.shrBorrow rfl rfl (hc.toCompat hD hw.2.2)),
          hw.2.1, (hc.wellFormed_compat hD).1.mp hw.2.2⟩
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β tf ts ts' hv hv' hα hprefix hseq hdead hw
    subst v; subst v'
    exact ⟨hw.1, sequence_weak hD hseq hw.1⟩
  case cyclicMutLoan =>
    intro Α Λ v v' vis vis' ℓ α β tf ts ts' hv hv' hα hprefix hseq hdead hw
    subst v; subst v'
    exact ⟨hw.1, sequence_weak hD hseq hw.1⟩
  case virtualMutLoan =>
    intro Α Λ v v' vc vc' α₀ α β tf ts ts' hv hv' hα hprefix hsub hseq hbase hforget ih ihf hw
    subst v; subst v'
    have hwc := ih hw.1
    exact ⟨hwc, (subtype_weak_compat hsub hw.1 hwc).symm.trans hw.2.1,
      hw.2.2.1, sequence_weak hD hseq hw.2.2.1⟩
  case fakeMutLoan =>
    intro Α Λ v v' vc vc' α β hv hv' hα hsub ih hw
    subst v; subst v'
    exact ih hw
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' vc α₀ α tf ts vl hv hd hlen hfirst hlast hsteps hviews ih hw
    subst v
    have hwalk : ∀ i (hi : i ≤ (tf :: ts).length), (vl[i]'(by omega)).WeakWellFormed D Δ := by
      intro i
      induction i with
      | zero =>
          intro hi
          simpa only [hfirst] using hw.1
      | succ i ihwalk =>
          intro hi
          exact ih i (by omega) (ihwalk (by omega))
    simpa only [hlast] using hwalk (tf :: ts).length (by omega)
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' vc α hv hd hsub ih hw
    subst v
    exact ih hw
  case shrLoan =>
    intro Α Λ v v' vc vc' vis vis' ℓ α β hv hv' hα hhidden hsub ih hw
    subst v; subst v'
    exact ih hw
  case shrLoanDeadLeft =>
    intro Α Λ v v' vc vis ℓ α hv hd hsub ih hw
    subst v
    exact ih hw
  case box =>
    intro Α Λ v v' vc vc' hv hv' hsub ih hw
    subst v; subst v'
    exact ih hw
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hsubs ih hw
    subst v; subst v'
    apply Values.WeakWellFormed.of_mem
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hi' : i < vs.length := by omega
    exact ih i hi' (hw.get (List.getElem?_eq_getElem hi'))
  case adt =>
    intro Α Λ v v' T n cons cons' αs αs' ts ts' vs vs'
      hv hv' hshape₀ hshape₁ hlents hargsCompat hheaderSub hlen hsubs hfold ih hw
    subst v; subst v'
    obtain ⟨⟨Td, hd, hshape₀', hα, ht, hn, hfields⟩, hvs, hargs⟩ := hw
    have hα' : ∀ as, αs' = some as → as.length = Td.lifetimes.length := by
      intro as he
      have hc : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [hshape₁.mp rfl] at he
      obtain ⟨Td', as', he', hd', ha', hrest⟩ := hfold hc
      cases hd.unique hd'
      cases he.symm.trans he'
      exact ha'
    have hargs' : ∀ t ∈ ts', t.WellFormed D Δ.toBC := by
      intro t hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj' : j < ts.length := by omega
      exact ((hargsCompat j hj').wellFormed_iff hD).mp
        (hargs _ (List.getElem_mem hj'))
    have ha : (αs.getD (List.replicate Td.lifetimes.length none)).length =
        Td.lifetimes.length := by
      cases αs with
      | none => simp
      | some as => exact hα as rfl
    have ha' : (αs'.getD (List.replicate Td.lifetimes.length none)).length =
        Td.lifetimes.length := by
      cases αs' with
      | none => simp
      | some as => exact hα' as rfl
    have hheader : (BC.Value.adt T
        (αs.getD (List.replicate Td.lifetimes.length none)) ts).WellFormed D Δ.toBC :=
      BC.Value.WellFormed.adt_iff.mpr ⟨⟨Td, hd, ha.symm, ht.symm⟩, hargs⟩
    have hheader' : (BC.Value.adt T
        (αs'.getD (List.replicate Td.lifetimes.length none)) ts').WellFormed D Δ.toBC :=
      BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨Td, hd, ha'.symm, ht.symm.trans hlents⟩, hargs'⟩
    have hshape : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hlents
      · intro j hj hj'
        simpa only [List.getElem_map] using
          (hargsCompat j (by simpa only [List.length_map] using hj)).toShape
    have hvs' : Values.WeakWellFormed D Δ vs' := by
      apply Values.WeakWellFormed.of_mem
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi' : i < vs.length := by omega
      exact ih i hi' (hvs.get (List.getElem?_eq_getElem hi'))
    refine ⟨⟨Td, hd, hshape₁, hα', hlents.symm.trans ht, hn, ?_⟩, hvs', hargs'⟩
    dsimp only
    intro fields he
    subst fields
    obtain ⟨hlenf, hf⟩ := hfields _ rfl
    have hlenf' :
        (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts).length =
        (Td.fieldTypes n (αs'.getD (List.replicate Td.lifetimes.length none)) ts').length := by
      simp [BC.TypeDecl.fieldTypes]
    refine ⟨by omega, ?_⟩
    intro i hi hif
    have hiv : i < vs.length := by omega
    have hif' : i <
        (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
    have hc := BC.TypeDecl.fieldTypes_compat hD hd hheader hheader' hshape i hif' hif
    exact (subtype_weak_compat (hsubs i hiv)
      (hvs.get (List.getElem?_eq_getElem hiv))
      (hvs'.get (List.getElem?_eq_getElem hi))).symm.trans ((hf i hiv hif').trans hc)
  case bot =>
    intro Α Λ v v' vc vc' τ hv hv' hsub hf hc ih ihf hw
    subst v; subst v'
    have hwc := ih hw
    exact ⟨hc, hwc, (BC.Compat.wellFormed_iff hD hc).mp hwc.toBC⟩
  case botBotEmpty =>
    intro Α Λ v v' τ τ' hv hv' hc hw
    subst v; subst v'
    exact (BC.Compat.wellFormed_iff hD hc).mp hw
  case botBotValue =>
    intro Α Λ v v' vc vc' τ τ' hv hv' hc hsub hf ht ih ihf hw
    subst v; subst v'
    exact ⟨ht, ih hw.2.1, (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩
  case mutBorrowDeadRight =>
    intro Α Λ v v' α tp tc hv hd hf hc ht ih hw
    subst v'
    have hwbc := (BC.Compat.wellFormed_iff hD ht).mp hw.toBC
    simp only [BC.Value.WellFormed] at hwbc
    exact ⟨hc, ht, hw, hwbc.2.1, hwbc.2.2⟩
  case shrBorrowDeadRight =>
    intro Α Λ v v' α τ hv hd hf ht ih hw
    subst v'
    have hwt := (BC.Compat.wellFormed_iff hD ht).mp hw.toBC
    exact ⟨ht, hw, by simpa only [BC.Value.WellFormed] using hwt⟩
  case virtualMutLoanRight =>
    intro Α Λ v v' vc vc' α tf ts hv hv' hl hsub hf ht hseq ih ihf hw
    subst v; subst v'
    have hwc := ih hw
    have hwt := (ht.wellFormed_iff hD).mp hwc.toBC
    exact ⟨hwc, ht.toCompat hD hwc.toBC, hwt, sequence_weak hD hseq hwt⟩
  case fakeMutLoanRight =>
    intro Α Λ v v' vc vc' α hv hv' hsub ih hw
    subst v; subst v'
    exact ih hw
  case shrLoanRight =>
    intro Α Λ v v' vc vc' vis ℓ α hv hv' hf hvf hhidden hsub ih hw
    subst v; subst v'
    exact ih hw
  case var | lit | tuple | mutBorrow | deadMutBorrow | mutLoan
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | shrLoan | box | bot | adt =>
    intros
    trivial

theorem EnvSubtypeAux.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Λ : Finset LoanId} {es es' : List EnvElem} {i : Nat} {v' : Value}
    (h : EnvSubtypeAux D Δ Γ Λ es es') (hl : (Env.mk es').lookup i = some v') :
    ∃ v Λ', (Env.mk es).lookup i = some v ∧ Λ ⊆ Λ' ∧ Subtype D Δ Γ ∅ Λ' v v' := by
  induction es generalizing Λ es' i with
  | nil =>
      cases es' with
      | nil => simp [Env.lookup, Env.bindings] at hl
      | cons e es' =>
          cases e with
          | binding b v => cases h
          | frame => cases h
  | cons e es ih =>
      cases es' with
      | nil =>
          cases e with
          | binding b v => cases h
          | frame => cases h
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | binding b v => cases h
              | frame =>
                  simpa [Env.lookup, Env.bindings] using ih h hl
          | binding b v =>
              cases e' with
              | frame => cases h
              | binding b' w =>
                  obtain ⟨rfl, hv, ht⟩ := h
                  cases i with
                  | zero =>
                      simp [Env.lookup, Env.bindings] at hl
                      subst v'
                      exact ⟨v, Λ, rfl, Finset.Subset.refl _, hv⟩
                  | succ i =>
                      have hl' : (Env.mk es').lookup i = some v' := by
                        simpa [Env.lookup, Env.bindings] using hl
                      obtain ⟨u, Λ', hu, hΛ, hsub⟩ := ih ht hl'
                      exact ⟨u, Λ', by simpa [Env.lookup, Env.bindings] using hu,
                        Finset.Subset.trans Finset.subset_union_left hΛ, hsub⟩

theorem EnvSubtype.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {v' : Value}
    (h : EnvSubtype D Δ Γ Ω Ω') (hl : Ω'.lookup i = some v') :
    ∃ v Λ, Ω.lookup i = some v ∧ Ω.loanSet ⊆ Λ ∧ Subtype D Δ Γ ∅ Λ v v' :=
  EnvSubtypeAux.lookup h hl

theorem EnvSubtype.weak_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed)
    (h : EnvSubtype D Δ Γ Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
  intro p hp
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
  have hl : Ω'.lookup i = some p.2 := by
    simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
  obtain ⟨v, Λ, hs, hΛ, hsub⟩ := h.lookup hl
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hs
  exact (hw (b, v) hb).subtype hD hsub

theorem EnvSubtype.closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') (hc : Ω.ClosedCycles) :
    Ω'.ClosedCycles := by
  intro π_l vis ℓ α tf ts hl
  cases hl with
  | @base root hl hr =>
      obtain ⟨v, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      have hvclosed : Value.ClosedCycles v :=
        hc.envRead (EnvRead.base (π := ⟨π_l.pos, []⟩) hv (.base rfl rfl)) (by simp)
      obtain ⟨Qb, β, tp, tc, vc, hb, hp⟩ := hsub.closedCycles hvclosed hr
      exact ⟨⟨π_l.pos, Qb⟩, β, tp, tc, vc, .base hl hb, rfl, hp⟩

end BorrowCheck.LLBCA

end
