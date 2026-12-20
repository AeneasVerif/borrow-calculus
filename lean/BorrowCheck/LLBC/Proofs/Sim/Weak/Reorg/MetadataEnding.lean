module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.EndLifetimes.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hn : v.noLifetimeFor Γ) :
    BC.Compat D v.toBC w.toBC :=
  ((h.toBC hn).wellFormedL_compat hD).2 hw.toBC

private theorem weak_sequence_end {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {t t' : BC.Ty} {ts ts' : List BC.Ty}
    (hD : D.WellFormed) (he : t.EndLifetimes D Γ t') (hlen : ts.length = ts'.length)
    (hes : ∀ i (hi : i < ts.length), ts[i].EndLifetimes D Γ ts'[i])
    (hw : t.WellFormed D δ)
    (hs : ∀ s ∈ ts, s.WellFormed D δ ∧ BC.Compat D t s) :
    t'.WellFormed D δ ∧ ∀ s ∈ ts', s.WellFormed D δ ∧ BC.Compat D t' s := by
  have ht := he.wellFormedL_compat (Δ := δ) hD
  refine ⟨endLifetimes_wellFormedBC hD he hw, ?_⟩
  intro s hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hi₀ : i < ts.length := by omega
  obtain ⟨hwi, hci⟩ := hs _ (List.getElem_mem hi₀)
  have hei := (hes i hi₀).wellFormedL_compat (Δ := δ) hD
  exact ⟨endLifetimes_wellFormedBC hD (hes i hi₀) hwi,
    (ht.2 hw.toL).symm.trans (hci.trans (hei.2 hwi.toL))⟩

private theorem weak_adt_from_ctor {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {cons : Bool} {αs : Option LLBCA.AdtHeader}
    {ts : List BC.Ty} {vs : List Value}
    (hD : D.WellFormed) (hc : (BC.Ty.cons T n ts (vs.map Value.toBC)).WellFormedL D Δ.toBC)
    (hshape : cons = true ↔ αs = none)
    (hcons : cons = true → ηs = [] ∧ ζ = none ∧ φ = false)
    (hdecl : (Value.adt T n cons αs ts vs ηs ζ φ).CtorDeclared D)
    (hvs : Values.WeakWellFormed D Δ vs)
    (hargsW : ∀ τ ∈ ts, BC.Ty.WellFormed D Δ.toBC τ)
    (hhdr : ∀ as θ₀, αs = some (as, θ₀) → ∀ Td, D.HasTypeDecl T Td →
      (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
        θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
        αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
      BC.Ty.WellFormed D Δ.toBC θ₀ ∧ BC.Compat D θ₀ (.adt T (as.map BC.LftVar.ofOpt) ts)) :
    (Value.adt T n cons αs ts vs ηs ζ φ).WeakWellFormed D Δ := by
  obtain ⟨hargs, ⟨Td, hd, ht, hn, hlen, hfields⟩, hfieldsWF⟩ :=
    BC.Ty.WellFormedL.cons_iff.mp hc
  obtain ⟨Td', hd', ha⟩ := hdecl rfl
  cases hd.unique hd'
  have hlookup : D.types.find? (·.name = T) = some Td := hd
  have ha' : ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).length = Td.lifetimes.length := by
    simpa only [Value.operandLifetimes, hlookup, Option.map_some, Option.getD_some] using ha
  have hh : (BC.Ty.adt T ((List.replicate Td.lifetimes.length none).map BC.LftVar.ofOpt)
      ts).WellFormedL D Δ.toBC :=
    hc.ofCons hd (by simp)
  have hh' : (BC.Ty.adt T
      (((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map BC.LftVar.ofOpt)
      ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr
      ⟨⟨Td, hd, by simpa only [List.length_map] using ha'.symm, ht⟩, hargs⟩
  refine ⟨⟨Td, hd, hshape, ?_, ht.symm, hn, hcons, ?_⟩, hvs, hargsW⟩
  · intro as θ₀ he
    exact ⟨by simpa only [he, Option.map_some, Option.getD_some] using ha', hhdr as θ₀ he Td hd⟩
  · dsimp only
    intro fs he
    subst fs
    refine ⟨?_, ?_⟩
    · simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen.symm
    · intro i hi hif
      have hi₀ : i < (Td.fieldTypes n (List.replicate Td.lifetimes.length none) ts).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hif
      have hf := hfields i hi₀ (by simpa only [List.length_map] using hi)
      have hcl : ∀ τ ∈ ts, τ.Closed := fun τ hτ => (hargsW τ hτ).closed
      have hf' := BC.TypeDecl.fieldTypes_compatRec hD hd hh hh' rfl hcl hcl i hi₀ hif
      change BC.Compat D vs[i].toBC _
      simpa only [List.getElem_map] using hf.symm.trans hf'

/-- `wellFormedL_compat`, plus the preservation of well-formedness
    (`endLifetimes_wellFormedBC`). -/
private theorem endLifetimes_wf3 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Ty} (hD : D.WellFormed) (h : τ.EndLifetimes D Γ τ')
    (hc : τ.Closed := by lcv_close) :
    (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧ (τ.WellFormedL D Δ → BC.Compat D τ τ') ∧
      (τ.WellFormed D Δ → τ'.WellFormed D Δ) :=
  ⟨(h.wellFormedL_compat hD hc).1, (h.wellFormedL_compat hD hc).2,
    endLifetimes_wellFormedBC hD h⟩

theorem Value.EndLifetimes.weak_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hn : v.noLifetimeFor Γ) :
    w.WeakWellFormed D Δ := by
  revert hw hn
  induction h with
  | fnPtr hv hw hlen hτs hτ hτ₀ =>
      rintro hweak -
      subst hv; subst hw
      rw [list_eq_map_of_getElem hlen hτs]
      exact hweak.fnPtr_endLifetimes hD hτ hτ₀
  | resBorrow hv hw hp hlen hs hf₀ hf =>
      intro hweak hno
      subst hv; subst hw
      obtain ⟨hpf, hwp, hwf, hfpin, hwfpin, hts⟩ := hweak
      obtain ⟨hwp', hts'⟩ := weak_sequence_end hD hp hlen hs hwp hts
      have hcp := (hp.wellFormedL_compat hD).2 hwp.toL
      have hcf := (hf.wellFormedL_compat hD).2 hwf.toL
      have hcf₀ := (hf₀.wellFormedL_compat hD).2 hwfpin.toL
      exact ⟨hcp.symm.trans (hpf.trans hcf), hwp', endLifetimes_wellFormedBC hD hf hwf,
        hcf.symm.trans (hfpin.trans hcf₀), endLifetimes_wellFormedBC hD hf₀ hwfpin, hts'⟩
  | cyclicResBorrow hv hw hp hlen hs hf₀ hf =>
      intro hweak hno
      subst hv; subst hw
      obtain ⟨hfp, hwf, hfpin, hwfpin, hwp, hts⟩ := hweak
      obtain ⟨hwp', hts'⟩ := weak_sequence_end hD hp hlen hs hwp hts
      have hcp := (hp.wellFormedL_compat hD).2 hwp.toL
      have hcf := (hf.wellFormedL_compat hD).2 hwf.toL
      have hcf₀ := (hf₀.wellFormedL_compat hD).2 hwfpin.toL
      exact ⟨hcf.symm.trans (hfp.trans hcp), endLifetimes_wellFormedBC hD hf hwf,
        hcf.symm.trans (hfpin.trans hcf₀), endLifetimes_wellFormedBC hD hf₀ hwfpin, hwp', hts'⟩
  | activatedResBorrow hv hw hp hf he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hmeta, hwc, htype⟩ := hweak
      obtain ⟨hpf, hwp, hwf, hα, hβ⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hmeta
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hf' := endLifetimes_wf3 (Δ := Δ.toBC) hD hf
      have hcp := hp'.2.1 hwp.toL
      have hcf := hf'.2.1 hwf.toL
      exact ⟨BC.Ty.WellFormed.resBorrow_iff.mpr
          ⟨hcp.symm.trans (hpf.trans hcf), hp'.2.2 hwp, hf'.2.2 hwf, hα, hβ⟩,
        ih hwc hno.2.2, (he.weak_compat hD hwc hno.2.2).symm.trans
          (htype.trans (.mutBorrow rfl rfl hcf hcp))⟩
  | resLoan hv hw hp he hf hlen hs ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hwc, hcp, hpf, hwp, hwf, hts⟩ := hweak
      obtain ⟨hwf', hts'⟩ := weak_sequence_end hD hf hlen hs hwf hts
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hpc := hp'.2.1 hwp.toL
      have hfc := (hf.wellFormedL_compat hD).2 hwf.toL
      exact ⟨ih hwc hno.2.2.2.2,
        (he.weak_compat hD hwc hno.2.2.2.2).symm.trans (hcp.trans hpc),
        hpc.symm.trans (hpf.trans hfc), hp'.2.2 hwp, hwf', hts'⟩
  | activatedResLoan hv hw hp hc hf he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hmeta, hwv, htype⟩ := hweak
      obtain ⟨hpc, hpf, hwp, hwc, hwf, hα, hβ⟩ := BC.Ty.WellFormed.resLoan_iff.mp hmeta
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hc' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc
      have hf' := endLifetimes_wf3 (Δ := Δ.toBC) hD hf
      exact ⟨BC.Ty.WellFormed.resLoan_iff.mpr
          ⟨(hp'.2.1 hwp.toL).symm.trans (hpc.trans (hc'.2.1 hwc.toL)),
            (hp'.2.1 hwp.toL).symm.trans (hpf.trans (hf'.2.1 hwf.toL)),
            hp'.2.2 hwp, hc'.2.2 hwc, hf'.2.2 hwf, hα, hβ⟩,
        ih hwv hno.2.2, (he.weak_compat hD hwv hno.2.2).symm.trans
          (htype.trans ((BC.Compat.mutLoan rfl (hf'.2.1 hwf.toL)).trans
            (BC.Compat.mutLoan rfl (.refl)).symm))⟩
  | cyclicResLoan hv hw hf hlen hs he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hwc, hwf, hts⟩ := hweak
      exact ⟨ih hwc hno.2.2, weak_sequence_end hD hf hlen hs hwf hts⟩
  | lit hv hw =>
      intro hweak hno
      subst hv; subst hw
      trivial
  | ifThenElse hv hw he hi₀ ht ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      have hτ := endLifetimes_wf3 (Δ := Δ.toBC) hD ht
      have hi := endLifetimes_wf3 (Δ := Δ.toBC) hD hi₀
      exact ⟨ih hweak.1 hno, hτ.2.2 hweak.2.1,
        (he.weak_compat hD hweak.1 hno).symm.trans
          (hweak.2.2.1.trans (hτ.2.1 hweak.2.1.toL)),
        (hi.2.1 hweak.2.2.2.2.toL).symm.trans (hweak.2.2.2.1.trans (hτ.2.1 hweak.2.1.toL)),
        hi.2.2 hweak.2.2.2.2⟩
  | var hv hw he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨τ, hl, ht, hc, hv⟩ := hweak
      exact ⟨τ, hl, ht, (he.weak_compat hD hv hno).symm.trans hc, ih hv hno⟩
  | @tuple v w vs ws hv hw hlen hes ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      apply Values.WeakWellFormed.of_mem
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hiv : i < vs.length := by omega
      exact ih i hiv (hweak.get (List.getElem?_eq_getElem hiv))
        (hno _ (List.getElem_mem hiv))
  | @mutLoan v w vis ℓ α₀ α tf tf' ts ts' hv hw hf hlen hts =>
      intro hweak hno
      subst hv; subst hw
      have htf := endLifetimes_wf3 (Δ := Δ.toBC) hD hf
      refine ⟨htf.2.2 hweak.1, ?_⟩
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi₀ : i < ts.length := by omega
      obtain ⟨hti, hci⟩ := hweak.2 _ (List.getElem_mem hi₀)
      have hei := (hts i hi₀).wellFormedL_compat (Δ := Δ.toBC) hD
      exact ⟨endLifetimes_wellFormedBC hD (hts i hi₀) hti, (htf.2.1 hweak.1.toL).symm.trans (hci.trans (hei.2 hti.toL))⟩
  | mutBorrow hv hw hpin hp he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      have htp := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have htp₀ := endLifetimes_wf3 (Δ := Δ.toBC) hD hpin
      exact ⟨(he.weak_compat hD hweak.2.1 hno.2.2).symm.trans
          (hweak.1.trans (htp.2.1 hweak.2.2.1.toL)),
        ih hweak.2.1 hno.2.2, htp.2.2 hweak.2.2.1,
        (htp.2.1 hweak.2.2.1.toL).symm.trans (hweak.2.2.2.1.trans (htp₀.2.1 hweak.2.2.2.2.toL)),
        htp₀.2.2 hweak.2.2.2.2⟩
  | deadMutBorrowNone hv hw hp₀ hp hc₀ hc =>
      intro hweak hno
      subst hv; subst hw
      obtain ⟨hpc, hwp, hwc, hpp, hwp₀, hcc, hwc₀⟩ := hweak
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hc' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc
      have hp₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp₀
      have hc₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc₀
      exact ⟨(hp'.2.1 hwp.toL).symm.trans (hpc.trans (hc'.2.1 hwc.toL)),
        hp'.2.2 hwp, hc'.2.2 hwc,
        (hp'.2.1 hwp.toL).symm.trans (hpp.trans (hp₀'.2.1 hwp₀.toL)), hp₀'.2.2 hwp₀,
        (hc₀'.2.1 hwc₀.toL).symm.trans (hcc.trans (hc'.2.1 hwc.toL)), hc₀'.2.2 hwc₀⟩
  | deadMutBorrowSome hv hw hp₀ hp hc₀ hc he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hpc, hwp, hwc, hpp, hwp₀, hcc, hwc₀, hct, hww⟩ := hweak
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hc' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc
      have hp₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp₀
      have hc₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc₀
      have hpromise := hp'.2.1 hwp.toL
      have hcurrent := hc'.2.1 hwc.toL
      exact ⟨hpromise.symm.trans (hpc.trans hcurrent),
        hp'.2.2 hwp, hc'.2.2 hwc,
        hpromise.symm.trans (hpp.trans (hp₀'.2.1 hwp₀.toL)), hp₀'.2.2 hwp₀,
        (hc₀'.2.1 hwc₀.toL).symm.trans (hcc.trans hcurrent), hc₀'.2.2 hwc₀,
        (he.weak_compat hD hww hno.2).symm.trans
          (hct.trans (.mutBorrow rfl rfl hpromise hcurrent)),
        ih hww hno.2⟩
  | @cyclicMutLoan v w vis ℓ A α tf tf' ts ts' hv hw hf hlen hts =>
      intro hweak hno
      subst hv; subst hw
      have htf := endLifetimes_wf3 (Δ := Δ.toBC) hD hf
      refine ⟨htf.2.2 hweak.1, ?_⟩
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi₀ : i < ts.length := by omega
      obtain ⟨hti, hci⟩ := hweak.2 _ (List.getElem_mem hi₀)
      have hei := (hts i hi₀).wellFormedL_compat (Δ := Δ.toBC) hD
      exact ⟨endLifetimes_wellFormedBC hD (hts i hi₀) hti, (htf.2.1 hweak.1.toL).symm.trans (hci.trans (hei.2 hti.toL))⟩
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp, hwp₀, hcc, hwc₀⟩ := hweak
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hc' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc
      have hp₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp₀
      have hc₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc₀
      have hpromise := hp'.2.1 hwp.toL
      have hcurrent := hc'.2.1 hwc.toL
      exact ⟨hpromise.symm.trans (hpc.trans hcurrent),
        (he.weak_compat hD hwv hno.2).symm.trans (hvc.trans hcurrent),
        ih hwv hno.2, hp'.2.2 hwp, hc'.2.2 hwc,
        hpromise.symm.trans (hpp.trans (hp₀'.2.1 hwp₀.toL)), hp₀'.2.2 hwp₀,
        (hc₀'.2.1 hwc₀.toL).symm.trans (hcc.trans hcurrent), hc₀'.2.2 hwc₀⟩
  | pinnedMutBorrow hv hw hp₀ hp hc he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp, hwp₀⟩ := hweak
      have hp' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp
      have hc' := endLifetimes_wf3 (Δ := Δ.toBC) hD hc
      have hp₀' := endLifetimes_wf3 (Δ := Δ.toBC) hD hp₀
      have hpromise := hp'.2.1 hwp.toL
      have hcurrent := hc'.2.1 hwc.toL
      exact ⟨hpromise.symm.trans (hpc.trans hcurrent),
        (he.weak_compat hD hwv hno.2.2).symm.trans (hvc.trans hcurrent),
        ih hwv hno.2.2, hp'.2.2 hwp, hc'.2.2 hwc,
        hpromise.symm.trans (hpp.trans (hp₀'.2.1 hwp₀.toL)), hp₀'.2.2 hwp₀⟩
  | @virtualMutLoan v w vi wi α₀ α tf tf' ts ts' hv hw he hf hlen hts ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      have htf := endLifetimes_wf3 (Δ := Δ.toBC) hD hf
      refine ⟨ih hweak.1 hno.2.2,
        (he.weak_compat hD hweak.1 hno.2.2).symm.trans
          (hweak.2.1.trans (htf.2.1 hweak.2.2.1.toL)), htf.2.2 hweak.2.2.1, ?_⟩
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi₀ : i < ts.length := by omega
      obtain ⟨hti, hci⟩ := hweak.2.2.2 _ (List.getElem_mem hi₀)
      have hei := (hts i hi₀).wellFormedL_compat (Δ := Δ.toBC) hD
      exact ⟨endLifetimes_wellFormedBC hD (hts i hi₀) hti, (htf.2.1 hweak.2.2.1.toL).symm.trans (hci.trans (hei.2 hti.toL))⟩
  | fakeMutLoan hv hw he ih | shrLoan hv hw he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      exact ih hweak hno.2
  | shrBorrow hv hw h₀ he =>
      intro hweak hno
      subst hv; subst hw
      have hi := endLifetimes_wf3 (Δ := Δ.toBC) hD h₀
      have hc := endLifetimes_wf3 (Δ := Δ.toBC) hD he
      exact ⟨(hi.2.1 hweak.2.1.toL).symm.trans (hweak.1.trans (hc.2.1 hweak.2.2.toL)),
        hi.2.2 hweak.2.1, hc.2.2 hweak.2.2⟩
  | deadShrBorrowNone hv hw h₀ he =>
      intro hweak hno
      subst hv; subst hw
      obtain ⟨hwτ, hcomp, hw₀⟩ := hweak
      have hc := endLifetimes_wf3 (Δ := Δ.toBC) hD he
      have hi := endLifetimes_wf3 (Δ := Δ.toBC) hD h₀
      exact ⟨hc.2.2 hwτ, (hi.2.1 hw₀.toL).symm.trans (hcomp.trans (hc.2.1 hwτ.toL)), hi.2.2 hw₀⟩
  | deadShrBorrowSome hv hw h₀ he hv₀ ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hwτ, hcomp, hw₀, hct, hww⟩ := hweak
      have hc := endLifetimes_wf3 (Δ := Δ.toBC) hD he
      have hi := endLifetimes_wf3 (Δ := Δ.toBC) hD h₀
      exact ⟨hc.2.2 hwτ, (hi.2.1 hw₀.toL).symm.trans (hcomp.trans (hc.2.1 hwτ.toL)), hi.2.2 hw₀,
        (hv₀.weak_compat hD hww hno.2).symm.trans
          (hct.trans (.shrBorrow rfl rfl (hc.2.1 hwτ.toL))),
        ih hww hno.2⟩
  | box hv hw he ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      exact ih hweak hno
  | @adt v w T n αs αs' θ₀ θ'₀ ts ts' vs vs' ηs ζ ζ' φ hv hw hlenα hα hlenτ het hθ hlenv hev hζ
      ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      have hwhole : Value.EndLifetimes D Γ (.adt T n false (some (αs, θ₀)) ts vs ηs ζ φ)
          (.adt T n false (some (αs', θ'₀)) ts' vs' ηs ζ' φ) :=
        .adt rfl rfl hlenα hα hlenτ het hθ hlenv hev hζ
      have hc := hwhole.ctorWf hD hweak.annotationsWf (hweak.ctorWf hD)
        (by simpa only [Value.noLifetimeFor] using hno) rfl
      have hd : (Value.adt T n false (some (αs', θ'₀)) ts' vs' ηs ζ' φ).CtorDeclared D := by
        intro T' tag cons as ts'' vs'' _ _ _ he
        exact (hwhole.declared (OperandPreservation.Declared.of_weak hweak)).1 (.base rfl he.symm)
      have hhdr : ∀ as θ, some (αs', θ'₀) = some (as, θ) → ∀ Td, D.HasTypeDecl T Td →
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ ∧ BC.Compat D θ (.adt T (as.map BC.LftVar.ofOpt) ts') := by
        intro as θ he Td hTd
        cases he
        obtain ⟨Td₀, hTd₀, -, hα₀, -⟩ := hweak.1
        cases hTd.unique hTd₀
        obtain ⟨-, ⟨αs₀, τs₀, rfl, hl₁, hl₂⟩, hwθ, hcθ⟩ := hα₀ αs θ₀ rfl
        have hcend : BC.Compat D θ'₀ (.adt T (αs'.map BC.LftVar.ofOpt) ts') :=
          ((endLifetimes_wf3 (Δ := Δ.toBC) hD hθ hwθ.closed).2.1 hwθ.toL).symm.trans
            (adtHeader_compat_args hcθ hlenα hlenτ fun j hj =>
              (endLifetimes_wf3 (Δ := Δ.toBC) hD (het j hj)
                (hweak.2.2 _ (List.getElem_mem hj)).closed).2.1
                (hweak.2.2 _ (List.getElem_mem hj)).toL)
        obtain ⟨τe, rfl, hlenτe, -⟩ := BC.Ty.EndLifetimes.adt_inv hθ
        exact ⟨⟨_, τe, rfl, by simpa [BC.endLftArgs] using hl₁, by omega⟩,
          endLifetimes_wellFormedBC hD hθ hwθ, hcend⟩
      refine weak_adt_from_ctor hD hc.2 (by simp) (fun h => by cases h) hd ?_ ?_ hhdr
      rotate_left
      · intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        have hj₀ : j < ts.length := by omega
        exact endLifetimes_wellFormedBC hD (het j hj₀) (hweak.2.2 _ (List.getElem_mem hj₀))
      apply Values.WeakWellFormed.of_mem
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi₀ : i < vs.length := by omega
      exact ih i hi₀ (hweak.2.1.get (List.getElem?_eq_getElem hi₀))
        (hno _ (List.getElem_mem hi₀))
  | @cons v w T n ts ts' vs vs' hv hw hlenτ het hlenv hev ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      have hwhole : Value.EndLifetimes D Γ (.adt T n true none ts vs [] none false)
          (.adt T n true none ts' vs' [] none false) := .cons rfl rfl hlenτ het hlenv hev
      have hc := hwhole.ctorWf hD hweak.annotationsWf (hweak.ctorWf hD)
        (by simpa only [Value.noLifetimeFor] using hno) rfl
      have hd : (Value.adt T n true none ts' vs' [] none false).CtorDeclared D := by
        intro T' tag cons as ts'' vs'' _ _ _ he
        exact (hwhole.declared (OperandPreservation.Declared.of_weak hweak)).1 (.base rfl he.symm)
      refine weak_adt_from_ctor hD hc.2 (by simp) (fun _ => ⟨rfl, rfl, rfl⟩) hd ?_ ?_
        (fun _ _ h => by cases h)
      rotate_left
      · intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        have hj₀ : j < ts.length := by omega
        exact (het j hj₀).wf_fwd hD (hweak.2.2 _ (List.getElem_mem hj₀))
      apply Values.WeakWellFormed.of_mem
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi₀ : i < vs.length := by omega
      exact ih i hi₀ (hweak.2.1.get (List.getElem?_eq_getElem hi₀))
        (hno _ (List.getElem_mem hi₀))
  | @variants v w T n ts ts' vs vs' V V' hv hw hlenv hvs hbc ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      obtain ⟨hnone, ⟨Td, hd, hn, hV, hf⟩, hvsW⟩ := hweak
      have hV' := endLifetimes_wellFormed_fullSet hD hV hd hn hnone hbc
      obtain ⟨ts₁, V₁, heq, hlenτ, hcompatτ, -, hnoneIff, -, -⟩ :=
        BC.Ty.EndLifetimes.variants_inv hbc
      injection heq with _ hτ hVe
      subst hτ hVe
      have hfields : ∀ i (hi : i < vs.length),
          (vs'[i]'(hlenv ▸ hi)).WeakWellFormed D Δ ∧
            BC.Compat D vs[i].toBC (vs'[i]'(hlenv ▸ hi)).toBC := by
        intro i hi
        have hwi := hvsW.get (List.getElem?_eq_getElem hi)
        have hni := hno _ (List.getElem_mem hi)
        exact ⟨ih i hi hwi hni, (hvs i hi).weak_compat hD hwi hni⟩
      obtain ⟨hh, hcl⟩ := hV.variants_header hd
      obtain ⟨hh', hcl'⟩ := hV'.variants_header hd
      have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
        refine List.ext_getElem (by simp [hlenτ]) fun j hj hj' => ?_
        simp only [List.getElem_map]
        exact (hcompatτ j (by simpa using hj) (by simpa using hj')).toShape
      refine ⟨(hnoneIff n).mp hnone, ⟨Td, hd, hn, hV', fun τf he => ?_⟩, ?_⟩
      · subst τf
        exact Values.fields_retarget hD hd hh hh' hshapes hcl hcl' (hf _ rfl) hlenv
          (fun i hi _ => (hfields i hi).2)
      · apply Values.WeakWellFormed.of_mem
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact (hfields i (by omega)).1
  | botNone hv hw hc =>
      intro hweak hno
      subst hv; subst hw
      exact hc.wf_fwd hD hweak
  | botSome hv hw he hc ih =>
      intro hweak hno
      subst hv; subst hw
      simp only [Value.noLifetimeFor] at hno
      exact ⟨(he.weak_compat hD hweak.2.1 hno).symm.trans (hweak.1.trans hc),
        ih hweak.2.1 hno, hc.wf_fwd hD hweak.2.2⟩

theorem Value.EndLifetimes.childAt {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) (e : PathElem) :
    Option.Rel (Value.EndLifetimes D Γ) (v.childAt e) (w.childAt e) := by
  cases h with
  | resBorrow hv hw | cyclicResBorrow hv hw =>
      subst hv; subst hw
      simp [Value.childAt]
  | activatedResBorrow hv hw hp hf he | activatedResLoan hv hw hp hc hf he
  | resLoan hv hw hp he hf hlen hts | cyclicResLoan hv hw hf hlen hts he =>
      subst hv; subst hw
      cases e with
      | loan => exact .some he
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]
  | lit hv hw | mutLoan hv hw | cyclicMutLoan hv hw | shrBorrow hv hw
  | deadMutBorrowNone hv hw | deadShrBorrowNone hv hw | botNone hv hw | fnPtr hv hw =>
      subst hv; subst hw
      simp [Value.childAt]
  | ifThenElse hv hw he ht =>
      subst hv; subst hw
      cases e with
      | ifThenElse => exact .some he
      | var | deref | loan | bot | cycle | field => simp [Value.childAt]
  | var hv hw he =>
      subst hv; subst hw
      cases e with
      | var => exact .some he
      | deref | loan | bot | cycle | field i | ifThenElse => simp [Value.childAt]
  | mutBorrow hv hw hpin hp he | box hv hw he | pinnedMutBorrow hv hw hpin hp hc he =>
      subst hv; subst hw
      cases e with
      | deref => exact .some he
      | var | loan | bot | cycle | field i | ifThenElse => simp [Value.childAt]
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he =>
      subst hv; subst hw
      cases e with
      | cycle => exact .some he
      | var | deref | loan | bot | field i | ifThenElse => simp [Value.childAt]
  | deadMutBorrowSome hv hw hp₀ hp hc₀ hc he | deadShrBorrowSome hv hw hp₀ hp he
  | botSome hv hw he hc =>
      subst hv; subst hw
      cases e with
      | bot => exact .some he
      | var | deref | loan | cycle | field i | ifThenElse => simp [Value.childAt]
  | virtualMutLoan hv hw he | fakeMutLoan hv hw he | shrLoan hv hw he =>
      subst hv; subst hw
      cases e with
      | loan => exact .some he
      | var | deref | bot | cycle | field i | ifThenElse => simp [Value.childAt]
  | @tuple v w vs ws hv hw hlen hes =>
      subst hv; subst hw
      cases e with
      | field i =>
          by_cases hi : i < vs.length
          · have hi' : i < ws.length := by omega
            simpa only [Value.childAt, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem hi'] using Option.Rel.some (hes i hi)
          · have hi' : ¬ i < ws.length := by omega
            simp [Value.childAt, List.getElem?_eq_none (by omega : vs.length ≤ i),
              List.getElem?_eq_none (by omega : ws.length ≤ i)]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt]
  | @adt v w T n αs αs' _ _ ts ts' vs ws _ _ _ _ hv hw _ _ hlenτ het _ hlen hes _
  | @cons v w T n ts ts' vs ws hv hw hlenτ het hlen hes
  | @variants v w T n ts ts' vs ws _ _ hv hw hlen hes _ =>
      subst hv; subst hw
      cases e with
      | field i =>
          by_cases hi : i < vs.length
          · have hi' : i < ws.length := by omega
            simpa only [Value.childAt, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem hi'] using Option.Rel.some (hes i hi)
          · have hi' : ¬ i < ws.length := by omega
            simp [Value.childAt, List.getElem?_eq_none (by omega : vs.length ≤ i),
              List.getElem?_eq_none (by omega : ws.length ≤ i)]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt]

theorem Value.EndLifetimes.read {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w u : Value} {P : PathElems} (h : Value.EndLifetimes D Γ v w) (hr : Read v P u) :
    ∃ u', Read w P u' ∧ Value.EndLifetimes D Γ u u' := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨v₁, hv, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hv] at hc
      cases hw : w.childAt e with
      | none =>
          rw [hw] at hc
          cases hc
      | some w₁ =>
          rw [hw] at hc
          cases hc with
          | some hs =>
              obtain ⟨u', hr', hs'⟩ := ih hs hr
              exact ⟨u', Read.cons_iff.mpr ⟨w₁, hw, hr'⟩, hs'⟩

theorem Value.EndLifetimes.ids {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  cases h with
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | mutLoan hv hw | mutBorrow hv hw
  | deadMutBorrowNone hv hw | deadMutBorrowSome hv hw | cyclicMutLoan hv hw
  | cyclicMutBorrow hv hw | pinnedMutBorrow hv hw | virtualMutLoan hv hw | fakeMutLoan hv hw
  | shrLoan hv hw
  | shrBorrow hv hw | deadShrBorrowNone hv hw | deadShrBorrowSome hv hw
  | box hv hw | adt hv hw | cons hv hw | botNone hv hw | botSome hv hw
  | resBorrow hv hw | activatedResBorrow hv hw | cyclicResBorrow hv hw
  | resLoan hv hw | activatedResLoan hv hw | cyclicResLoan hv hw | fnPtr hv hw
  | variants hv hw =>
      subst hv; subst hw
      exact ⟨rfl, rfl⟩

theorem Value.EndLifetimes.mutable_heads {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match v with
    | .mutLoan vis ℓ α₀ α tf _ =>
        ∃ tf' ts', w = .mutLoan vis ℓ α₀ α tf' ts' ∧ BC.Ty.EndLifetimes D Γ tf tf'
    | .mutBorrow ℓ α₀ α _ tp vc =>
        ∃ tp₀' tp' vc', w = .mutBorrow ℓ α₀ α tp₀' tp' vc' ∧
          BC.Ty.EndLifetimes D Γ tp tp' ∧ Value.EndLifetimes D Γ vc vc'
    | .cyclicMutLoan vis ℓ A α tf _ =>
        ∃ tf' ts', w = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Γ A) α tf' ts' ∧
          BC.Ty.EndLifetimes D Γ tf tf'
    | .cyclicMutBorrow ℓ A α _ _ _ _ vc =>
        ∃ tp'₀ tp' tc'₀ tc' vc',
          w = .cyclicMutBorrow ℓ (BC.LftSet.validIn Γ A) α tp'₀ tp' tc'₀ tc' vc' ∧
          Value.EndLifetimes D Γ vc vc'
    | .pinnedMutBorrow ℓ α₀ β_c _ tp _ vc =>
        ∃ tp₀' tp' tc' vc', w = .pinnedMutBorrow ℓ α₀ β_c tp₀' tp' tc' vc' ∧
          BC.Ty.EndLifetimes D Γ tp tp' ∧ Value.EndLifetimes D Γ vc vc'
    | _ => True := by
  cases h with
  | mutLoan hv hw hf hlen hts => subst hv; exact ⟨_, _, hw, hf⟩
  | mutBorrow hv hw hpin hp he => subst hv; exact ⟨_, _, _, hw, hp, he⟩
  | cyclicMutLoan hv hw hf hlen hts => subst hv; exact ⟨_, _, hw, hf⟩
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he => subst hv; exact ⟨_, _, _, _, _, hw, he⟩
  | pinnedMutBorrow hv hw hp₀ hp hc he => subst hv; exact ⟨_, _, _, _, hw, hp, he⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | deadMutBorrowNone hv hw | deadMutBorrowSome hv hw
  | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw | shrBorrow hv hw
  | deadShrBorrowNone hv hw | deadShrBorrowSome hv hw | box hv hw | adt hv hw | cons hv hw
  | botNone hv hw | botSome hv hw | resBorrow hv hw | activatedResBorrow hv hw
  | cyclicResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw | cyclicResLoan hv hw
      | fnPtr hv hw
  | variants hv hw =>
      subst hv; trivial

theorem Value.EndLifetimes.mutable_heads_back {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match w with
    | .mutLoan vis ℓ α₀ α tf _ =>
        ∃ tf₀ ts₀, v = .mutLoan vis ℓ α₀ α tf₀ ts₀ ∧ BC.Ty.EndLifetimes D Γ tf₀ tf
    | .mutBorrow ℓ α₀ α _ tp vc =>
        ∃ pin₀ tp₀ vc₀, v = .mutBorrow ℓ α₀ α pin₀ tp₀ vc₀ ∧
          BC.Ty.EndLifetimes D Γ tp₀ tp ∧ Value.EndLifetimes D Γ vc₀ vc
    | .cyclicMutLoan vis ℓ A α tf _ =>
        ∃ A₀ tf₀ ts₀, v = .cyclicMutLoan vis ℓ A₀ α tf₀ ts₀ ∧
          A = BC.LftSet.validIn Γ A₀ ∧ BC.Ty.EndLifetimes D Γ tf₀ tf
    | .cyclicMutBorrow ℓ A α _ _ _ _ vc =>
        ∃ A₀ tp₀₀ tp₀ tc₀₀ tc₀ vc₀, v = .cyclicMutBorrow ℓ A₀ α tp₀₀ tp₀ tc₀₀ tc₀ vc₀ ∧
          A = BC.LftSet.validIn Γ A₀ ∧ Value.EndLifetimes D Γ vc₀ vc
    | _ => True := by
  cases h with
  | mutLoan hv hw hf hlen hts => subst hw; exact ⟨_, _, hv, hf⟩
  | mutBorrow hv hw hpin hp he => subst hw; exact ⟨_, _, _, hv, hp, he⟩
  | cyclicMutLoan hv hw hf hlen hts => subst hw; exact ⟨_, _, _, hv, rfl, hf⟩
  | cyclicMutBorrow hv hw hp₀ hp hc₀ hc he => subst hw; exact ⟨_, _, _, _, _, _, hv, rfl, he⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | deadMutBorrowNone hv hw | deadMutBorrowSome hv hw
  | virtualMutLoan hv hw | fakeMutLoan hv hw | shrLoan hv hw | shrBorrow hv hw
  | deadShrBorrowNone hv hw | deadShrBorrowSome hv hw | box hv hw | adt hv hw | cons hv hw
  | botNone hv hw | botSome hv hw | resBorrow hv hw | activatedResBorrow hv hw | pinnedMutBorrow hv hw
  | cyclicResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw | cyclicResLoan hv hw | fnPtr hv hw
  | variants hv hw =>
      subst hw; trivial

private theorem Value.EndLifetimes.cyclicReserved_heads {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match v with
    | .cyclicResBorrow ℓ A β₀ β _ _ _ _ =>
        ∃ f₀ f p ts, w = .cyclicResBorrow ℓ (BC.LftSet.validIn Γ A) β₀ β f₀ f p ts
    | .cyclicResLoan vis ℓ A β₀ β _ _ _ =>
        ∃ f ts c, w = .cyclicResLoan vis ℓ (BC.LftSet.validIn Γ A) β₀ β f ts c
    | _ => True := by
  cases h with
  | cyclicResBorrow hv hw => subst hv; exact ⟨_, _, _, _, hw⟩
  | cyclicResLoan hv hw => subst hv; exact ⟨_, _, _, hw⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | mutLoan hv hw | mutBorrow hv hw
  | deadMutBorrowNone hv hw | deadMutBorrowSome hv hw | cyclicMutLoan hv hw
  | cyclicMutBorrow hv hw | pinnedMutBorrow hv hw | virtualMutLoan hv hw | fakeMutLoan hv hw
  | shrLoan hv hw
  | shrBorrow hv hw | deadShrBorrowNone hv hw | deadShrBorrowSome hv hw
  | box hv hw | adt hv hw | cons hv hw | botNone hv hw | botSome hv hw
  | resBorrow hv hw | activatedResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw
      | fnPtr hv hw
  | variants hv hw =>
      subst hv; trivial

private theorem Value.EndLifetimes.cyclicReserved_heads_back {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Value.EndLifetimes D Γ v w) :
    match w with
    | .cyclicResBorrow ℓ A β₀ β _ _ _ _ =>
        ∃ A₀ f₀ f p ts, v = .cyclicResBorrow ℓ A₀ β₀ β f₀ f p ts ∧ A = BC.LftSet.validIn Γ A₀
    | .cyclicResLoan vis ℓ A β₀ β _ _ _ =>
        ∃ A₀ f ts c, v = .cyclicResLoan vis ℓ A₀ β₀ β f ts c ∧ A = BC.LftSet.validIn Γ A₀
    | _ => True := by
  cases h with
  | cyclicResBorrow hv hw => subst hw; exact ⟨_, _, _, _, _, hv, rfl⟩
  | cyclicResLoan hv hw => subst hw; exact ⟨_, _, _, _, hv, rfl⟩
  | lit hv hw | ifThenElse hv hw
  | var hv hw | tuple hv hw | mutLoan hv hw | mutBorrow hv hw
  | deadMutBorrowNone hv hw | deadMutBorrowSome hv hw | cyclicMutLoan hv hw
  | cyclicMutBorrow hv hw | pinnedMutBorrow hv hw | virtualMutLoan hv hw | fakeMutLoan hv hw
  | shrLoan hv hw
  | shrBorrow hv hw | deadShrBorrowNone hv hw | deadShrBorrowSome hv hw
  | box hv hw | adt hv hw | cons hv hw | botNone hv hw | botSome hv hw
  | resBorrow hv hw | activatedResBorrow hv hw | resLoan hv hw | activatedResLoan hv hw
      | fnPtr hv hw
  | variants hv hw =>
      subst hw; trivial

theorem Env.EndLifetimes.lookup {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.EndLifetimes D Γ Ω Ω') (i : Nat) :
    Option.Rel (Value.EndLifetimes D (Γ.extend Ω.hidden [])) (Ω.lookup i) (Ω'.lookup i) := by
  have h := Env.EndLifetimes.iff_extend.mp h
  have hlen := h.2.1.length_eq
  by_cases hi : i < Ω.bindings.length
  · have hi' : i < Ω'.bindings.length := by omega
    simp only [Env.lookup, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some]
    exact .some (h.2.1.get hi hi').2
  · have hi' : ¬ i < Ω'.bindings.length := by omega
    simp [Env.lookup, List.getElem?_eq_none (by omega : Ω.bindings.length ≤ i),
      List.getElem?_eq_none (by omega : Ω'.bindings.length ≤ i)]

theorem Env.EndLifetimes.read {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ Value.EndLifetimes D (Γ.extend Ω.hidden []) v w := by
  cases hr with
  | base hl hr =>
      have hrel := h.lookup π.pos
      rw [hl] at hrel
      cases ht : Ω'.lookup π.pos with
      | none => rw [ht] at hrel; cases hrel
      | some w =>
          rw [ht] at hrel
          cases hrel with
          | some he =>
              obtain ⟨u, hu, he'⟩ := he.read hr
              exact ⟨u, .base ht hu, he'⟩

theorem Env.EndLifetimes.read_inv {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {π : Path} {w : Value} (hr : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ Value.EndLifetimes D (Γ.extend Ω.hidden []) v w := by
  cases hr with
  | base hl hr =>
      have hrel := h.lookup π.pos
      rw [hl] at hrel
      cases ht : Ω.lookup π.pos with
      | none => rw [ht] at hrel; cases hrel
      | some v =>
          rw [ht] at hrel
          cases hrel with
          | some he =>
              obtain ⟨u, hu, he'⟩ := he.read_inv hr
              exact ⟨u, .base ht hu, he'⟩

theorem Env.EndLifetimes.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Env.EndLifetimes D Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Ξ) (hn : Ω.noLifetimeFor Γ) (hcl : Ω.ClosedCycles) :
    Ω'.WeakWellFormed D Δ Ξ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have hl : Ω'.lookup i = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
    obtain ⟨v, hv, hval⟩ := h.read_inv (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))
    exact hval.weak_value hs.declsWf (hs.read hv) (hn.read hv)
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨v₁, h₁, he₁⟩ := h.read_inv hr'
    exact hs.loanUnique h₀ h₁ (he₀.ids.1.trans hid) (he₁.ids.1.trans hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨v₁, h₁, he₁⟩ := h.read_inv hr'
    exact hs.borrowUnique h₀ h₁ (he₀.ids.2.trans hid) (he₁.ids.2.trans hid')
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨tf₀, ts₀, rfl, htf⟩ := he₀.mutable_heads_back
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := hs.mlToMb h₀
    have hcf := (htf.wellFormedL_compat hs.declsWf (hs.read h₀).1.closed).2
      ((hs.read h₀).1).toL
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨vb, hb', heb⟩ := h.read hb
      obtain ⟨tp₀', tp', vc', rfl, htp, hvc⟩ := heb.mutable_heads
      have hcp := (htp.wellFormedL_compat hs.declsWf (hs.read hb).2.2.1.closed).2
        ((hs.read hb).2.2.1).toL
      exact ⟨π_b, β₀, β, tp₀', tp', vc', Or.inl hb', hcf.symm.trans (hc.trans hcp)⟩
    · obtain ⟨vb, hb', heb⟩ := h.read hb
      obtain ⟨tp₀', tp', tc', vc', rfl, htp, hvc⟩ := heb.mutable_heads
      have hcp := (htp.wellFormedL_compat hs.declsWf (hs.read hb).2.2.2.1.closed).2
        ((hs.read hb).2.2.2.1).toL
      exact ⟨π_b, β₀, β, tp₀', tp', vc', Or.inr ⟨tc', hb'⟩, hcf.symm.trans (hc.trans hcp)⟩
  · intro π ℓ β₀ β pin tp vc hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨pin₀, tp₀, vc₀, rfl, htp, hvc⟩ := he₀.mutable_heads_back
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨vl, hl', hel⟩ := h.read hl
    obtain ⟨tf', ts', rfl, htf⟩ := hel.mutable_heads
    have hcf := (htf.wellFormedL_compat hs.declsWf (hs.read hl).1.closed).2
      ((hs.read hl).1).toL
    have hcp := (htp.wellFormedL_compat hs.declsWf (hs.read h₀).2.2.1.closed).2
      ((hs.read h₀).2.2.1).toL
    exact ⟨π_l, vis, α₀, α, tf', ts', hl', hcf.symm.trans (hc.trans hcp)⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨A₀, tf₀, ts₀, rfl, rfl, htf⟩ := he₀.mutable_heads_back
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨vb, hb', heb⟩ := h.read hb
    obtain ⟨tp'₀, tp', tc'₀, tc', vc', rfl, hvc⟩ := heb.mutable_heads
    have hcf := (htf.wellFormedL_compat hs.declsWf (hs.read h₀).1.closed).2
      ((hs.read h₀).1).toL
    have hcc := hvc.weak_compat hs.declsWf (hs.read hb).2.2.1
      (hn.read (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
    exact ⟨π_b, β, tp'₀, tp', tc'₀, tc', vc', hb', hcc.symm.trans (hc.trans hcf)⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨A₀, sp₀, sp, sc₀, sc, vc₀, rfl, rfl, hvc⟩ := he₀.mutable_heads_back
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨vl, hl', hel⟩ := h.read hl
    obtain ⟨tf', ts', rfl, htf⟩ := hel.mutable_heads
    have hcf := (htf.wellFormedL_compat hs.declsWf (hs.read hl).1.closed).2
      ((hs.read hl).1).toL
    have hcc := hvc.weak_compat hs.declsWf (hs.read h₀).2.2.1
      (hn.read (h₀.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
    exact ⟨π_l, vis, α, tf', ts', hl', hcc.symm.trans (hc.trans hcf)⟩

  · intros; rename_i hl hb
    obtain ⟨vl, hl₀, hel⟩ := h.read_inv hl
    obtain ⟨vb, hb₀, heb⟩ := h.read_inv hb
    cases hel with
    | resLoan hv ht hp hc hf hn hts =>
        subst vl
        cases ht
        cases heb with
        | resBorrow hv ht hp' hn' hts' hf₀' hf' =>
            subst vb
            cases ht
            have hfl := (hf.wellFormedL_compat hs.declsWf (hs.read hl₀).2.2.2.2.1.closed).2
              ((hs.read hl₀).2.2.2.2.1).toL
            have hfb := (hf'.wellFormedL_compat hs.declsWf (hs.read hb₀).2.2.1.closed).2
              ((hs.read hb₀).2.2.1).toL
            exact hfl.symm.trans ((hs.rlRbCompat hl₀ hb₀).trans hfb)
        | lit hv ht | ifThenElse hv ht
        | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
        | deadMutBorrowNone hv ht | deadMutBorrowSome hv ht | cyclicMutLoan hv ht
        | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht
    | shrLoan hv ht
        | shrBorrow hv ht | deadShrBorrowNone hv ht | deadShrBorrowSome hv ht
        | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
        | activatedResBorrow hv ht | cyclicResBorrow hv ht | resLoan hv ht
        | activatedResLoan hv ht | cyclicResLoan hv ht | fnPtr hv ht
        | variants hv ht => cases ht
    | lit hv ht | ifThenElse hv ht
    | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
    | deadMutBorrowNone hv ht | deadMutBorrowSome hv ht | cyclicMutLoan hv ht
    | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht
    | shrLoan hv ht
    | shrBorrow hv ht | deadShrBorrowNone hv ht | deadShrBorrowSome hv ht
    | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
    | resBorrow hv ht | activatedResBorrow hv ht | cyclicResBorrow hv ht
    | activatedResLoan hv ht | cyclicResLoan hv ht | fnPtr hv ht
    | variants hv ht => cases ht
  · intros; rename_i hl hb
    obtain ⟨vl, hl₀, hel⟩ := h.read_inv hl
    obtain ⟨vb, hb₀, heb⟩ := h.read_inv hb
    cases hel with
    | cyclicResLoan hv ht hf hn hts hc =>
        subst vl
        cases ht
        cases heb with
        | cyclicResBorrow hv ht hp hn' hts' hf₀' hf' =>
            subst vb
            injection ht with hℓ hA hβ₀ hβ hf₀₁ hf₁ hp₁ hts₁
            subst hℓ hβ₀ hβ hf₀₁ hf₁ hp₁ hts₁
            /- The pre-state pair shares its stored set: the closed cycle of the
               borrow reaches a cyclic reserved loan with the borrow's set, which
               is the loan read above by loan uniqueness. -/
            obtain ⟨π_l', _, _, _, _, _, hl', _⟩ := hcl.2 hb₀
            have hpath := hs.loanUnique hl₀ hl' rfl rfl
            subst hpath
            have hAeq := hl₀.det hl'
            injection hAeq with _ _ hAeq
            subst hAeq
            have hfl := (hf.wellFormedL_compat hs.declsWf (hs.read hl₀).2.1.closed).2
              ((hs.read hl₀).2.1).toL
            have hfb := (hf'.wellFormedL_compat hs.declsWf (hs.read hb₀).2.1.closed).2
              ((hs.read hb₀).2.1).toL
            exact hfl.symm.trans ((hs.crlCrbCompat hl₀ hb₀).trans hfb)
        | lit hv ht | ifThenElse hv ht
        | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
        | deadMutBorrowNone hv ht | deadMutBorrowSome hv ht | cyclicMutLoan hv ht
        | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht
    | shrLoan hv ht
        | shrBorrow hv ht | deadShrBorrowNone hv ht | deadShrBorrowSome hv ht
        | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
        | resBorrow hv ht | activatedResBorrow hv ht | resLoan hv ht
        | activatedResLoan hv ht | cyclicResLoan hv ht | fnPtr hv ht
        | variants hv ht => cases ht
    | lit hv ht | ifThenElse hv ht
    | var hv ht | tuple hv ht | mutLoan hv ht | mutBorrow hv ht
    | deadMutBorrowNone hv ht | deadMutBorrowSome hv ht | cyclicMutLoan hv ht
    | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | virtualMutLoan hv ht | fakeMutLoan hv ht
    | shrLoan hv ht
    | shrBorrow hv ht | deadShrBorrowNone hv ht | deadShrBorrowSome hv ht
    | box hv ht | adt hv ht | cons hv ht | botNone hv ht | botSome hv ht
    | resBorrow hv ht | activatedResBorrow hv ht | cyclicResBorrow hv ht
    | resLoan hv ht | activatedResLoan hv ht | fnPtr hv ht | variants hv ht => cases ht

theorem Env.EndLifetimes.closedCycles {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (hc : Ω.ClosedCycles) : Ω'.ClosedCycles := by
  constructor
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨A₀, tf₀, ts₀, rfl, rfl, htf⟩ := he₀.mutable_heads_back
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hprefix⟩ := hc.1 h₀
    obtain ⟨vb, hb', heb⟩ := h.read hb
    obtain ⟨tp'₀, tp', tc'₀, tc', vc', rfl, hvc⟩ := heb.mutable_heads
    exact ⟨π_b, β, tp'₀, tp', tc'₀, tc', vc', hb', hprefix⟩
  · intro π ℓ A β₀ β f₀ f p ts hr
    obtain ⟨v₀, h₀, he₀⟩ := h.read_inv hr
    obtain ⟨A₀, pin₀, f₁, p₀, ts₀, rfl, rfl⟩ := he₀.cyclicReserved_heads_back
    obtain ⟨π_l, vis, β_l, f_l, ts_l, vc, hl, hprefix⟩ := hc.2 h₀
    obtain ⟨vl, hl', hel⟩ := h.read hl
    obtain ⟨f', ts', vc', rfl⟩ := hel.cyclicReserved_heads
    exact ⟨π_l, vis, β_l, f', ts', vc', hl', hprefix⟩

end BorrowCheck.LLBCA

end
