module

public import BorrowCheck.LLBCA.CyclicRefinement
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EqModCompList.forall₂ {D : BC.DeclCtx} {vs ws : List Value}
    (h : EqModCompList D vs ws) : List.Forall₂ (EqModComp D) vs ws := by
  cases h with
  | nil hv hw => subst vs; subst ws; exact .nil
  | cons hv h hd hw => subst vs; subst ws; exact .cons h hd.forall₂
termination_by vs.length

theorem EqModCompOpt.optionRel {D : BC.DeclCtx} {v w : Option Value}
    (h : EqModCompOpt D v w) : Option.Rel (EqModComp D) v w := by
  cases h with
  | none hv hw => subst v; subst w; exact .none
  | some hv h hw => subst v; subst w; exact .some h

private theorem repr_loan_compat {D : BC.DeclCtx} {α β : Option Lifetime}
    {τ τ' : BC.Ty} (h : BC.Compat D τ τ') :
    BC.Compat D (.mutLoan α τ) (.mutLoan β τ') :=
  (BC.Compat.mutLoan rfl h).trans (BC.Compat.mutLoan rfl (.refl)).symm

private theorem repr_shrLoan_compat {D : BC.DeclCtx} {α β : Option Lifetime}
    {τ τ' : BC.Ty} (h : BC.Compat D τ τ') :
    BC.Compat D (.shrLoan α τ) (.shrLoan β τ') :=
  (BC.Compat.shrLoan rfl h).trans (BC.Compat.shrLoan rfl (.refl)).symm

private theorem repr_bot_compat {D : BC.DeclCtx} {τ τ' : BC.Ty}
    (h : BC.Compat D τ τ') : BC.Compat D (.bot τ) (.bot τ') :=
  (BC.Compat.bot rfl h).trans (BC.Compat.bot rfl (.refl)).symm

private theorem repr_futures {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {τ τ' : BC.Ty} {ts ts' : List BC.Ty}
    (hc : BC.Compat D τ τ') (ht : ∀ t ∈ ts', BC.Compat D τ' t)
    (hw : τ.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) :
    (τ'.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts', t.WellFormed D Δ.toBC ∧ BC.Compat D τ' t) ∧
      BC.Compat D (latestFuture τ ts) (latestFuture τ' ts') := by
  have hw' : τ'.WellFormed D Δ.toBC := hc.wf_fwd hD hw.1
  have hts : ∀ t ∈ ts', t.WellFormed D Δ.toBC ∧ BC.Compat D τ' t := by
    intro t hm
    exact ⟨(ht t hm).wf_fwd hD hw', ht t hm⟩
  exact ⟨⟨hw', hts⟩, (weak_latestFutureWF hw.1 hw.2).2.symm.trans
    (hc.trans (weak_latestFutureWF hw' hts).2)⟩

private theorem repr_adt_fold {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {Td : BC.TypeDecl} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader}
    {ts : List BC.Ty} {vs : List Value}
    (hd : D.HasTypeDecl T Td)
    (hw : (Value.adt T n cons αs? ts vs ηs ζ φ).WeakWellFormed D Δ) :
    BC.Compat D (Value.adt T n cons αs? ts vs ηs ζ φ).toBC
      (.adt T ((αs?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts) := by
  obtain ⟨⟨Td', hd', hshape, hα, ht, hn, -, hf⟩, hvs, hargs⟩ := hw
  obtain rfl := hd.unique hd'
  cases cons with
  | false =>
      cases αs? with
      | none => simp at hshape
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          simp only [Value.toBC, Option.map_some, Option.getD_some]
          exact .refl
  | true =>
      have hnone := hshape.mp rfl
      subst αs?
      simp only [Option.map_none, Option.getD_none] at hf ⊢
      obtain ⟨hlen, hf⟩ := hf _ rfl
      simp only [Value.toBC]
      refine .consAdtOld (αs' := List.replicate Td.lifetimes.length none) rfl
        (by rw [coeLft_eq_map]) hd (by simp) rfl (fun _ _ => .refl) hn rfl ?_ ?_ ht
      · simpa only [List.length_map] using hlen
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map, CompatType] using hf i hi (by omega)

private theorem repr_literal_compat {D : BC.DeclCtx} {lit : BC.Literal.Val}
    {transparent transparent' : Bool} :
    BC.Compat D (.lit (Literal.toBC ⟨transparent, lit⟩))
      (.lit (Literal.toBC ⟨transparent', lit⟩)) := by
  cases transparent with
  | false =>
      cases transparent' with
      | false => exact .refl
      | true => exact (BC.Compat.literalValue rfl rfl).symm
  | true =>
      cases transparent' with
      | false => exact .literalValue rfl rfl
      | true => exact .refl

mutual

theorem EqModComp.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v w : Value} (h : EqModComp D v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    w.WeakWellFormed D Δ ∧ BC.Compat D v.toBC w.toBC := by
  cases h with
  | @lit v w q transparent transparent' lit hv hw' =>
      subst v; subst w
      have hc := repr_literal_compat (D := D) (transparent := transparent)
        (transparent' := transparent') (lit := lit)
      cases q with
      | none =>
          simp only [Value.toBC]
          exact ⟨trivial, hc⟩
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact ⟨trivial, hc⟩
          | true =>
              simp only [Value.toBC]
              exact ⟨trivial, (BC.Compat.symbolic rfl hc).trans
                (BC.Compat.symbolic rfl (.refl)).symm⟩
  | @ifThenElse v w inner inner' s b τ_i_0 τ τ' hv hw' hr hc =>
      subst v; subst w
      obtain ⟨hinner, hchild⟩ := hr.weak_compat hD hw.1
      have hnew : (Value.ifThenElse s b inner' τ_i_0 τ').WeakWellFormed D Δ :=
        ⟨hinner, hc.wf_fwd hD hw.2.1,
          hchild.symm.trans (hw.2.2.1.trans hc), hw.2.2.2.1.trans hc, hw.2.2.2.2⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hw.toBC hnew.toBC hw.toBC_closed hnew.toBC_closed ?_⟩
      cases b with
      | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.shape] using hc.toShape
      | true => simpa only [Value.toBC, ↓reduceIte, BC.Ty.shape] using hchild.toShape
  | var hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hv
      exact ⟨⟨τ, hl, ht, hcomp.symm.trans hc, hnew⟩, .refl⟩
  | tuple hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      refine ⟨hnew, .tuple rfl rfl hcomp.length_eq ?_⟩
      intro i hi
      exact hcomp.get hi (by simpa only [← hcomp.length_eq] using hi)
  | box hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      exact ⟨hnew, .box rfl rfl hcomp⟩
  | mutLoan hv hc ht hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := repr_futures hD hc ht hw
      refine ⟨hnew, ?_⟩
      rename_i vis ℓ α₀ α tf tf' ts ts'
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simp only [Value.toBC]
          exact repr_loan_compat (α := some α) (β := some α) hcomp
  | mutBorrow hv hc hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.1
      exact ⟨⟨hcomp.symm.trans (hw.1.trans hc), hnew,
        hc.wf_fwd hD hw.2.2.1, hc.symm.trans hw.2.2.2.1, hw.2.2.2.2⟩,
        .mutBorrow rfl rfl hc hcomp⟩
  | @deadMutBorrow v w α tp₀ tp tp' tc₀ tc tc' u u' hv hp hc hr hw' =>
      subst v; subst w
      have hcomp : BC.Compat D (.mutBorrow α tp tc) (.mutBorrow α tp' tc') :=
        .mutBorrow rfl rfl hp hc
      cases hr with
      | none hv hw' =>
          subst_vars
          simp only [Value.toBC]
          exact ⟨⟨hp.symm.trans (hw.1.trans hc),
            hp.wf_fwd hD hw.2.1,
            hc.wf_fwd hD hw.2.2.1,
            hp.symm.trans hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1.trans hc,
            hw.2.2.2.2.2.2⟩, hcomp⟩
      | some hv hr hw' =>
          subst_vars
          simp only [Value.toBC]
          obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.2.2.2.2.2.2.2
          exact ⟨⟨hp.symm.trans (hw.1.trans hc),
            hp.wf_fwd hD hw.2.1,
            hc.wf_fwd hD hw.2.2.1,
            hp.symm.trans hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1.trans hc,
            hw.2.2.2.2.2.2.1, hchild.symm.trans (hw.2.2.2.2.2.2.2.1.trans hcomp), hnew⟩, hcomp⟩
  | cyclicMutLoan hv hc ht hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := repr_futures hD hc ht hw
      refine ⟨hnew, ?_⟩
      rename_i vis ℓ _ α tf tf' ts ts'
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat hcomp
  | cyclicMutBorrow hv hp hc hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.2.1
      exact ⟨⟨hp.symm.trans (hw.1.trans hc), hchild.symm.trans (hw.2.1.trans hc),
        hnew, hp.wf_fwd hD hw.2.2.2.1,
        hc.wf_fwd hD hw.2.2.2.2.1,
        hp.symm.trans hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1.trans hc,
        hw.2.2.2.2.2.2.2.2⟩, .mutBorrow rfl rfl hp hc⟩
  | pinnedMutBorrow hv hp hc hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.2.1
      exact ⟨⟨hp.symm.trans (hw.1.trans hc), hchild.symm.trans (hw.2.1.trans hc),
        hnew, hp.wf_fwd hD hw.2.2.2.1,
        hc.wf_fwd hD hw.2.2.2.2.1,
        hp.symm.trans hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩,
        .mutBorrow rfl rfl hp hc⟩
  | virtualMutLoan hv hr hc ht hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.1
      obtain ⟨hfuture, hcomp⟩ := repr_futures hD hc ht hw.2.2
      exact ⟨⟨hnew, hchild.symm.trans (hw.2.1.trans hc), hfuture⟩,
        repr_loan_compat (α := some _) (β := some _) hcomp⟩
  | resLoan hv hw' hp hf hs hr =>
      subst v; subst w
      rename_i v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ'_p τ_f τ'_f τs τs'
      have hbc := hw.toBC
      have hbcc := hw.toBC_closed
      obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hc
      obtain ⟨hfuture, hcomp⟩ := repr_futures hD hf hs ⟨hwf, hts⟩
      have hnew : (Value.resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs').WeakWellFormed D Δ :=
        ⟨hcurrent, hchild.symm.trans (hcp.trans hp), hp.symm.trans (hpf.trans hf),
          hp.wf_fwd hD hwp, hfuture⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcc hnew.toBC_closed ?_⟩
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hcomp.toShape
          | true => simpa only [Value.toBC, BC.Ty.shape] using hcomp.toShape
      | true => simpa only [Value.toBC, BC.Ty.shape] using hchild.toShape
  | resBorrow hv hw' hp hf hs =>
      subst v; subst w
      rename_i res_b ℓ α₀ α β₀ β τ_p τ'_p τ_f_0 τ_f τ'_f τs τs'
      have hbc := hw.toBC
      have hbcc := hw.toBC_closed
      obtain ⟨hpf, hwp, hwf, hfpin, hwfpin, hts⟩ := hw
      obtain ⟨hcurrent, hcomp⟩ := repr_futures hD hp hs ⟨hwp, hts⟩
      have hnew : (Value.resBorrow res_b ℓ α₀ α τ'_p τs' β₀ β τ_f_0 τ'_f).WeakWellFormed D Δ :=
        ⟨hp.symm.trans (hpf.trans hf), hcurrent.1,
          hf.wf_fwd hD hwf, hf.symm.trans hfpin, hwfpin, hcurrent.2⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcc hnew.toBC_closed ?_⟩
      cases res_b with
      | false =>
          simp only [Value.toBC, BC.Ty.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
      | true =>
          simp only [Value.toBC, BC.Ty.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
  | activatedResLoan hv hw' hp hc hf hr =>
      subst v; subst w
      rename_i v_l v'_l α β τ_p τ'_p τ_c τ'_c τ_f τ'_f
      have hbc := hw.toBC
      have hbcc := hw.toBC_closed
      have hsrcBC := BC.Ty.WellFormed.resLoan_iff.mp hw.1
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hw.2.1
      have hnewBC : BC.Ty.WellFormed D Δ.toBC (.resLoan α τ'_p τ'_c β τ'_f) :=
        .resLoan rfl (hp.symm.trans (hsrcBC.1.trans hc)) (hp.symm.trans (hsrcBC.2.1.trans hf))
          (hp.wf_fwd hD hsrcBC.2.2.1) (hc.wf_fwd hD hsrcBC.2.2.2.1)
          (hf.wf_fwd hD hsrcBC.2.2.2.2.1)
      have hnew : (Value.activatedResLoan α τ'_p τ'_c β τ'_f v'_l).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (repr_loan_compat hf))⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcc hnew.toBC_closed ?_⟩
      simpa only [Value.toBC, BC.Ty.shape] using hc.toShape
  | activatedResBorrow hv hw' hp hf hr =>
      subst v; subst w
      rename_i v_b v'_b α β τ_p τ'_p τ_f τ'_f
      have hbc := hw.toBC
      have hbcc := hw.toBC_closed
      have hsrcBC := BC.Ty.WellFormed.resBorrow_iff.mp hw.1
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hw.2.1
      have hnewBC : BC.Ty.WellFormed D Δ.toBC (.resBorrow α τ'_p β τ'_f) :=
        .resBorrow rfl (hp.symm.trans (hsrcBC.1.trans hf)) (hp.wf_fwd hD hsrcBC.2.1)
          (hf.wf_fwd hD hsrcBC.2.2.1)
      have hnew : (Value.activatedResBorrow α τ'_p β τ'_f v'_b).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent,
          hchild.symm.trans (hw.2.2.trans (.mutBorrow rfl rfl hf hp))⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcc hnew.toBC_closed ?_⟩
      simp only [Value.toBC, BC.Ty.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape hp.toShape
  | cyclicResLoan hv hw' hf hs hr =>
      subst v; subst w
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hw.1
      obtain ⟨hfuture, hcomp⟩ := repr_futures hD hf hs hw.2
      refine ⟨⟨hcurrent, hfuture⟩, ?_⟩
      rename_i v_c v'_c vis ℓ _ β₀ β τ_f τ'_f τs τs'
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simp only [Value.toBC]
          exact repr_loan_compat (α := some β) (β := some β) hcomp
  | cyclicResBorrow hv hw' hp hf hs =>
      subst v; subst w
      obtain ⟨hfp, hwf, hfpin, hwfpin, hwp, hts⟩ := hw
      obtain ⟨hcurrent, hcomp⟩ := repr_futures hD hp hs ⟨hwp, hts⟩
      refine ⟨⟨hf.symm.trans (hfp.trans hp),
        hf.wf_fwd hD hwf, hf.symm.trans hfpin, hwfpin, hcurrent⟩, ?_⟩
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hf hcomp
  | fakeMutLoan hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | shrLoan hv hr hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      refine ⟨hnew, ?_⟩
      rename_i v v' vis vis' ℓ α
      cases vis with
      | false =>
          cases vis' with
          | false => simpa only [Value.toBC] using hcomp
          | true =>
              simp only [Value.toBC]
              exact (BC.Compat.shrLoan rfl hcomp.symm).symm
      | true =>
          cases vis' with
          | false =>
              simp only [Value.toBC]
              exact BC.Compat.shrLoan rfl hcomp
          | true =>
              simpa only [Value.toBC] using repr_shrLoan_compat hcomp
  | shrBorrow hv h₀ hc hw' =>
      subst v; subst w
      simp only [Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc),
        h₀.wf_fwd hD hw.2.1, hc.wf_fwd hD hw.2.2⟩, .shrBorrow rfl rfl hc⟩
  | @deadShrBorrow v w α τ₀ τ τ' u u' hv hc hr hw' =>
      subst v; subst w
      cases hr with
      | none hv hw' =>
          subst_vars
          simp only [Value.toBC]
          exact ⟨⟨hc.wf_fwd hD hw.1, hw.2.1.trans hc, hw.2.2⟩,
            .shrBorrow rfl rfl hc⟩
      | some hv hr hw' =>
          subst_vars
          simp only [Value.toBC]
          obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.2.2.2
          exact ⟨⟨hc.wf_fwd hD hw.1, hw.2.1.trans hc, hw.2.2.1,
            hchild.symm.trans (hw.2.2.2.1.trans (.shrBorrow rfl rfl hc)), hnew⟩,
            .shrBorrow rfl rfl hc⟩
  | @adt v w T n cons cons' αs? αs'? ts ts' vs ws ηs ζ ζ' φ φ'
      hv hshape hshape' harities hboth hlen hargs hr _ hex hη hφ hζ hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.1
      obtain ⟨⟨Td, hd, _, hα, ht, hn, hcons, hf⟩, hvs, hargsWf⟩ := hw
      have hα' : ∀ αs θ₀, αs'? = some (αs, θ₀) → αs.length = Td.lifetimes.length ∧
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ₀ ∧
          BC.Compat D θ₀ (.adt T (αs.map BC.LftVar.ofOpt) ts') := by
        intro αs θ₀ he
        have hc' : cons' = false := by
          cases hc : cons' with
          | false => rfl
          | true => simp [hshape'.mp hc] at he
        have hc : cons = false := by
          cases hc : cons with
          | false => rfl
          | true => exact absurd (hex (by rw [hc, hc']; decide)).1 (by rw [hc]; decide)
        cases hs : αs? with
        | none => simp [hshape.mpr hs] at hc
        | some p =>
            obtain ⟨αs₀, θ'₀⟩ := p
            have hp := hboth αs₀ θ'₀ αs θ₀ hs he
            simp only [Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            obtain ⟨h₁, h₂, h₃, h₄⟩ := hα αs₀ θ'₀ hs
            exact ⟨h₁, h₂, h₃, adtHeader_compat_args h₄ rfl hlen hargs⟩
      have hchoose : ∀ as? : Option AdtHeader,
          (∀ as θ, as? = some (as, θ) → as.length = Td.lifetimes.length) →
          ((as?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).length =
            Td.lifetimes.length := by
        intro as? ha
        cases as? with
        | none => simp
        | some p =>
            obtain ⟨as, θ⟩ := p
            exact ha as θ rfl
      have hheader : BC.Compat D
          (.adt T ((αs?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts)
          (.adt T ((αs'?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts') :=
        .adt (by rw [coeLft_eq_map]) (by rw [coeLft_eq_map])
          ((hchoose αs? (fun a t h => (hα a t h).1)).trans
            (hchoose αs'? (fun a t h => (hα' a t h).1)).symm) hlen hargs
      have hheaderSrc : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (((αs?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map BC.LftVar.ofOpt) ts) :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simpa using (hchoose αs? (fun a t h => (hα a t h).1)).symm, ht.symm⟩,
            fun t h => (hargsWf t h).toL⟩
      have hheaderWf : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (((αs'?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map BC.LftVar.ofOpt) ts') :=
        by
          have h := (hheader.wellFormedL_iff hD (by
            rw [coeLft_eq_map]
            exact ⟨fun _ hα => BC.LftVar.closed_of_mem_map_ofOpt hα,
              BC.Tys.LC_iff.mpr (fun t h => (hargsWf t h).closed t)⟩)).mp
            (by rw [coeLft_eq_map]; exact hheaderSrc)
          rwa [coeLft_eq_map] at h
      have hargsWf' : ∀ t ∈ ts', BC.Ty.WellFormed D Δ.toBC t := by
        intro t hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hargs i (by omega)).wf_fwd hD (hargsWf _ (List.getElem_mem _))
      have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
        have hs := hheader.toShape
        simpa only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] using hs
      have hcons' : cons' = true → ηs = [] ∧ ζ' = none ∧ φ' = false := by
        intro hc'
        subst hc'
        refine ⟨?_, by simp [hζ], by simp [hφ]⟩
        by_contra hne
        exact Bool.false_ne_true ((hη hne).2.symm.trans rfl)
      have hw' : (Value.adt T n cons' αs'? ts' ws ηs ζ' φ').WeakWellFormed D Δ := by
        refine ⟨⟨Td, hd, hshape', hα', hlen.symm.trans ht, hn, hcons', ?_⟩, hnew, hargsWf'⟩
        dsimp only
        intro fields he
        subst fields
        obtain ⟨hlenf, hf⟩ := hf _ rfl
        have hlenf' :
            (Td.fieldTypes n ((αs?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).length =
            (Td.fieldTypes n ((αs'?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        have hlenv := hr.forall₂.length_eq
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n
            ((αs?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
        have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hheaderSrc hheaderWf hshapes
          (fun t h => (hargsWf t h).closed) (fun t h => (hargsWf' t h).closed) i hif' hif
        have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
        simp only [List.get_eq_getElem, List.getElem_map] at hchild
        exact hchild.symm.trans ((hf i hiv hif').trans hfield)
      have hw : (Value.adt T n cons αs? ts vs ηs ζ φ).WeakWellFormed D Δ :=
        ⟨⟨Td, hd, hshape, hα, ht, hn, hcons, hf⟩, hvs, hargsWf⟩
      exact ⟨hw', (repr_adt_fold hd hw).trans (hheader.trans (repr_adt_fold hd hw').symm)⟩
  | @variants v w T Td₀ n ts ts' vs ws V V' σ hv hw' hd₀ hlenτ₀ harity₀ hτs₀ hVV hV'len hnone' hincl
      hlenμ hμ hσ hlnew hcnew hr =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.2
      have hsrc := hw.toBC
      have hsrcC := hw.toBC_closed
      obtain ⟨-, ⟨Td, hd, hn, hV, hf⟩, -⟩ := hw
      subst hσ
      obtain rfl : Td = Td₀ := hd.unique hd₀
      have hV' : (BC.Ty.variants T ts'
          (V'.set n (some (Td.fieldTypes n Td.emptyLftArgs ts')))).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.variants_retarget_set hD hV hd₀ hn hlenτ₀ hτs₀ hVV hlenμ hμ hlnew hcnew
      have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
        refine List.ext_getElem (by simp [hlenτ₀]) fun i hi hi' => ?_
        simp only [List.getElem_map]
        exact (hτs₀ i (by simpa using hi)).toShape
      obtain ⟨hargs, ⟨Td₁, hd₁, hlenτ, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
      obtain ⟨hargs', ⟨Td₂, hd₂, hlenτ', -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV'.toL
      obtain rfl := hd.unique hd₁
      obtain rfl := hd.unique hd₂
      have hheaderSrc : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (Td.emptyLftArgs.map BC.LftVar.ofOpt) ts) :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simp [BC.TypeDecl.emptyLftArgs], hlenτ⟩, hargs⟩
      have hheaderWf : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (Td.emptyLftArgs.map BC.LftVar.ofOpt) ts') :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simp [BC.TypeDecl.emptyLftArgs], hlenτ'⟩, hargs'⟩
      have hcl : ∀ t ∈ ts, t.Closed := by
        have hc := hV.closed
        simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
        exact BC.Tys.LC_iff.mp hc.1
      have hcl' : ∀ t ∈ ts', t.Closed := by
        have hc := hV'.closed
        simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
        exact BC.Tys.LC_iff.mp hc.1
      have hw'' : (Value.variants T n ts' ws V').WeakWellFormed D Δ := by
        refine ⟨hnone', ⟨Td, hd, hn, hV', ?_⟩, hnew⟩
        intro fields he
        subst fields
        obtain ⟨hlenf, hf⟩ := hf _ rfl
        have hlenf' : (Td.fieldTypes n Td.emptyLftArgs ts).length =
            (Td.fieldTypes n Td.emptyLftArgs ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        have hlenv := hr.forall₂.length_eq
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n Td.emptyLftArgs ts).length := by omega
        have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hheaderSrc hheaderWf hshapes
          hcl hcl' i hif' hif
        have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
        simp only [List.get_eq_getElem, List.getElem_map] at hchild
        exact hchild.symm.trans ((hf i hiv hif').trans hfield)
      refine ⟨hw'', BC.Compat.ofShapeRec hsrc hw''.toBC hsrcC hw''.toBC_closed ?_⟩
      simp only [Value.toBC, BC.Ty.shape, hshapes]
  | @variantsCons v w T n ts ts' vs ws V hv hw' hlen hargsC hr =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.2
      have hsrc := hw.toBC
      have hsrcC := hw.toBC_closed
      obtain ⟨-, ⟨Td, hd, hn, hV, hf⟩, -⟩ := hw
      obtain ⟨hargs, ⟨Td₁, hd₁, hlenτ, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
      obtain rfl := hd.unique hd₁
      have hcl : ∀ t ∈ ts, t.Closed := by
        have hc := hV.closed
        simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
        exact BC.Tys.LC_iff.mp hc.1
      have hargsWf' : ∀ t ∈ ts', BC.Ty.WellFormed D Δ.toBC t := by
        intro t hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hargsC i (by omega)).wf_fwd hD (hV.variants_inv.1 _ (List.getElem_mem _))
      have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
        refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
        simp only [List.getElem_map]
        exact (hargsC i (by simpa using hi)).toShape
      have hheaderSrc : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (Td.emptyLftArgs.map BC.LftVar.ofOpt) ts) :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simp [BC.TypeDecl.emptyLftArgs], hlenτ⟩, hargs⟩
      have hheaderWf : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (Td.emptyLftArgs.map BC.LftVar.ofOpt) ts') :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simp [BC.TypeDecl.emptyLftArgs], by omega⟩,
            fun t h => (hargsWf' t h).toL⟩
      have hw'' : (Value.adt T n true none ts' ws [] none false).WeakWellFormed D Δ := by
        refine ⟨⟨Td, hd, by simp, (fun _ _ h => nomatch h), by omega, hn,
          fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩, hnew, hargsWf'⟩
        simp only [Option.map_none, Option.getD_none]
        intro fields he
        subst fields
        obtain ⟨hlenf, hf⟩ := hf _ rfl
        have hlenf' : (Td.fieldTypes n Td.emptyLftArgs ts).length =
            (Td.fieldTypes n (List.replicate Td.lifetimes.length none) ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        have hlenv := hr.forall₂.length_eq
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n Td.emptyLftArgs ts).length := by omega
        have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hheaderSrc hheaderWf hshapes
          hcl (fun t h => (hargsWf' t h).closed) i hif' hif
        have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
        simp only [List.get_eq_getElem, List.getElem_map] at hchild
        exact hchild.symm.trans ((hf i hiv hif').trans hfield)
      refine ⟨hw'', BC.Compat.ofShapeRec hsrc hw''.toBC hsrcC hw''.toBC_closed ?_⟩
      simp only [Value.toBC, BC.Ty.shape, hshapes]
  | @fnPtr v w f τs τ_fn τ'_fn τ_fn_0 hv hfn hw' =>
      subst v; subst w
      obtain ⟨hτs, hτ, f_d, hf, ⟨n, κs, hc⟩, hlτ, hc₀, hw₀⟩ := hw
      exact ⟨⟨hτs, hfn.wf_fwd hD hτ, f_d, hf, ⟨n, κs, hc.1, hc.2.trans hfn⟩, hlτ, hc₀.trans hfn,
          hw₀⟩,
        by simpa only [Value.toBC] using hfn⟩
  | bot hv hc hr hw' =>
      subst v; subst w
      cases hr with
      | none hv hw' =>
          subst_vars
          simp only [Value.toBC]
          exact ⟨hc.wf_fwd hD hw, repr_bot_compat hc⟩
      | some hv hr hw' =>
          subst_vars
          simp only [Value.toBC]
          obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.1
          exact ⟨⟨hchild.symm.trans (hw.1.trans hc), hnew,
            hc.wf_fwd hD hw.2.2⟩, repr_bot_compat hc⟩
termination_by sizeOf v

theorem EqModCompList.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs ws : List Value} (h : EqModCompList D vs ws) (hD : D.WellFormed)
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ ws ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (ws.map Value.toBC) := by
  cases h with
  | nil hv hw' => subst vs; subst ws; exact ⟨trivial, .nil⟩
  | cons hv h hd hw' =>
      subst vs; subst ws
      obtain ⟨hnew, hc⟩ := h.weak_compat hD hw.1
      obtain ⟨hnews, hcs⟩ := hd.weak_compat hD hw.2
      exact ⟨⟨hnew, hnews⟩, .cons hc hcs⟩
termination_by sizeOf vs

end

end BorrowCheck.LLBCA

end
