module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicFutureObservations
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransportB

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem shrLoan_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Value.shape]

private theorem adt_shape (T : String) (n : Nat) (cons : Bool)
    (αs : Option (List (Option Lifetime))) (τs : List BC.Value) (vs : List Value)
    (ηs : List Lifetime) :
    (Value.adt T n cons αs τs vs ηs).toBC.shape = .adt T (τs.map BC.Value.shape) := by
  cases cons with
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Value.shape]
      | some αs => simp only [Value.toBC, BC.Value.shape]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem ml_shape (vis : Bool) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape = (latestFuture τ_f τs).shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Value.shape]

private theorem cml_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC.shape = (latestFuture τ_f τs).shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Value.shape]

private theorem resLoan_shape (res : Bool) (ℓ : LoanId) (a₀ : Lifetime) (α : Option Lifetime)
    (p : BC.Value) (c : Value) (vis : Bool) (b₀ : Lifetime) (β : Option Lifetime)
    (f : BC.Value) (ts : List BC.Value) :
    (Value.resLoan res ℓ a₀ α p c vis b₀ β f ts).toBC.shape =
      if res then c.toBC.shape else (latestFuture f ts).shape := by
  cases res with
  | false =>
      cases vis with
      | false => simp only [Value.toBC, Bool.false_eq_true, if_false]
      | true => simp only [Value.toBC, BC.Value.shape, Bool.false_eq_true, if_false]
  | true => simp only [Value.toBC, BC.Value.shape, if_true]

private theorem crl_shape (vis : Bool) (ℓ : LoanId) (b₀ β : Lifetime)
    (f : BC.Value) (ts : List BC.Value) (c : Value) :
    (Value.cyclicResLoan vis ℓ Α_c b₀ β f ts c).toBC.shape = (latestFuture f ts).shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Value.shape]

private theorem latest_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ σ : BC.Value} {τs σs : List BC.Value}
    (hs : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs τs)
    (h : σ.shape = τ.shape) :
    (latestFuture σ σs).shape = (latestFuture τ τs).shape := by
  induction hs generalizing τ σ with
  | nil => exact h
  | cons hhead htail ih => exact ih hhead.toShape

mutual
/-- Cyclic representation preserves shape, not arbitrary local BC conversion. -/
theorem CyclicRepr.toBC_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ_s v w) :
    w.toBC.shape = v.toBC.shape := by
  unfold CyclicRepr at h
  split at h
  case h_1 => obtain ⟨rfl, rfl⟩ := h; rfl
  case h_2 => obtain ⟨rfl, hc⟩ := h; simp only [Value.toBC]
  case h_3 =>
      simp only [Value.toBC, BC.Value.shape, List.map_map, Function.comp_def,
        CyclicReprList.toBC_shape h]
  case h_4 =>
      simp only [Value.toBC, BC.Value.shape, CyclicRepr.toBC_shape h]
  case h_5 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hx⟩ := h
      simp only [ml_shape, ViewExt.shape hx]
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, hs⟩ := h
      simp only [Value.toBC, BC.Value.shape, hs.toShape]
  case h_6 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape, CyclicRepr.toBC_shape hc]
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      simp only [Value.toBC]
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hx, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape, ViewExt.shape hx]
  case h_10 =>
      obtain ⟨rfl, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape, CyclicRepr.toBC_shape hc]
  case h_25 =>
      obtain ⟨rfl, hc⟩ := h
      simp only [Value.toBC, CyclicRepr.toBC_shape hc]
  case h_11 =>
      obtain ⟨-, rfl, rfl, hc⟩ := h
      simp only [shrLoan_shape, CyclicRepr.toBC_shape hc]
  case h_13 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  case h_14 =>
      obtain ⟨rfl, hc⟩ := h
      simp only [Value.toBC]
  case h_15 =>
      obtain ⟨rfl, rfl, rfl, hq, hc⟩ := h
      simp only [adt_shape]
  case h_16 =>
      obtain ⟨rfl, rfl, rfl, rfl, hb, σs₀, hs, hx⟩ := h
      rw [cml_shape, cml_shape, ViewExt.shape hx]
      exact latest_shape hs hb.toShape
  case h_17 =>
      obtain ⟨he, hx, hc⟩ := h
      cases he
      simp only [resLoan_shape, CyclicRepr.toBC_shape hc, ViewExt.shape hx]
  case h_19 =>
      obtain ⟨he, hf, hc⟩ := h
      cases he
      simp only [Value.toBC, BC.Value.shape]
  case h_20 =>
      obtain ⟨he, hp, hc⟩ := h
      cases he
      simp only [Value.toBC, BC.Value.shape, hp.toShape]
  case h_21 =>
      obtain ⟨he, hx, hc⟩ := h
      cases he
      simp only [crl_shape, ViewExt.shape hx]
  case h_18 =>
      obtain ⟨he, σs, hviews, hx⟩ := h
      cases he
      simp only [Value.resBorrow_toBC_shape]
      rw [ViewExt.shape hx]
      exact congrArg (BC.Shape.mutBorrow _) (latest_shape hviews rfl)
  case h_22 =>
      obtain ⟨he, hp, σs, hviews, hx⟩ := h
      cases he
      simp only [Value.toBC, BC.Value.shape]
      rw [ViewExt.shape hx]
      exact congrArg (BC.Shape.mutBorrow _) (latest_shape hviews hp.toShape)
  case h_23 =>
      obtain ⟨rfl, rfl, rfl, ⟨F, hF⟩, hc⟩ := h
      have hτs : _ := hF.toShape.symm
      simp only [Value.toBC]
      split
      · simp only [BC.Value.shape, CyclicRepr.toBC_shape hc]
      · simp only [BC.Value.shape, hτs]
  case h_24 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_26 => cases h
termination_by sizeOf v

theorem CyclicReprList.toBC_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx}
    {vs ws : List Value} (h : CyclicReprList D Δ Γ_s vs ws) :
    ws.map (fun v => v.toBC.shape) = vs.map (fun v => v.toBC.shape) := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [List.map_cons, CyclicRepr.toBC_shape h.1, CyclicReprList.toBC_shape h.2]
termination_by sizeOf vs
end

theorem CyclicRepr.compatType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γwf : LftCtx} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ_s v w)
    (hv : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (hc : CompatType D v τ) : CompatType D w τ := by
  have hold : BC.Compat D v.toBC τ := hc
  have hτ := (BC.Compat.wellFormedL_iff hD hold).mp hv.toBC
  have hτc := (BC.Compat.closed_iff hD hold).mp (hv.weak hD).toBC_closed
  exact BC.Compat.ofShapeRec hw.toBC hτ (hw.weak hD).toBC_closed hτc
    (h.toBC_shape.trans hold.toShape)

/-- Old shared observations survive structural cyclic changes. The base bound
    is transported explicitly to the typing context, including killed contexts.
    The two actual local WF facts supply compatibility and new-base typing. -/
theorem CyclicRepr.sharedSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s : LftCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Value}
    (hD : D.WellFormed) (hΓ : BC.Ctx.Le Γ_s Γ)
    (hrel : CyclicRepr D Δ Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (hm : m.IsShared)
    (h : SharedSubtypeVT D Δ Γ m v σ) : SharedSubtypeVT D Δ Γ m w σ := by
  induction h generalizing w Γwf Α₀ Α₁ allow₀ allow₁ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hΓ hrel hsrc hw hm)
  | resBorrowRight ht hi ih =>
      exact .resBorrowRight ht (ih hΓ hrel hsrc hw hm)
  | resLoan hv ha hb hp hc hmem hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .resLoan rfl ha hb hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1 hm.strict_isShared)
        (ViewExt.mem hx hmem) hs
  | resLoanExists hv hmE hμ ha hb hp hc hmem hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .resLoanExists rfl hmE hμ ha hb hp
        (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1
          ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _))
        (ViewExt.mem hx hmem) hs
  | resBorrow hv ha hb hmem hf hs =>
      rw [hv] at hrel
      obtain ⟨ts', rfl, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .resBorrow rfl ha hb List.mem_cons_self hf hs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        refine .resBorrow rfl ha hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hf
          (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hm ?_) hs)
        refine .resBorrow rfl rfl (.refl rfl) (.refl rfl) ?_ (.refl rfl)
        exact (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha
  | resBorrowExists hv hmE ha hb hmem hp hs =>
      rw [hv] at hrel
      obtain ⟨ts', rfl, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .resBorrowExists rfl hmE ha hb List.mem_cons_self hp hs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        refine .resBorrowExists rfl hmE ha hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hp
          (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hm ?_) hs)
        refine .resBorrow rfl rfl (.refl rfl) (.refl rfl) ?_ (.refl rfl)
        exact (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha
  | cyclicResLoan hv hb hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .cyclicResLoan rfl hb (ViewExt.mem hx hmem) hs
  | cyclicResLoanExists hv hmE hb hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .cyclicResLoanExists rfl hmE hb (ViewExt.mem hx hmem) hs
  | cyclicResBorrow hv ht hb hmem hf hc =>
      rw [hv] at hrel hsrc
      obtain ⟨p', ts', rfl, hbase, σs, hviews, hx⟩ := hrel.invert
      have hp := (hbase.toSharedRec).mono hΓ
      have hst := hm.strict_isShared
      rcases List.mem_cons.mp hmem with he | hmem
      · subst he
        exact .cyclicResBorrow rfl ht hb List.mem_cons_self hf
          (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hst hp) hc)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        exact .cyclicResBorrow rfl ht hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hf
          (BC.ExtSubtype.trans_ext
            (BC.SharedSubtype.toExt hst (BC.SharedSubtype.mono hΓ (hviews.get hi' hi))) hc)
  | cyclicResBorrowExists hv ht hmE hb hmem hp hs =>
      have hτw := ((SharedSubtypeVT.cyclicResBorrowExists hv ht hmE hb hmem hp hs).wellFormed
        hD hsrc).toWF ((SharedSubtypeVT.cyclicResBorrowExists hv ht hmE hb hmem hp hs).closed
          hD hsrc)
      rw [hv] at hrel hsrc
      obtain ⟨p', ts', rfl, hbase, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hmem with he | hmem
      · subst he
        exact .cyclicResBorrowExists rfl ht hmE hb List.mem_cons_self hp
          (Pin.cons_wfc hD (ht ▸ hτw) (BC.SharedSubtype.toExt hm
            (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl)
              ((hbase.toSharedRec).mono hΓ).of_empty_alpha)) hs)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        exact .cyclicResBorrowExists rfl ht hmE hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hp
          (Pin.cons_wfc hD (ht ▸ hτw) (BC.SharedSubtype.toExt hm
            (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl)
              (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha)) hs)
  | activatedResLoan hv ht hd hp hc hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoan rfl ht hd hp hc (ih hΓ hr hsrc.2.2.1 hw.2.2.1 hm)
  | activatedResBorrow hv ht hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, p', rfl, hp, hr⟩ := hrel.invert
      exact .activatedResBorrow rfl ht (ih hΓ hr hsrc.2.1 hw.2.1 hm)
  | activatedResLoanSkip hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoanSkip rfl (ih hΓ hr hsrc.2.2.1 hw.2.2.1 hm)
  | activatedResBorrowSkip hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, p', rfl, hp, hr⟩ := hrel.invert
      exact .activatedResBorrowSkip rfl (ih hΓ hr hsrc.2.1 hw.2.1 hm)
  | ghost hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .ghost rfl (ih hΓ hr hsrc hw hm)
  | lit hv hσ hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .lit rfl hσ hs
  | fnPtr hv hτ hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .fnPtr rfl hτ hs
  | var hv hσ hx =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      exact .var rfl hσ hx
  | tuple hv hσ hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .tuple rfl hσ (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc i (by omega)) (Values.WellFormed.get hw i hi) hm
  | mutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrow rfl hσ hge hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1 hm.strict_isShared)
  | mutBorrowExists hv hσ hmE hγ hβ hp hc hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrowExists rfl hσ hmE hγ hβ hp
        (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1 (hm.cross_isShared _ _)) hs
  | cyclicMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicMutBorrow rfl hσ hge hp hc
  | cyclicMutBorrowExists hv hσ hmE hge hp hc =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicMutBorrowExists rfl hσ hmE hge hp hc
  | deadMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrow rfl hσ hge hp hc
  | deadMutBorrowExists hv hσ hmE hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrowExists rfl hσ hmE hge hp hc
  | shrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert
      exact .shrBorrow rfl hσ hge hs
  | deadShrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadShrBorrow rfl hσ hge hs
  | mutLoan hv hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨τs', rfl, hx⟩ := hrel.invert
      exact .mutLoan rfl hge (ViewExt.mem hx hmem) hs
  | mutLoanExists hv hmE hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨τs', rfl, hx⟩ := hrel.invert
      exact .mutLoanExists rfl hmE hge (ViewExt.mem hx hmem) hs
  | virtualMutLoan hv hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, τs', rfl, hx, hr⟩ := hrel.invert
      exact .virtualMutLoan rfl hge (ViewExt.mem hx hmem) hs
  | virtualMutLoanExists hv hmE hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, τs', rfl, hx, hr⟩ := hrel.invert
      exact .virtualMutLoanExists rfl hmE hge (ViewExt.mem hx hmem) hs
  | @cyclicMutLoan Γ m v τ vis ℓ Α_c α β τ_f τ_view τs hv hmem hs =>
      rw [hv] at hrel
      obtain ⟨σ_f, σs, rfl, hbase, σs₀, hseq, xs, rfl, -⟩ := hrel.invert
      have hseq' : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs₀ τs := by
        exact hseq.imp (fun _ _ h => BC.SharedSubtype.mono hΓ h)
      exact cyclic_future_observation (τs' := σs₀) (xs := xs) hm hD
        (fun σ hσ => (List.mem_cons.mp hσ).elim (fun he => he ▸ hw.2.2.2.1) (hw.2.2.2.2 σ))
        (BC.SharedSubtype.mono hΓ hbase) hseq' hmem hs
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoan rfl hσ hle (ih hΓ hr hsrc hw hm.strict_isShared)
  | fakeMutLoanExists hv hσ hmE hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanExists rfl hσ hmE hle
        (ih hΓ hr hsrc hw BC.ExtSubtypeMode.isShared_sharedStrict)
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, τs', rfl, -, hr⟩ := hrel.invert
      exact .virtualMutLoanSkip rfl (ih hΓ hr hsrc.1 hw.1 hm)
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanSkip rfl (ih hΓ hr hsrc hw hm)
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨vis', c, rfl, -, hr⟩ := hrel.invert
      exact .shrLoan rfl hσ (ih hΓ hr hsrc.2 hw.2 hm)
  | box hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .box rfl hσ (ih hΓ hr hsrc hw hm)
  | botBot hv hσ hc =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .botBot rfl hσ hc
  | botEnter hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .botEnter rfl (ih hΓ hr hsrc.2.2.1 hw.2.2.1 hm)
  | adt hv hσ hT hlenα hlenτ hc hn hη hηρ hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hσ hT hlenα hlenτ hc hn hη hηρ hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi) hm
  | adtView hv hσ hmE hT hlenα hlenτ hc hn hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .adtView rfl hσ hmE hT hlenα hlenτ hc hn hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi) hm
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi) hm
  | bot hσ hc => exact .bot hσ (hrel.compatType hD hsrc hw hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨vis', c, rfl, -, hr⟩ := hrel.invert
      exact .shrLoanLeft rfl (ih hΓ hr hsrc.2 hw.2 hm)
  | @mutLoanRight Γ m v σ α τ hσ hs ih =>
      exact .mutLoanRight hσ (ih (LftCtx.kill_toLftCtx Γ α ▸
        hΓ.trans (BC.Ctx.Le.kill_self _ _)) hrel hsrc hw
        BC.ExtSubtypeMode.isShared_sharedStrict)
  | mutLoanRightExists hσ hmE hs hb ih =>
      exact .mutLoanRightExists hσ hmE (ih hΓ hrel hsrc hw hm) hb
  | resBorrowRightExists hσ hmE hs hb ih =>
      exact .resBorrowRightExists hσ hmE (ih hΓ hrel hsrc hw hm) hb
  | lower hmE hle hs ih =>
      exact .lower hmE hle (ih hΓ hrel hsrc hw (BC.ExtSubtypeMode.isShared_sharedExists _))
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hΓ hrel hsrc hw hm)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, τ', rfl, -, hr⟩ := hrel.invert
      exact .ifThenElseTrue rfl ht (ih hΓ hr hsrc.1 hw.1 hm) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, τ', rfl, -, hr⟩ := hrel.invert
      exact .ifThenElseFalse rfl ht hi (ih hΓ hr hsrc.1 hw.1 hm)


/-- Old bounded shared observations survive structural cyclic changes. The base bound
    is transported explicitly to the typing context, including killed contexts.
    The two actual local WF facts supply compatibility and new-base typing. -/
theorem CyclicRepr.sharedSubtypeB {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)}
    {Γ_s : LftCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Value}
    (hD : D.WellFormed) (hΓ : BC.Ctx.Le Γ_s Γ)
    (hrel : CyclicRepr D Δ Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (hm : m.IsShared)
    (h : SharedSubtypeVTB D Δ U Γ m v σ) : SharedSubtypeVTB D Δ U Γ m w σ := by
  induction h generalizing w Γwf Α₀ Α₁ allow₀ allow₁ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hΓ hrel hsrc hw hm)
  | resBorrowRight ht hi ih =>
      exact .resBorrowRight ht (ih hΓ hrel hsrc hw hm)
  | resLoan hv ha hb hp hc hmem hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .resLoan rfl ha hb hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1 hm.strict_isShared)
        (ViewExt.mem hx hmem) hs
  | resLoanExists hv hmE hμ hμU ha hb hp hc hmem hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .resLoanExists rfl hmE hμ hμU ha hb hp
        (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1
          ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _))
        (ViewExt.mem hx hmem) hs
  | resBorrow hv ha hb hmem hf hs =>
      rw [hv] at hrel
      obtain ⟨ts', rfl, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .resBorrow rfl ha hb List.mem_cons_self hf hs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        refine .resBorrow rfl ha hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hf
          (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hm ?_) hs)
        refine .resBorrow rfl rfl (.refl rfl) (.refl rfl) ?_ (.refl rfl)
        exact (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha
  | resBorrowExists hv hmE ha hb hmem hp hs =>
      rw [hv] at hrel
      obtain ⟨ts', rfl, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .resBorrowExists rfl hmE ha hb List.mem_cons_self hp hs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        refine .resBorrowExists rfl hmE ha hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hp
          (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hm ?_) hs)
        refine .resBorrow rfl rfl (.refl rfl) (.refl rfl) ?_ (.refl rfl)
        exact (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha
  | cyclicResLoan hv hb hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .cyclicResLoan rfl hb (ViewExt.mem hx hmem) hs
  | cyclicResLoanExists hv hmE hb hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .cyclicResLoanExists rfl hmE hb (ViewExt.mem hx hmem) hs
  | cyclicResBorrow hv ht hb hmem hf hc =>
      rw [hv] at hrel hsrc
      obtain ⟨p', ts', rfl, hbase, σs, hviews, hx⟩ := hrel.invert
      have hp := (hbase.toSharedRec).mono hΓ
      have hst := hm.strict_isShared
      rcases List.mem_cons.mp hmem with he | hmem
      · subst he
        exact .cyclicResBorrow rfl ht hb List.mem_cons_self hf
          (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hst hp) hc)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        exact .cyclicResBorrow rfl ht hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hf
          (BC.ExtSubtype.trans_ext
            (BC.SharedSubtype.toExt hst (BC.SharedSubtype.mono hΓ (hviews.get hi' hi))) hc)
  | cyclicResBorrowExists hv ht hmE hb hmem hp hs =>
      have hτw := ((SharedSubtypeVTB.cyclicResBorrowExists hv ht hmE hb hmem hp hs).toVT.wellFormed
        hD hsrc).toWF ((SharedSubtypeVTB.cyclicResBorrowExists hv ht hmE hb hmem hp hs).toVT.closed
          hD hsrc)
      rw [hv] at hrel hsrc
      obtain ⟨p', ts', rfl, hbase, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hmem with he | hmem
      · subst he
        exact .cyclicResBorrowExists rfl ht hmE hb List.mem_cons_self hp
          (PinB.cons hD (ht ▸ hτw) (BC.SharedSubtype.toExt hm
            (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl)
              ((hbase.toSharedRec).mono hΓ).of_empty_alpha)) hs)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        exact .cyclicResBorrowExists rfl ht hmE hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hp
          (PinB.cons hD (ht ▸ hτw) (BC.SharedSubtype.toExt hm
            (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl)
              (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha)) hs)
  | activatedResLoan hv ht hd hp hc hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoan rfl ht hd hp hc (ih hΓ hr hsrc.2.2.1 hw.2.2.1 hm)
  | activatedResBorrow hv ht hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, p', rfl, hp, hr⟩ := hrel.invert
      exact .activatedResBorrow rfl ht (ih hΓ hr hsrc.2.1 hw.2.1 hm)
  | activatedResLoanSkip hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoanSkip rfl (ih hΓ hr hsrc.2.2.1 hw.2.2.1 hm)
  | activatedResBorrowSkip hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, p', rfl, hp, hr⟩ := hrel.invert
      exact .activatedResBorrowSkip rfl (ih hΓ hr hsrc.2.1 hw.2.1 hm)
  | ghost hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .ghost rfl (ih hΓ hr hsrc hw hm)
  | lit hv hσ hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .lit rfl hσ hs
  | fnPtr hv hτ hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .fnPtr rfl hτ hs
  | var hv hσ hx =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      exact .var rfl hσ hx
  | tuple hv hσ hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .tuple rfl hσ (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc i (by omega)) (Values.WellFormed.get hw i hi) hm
  | mutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrow rfl hσ hge hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1 hm.strict_isShared)
  | mutBorrowExists hv hσ hmE hγ hβ hp hc hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrowExists rfl hσ hmE hγ hβ hp
        (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1 (hm.cross_isShared _ _)) hs
  | cyclicMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicMutBorrow rfl hσ hge hp hc
  | cyclicMutBorrowExists hv hσ hmE hge hp hc =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicMutBorrowExists rfl hσ hmE hge hp hc
  | deadMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrow rfl hσ hge hp hc
  | deadMutBorrowExists hv hσ hmE hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrowExists rfl hσ hmE hge hp hc
  | shrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert
      exact .shrBorrow rfl hσ hge hs
  | deadShrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadShrBorrow rfl hσ hge hs
  | mutLoan hv hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨τs', rfl, hx⟩ := hrel.invert
      exact .mutLoan rfl hge (ViewExt.mem hx hmem) hs
  | mutLoanExists hv hmE hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨τs', rfl, hx⟩ := hrel.invert
      exact .mutLoanExists rfl hmE hge (ViewExt.mem hx hmem) hs
  | virtualMutLoan hv hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, τs', rfl, hx, hr⟩ := hrel.invert
      exact .virtualMutLoan rfl hge (ViewExt.mem hx hmem) hs
  | virtualMutLoanExists hv hmE hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, τs', rfl, hx, hr⟩ := hrel.invert
      exact .virtualMutLoanExists rfl hmE hge (ViewExt.mem hx hmem) hs
  | @cyclicMutLoan U Γ m v τ vis ℓ Α_c α β τ_f τ_view τs hv hmem hs =>
      rw [hv] at hrel
      obtain ⟨σ_f, σs, rfl, hbase, σs₀, hseq, xs, rfl, -⟩ := hrel.invert
      have hseq' : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs₀ τs := by
        exact hseq.imp (fun _ _ h => BC.SharedSubtype.mono hΓ h)
      exact cyclic_future_observationB (τs' := σs₀) (xs := xs) hm hD
        (fun σ hσ => (List.mem_cons.mp hσ).elim (fun he => he ▸ hw.2.2.2.1) (hw.2.2.2.2 σ))
        (BC.SharedSubtype.mono hΓ hbase) hseq' hmem hs
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoan rfl hσ hle (ih hΓ hr hsrc hw hm.strict_isShared)
  | fakeMutLoanExists hv hσ hmE hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanExists rfl hσ hmE hle
        (ih hΓ hr hsrc hw BC.ExtSubtypeMode.isShared_sharedStrict)
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, τs', rfl, -, hr⟩ := hrel.invert
      exact .virtualMutLoanSkip rfl (ih hΓ hr hsrc.1 hw.1 hm)
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanSkip rfl (ih hΓ hr hsrc hw hm)
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨vis', c, rfl, -, hr⟩ := hrel.invert
      exact .shrLoan rfl hσ (ih hΓ hr hsrc.2 hw.2 hm)
  | box hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .box rfl hσ (ih hΓ hr hsrc hw hm)
  | botBot hv hσ hc =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .botBot rfl hσ hc
  | botEnter hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .botEnter rfl (ih hΓ hr hsrc.2.2.1 hw.2.2.1 hm)
  | adt hv hσ hT hlenα hlenτ hc hn hη hηρ hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hσ hT hlenα hlenτ hc hn hη hηρ hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi) hm
  | adtView hv hσ hmE hT hlenα hlenτ hc hn hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .adtView rfl hσ hmE hT hlenα hlenτ hc hn hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi) hm
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi) hm
  | bot hσ hc => exact .bot hσ (hrel.compatType hD hsrc hw hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨vis', c, rfl, -, hr⟩ := hrel.invert
      exact .shrLoanLeft rfl (ih hΓ hr hsrc.2 hw.2 hm)
  | @mutLoanRight U Γ m v σ α τ hσ hs ih =>
      exact .mutLoanRight hσ (ih (LftCtx.kill_toLftCtx Γ α ▸
        hΓ.trans (BC.Ctx.Le.kill_self _ _)) hrel hsrc hw
        BC.ExtSubtypeMode.isShared_sharedStrict)
  | mutLoanRightExists hσ hmE hs hb ih =>
      exact .mutLoanRightExists hσ hmE (ih hΓ hrel hsrc hw hm) hb
  | resBorrowRightExists hσ hmE hs hb ih =>
      exact .resBorrowRightExists hσ hmE (ih hΓ hrel hsrc hw hm) hb
  | lower hmE hle hU hs ih =>
      exact .lower hmE hle hU (ih hΓ hrel hsrc hw (BC.ExtSubtypeMode.isShared_sharedExists _))
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hΓ hrel hsrc hw hm)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, τ', rfl, -, hr⟩ := hrel.invert
      exact .ifThenElseTrue rfl ht (ih hΓ hr hsrc.1 hw.1 hm) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, τ', rfl, -, hr⟩ := hrel.invert
      exact .ifThenElseFalse rfl ht hi (ih hΓ hr hsrc.1 hw.1 hm)
end BorrowCheck.LLBCA

end
