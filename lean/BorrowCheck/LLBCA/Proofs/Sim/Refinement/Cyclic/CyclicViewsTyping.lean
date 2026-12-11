module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsSharedViews
public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicFutureObservations
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem shrLoan_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Ty.shape]

private theorem adt_shape (T : String) (n : Nat) (cons : Bool)
    (αs : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) :
    (Value.adt T n cons αs τs vs ηs ζ φ).toBC.shape = .adt T (τs.map BC.Ty.shape) := by
  cases cons with
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          simp only [Value.toBC, BC.Ty.shape]
  | true => simp only [Value.toBC, BC.Ty.shape]

private theorem ml_shape (vis : Bool) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_f : BC.Ty) (τs : List BC.Ty) :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape = (latestFuture τ_f τs).shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Ty.shape]

private theorem cml_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty) :
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC.shape = (latestFuture τ_f τs).shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Ty.shape]

private theorem resLoan_shape (res : Bool) (ℓ : LoanId) (a₀ : Lifetime) (α : Option Lifetime)
    (p : BC.Ty) (c : Value) (vis : Bool) (b₀ : Lifetime) (β : Option Lifetime)
    (f : BC.Ty) (ts : List BC.Ty) :
    (Value.resLoan res ℓ a₀ α p c vis b₀ β f ts).toBC.shape =
      if res then c.toBC.shape else (latestFuture f ts).shape := by
  cases res with
  | false =>
      cases vis with
      | false => simp only [Value.toBC, Bool.false_eq_true, if_false]
      | true => simp only [Value.toBC, BC.Ty.shape, Bool.false_eq_true, if_false]
  | true => simp only [Value.toBC, BC.Ty.shape, if_true]

private theorem crl_shape (vis : Bool) (ℓ : LoanId) (b₀ β : Lifetime)
    (f : BC.Ty) (ts : List BC.Ty) (c : Value) :
    (Value.cyclicResLoan vis ℓ Α_c b₀ β f ts c).toBC.shape = (latestFuture f ts).shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Ty.shape]

private theorem latest_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ σ : BC.Ty} {τs σs : List BC.Ty}
    (hs : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs τs)
    (h : σ.shape = τ.shape) :
    (latestFuture σ σs).shape = (latestFuture τ τs).shape := by
  induction hs generalizing τ σ with
  | nil => exact h
  | cons hhead htail ih => exact ih hhead.toShape

mutual
/-- Cyclic representation preserves shape, not arbitrary local BC conversion. -/
theorem CyclicRepr.toBC_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ_s v w) :
    w.toBC.shape = v.toBC.shape := by
  unfold CyclicRepr at h
  split at h
  case h_1 => obtain ⟨rfl, rfl⟩ := h; rfl
  case h_2 => obtain ⟨rfl, hc⟩ := h; simp only [Value.toBC]
  case h_3 =>
      simp only [Value.toBC, BC.Ty.shape, List.map_map, Function.comp_def,
        CyclicReprList.toBC_shape h]
  case h_4 =>
      simp only [Value.toBC, BC.Ty.shape, CyclicRepr.toBC_shape h]
  case h_5 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hx⟩ := h
      simp only [ml_shape, ViewExt.shape hx]
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, hs⟩ := h
      simp only [Value.toBC, BC.Ty.shape, hs.toShape]
  case h_6 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      simp only [Value.toBC, BC.Ty.shape, CyclicRepr.toBC_shape hc]
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
      simp only [Value.toBC]
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      simp only [Value.toBC]
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hx, hc⟩ := h
      simp only [Value.toBC, BC.Ty.shape, ViewExt.shape hx]
  case h_10 =>
      obtain ⟨rfl, hc⟩ := h
      simp only [Value.toBC, BC.Ty.shape, CyclicRepr.toBC_shape hc]
  case h_11 =>
      obtain ⟨-, rfl, rfl, hc⟩ := h
      simp only [shrLoan_shape, CyclicRepr.toBC_shape hc]
  case h_13 =>
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      simp only [Value.toBC]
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
      simp only [Value.toBC, BC.Ty.shape]
  case h_20 =>
      obtain ⟨he, hp, hc⟩ := h
      cases he
      simp only [Value.toBC, BC.Ty.shape, hp.toShape]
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
      simp only [Value.toBC, BC.Ty.shape]
      rw [ViewExt.shape hx]
      exact congrArg (BC.Shape.mutBorrow _) (latest_shape hviews hp.toShape)
  case h_23 =>
      obtain ⟨rfl, rfl, rfl, ⟨F, hF⟩, hc⟩ := h
      have hτs : _ := hF.toShape.symm
      simp only [Value.toBC]
      split
      · simp only [BC.Ty.shape, CyclicRepr.toBC_shape hc]
      · simp only [BC.Ty.shape, hτs]
  case h_24 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_25 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      simp only [Value.toBC]
  case h_26 =>
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h
      simp only [Value.toBC, BC.Ty.shape]
  case h_27 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
      simp only [Value.toBC, BC.Ty.shape]
  case h_28 => cases h
termination_by sizeOf v

theorem CyclicReprList.toBC_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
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
    {Γ_s Γwf : BC.LftCtx} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {τ : BC.Ty}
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
    {Γ_s Γ Γwf : BC.LftCtx} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Ty}
    (hD : D.WellFormed) (hΓ : BC.Ctx.Le Γ_s Γ)
    (hrel : CyclicRepr D Δ Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (h : SharedSubtypeVT D Δ Γ v σ) : SharedSubtypeVT D Δ Γ w σ := by
  induction h generalizing w Γwf Α₀ Α₁ allow₀ allow₁ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hΓ hrel hsrc hw)
  | resBorrowRight ht hi ih =>
      exact .resBorrowRight ht (ih hΓ hrel hsrc hw)
  | resLoan hv ha hb hp hc hm hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .resLoan rfl ha hb hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1) (ViewExt.mem hx hm) hs
  | resBorrow hv ha hb hm hf hs =>
      rw [hv] at hrel
      obtain ⟨ts', rfl, σs, hviews, hx⟩ := hrel.invert
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .resBorrow rfl ha hb List.mem_cons_self hf hs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        refine .resBorrow rfl ha hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hf
          (BC.SubtypeM.trans ?_ hs)
        refine .resBorrow rfl rfl (.refl) (.refl) ?_ (.refl)
        exact (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)).of_empty_alpha
  | cyclicResLoan hv hb hm hs =>
      rw [hv] at hrel
      obtain ⟨c, ts', rfl, hx, hr⟩ := hrel.invert
      exact .cyclicResLoan rfl hb (ViewExt.mem hx hm) hs
  | cyclicResBorrow hv ht hb hm hf hc =>
      rw [hv] at hrel hsrc
      obtain ⟨p', ts', rfl, hbase, σs, hviews, hx⟩ := hrel.invert
      have hp := (hbase.toSharedRec).mono hΓ
      rcases List.mem_cons.mp hm with he | hm
      · subst he
        exact .cyclicResBorrow rfl ht hb List.mem_cons_self hf (BC.SubtypeM.trans hp hc)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi' : i < σs.length := by rw [hviews.length_eq]; exact hi
        exact .cyclicResBorrow rfl ht hb
          (ViewExt.mem hx (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hf
          (BC.SubtypeM.trans (BC.SharedSubtype.mono hΓ (hviews.get hi' hi)) hc)
  | activatedResLoan hv ht hd hp hc hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoan rfl ht hd hp hc (ih hΓ hr hsrc.2.2.1 hw.2.2.1)
  | activatedResBorrow hv ht hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, p', rfl, hp, hr⟩ := hrel.invert
      exact .activatedResBorrow rfl ht (ih hΓ hr hsrc.2.1 hw.2.1)
  | activatedResLoanSkip hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoanSkip rfl (ih hΓ hr hsrc.2.2.1 hw.2.2.1)
  | activatedResBorrowSkip hv hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, p', rfl, hp, hr⟩ := hrel.invert
      exact .activatedResBorrowSkip rfl (ih hΓ hr hsrc.2.1 hw.2.1)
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
        (Values.WellFormed.get hsrc i (by omega)) (Values.WellFormed.get hw i hi)
  | mutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrow rfl hσ hge hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1)
  | cyclicMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicMutBorrow rfl hσ hge hp hc
  | deadMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .deadMutBorrow rfl hσ hge hp hc
  | shrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert
      exact .shrBorrow rfl hσ hge hs
  | deadShrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .deadShrBorrow rfl hσ hge hs
  | mutLoan hv hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨τs', rfl, hx⟩ := hrel.invert
      exact .mutLoan rfl hge (ViewExt.mem hx hmem) hs
  | virtualMutLoan hv hge hmem hs =>
      rw [hv] at hrel
      obtain ⟨c, τs', rfl, hx, hr⟩ := hrel.invert
      exact .virtualMutLoan rfl hge (ViewExt.mem hx hmem) hs
  | @cyclicMutLoan Γ v τ vis ℓ Α_c α β τ_f τ_view τs hv hmem hs =>
      rw [hv] at hrel
      obtain ⟨σ_f, σs, rfl, hbase, σs₀, hseq, xs, rfl, -⟩ := hrel.invert
      have hseq' : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs₀ τs := by
        exact hseq.imp (fun _ _ h => BC.SharedSubtype.mono hΓ h)
      exact cyclic_future_observation (τs' := σs₀) (xs := xs)
        (BC.SharedSubtype.mono hΓ hbase) hseq' hmem hs
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoan rfl hσ hle (ih hΓ hr hsrc hw)
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, τs', rfl, -, hr⟩ := hrel.invert
      exact .virtualMutLoanSkip rfl (ih hΓ hr hsrc.1 hw.1)
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanSkip rfl (ih hΓ hr hsrc hw)
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨vis', c, rfl, -, hr⟩ := hrel.invert
      exact .shrLoan rfl hσ (ih hΓ hr hsrc.2 hw.2)
  | box hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .box rfl hσ (ih hΓ hr hsrc hw)
  | botBot hv hσ hc =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .botBot rfl hσ hc
  | botEnter hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .botEnter rfl (ih hΓ hr hsrc.2.2.1 hw.2.2.1)
  | deadMutBorrowEnter hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .deadMutBorrowEnter rfl
        (ih hΓ hr hsrc.2.2.2.2.2.2.2.2.2 hw.2.2.2.2.2.2.2.2.2)
  | deadShrBorrowEnter hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .deadShrBorrowEnter rfl (ih hΓ hr hsrc.2.2.2.2.2.2 hw.2.2.2.2.2.2)
  | adt hv hσ hT hlenα hlenτ hc hm hη hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, ζ', φ', rfl, hq, hr, hζq⟩ := hrel.invert
      have hζ' : ζ' = none := by
        cases q with
        | false => exact (hζq rfl).1
        | true =>
            obtain ⟨_, _, _, _, _, _, hcw, _⟩ := hw
            exact (hcw rfl).2.1
      subst hζ'
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hσ hT hlenα hlenτ hc hm hη hf (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc.adt_values i (by omega))
        (Values.WellFormed.get hw.adt_values i hi)
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, ζ', φ', rfl, hq, hr, hζq⟩ := hrel.invert
      have hζ' : ζ' = none := by
        cases q with
        | false => exact (hζq rfl).1
        | true =>
            obtain ⟨_, _, _, _, _, _, hcw, _⟩ := hw
            exact (hcw rfl).2.1
      subst hζ'
      have hlen' := hr.forall₂.length_eq
      refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc.adt_values i (by omega))
        (Values.WellFormed.get hw.adt_values i hi)
  | folded hv hne hs =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, ζ', φ', rfl, hq, hr, hζq⟩ := hrel.invert
      rcases hq with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl, T_d', hT', hex⟩
      · obtain ⟨rfl, rfl⟩ := hζq rfl
        exact .folded rfl hne hs
      · /- A folded value has hidden lifetimes (well-formedness), hence existential
           lifetimes, so it is never represented as a constructor value. -/
        obtain ⟨T_d, hT, -, -, -, -, -, hnc, -⟩ := hsrc
        obtain rfl := hT'.unique hT
        obtain ⟨hlenη, -, hanc⟩ := hnc rfl
        exact ((hne.elim id hanc) (List.length_eq_zero_iff.mp (by rw [hlenη, hex]; rfl))).elim
  | pinnedMutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .pinnedMutBorrow rfl hσ hge hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1)
  | variants hv hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm ih =>
      rw [hv] at hrel hsrc
      rcases hrel.invert with ⟨ws, V'', rfl, -, hr⟩ | ⟨ws, rfl, hr⟩
      · have hlen' := hr.forall₂.length_eq
        refine .variants rfl hτ hd hlenτ hcompat hV' hlk (hlen'.symm.trans hlen) ?_ hσ hlenm hcm
        intro i hi
        have hri := hr.forall₂.get (by omega) hi
        exact ih i (by omega) hΓ hri
          (Values.WellFormed.get hsrc.2.2 i (by omega))
          (Values.WellFormed.get hw.2.2 i hi)
      · have hlen' := hr.forall₂.length_eq
        refine .consVariants rfl hτ hd hlenτ hcompat hV' hlk (hlen'.symm.trans hlen) ?_ hσ hlenm hcm
        intro i hi
        have hri := hr.forall₂.get (by omega) hi
        exact ih i (by omega) hΓ hri
          (Values.WellFormed.get hsrc.2.2 i (by omega))
          (Values.WellFormed.get hw.adt_values i hi)
  | consVariants hv hτ hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, ζ', φ', rfl, hq, hr, hζq⟩ := hrel.invert
      have hζ' : ζ' = none := by
        cases q with
        | false => exact (hζq rfl).1
        | true =>
            obtain ⟨_, _, _, _, _, _, hcw, _⟩ := hw
            exact (hcw rfl).2.1
      subst hζ'
      have hlen' := hr.forall₂.length_eq
      refine .consVariants rfl hτ hd hlenτ hcompat hV' hlk (hlen'.symm.trans hlen) ?_ hσ hlenm hcm
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc.adt_values i (by omega))
        (Values.WellFormed.get hw.adt_values i hi)
  | variantsAdt hv hτ hd hlenα hlenτ hcompat hn hex hσ hlen hfields ih =>
      rw [hv] at hrel hsrc
      rcases hrel.invert with ⟨ws, V'', rfl, -, hr⟩ | ⟨ws, rfl, hr⟩
      · have hlen' := hr.forall₂.length_eq
        refine .variantsAdt rfl hτ hd hlenα hlenτ hcompat hn hex hσ (hlen'.symm.trans hlen) ?_
        intro i hi
        have hri := hr.forall₂.get (by omega) hi
        exact ih i (by omega) hΓ hri
          (Values.WellFormed.get hsrc.2.2 i (by omega))
          (Values.WellFormed.get hw.2.2 i hi)
      · have hlen' := hr.forall₂.length_eq
        refine .adt rfl hτ hd hlenα hlenτ hcompat hn hex hσ (hlen'.symm.trans hlen) ?_
        intro i hi
        have hri := hr.forall₂.get (by omega) hi
        exact ih i (by omega) hΓ hri
          (Values.WellFormed.get hsrc.2.2 i (by omega))
          (Values.WellFormed.get hw.adt_values i hi)
  | variantsCons hv hτ hlenτ hcompat hlen hfields ih =>
      rw [hv] at hrel hsrc
      rcases hrel.invert with ⟨ws, V'', rfl, -, hr⟩ | ⟨ws, rfl, hr⟩
      · have hlen' := hr.forall₂.length_eq
        refine .variantsCons rfl hτ hlenτ hcompat (hlen'.symm.trans hlen) ?_
        intro i hi
        have hri := hr.forall₂.get (by omega) hi
        exact ih i (by omega) hΓ hri
          (Values.WellFormed.get hsrc.2.2 i (by omega))
          (Values.WellFormed.get hw.2.2 i hi)
      · have hlen' := hr.forall₂.length_eq
        refine .cons rfl hτ hlenτ hcompat (hlen'.symm.trans hlen) ?_
        intro i hi
        have hri := hr.forall₂.get (by omega) hi
        exact ih i (by omega) hΓ hri
          (Values.WellFormed.get hsrc.2.2 i (by omega))
          (Values.WellFormed.get hw.adt_values i hi)
  | bot hσ hc => exact .bot hσ (hrel.compatType hD hsrc hw hc)
  | mutBorrowDeadRight hσ hdeadR hc => exact .mutBorrowDeadRight hσ hdeadR (hrel.compatType hD hsrc hw hc)
  | shrBorrowDeadRight hσ hdeadR hc => exact .shrBorrowDeadRight hσ hdeadR (hrel.compatType hD hsrc hw hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨vis', c, rfl, -, hr⟩ := hrel.invert
      exact .shrLoanLeft rfl (ih hΓ hr hsrc.2 hw.2)
  | mutLoanRight hσ hs ih =>
      exact .mutLoanRight hσ (ih (hΓ.trans (BC.Ctx.Le.kill_self _ _)) hrel hsrc hw)
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hΓ hrel hsrc hw)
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
      exact .ifThenElseTrue rfl ht (ih hΓ hr hsrc.1 hw.1) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, τ', rfl, -, hr⟩ := hrel.invert
      exact .ifThenElseFalse rfl ht hi (ih hΓ hr hsrc.1 hw.1)

end BorrowCheck.LLBCA

end
