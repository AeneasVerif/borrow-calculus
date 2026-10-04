module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicFutureObservations

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem shrLoan_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Value.shape]

private theorem adt_shape (T : String) (n : Nat) (cons : Bool)
    (αs : Option (List (Option Lifetime))) (τs : List BC.Value) (vs : List Value) :
    (Value.adt T n cons αs τs vs).toBC.shape = .adt T (τs.map BC.Value.shape) := by
  cases cons with
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Value.shape]
      | some αs => simp only [Value.toBC, BC.Value.shape]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem cml_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.cyclicMutLoan vis ℓ α τ_f τs).toBC.shape = (latestFuture τ_f τs).shape := by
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
    (Value.cyclicResLoan vis ℓ b₀ β f ts c).toBC.shape = (latestFuture f ts).shape := by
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
theorem CyclicRepr.toBC_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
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
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ := h
      simp only [Value.toBC, BC.Value.shape, hs.toShape]
  case h_6 =>
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape, CyclicRepr.toBC_shape hc]
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hc⟩ := h
      simp only [Value.toBC]
  case h_8 | h_9 =>
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := h
      simp only [Value.toBC]
  case h_10 =>
      obtain ⟨rfl, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape, CyclicRepr.toBC_shape hc]
  case h_11 =>
      obtain ⟨rfl, rfl, rfl, hc⟩ := h
      simp only [shrLoan_shape, CyclicRepr.toBC_shape hc]
  case h_13 =>
      obtain ⟨rfl, rfl, hc⟩ := h
      simp only [Value.toBC]
  case h_14 =>
      obtain ⟨rfl, hc⟩ := h
      simp only [Value.toBC]
  case h_15 =>
      obtain ⟨rfl, rfl, rfl, hq, hc⟩ := h
      simp only [adt_shape]
  case h_16 =>
      obtain ⟨rfl, rfl, rfl, hb, hs⟩ := h
      simpa only [cml_shape] using latest_shape hs hb.toShape
  case h_17 =>
      obtain ⟨he, hc⟩ := h
      cases he
      simp only [resLoan_shape, CyclicRepr.toBC_shape hc]
  case h_19 =>
      obtain ⟨he, hf, hc⟩ := h
      cases he
      simp only [Value.toBC, BC.Value.shape]
  case h_20 =>
      obtain ⟨he, hp, hc⟩ := h
      cases he
      simp only [Value.toBC, BC.Value.shape, hp.toShape]
  case h_21 =>
      obtain ⟨he, hc⟩ := h
      cases he
      simp only [crl_shape]
  case h_18 =>
      obtain ⟨he, hs, hviews⟩ := h
      cases he
      simp only [Value.resBorrow_toBC_shape]
      exact congrArg (BC.Shape.mutBorrow _) (latest_shape hviews rfl)
  case h_22 =>
      obtain ⟨he, hp, hs, hviews⟩ := h
      cases he
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg (BC.Shape.mutBorrow _) (latest_shape hviews hp.toShape)
  case h_23 =>
      obtain ⟨rfl, rfl, rfl, hc⟩ := h
      simp only [Value.toBC]
      split
      · simp only [BC.Value.shape, CyclicRepr.toBC_shape hc]
      · simp only [BC.Value.shape]
  case h_24 => cases h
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
    {Γ_s Γwf : BC.LftCtx} {S : SymbolFacts} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ_s v w)
    (hv : v.WellFormed D Δ Γwf S Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf S Α₁ allow₁)
    (hc : CompatType D v τ) : CompatType D w τ := by
  have hold : BC.Compat D v.toBC τ := hc
  have hτ := (BC.Compat.wellFormed_iff hD hold).mp hv.toBC
  exact BC.Compat.ofShape hw.toBC hτ (h.toBC_shape.trans hold.toShape)

/-- Old shared observations survive structural cyclic changes. The base bound
    is transported explicitly to the typing context, including killed contexts.
    The two actual local WF facts supply compatibility and new-base typing. -/
theorem CyclicRepr.sharedSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γ Γwf : BC.LftCtx} {S : SymbolFacts} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Value}
    (hD : D.WellFormed) (hΓ : BC.Ctx.Le Γ_s Γ)
    (hrel : CyclicRepr D Δ Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf S Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf S Α₁ allow₁)
    (h : SharedSubtypeVT D Δ Γ S v σ) : SharedSubtypeVT D Δ Γ S w σ := by
  induction h generalizing w Γwf Α₀ Α₁ allow₀ allow₁ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hΓ hrel hsrc hw)
  | resBorrowDeadRight ht hi ih =>
      exact .resBorrowDeadRight ht (ih hΓ hrel hsrc hw)
  | resLoan hv ha hb hp hc hm hs hwt ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .resLoan rfl ha hb hp (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1) hm hs hwt
  | resBorrow hv ha hb hm hf hs hwt =>
      rw [hv] at hrel
      obtain ⟨ts', rfl, hts, hviews⟩ := hrel.invert
      rcases hts with rfl | rfl
      · exact .resBorrow rfl ha hb hm hf hs hwt
      · refine .resBorrow rfl ha hb (List.mem_cons_self) hf (.transRule ?_ hs) hwt
        simp only [SymbolFacts.resolve]
        refine .resBorrow rfl rfl (.refl rfl) (.refl rfl) ?_ (.refl rfl)
        refine ResolvedSharedSubtype.of_sharedSubtype hD _ ?_ hw.2.2.2.2.2.2.1
        apply BC.SharedSubtype.mono hΓ
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .refl rfl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hselected := hviews.get (i := i) (by simpa using hi) hi
          simpa only [List.get_eq_getElem, List.getElem_replicate] using hselected
  | cyclicResLoan hv hb hm hs hwt =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicResLoan rfl hb hm hs hwt
  | cyclicResBorrow hv ht hb hm hf hc hwt =>
      rw [hv] at hrel hsrc
      obtain ⟨p', ts', rfl, hbase, hts, hviews⟩ := hrel.invert
      have hp := (hbase.toShared hD hw.2.2.2.2.1).mono hΓ
      rcases hts with rfl | rfl
      · rcases List.mem_cons.mp hm with he | hm
        · subst he
          exact .cyclicResBorrow rfl ht hb List.mem_cons_self hf
            (.transRule (ResolvedSharedSubtype.of_sharedSubtype hD _ hp hw.2.2.2.2.1) hc) hwt
        · exact .cyclicResBorrow rfl ht hb (List.mem_cons_of_mem _ hm) hf hc hwt
      · refine .cyclicResBorrow rfl ht hb (List.mem_cons_self) hf
          (.transRule (ResolvedSharedSubtype.of_sharedSubtype hD _ ?_ hw.2.2.2.2.1) hc) hwt
        apply BC.SharedSubtype.transRule hp
        apply BC.SharedSubtype.mono hΓ
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .refl rfl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hselected := hviews.get (i := i) (by simpa using hi) hi
          simpa only [List.get_eq_getElem, List.getElem_replicate] using hselected
  | activatedResLoan hv ht hd hp hc hwt hl ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, f', rfl, hf, hr⟩ := hrel.invert
      exact .activatedResLoan rfl ht hd hp hc hwt (ih hΓ hr hsrc.2.2.1 hw.2.2.1)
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
      exact .mutBorrow rfl hσ hge hp (ih hΓ hr hsrc.2.2.1 hw.2.2.1)
  | cyclicMutBorrow hv hσ hge hp hc hwt =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .cyclicMutBorrow rfl hσ hge hp hc hwt
  | deadMutBorrow hv hσ hge hp hc hwt =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .deadMutBorrow rfl hσ hge hp hc hwt
  | deadMutBorrowSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .deadMutBorrowSkip rfl (ih hΓ hr hsrc.2.2.2.2.1 hw.2.2.2.2.1)
  | shrBorrow hv hσ hge hs hwt =>
      rw [hv] at hrel
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert
      exact .shrBorrow rfl hσ hge hs hwt
  | deadShrBorrow hv hσ hge hs hwt =>
      rw [hv] at hrel
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      exact .deadShrBorrow rfl hσ hge hs hwt
  | deadShrBorrowSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨opt, rfl, hr⟩ := hrel.invert
      obtain ⟨c, rfl, hr⟩ := hr.some
      exact .deadShrBorrowSkip rfl (ih hΓ hr hsrc.2.2.2.1 hw.2.2.2.1)
  | mutLoan hv hge hmem hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .mutLoan rfl hge hmem hs hwt
  | virtualMutLoan hv hge hmem hs hwt =>
      rw [hv] at hrel
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .virtualMutLoan rfl hge hmem hs hwt
  | @cyclicMutLoan Γ S v τ vis ℓ α β τ_f τ_view τs hv hmem hs hwt =>
      rw [hv] at hrel
      obtain ⟨σ_f, σs, rfl, hbase, hseq⟩ := hrel.invert
      have hwMembers : ∀ σ ∈ σ_f :: σs, σ.WellFormed D Δ.toBC := by
        intro σ hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hw.2.2.1
        · exact hw.2.2.2 σ hm
      have hseq' : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs τs := by
        exact hseq.imp (fun _ _ h => BC.SharedSubtype.mono hΓ h)
      exact cyclic_future_observation hD hwMembers
        (BC.SharedSubtype.mono hΓ hbase) hseq' hmem hs hwt
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoan rfl hσ hle (ih hΓ hr hsrc hw)
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .virtualMutLoanSkip rfl (ih hΓ hr hsrc.1 hw.1)
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanSkip rfl (ih hΓ hr hsrc hw)
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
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
  | adt hv hσ hT hlenα hlenτ hc hm hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hσ hT hlenα hlenτ hc hm hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi)
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨q, αs', ws, rfl, hq, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hΓ hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi)
  | bot hσ hc => exact .bot hσ (hrel.compatType hD hsrc hw hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .shrLoanLeft rfl (ih hΓ hr hsrc.2 hw.2)
  | mutLoanRight hσ hs ih =>
      exact .mutLoanRight hσ (ih (hΓ.trans (BC.Ctx.Le.kill_self _ _)) hrel hsrc hw)
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hΓ hrel hsrc hw)
  | mutBorrowDeadRight hσ hd hc =>
      exact .mutBorrowDeadRight hσ hd (hrel.compatType hD hsrc hw hc)
  | shrBorrowDeadRight hσ hd hc =>
      exact .shrBorrowDeadRight hσ hd (hrel.compatType hD hsrc hw hc)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hc hs hwt ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, rfl, hr⟩ := hrel.invert
      exact .ifThenElseTrue rfl ht (ih hΓ hr hsrc.1 hw.1) hs hwt
  | ifThenElseFalse hv ht hs hc hwt ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, rfl, hr⟩ := hrel.invert
      exact .ifThenElseFalse rfl ht hs (ih hΓ hr hsrc.1 hw.1) hwt
  | ifThenElseElim hv hc hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, rfl, hr⟩ := hrel.invert
      exact .ifThenElseElim rfl (ih hΓ hr hsrc.1 hw.1) hs
  | ifThenElseKnownElim hv hg hc ih =>
      rw [hv] at hrel hsrc
      obtain ⟨d, rfl, hr⟩ := hrel.invert
      exact .ifThenElseKnownElim rfl hg (ih hΓ hr hsrc.1 hw.1)
  | ifThenElseKnownIntroTrue ht hg hc hτ hwt ih =>
      exact .ifThenElseKnownIntroTrue ht hg (ih hΓ hrel hsrc hw) hτ hwt
  | ifThenElseKnownIntroFalse ht hg hc hτ hwt ih =>
      exact .ifThenElseKnownIntroFalse ht hg (ih hΓ hrel hsrc hw) hτ hwt

end BorrowCheck.LLBCA

end
