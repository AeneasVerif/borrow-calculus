/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Symbols — extended subtyping commutes with a renaming
  of symbols.

  A derivation between well-formed types maps along any renaming `ρ` of symbols
  (`Value.substSymbols`). Renaming keeps the lifetimes, so every `no_forbidden` premise
  carries over; compatibility premises are recovered from the compatibility of a well-formed
  type with its renaming (`Value.WellFormedV.compat_substSymbols`). Renaming does not enter
  the layout annotations (constructor type arguments, contents of `⊥`), so the instantiated
  field types of ExtSubtype-Cons-Adt, ExtSubtype-Adt-Struct and ExtForgettable-Struct at the
  renamed type arguments are only layout equivalent to the renamed field types
  (`TypeDecl.fieldTypes_substSymbols_layoutEquivalent`); the gap is closed by layout
  absorption (`LLBCA.ExtSubtype.layoutRight`, `LLBCA.ExtSubtype.layoutLeft`,
  `LLBCA.ExtForgettable.layoutEx`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutLeft
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Mode
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- The component of a well-formed closed value is well formed and closed. -/
local macro "wfc " h:term : tactic =>
  `(tactic| exact Value.WellFormedL.toV $h (by lcv_close))

/-- Renaming symbols keeps the lifetimes, hence `no_forbidden`. -/
theorem ExtLftCtx.NoForbidden.substSymbols {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    (ρ : SymbolId → SymbolId) : Γ.NoForbidden (τ.substSymbols ρ) := by
  unfold ExtLftCtx.NoForbidden
  rw [LLBCA.bcValue_lifetimes_substSymbols]
  exact h

/-- A context with no hide nor reveal set is tidy. -/
theorem ExtLftCtx.Tidy.of_empty {Γ : ExtLftCtx} (hH : Γ.hide = ∅) (hR : Γ.reveal = ∅) :
    Γ.Tidy :=
  ⟨fun x hx => by simp [ExtLftCtx.exists, hH, hR] at hx,
    fun x hx => by simp [hH] at hx,
    fun x hx => by simp [ExtLftCtx.exists, hH, hR] at hx⟩

/-- The argument lists of a well-formed ADT type and of its renaming satisfy `SubstWfOk`. -/
theorem SubstWfOk.of_adt_substSymbols {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {αs : List (Option LftVar)}
    {τs : List Value} (hw : (Value.adt T αs τs).WellFormedV D Δ) (ρ : SymbolId → SymbolId) :
    SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) := by
  have hc := hw.closed
  have hτc : ∀ v ∈ τs, v.Closed := Values.LC_iff.mp (by lcv_close)
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hτw⟩ := Value.WellFormedL.adt_iff.mp hw.toL
  obtain rfl := hd.unique hd'
  have hv : ∀ v ∈ τs, v.WellFormedV D Δ := fun v hv => (hτw v hv).toV (hτc v hv)
  refine ⟨hD, hlenτ, by simpa using hlenτ, hτw, ?_, ?_, hτc, ?_⟩
  · intro v hv'
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hv'
    exact ((hv w hw').substSymbols ρ).toL
  · rw [List.map_map]
    exact List.map_congr_left fun v hv' => ((hv v hv').compat_substSymbols ρ).toShape
  · intro v hv'
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hv'
    exact ((hv w hw').substSymbols ρ).closed

/-- The renamed field types are layout equivalent to the field types at the renamed type
    arguments, and both are well formed. -/
theorem TypeDecl.fieldTypes_substSymbols_ext {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    (hn : n < T_d.constructors.length) {αs : List (Option Lifetime)} {τs : List Value}
    {γs : List (Option Lifetime)} (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedV D Δ)
    (ρ : SymbolId → SymbolId) (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    Value.LayoutEquivalent D ((T_d.fieldTypes n αs τs γs)[k].substSymbols ρ)
        ((T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)) γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) ∧
      (T_d.fieldTypes n αs τs γs)[k].WellFormedV D Δ ∧
      ((T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)) γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)).WellFormedV D Δ := by
  have hw' : (Value.adt T (αs.map LftVar.ofOpt) (τs.map (Value.substSymbols ρ))).WellFormedV
      D Δ := by simpa only [Value.substSymbols] using hw.substSymbols ρ
  have hk' : k < (T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)) γs).length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  refine ⟨TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ
      (SubstWfOk.of_adt_substSymbols hD hd hw ρ) hd hn k hk,
    (TypeDecl.fieldTypes_layout_ext hD hd hw hw rfl (fun i _ => .refl rfl) k hk).2.1,
    (TypeDecl.fieldTypes_layout_ext hD hd hw' hw' rfl (fun i _ => .refl rfl) k hk').2.1⟩

/-- The literal types carry no symbol. -/
theorem Literal.Val.toType_substSymbols (lit : Literal.Val) (ρ : SymbolId → SymbolId) :
    lit.toType.substSymbols ρ = lit.toType := by
  cases lit with
  | bool => simp [Literal.Val.toType, Value.substSymbols]
  | int => simp [Literal.Val.toType, Value.substSymbols]

open ExtLftCtx

mutual

/-- **Extended subtyping commutes with a renaming of symbols.** -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.substSymbols
    {D : DeclCtx} (hD : D.WellFormed) (ρ : SymbolId → SymbolId) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ') :
    Γ.Tidy → τ.WellFormedV D Δ → τ'.WellFormedV D Δ →
      LLBCA.ExtSubtype μ D Δ Γ Α m (τ.substSymbols ρ) (τ'.substSymbols ρ) := by
  match h with
  | .refl h₀ h₁ hnf =>
      intro _ _ _
      subst h₀ h₁
      exact .refl rfl rfl (hnf.substSymbols ρ)
  | .literalValue h₀ h₁ =>
      intro _ _ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      rw [Literal.Val.toType_substSymbols]
      exact .literalValue rfl rfl
  | .transRule h₀ h₁ =>
      have ih_h₀ := h₀.substSymbols hD ρ
      have ih_h₁ := h₁.substSymbols hD ρ
      intro ht hw₁ hw₂
      have hwm := h₀.wellFormedV_fwd hD hw₁
      exact .transRule (ih_h₀ ht.toSeal hw₁ hwm)
        (ih_h₁ ht.toSeal hwm hw₂)
  | .mutBorrow h₀ h₁ hle hnf hp hc =>
      have ih_hp := hp.substSymbols hD ρ
      have ih_hc := hc.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
      exact .mutBorrow rfl rfl hle hnf
        (ih_hp ht.toSeal (by wfc hl₂.2.1) (by wfc hl₁.2.1))
        (ih_hc (ht.sealIfDead _ _ _) (by wfc hl₁.2.2) (by wfc hl₂.2.2))
  | .shrBorrow h₀ h₁ hle hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .shrBorrow rfl rfl hle hnf (ih_hs ht.toSeal
        (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₂.toL))
  | .mutLoan h₀ h₁ hle hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .mutLoan rfl rfl hle hnf (ih_hs ht.toSeal
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .resBorrow h₀ h₁ ha hb hnf hp hf =>
      have ih_hp := hp.substSymbols hD ρ
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resBorrow_iff.mp hw₂.toL
      exact .resBorrow rfl rfl ha hb hnf
        (ih_hp ht.toSeal (by wfc hl₁.2.1) (by wfc hl₂.2.1))
        (ih_hf ht.toSeal (by wfc hl₂.2.2) (by wfc hl₁.2.2))
  | .resBorrowActivate h₀ h₁ hm hd hnf =>
      intro _ _ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      exact .resBorrowActivate rfl rfl hm hd hnf
  | .resBorrowRight h₀ h₁ hnf =>
      intro _ _ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      exact .resBorrowRight rfl rfl hnf
  | .resLoan h₀ h₁ ha hb hnf hp hc hf =>
      have ih_hp := hp.substSymbols hD ρ
      have ih_hc := hc.substSymbols hD ρ
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .resLoan rfl rfl ha hb hnf
        (ih_hp ht.toSeal (by wfc hl₂.2.2.1) (by wfc hl₁.2.2.1))
        (ih_hc (ht.sealIfDead _ _ _) (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1))
        (ih_hf ht.toSeal (by wfc hl₁.2.2.2.2) (by wfc hl₂.2.2.2.2))
  | .resLoanActivate h₀ h₁ hm hd hle hnf hcf hfg hf =>
      have ih_hfg := hfg.substSymbols hD ρ
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hwc : _ := Value.WellFormedL.toV hl₁.2.2.2.1 (by lcv_close)
      have hwf : _ := Value.WellFormedL.toV hl₁.2.2.2.2 (by lcv_close)
      have hfg' := ih_hfg ht
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₁.1, hl₁.2.2.1, hl₁.2.2.2.1⟩)
      simp only [Value.substSymbols] at hfg'
      exact .resLoanActivate rfl rfl hm hd hle hnf
        ((hwc.compat_substSymbols ρ).symm.trans (hcf.trans (hwf.compat_substSymbols ρ))) hfg'
        (ih_hf ht.toSeal hwf
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .resLoanDeadRight h₀ h₁ hm hd hnf hnp hnc hpc hcf =>
      intro _ _ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₂ := hw₂.closed
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      have hwp : _ := Value.WellFormedL.toV hl₂.2.2.1 (by lcv_close)
      have hwc : _ := Value.WellFormedL.toV hl₂.2.2.2.1 (by lcv_close)
      have hwf : _ := Value.WellFormedL.toV hl₂.2.2.2.2 (by lcv_close)
      exact .resLoanDeadRight rfl rfl hm hd hnf (hnp.substSymbols ρ) (hnc.substSymbols ρ)
        ((hwp.compat_substSymbols ρ).symm.trans (hpc.trans (hwc.compat_substSymbols ρ)))
        ((hwc.compat_substSymbols ρ).symm.trans (hcf.trans (hwf.compat_substSymbols ρ)))
  | .shrLoan h₀ h₁ hle hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .shrLoan rfl rfl hle hnf (ih_hs ht.toSeal
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL))
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      exact .shrLoanSubsumed rfl rfl hm hβ hle hnf (ih_hs ht.toSeal
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL) hw₂)
  | .box h₀ h₁ hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .box rfl rfl (ih_hs ht
        (by wfc Value.WellFormedL.box_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.box_iff.mp hw₂.toL))
  | .bot h₀ h₁ hf hc hm =>
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw₁ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      refine .bot rfl rfl (ih_hf ht hw₁) (hc.trans (hw₁.compat_substSymbols ρ))
        fun hfn => ?_
      obtain ⟨τ'', rfl⟩ := hm hfn
      exact ⟨τ'', by simp only [Value.substSymbols]⟩
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      exact .mutLoanDeadLeft rfl rfl hm hd (ih_hs ht
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL) hw₂)
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      exact .shrLoanDeadLeft rfl rfl hm hd (ih_hs ht.toSeal
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL) hw₂)
  | .mutLoanRight h₀ h₁ hm hnf hs hf =>
      have ih_hs := hs.substSymbols hD ρ
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₂ := hw₂.closed
      exact .mutLoanRight rfl rfl hm hnf (ih_hs (ht.toSeal.kill _) hw₁
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)) (ih_hf ht hw₁)
  | .mutLoanSame h₀ h₁ hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₂ := hw₂.closed
      exact .mutLoanSame rfl rfl hnf (ih_hs ht.toSeal hw₁
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .shrLoanRight h₀ h₁ hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₂ := hw₂.closed
      exact .shrLoanRight rfl rfl hnf (ih_hs ht.toSeal hw₁
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL))
  | .tuple h₀ h₁ hlen hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.tuple_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
      refine .tuple rfl rfl (by simpa using hlen) hsplit (by simpa using hlenΓ) fun i hi => ?_
      have hi' := hi
      rw [List.length_map] at hi'
      simp only [List.getElem_map]
      exact (ih_hall i hi') (ht.split_child hsplit i (by omega))
        ((hl₁ _ (List.getElem_mem hi')).toV (by lcv_close))
        ((hl₂ _ (List.getElem_mem (hlen ▸ hi'))).toV (by lcv_close))
  | .adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ hτ =>
      have ih_hτ := fun x0 x1 => (hτ x0 x1).substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      refine .adt rfl rfl hd hlenα (by simpa using hlenτ) hα hnfα (fun j hj => ?_)
        fun j hj => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact ⟨(hnfτ j hj').1.substSymbols ρ, (hnfτ j hj').2.substSymbols ρ⟩
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (ih_hτ j hj') ht.toSeal
          ((hl₁ _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₂ _ (List.getElem_mem (hlenτ ▸ hj'))).toV (by lcv_close))
  | .cons h₀ h₁ hlenτ hct hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .cons rfl rfl hlenτ hct (by simpa using hlenυ) hsplit (by simpa using hlenΓ)
        fun k hk => ?_
      have hk' := hk
      rw [List.length_map] at hk'
      simp only [List.getElem_map]
      exact (ih_hall k hk') (ht.split_child hsplit k (by omega))
        ((hl₁.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
        ((hl₂.2.2 _ (List.getElem_mem (hlenυ ▸ hk'))).toV (by lcv_close))
  | @LLBCA.ExtSubtype.consAdt _ _ _ _ _ _ _ _ _ T_d n αs' τs τs' υs _ γs _ h₀ h₁ hd hlenα hlenτ
      hct hn hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 x2 => (hall x0 x1 x2).substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁ hτf
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      have hτc : ∀ τ ∈ τs', τ.Closed := Values.LC_iff.mp (by lcv_close)
      have hts : (Γ.withHide (Γ.hide \ γs.toFinset)).Tidy := ht.withHide Finset.sdiff_subset
      refine .consAdt rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => ?_) hn hγlen hγ hnd
        hnα (fun j hj => ?_) rfl (by simpa [TypeDecl.fieldTypes] using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk hk' => ?_
      · simp only [List.getElem_map]
        exact (hct j hj).trans
          (((hl₂ _ (List.getElem_mem (hlenτ ▸ hj))).toV (by lcv_close)).compat_substSymbols ρ)
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnτ j hj').substSymbols ρ
      · have hk₁ : k < υs.length := by simpa using hk
        have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk'
        obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_substSymbols_ext hD hd hn hw₂ ρ k hkf
        have hih := (ih_hall k hk₁ hkf) (hts.split_child hsplit k (by omega))
          ((hl₁.2.2 _ (List.getElem_mem hk₁)).toV (by lcv_close)) wk₁
        simp only [List.getElem_map]
        exact hih.layoutRight hD ek (hts.split_child hsplit k (by omega))
          ((TypeDecl.fieldTypes_noForbidden_hide hD hd ht hγ hsplit k (by omega) hτc
            (fun i hi => hnα i hi) (fun j hj => hnτ j hj) (List.getElem_mem hkf)).substSymbols ρ)
          (wk₁.substSymbols ρ) wk₂
  | @LLBCA.ExtSubtype.adtStruct _ _ _ _ _ _ _ _ _ T_d αs τs τs' υs _ γs _ h₀ h₁ hd hlenα hn1
      hlenτ hct hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 x2 => (hall x0 x1 x2).substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁ hτf
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      have hτc : ∀ τ ∈ τs, τ.Closed := Values.LC_iff.mp (by lcv_close)
      have hts : (Γ.withReveal (Γ.reveal \ γs.toFinset)).Tidy :=
        ht.withReveal Finset.sdiff_subset
      have hn : 0 < T_d.constructors.length := by omega
      refine .adtStruct rfl rfl hd hlenα hn1 (by simpa using hlenτ) (fun j hj => ?_) hγlen hγ
        hnd hnα (fun j hj => ?_) rfl (by simpa using hlenυ) hsplit (by simpa using hlenΓ)
        fun k hk hk' => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (((hl₁ _ (List.getElem_mem hj')).toV (by lcv_close)).compat_substSymbols ρ).symm.trans
          (hct j hj')
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnτ j hj').substSymbols ρ
      · have hk₁ : k < υs.length := by simpa using hk
        have hkf : k < (T_d.fieldTypes 0 αs τs (γs.map some)).length := by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk'
        obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_substSymbols_ext hD hd hn hw₁ ρ k hkf
        have hih := (ih_hall k hk₁ hkf) (hts.split_child hsplit k (by omega)) wk₁
          ((hl₂.2.2 _ (List.getElem_mem hk₁)).toV (by lcv_close))
        simp only [List.getElem_map]
        exact hih.layoutLeft hD ek (hts.split_child hsplit k (by omega))
          ((TypeDecl.fieldTypes_noForbidden_reveal hD hd ht hγ hsplit k (by omega) hτc
            (fun i hi => hnα i hi) (fun j hj => hnτ j hj) (List.getElem_mem hkf)).substSymbols ρ)
          (wk₁.substSymbols ρ) wk₂
  | @LLBCA.ExtSubtype.fnPtr _ _ _ _ _ _ Γ''' _ _ _ _ γ _ n n' _ _ τs τs' _ _ βs ιs hnf₀ hnf₁ hγ hΓ'
      hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret =>
      have ih_hargs := fun x0 x1 => (hargs x0 x1).substSymbols hD ρ
      have ih_hret := hret.substSymbols hD ρ
      intro ht hw₁ hw₂
      have ht''' : Γ'''.Tidy := by
        refine .of_empty ?_ ?_
        · rw [hΓ''', hΓ'', hΓ']
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
        · rw [hΓ''', hΓ'', hΓ']
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      have hrw : ∀ {v : Value}, v.WellFormedV D Δ →
          (Value.replaceDead Γ.ctx γ v).WellFormedV D Δ := fun hv =>
        ⟨Value.LC_mapOptLifetimes _ _ hv.closed,
          (Value.WellFormedL.mapOptLifetimes_iff hD _ _ hv.closed).mpr hv.toL⟩
      have hf₀ := hrw hw₁
      have hf₁ := hrw hw₂
      rw [hr₀] at hf₀
      rw [hr₁] at hf₁
      have hc₀ := hf₀.closed
      have hc₁ := hf₁.closed
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc₀ hc₁
      have hlι : (ιs.map some).length = n := by simpa using hιs
      have hlβ : (βs.map some).length = n' := by simpa using hβs.1
      have ho₀ := Value.WellFormedL.fnPtr_open hD hf₀.toL hf₀.closed (ιs.map some) hlι
      have ho₁ := Value.WellFormedL.fnPtr_open hD hf₁.toL hf₁.closed (βs.map some) hlβ
      have hsub : ∀ {v w : Value}, Value.replaceDead Γ.ctx γ v = w →
          Value.replaceDead Γ.ctx γ (v.substSymbols ρ) = w.substSymbols ρ := by
        intro v w he
        unfold Value.replaceDead at he ⊢
        rw [← Value.substSymbols_mapOptLifetimes, he]
      have hr₀' := hsub hr₀
      have hr₁' := hsub hr₁
      simp only [Value.substSymbols] at hr₀' hr₁'
      refine .fnPtr (hnf₀.substSymbols ρ) (hnf₁.substSymbols ρ) ?_ hΓ' hr₀' hr₁'
        (by simpa using hlen) ?_ hC' hΓ'' ?_ hΓ''' hιs hι hC hsat (fun k hk => ?_) ?_
      · rw [Value.allLifetimes_substSymbols, Value.allLifetimes_substSymbols]
        exact hγ
      · rw [Value.allLifetimes_substSymbols, Value.allLifetimes_substSymbols]
        exact hβs
      · rw [Value.allLifetimes_substSymbols, Value.allLifetimes_substSymbols]
        exact hδ
      · have hk' := hk
        rw [List.length_map] at hk'
        have hk₁ : k < τs'.length := hlen ▸ hk'
        simp only [List.getElem_map]
        rw [← Value.substSymbols_openBody, ← Value.substSymbols_openBody]
        exact ih_hargs k hk' ht'''
          ((ho₁.2.1 _ (List.getElem_mem hk₁)).toV
            (Value.LC_openBody hlβ (hc₁.2.1 _ (List.getElem_mem hk₁))))
          ((ho₀.2.1 _ (List.getElem_mem hk')).toV
            (Value.LC_openBody hlι (hc₀.2.1 _ (List.getElem_mem hk'))))
      · rw [← Value.substSymbols_openBody, ← Value.substSymbols_openBody]
        exact ih_hret ht''' (ho₀.2.2.toV (Value.LC_openBody hlι hc₀.2.2))
          (ho₁.2.2.toV (Value.LC_openBody hlβ hc₁.2.2))
  | .symbolicElim h₀ h₁ hm =>
      intro _ _ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      exact .symbolicElim rfl rfl hm
  | .symbolicSubtype h₀ h₁ hm hs =>
      intro _ _ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      exact .symbolicSubtype rfl rfl hm hs
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih_hs₀ := hs₀.substSymbols hD ρ
      have ih_hs₁ := hs₁.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
      exact .ifThenElse rfl rfl
        (ih_hs₀ ht (by wfc hl₁.2.1) (by wfc hl₂.2.1))
        (ih_hs₁ ht (by wfc hl₁.2.2) (by wfc hl₂.2.2))
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      exact .sharedShrLoanLeft hm rfl rfl (ih_hs ht.toSeal
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL) hw₂)
  | .sharedBot hm h₀ h₁ hc =>
      intro _ hw₁ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      exact .sharedBot hm rfl rfl ((hw₁.compat_substSymbols ρ).symm.trans hc)
  | .sharedMutLoanRight hm h₀ h₁ hnf hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₂ := hw₂.closed
      exact .sharedMutLoanRight hm rfl rfl hnf (ih_hs (ht.toSeal.kill _) hw₁
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .sharedResLoan hm h₀ h₁ ha hb hnf hpc hc hf =>
      have ih_hc := hc.substSymbols hD ρ
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw₁ hw₂
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      have hwp₁ : _ := Value.WellFormedL.toV hl₁.2.2.1 (by lcv_close)
      have hwp₂ : _ := Value.WellFormedL.toV hl₂.2.2.1 (by lcv_close)
      exact .sharedResLoan hm rfl rfl ha hb hnf
        ((hwp₁.compat_substSymbols ρ).symm.trans (hpc.trans (hwp₂.compat_substSymbols ρ)))
        (ih_hc (ht.sealIfDead _ _ _) (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1))
        (ih_hf ht.toSeal (by wfc hl₁.2.2.2.2) (by wfc hl₂.2.2.2.2))
  | .sharedResLoanActivate hm h₀ h₁ hd hnf hpc hcf =>
      intro _ hw₁ _
      subst h₀ h₁
      simp only [Value.substSymbols]
      have hc₁ := hw₁.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hwp : _ := Value.WellFormedL.toV hl₁.2.2.1 (by lcv_close)
      have hwc : _ := Value.WellFormedL.toV hl₁.2.2.2.1 (by lcv_close)
      have hwf : _ := Value.WellFormedL.toV hl₁.2.2.2.2 (by lcv_close)
      exact .sharedResLoanActivate hm rfl rfl hd hnf
        ((hwp.compat_substSymbols ρ).symm.trans (hpc.trans (hwc.compat_substSymbols ρ)))
        ((hwc.compat_substSymbols ρ).symm.trans (hcf.trans (hwf.compat_substSymbols ρ)))

/-- `LLBCA.ExtSubtype.substSymbols` for the variance-indexed judgement. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.substSymbols
    {D : DeclCtx} (hD : D.WellFormed) (ρ : SymbolId → SymbolId) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ' : Value}
    (h : LLBCA.ExtSubtypeV μ D Δ Γ m p τ τ') :
    Γ.Tidy → τ.WellFormedV D Δ → τ'.WellFormedV D Δ →
      LLBCA.ExtSubtypeV μ D Δ Γ m p (τ.substSymbols ρ) (τ'.substSymbols ρ) := by
  match h with
  | .covariant hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      exact .covariant (ih_hs ht hw₁ hw₂)
  | .contravariant hs =>
      have ih_hs := hs.substSymbols hD ρ
      intro ht hw₁ hw₂
      exact .contravariant (ih_hs ht hw₂ hw₁)
  | .invariant hs hs' =>
      have ih_hs := hs.substSymbols hD ρ
      have ih_hs' := hs'.substSymbols hD ρ
      intro ht hw₁ hw₂
      exact .invariant (ih_hs ht hw₁ hw₂) (ih_hs' ht hw₂ hw₁)

/-- `LLBCA.ExtSubtype.substSymbols` for extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.substSymbols
    {D : DeclCtx} (hD : D.WellFormed) (ρ : SymbolId → SymbolId) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable μ D Δ Γ α Α inside τ) :
    Γ.Tidy → τ.WellFormedV D Δ →
      LLBCA.ExtForgettable μ D Δ Γ α Α inside (τ.substSymbols ρ) := by
  match h with
  | .subtype hs h₁ h₂ =>
      have ih_h₁ := h₁.substSymbols hD ρ
      have ih_h₂ := h₂.substSymbols hD ρ
      intro ht hw
      have hw' := h₁.wellFormedV_fwd hD hw
      exact .subtype hs (ih_h₁ (ht.split_child hs 0 (by simp)) hw hw')
        (ih_h₂ (ht.split_child hs 1 (by simp)) hw')
  | .var h₀ hv =>
      intro _ _
      subst h₀
      simp only [Value.substSymbols]
      exact .var rfl hv
  | .box h₀ hf =>
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      exact .box rfl (ih_hf ht (by wfc Value.WellFormedL.box_iff.mp hw.toL))
  | .lit h₀ =>
      intro _ _
      subst h₀
      simp only [Value.substSymbols]
      exact .lit rfl
  | .shrBorrow h₀ hnf =>
      intro _ _
      subst h₀
      simp only [Value.substSymbols]
      exact .shrBorrow rfl (by simpa only [Value.substSymbols] using hnf.substSymbols ρ)
  | .bot h₀ =>
      intro _ _
      subst h₀
      simp only [Value.substSymbols]
      exact .bot rfl
  | .fnPtr h₀ hnf =>
      intro _ _
      subst h₀
      simp only [Value.substSymbols]
      exact .fnPtr rfl (by simpa only [Value.substSymbols] using hnf.substSymbols ρ)
  | .tuple h₀ hs hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.tuple_iff.mp hw.toL
      refine .tuple rfl hs (by simpa using hlenΓ) fun i hi => ?_
      have hi' := hi
      rw [List.length_map] at hi'
      simp only [List.getElem_map]
      exact (ih_hall i hi') (ht.split_child hs i (by omega))
        ((hl _ (List.getElem_mem hi')).toV (by lcv_close))
  | .mutLoan h₀ hnfβ hf hcond =>
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      exact .mutLoan rfl hnfβ (ih_hf ht.toSeal
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL)) hcond
  | .shrLoan h₀ hnfβ hf hcond =>
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      exact .shrLoan rfl hnfβ (ih_hf ht.toSeal
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)) hcond
  | @LLBCA.ExtForgettable.mutBorrow _ _ _ _ _ _ _ _ β τ_p τ_c h₀ hnfβ hnfp hks hf =>
      have ih_hks := hks.substSymbols hD ρ
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.mutBorrow_iff.mp hw.toL
      exact .mutBorrow rfl hnfβ (hnfp.substSymbols ρ)
        (ih_hks ((ht.forgetKill β).sealIfDead μ β β) (by wfc hl.2.2)
          (by wfc hl.2.1))
        (ih_hf (ht.sealIfDead μ β β) (by wfc hl.2.2))
  | .resBorrow h₀ hf =>
      have ih_hf := hf.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.resBorrow_iff.mp hw.toL
      have hf' := ih_hf ht (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl.1.symm, hl.2.2, hl.2.1⟩)
      simp only [Value.substSymbols] at hf'
      exact .resBorrow rfl hf'
  | .resLoan h₀ hmb hml =>
      have ih_hmb := hmb.substSymbols hD ρ
      have ih_hml := hml.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
      have hmb' := ih_hmb ht
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl.1, hl.2.2.1, hl.2.2.2.1⟩)
      have hml' := ih_hml ht (by wfc Value.WellFormedL.mutLoan_iff.mpr hl.2.2.2.2)
      simp only [Value.substSymbols] at hmb' hml'
      exact .resLoan rfl hmb' hml'
  | .adt h₀ hd hlenα hlenτ hnfα hnfτ hadt hforg =>
      have ih_hforg := fun x0 x1 x2 => (hforg x0 x1 x2).substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := (Value.WellFormedL.adt_iff.mp hw.toL).2
      refine .adt rfl hd hlenα (by simpa using hlenτ) hnfα (fun j hj => ?_) hadt
        fun j hj hfj => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnfτ j hj').substSymbols ρ
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (ih_hforg j hj' hfj) ht.toSeal
          ((hl _ (List.getElem_mem hj')).toV (by lcv_close))
  | .cons h₀ hd hlenτ hn hlenυ hs hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.cons_iff.mp hw.toL
      refine .cons rfl hd hlenτ hn (by simpa using hlenυ) hs (by simpa using hlenΓ)
        fun k hk => ?_
      have hk' := hk
      rw [List.length_map] at hk'
      simp only [List.getElem_map]
      exact (ih_hall k hk') (ht.split_child hs k (by omega))
        ((hl.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
  | .consExists h₀ hd hlenτ hn hlenυ hγlen hγ hnd hΓ' hs hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substSymbols hD ρ
      intro ht hw
      subst h₀ hΓ'
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.cons_iff.mp hw.toL
      refine .consExists rfl hd hlenτ hn (by simpa using hlenυ) hγlen hγ hnd rfl hs
        (by simpa using hlenΓ) fun k hk => ?_
      have hk' := hk
      rw [List.length_map] at hk'
      simp only [List.getElem_map]
      exact (ih_hall k hk')
        (((ht.withHide Finset.sdiff_subset).extendC _).split_child hs k (by omega))
        ((hl.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
  | @LLBCA.ExtForgettable.struct _ _ _ _ _ _ _ _ _ T_d αs' τs _ _ h₀ hd hlenα hlenτ hn1 hex hnfα
      hnfτ hτf hs hlenΓ hall =>
      have ih_hall := fun x0 x1 x2 => (hall x0 x1 x2).substSymbols hD ρ
      intro ht hw
      subst h₀ hτf
      simp only [Value.substSymbols]
      have hn : 0 < T_d.constructors.length := by omega
      refine .struct rfl hd hlenα (by simpa using hlenτ) hn1 hex hnfα (fun j hj => ?_) rfl hs
        hlenΓ fun k hk hk' => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnfτ j hj').substSymbols ρ
      · have hkf : k < (T_d.fieldTypes 0 αs' τs []).length := by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk'
        obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_substSymbols_ext hD hd hn hw ρ k hkf
        exact ((ih_hall k hk hkf) (ht.split_child hs k hk) wk₁).layoutEx hD ek
          (ht.split_child hs k hk) (wk₁.substSymbols ρ) wk₂
  | .symbolic h₀ =>
      intro _ _
      subst h₀
      simp only [Value.substSymbols]
      exact .symbolic rfl
  | .ifThenElse h₀ h₁ h₂ =>
      have ih_h₁ := h₁.substSymbols hD ρ
      have ih_h₂ := h₂.substSymbols hD ρ
      intro ht hw
      subst h₀
      simp only [Value.substSymbols]
      have hc := hw.closed
      have hl := Value.WellFormedL.ifThenElse_iff.mp hw.toL
      exact .ifThenElse rfl (ih_h₁ ht (by wfc hl.2.1))
        (ih_h₂ ht (by wfc hl.2.2))

end

/-- **Extended environment subtyping commutes with a renaming of symbols**, between
    environments of well-formed bindings in a tidy context. -/
theorem ExtEnvSubtype.substSymbols {D : DeclCtx} (hD : D.WellFormed) (ρ : SymbolId → SymbolId)
    {Δ : TyVarCtx} :
    ∀ {Γ : ExtLftCtx} {Ω Ω' : Env}, Γ.Tidy → ExtEnvSubtype D Δ Γ Ω Ω' →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) → (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) →
      ExtEnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ)
  | _, ⟨[]⟩, ⟨[]⟩, _, _, _, _ => by
      simp only [Env.substSymbols, List.map_nil]
      unfold ExtEnvSubtype
      trivial
  | Γ, ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, ht, h, hw, hw' => by
      unfold ExtEnvSubtype at h
      obtain ⟨hx, Γ₁, Γ₂, hsp, hs, hrest⟩ := h
      have ih := ExtEnvSubtype.substSymbols hD ρ (Γ := Γ₂) (Ω := ⟨Ω⟩) (Ω' := ⟨Ω'⟩)
        (ht.split_child hsp 1 (by simp)) hrest (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun p hp => hw' p (List.mem_cons_of_mem _ hp))
      simp only [Env.substSymbols, List.map_cons] at ih ⊢
      unfold ExtEnvSubtype
      exact ⟨hx, Γ₁, Γ₂, hsp, (hs.toStrict.substSymbols hD ρ (ht.split_child hsp 0 (by simp))
        (hw _ List.mem_cons_self) (hw' _ List.mem_cons_self)).toBC, ih⟩
  | _, ⟨[]⟩, ⟨_ :: _⟩, _, h, _, _ => by simp [ExtEnvSubtype] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, _, h, _, _ => by simp [ExtEnvSubtype] at h

end BorrowCheck.BC

end
