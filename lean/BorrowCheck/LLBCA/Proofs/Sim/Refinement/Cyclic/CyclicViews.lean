module

public import BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement
public import BorrowCheck.LLBCA.CyclicRefinement
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
theorem CyclicRepr.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (v : Value) : CyclicRepr D Δ Γ v v := by
  cases v with
  | lit l => rfl
  | var x v => exact ⟨rfl, CyclicRepr.refl v⟩
  | tuple vs => exact CyclicReprList.refl vs
  | box v => exact CyclicRepr.refl v
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mutBorrow ℓ α₀ α τ v | cyclicMutBorrow ℓ α τ_p τ v
  | virtualMutLoan α₀ α v τ_f τs =>
      exact ⟨rfl, rfl, rfl, rfl, CyclicRepr.refl v⟩
  | deadMutBorrow α τ_p τ_c v =>
      exact ⟨rfl, rfl, rfl, CyclicReprOpt.refl v⟩
  | fakeMutLoan α v => exact ⟨rfl, CyclicRepr.refl v⟩
  | shrLoan vis ℓ α v => exact ⟨rfl, rfl, rfl, CyclicRepr.refl v⟩
  | shrBorrow ℓ P α₀ τ₀ α τ => exact ⟨rfl, rfl, rfl, rfl, rfl, .refl rfl⟩
  | deadShrBorrow α τ v => exact ⟨rfl, rfl, CyclicReprOpt.refl v⟩
  | bot v τ => exact ⟨rfl, CyclicReprOpt.refl v⟩
  | adt T n q αs τs vs =>
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, CyclicReprList.refl vs⟩
  | cyclicMutLoan vis ℓ α τ_f τs =>
      refine ⟨rfl, rfl, rfl, .refl rfl, ?_⟩
      induction τs with
      | nil => exact .nil
      | cons τ τs ih => exact .cons (.refl rfl) ih
termination_by sizeOf v

theorem CyclicReprList.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (vs : List Value) : CyclicReprList D Δ Γ vs vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨CyclicRepr.refl v, CyclicReprList.refl vs⟩
termination_by sizeOf vs

theorem CyclicReprOpt.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (v : Option Value) : CyclicReprOpt D Δ Γ v v := by
  cases v with
  | none => trivial
  | some v => exact CyclicRepr.refl v
termination_by sizeOf v
end

theorem CyclicReprList.forall₂ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} (h : CyclicReprList D Δ Γ vs ws) :
    List.Forall₂ (CyclicRepr D Δ Γ) vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws => exact .cons h.1 (ih h.2)

theorem CyclicReprList.getElem? {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} (h : CyclicReprList D Δ Γ vs ws) (i : Nat) :
    Option.Rel (CyclicRepr D Δ Γ) vs[i]? ws[i]? := by
  induction vs generalizing ws i with
  | nil =>
      cases ws with
      | nil => exact .none
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          cases i with
          | zero => exact .some h.1
          | succ i => exact ih h.2 i

theorem CyclicReprList.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} {i : Nat} {v : Value}
    (h : CyclicReprList D Δ Γ vs ws) (hv : vs[i]? = some v) :
    ∃ w, ws[i]? = some w ∧ CyclicRepr D Δ Γ v w := by
  have hp := h.getElem? i
  rw [hv] at hp
  cases hw : ws[i]? with
  | none =>
      rw [hw] at hp
      cases hp
  | some w =>
      rw [hw] at hp
      cases hp with
      | some hr => exact ⟨w, rfl, hr⟩

theorem CyclicReprOpt.optionRel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Option Value} (h : CyclicReprOpt D Δ Γ v w) :
    Option.Rel (CyclicRepr D Δ Γ) v w := by
  cases v with
  | none =>
      cases w with
      | none => exact .none
      | some w => cases h
  | some v =>
      cases w with
      | none => cases h
      | some w => exact .some h

theorem CyclicReprOpt.some {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {w : Option Value} (h : CyclicReprOpt D Δ Γ (some v) w) :
    ∃ c, w = some c ∧ CyclicRepr D Δ Γ v c := by
  cases w with
  | none => cases h
  | some w => exact ⟨w, rfl, h⟩

/-- Complete constructor inversion, retaining the direction of the base bound. -/
theorem CyclicRepr.invert {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) :
    match v with
    | .lit l => w = .lit l
    | .var x c => ∃ d, w = .var x d ∧ CyclicRepr D Δ Γ c d
    | .tuple cs => ∃ ds, w = .tuple ds ∧ CyclicReprList D Δ Γ cs ds
    | .box c => ∃ d, w = .box d ∧ CyclicRepr D Δ Γ c d
    | .mutLoan vis ℓ α₀ α τ_f τs => w = .mutLoan vis ℓ α₀ α τ_f τs
    | .mutBorrow ℓ α₀ α τ c =>
        ∃ d, w = .mutBorrow ℓ α₀ α τ d ∧ CyclicRepr D Δ Γ c d
    | .deadMutBorrow α τ_p τ_c c =>
        ∃ d, w = .deadMutBorrow α τ_p τ_c d ∧ CyclicReprOpt D Δ Γ c d
    | .cyclicMutBorrow ℓ α τ_p τ_c c =>
        ∃ d, w = .cyclicMutBorrow ℓ α τ_p τ_c d ∧ CyclicRepr D Δ Γ c d
    | .virtualMutLoan α₀ α c τ_f τs =>
        ∃ d, w = .virtualMutLoan α₀ α d τ_f τs ∧ CyclicRepr D Δ Γ c d
    | .fakeMutLoan α c => ∃ d, w = .fakeMutLoan α d ∧ CyclicRepr D Δ Γ c d
    | .shrLoan vis ℓ α c => ∃ d, w = .shrLoan vis ℓ α d ∧ CyclicRepr D Δ Γ c d
    | .shrBorrow ℓ P α₀ τ₀ α τ =>
        ∃ τ', w = .shrBorrow ℓ P α₀ τ₀ α τ' ∧ BC.SharedSubtype D Δ.toBC Γ τ' τ
    | .deadShrBorrow α τ c =>
        ∃ d, w = .deadShrBorrow α τ d ∧ CyclicReprOpt D Δ Γ c d
    | .bot c τ => ∃ d, w = .bot d τ ∧ CyclicReprOpt D Δ Γ c d
    | .adt T n q αs τs cs =>
        ∃ q' αs' ds, w = .adt T n q' αs' τs ds ∧
          ((q' = q ∧ αs' = αs) ∨ (q = false ∧ q' = true ∧ αs' = none)) ∧
          CyclicReprList D Δ Γ cs ds
    | .cyclicMutLoan vis ℓ α τ_f τs =>
        ∃ σ_f σs, w = .cyclicMutLoan vis ℓ α σ_f σs ∧
          BC.SharedSubtype D Δ.toBC Γ σ_f τ_f ∧
          List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs τs := by
  unfold CyclicRepr at h
  split at h
  case h_1 => cases h; rfl
  case h_2 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_3 | h_4 => exact ⟨_, rfl, h⟩
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ := h
      exact ⟨_, rfl, hs⟩
  case h_6 | h_8 | h_9 =>
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_7 | h_11 =>
      obtain ⟨rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_10 | h_14 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_13 => obtain ⟨rfl, rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_15 =>
      obtain ⟨rfl, rfl, rfl, hq, hc⟩ := h
      exact ⟨_, _, _, rfl, hq, hc⟩
  case h_16 =>
      obtain ⟨rfl, rfl, rfl, hb, hs⟩ := h
      exact ⟨_, _, rfl, hb, hs⟩
  case h_17 => cases h

mutual
/-- Translate checked view bounds at the same runtime endpoints. Source weak
    WF excludes malformed ADT flag/metadata pairs not excluded by the raw relation. -/
theorem CyclicRepr.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value}
    (h : CyclicRepr D Δ Γ v w) (hD : D.WellFormed)
    (hv : v.WeakWellFormed D Δ)
    (hw : w.WellFormed D Δ Γ Α allowDead) : EqModComp D v w := by
  cases v with
  | lit l =>
      rw [show w = .lit l from h.invert]
      exact .lit rfl rfl
  | var x v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      obtain ⟨τ, hlook, hw, hrest⟩ := hw
      obtain ⟨_, _, _, _, hv⟩ := hv
      exact .var rfl (hc.toRaw hD hv hw) rfl
  | tuple vs =>
      obtain ⟨ws, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .tuple rfl (hc.toRaw hD hv hw) rfl
  | box v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .box rfl (hc.toRaw hD hv hw) rfl
  | mutLoan vis ℓ α₀ α τ_f τs =>
      have he : w = .mutLoan vis ℓ α₀ α τ_f τs := h.invert
      subst w
      simp only [Value.WellFormed] at hw
      refine .mutLoan rfl (.refl rfl) ?_ rfl
      intro τ hτ
      exact (hw.2.2.1.mem_subtype (List.mem_cons_of_mem _ hτ)).toCompat hD hw.2.2.2.1
  | mutBorrow ℓ α₀ α τ v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .mutBorrow rfl (.refl rfl) (hc.toRaw hD hv.2.1 hw.2.2.1) rfl
  | deadMutBorrow α τ_p τ_c v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      refine .deadMutBorrow rfl (.refl rfl) (.refl rfl)
        (hc.toRaw (Α := Α) (allowDead := true) hD ?_ ?_) rfl
      · intro u he
        subst v
        exact hv.2.2.1
      · intro u he
        subst w
        simp only [Value.WellFormed] at hw
        exact hw.2.2.2.2.1
  | cyclicMutBorrow ℓ α τ_p τ_c v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .cyclicMutBorrow rfl (.refl rfl) (.refl rfl)
        (hc.toRaw hD hv.2.2.1 hw.2.2.2.1) rfl
  | virtualMutLoan α₀ α v τ_f τs =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      refine .virtualMutLoan rfl (hc.toRaw hD hv.1 hw.1) (.refl rfl) ?_ rfl
      intro τ hτ
      exact (hw.2.2.2.1.mem_subtype (List.mem_cons_of_mem _ hτ)).toCompat hD hw.2.2.2.2.2.1
  | fakeMutLoan α v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .fakeMutLoan rfl (hc.toRaw hD hv hw) rfl
  | shrLoan vis ℓ α v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .shrLoan rfl (hc.toRaw hD hv hw.2) rfl
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      obtain ⟨τ', rfl, hs⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .shrBorrow rfl (.refl rfl) (hs.toCompat hD hw.2.2.2).symm rfl
  | deadShrBorrow α τ v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      refine .deadShrBorrow rfl (.refl rfl)
        (hc.toRaw (Α := Α) (allowDead := true) hD ?_ ?_) rfl
      · intro u he
        subst v
        exact hv.2.1
      · intro u he
        subst w
        simp only [Value.WellFormed] at hw
        exact hw.2.2.2.1
  | bot v τ =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      refine .bot rfl (.refl rfl) (hc.toRaw (Α := Α) (allowDead := allowDead) hD ?_ ?_) rfl
      · intro u he
        subst v
        exact hv.2.1
      · intro u he
        subst w
        simp only [Value.WellFormed] at hw
        exact hw.2.2.1
  | adt T n q αs τs vs =>
      obtain ⟨q', αs', ws, rfl, hq, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      obtain ⟨Td, hd, hshape, harity, hrest⟩ := hw.1
      obtain ⟨Td₀, hd₀, hshape₀, harity₀, hrest₀⟩ := hv.1
      refine .adt rfl hshape₀ hshape ?_ ?_ rfl
        (fun _ _ => .refl rfl) (hc.toRaw hD hv.2.1 hw.2.1) rfl
      · intro βs hβs γs hγs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hβs
        rcases hβs with rfl | rfl
        · exact ⟨Td₀, hd₀, harity₀ γs hγs⟩
        · exact ⟨Td, hd, harity γs hγs⟩
      · intro γs γs' hγs hγs'
        rcases hq with ⟨_, he⟩ | ⟨_, _, he⟩
        · exact Option.some.inj (hγs.symm.trans (he.symm.trans hγs'))
        · rw [he] at hγs'
          cases hγs'
  | cyclicMutLoan vis ℓ α τ_f τs =>
      obtain ⟨σ_f, σs, rfl, hb, hs⟩ := h.invert
      simp only [Value.WellFormed] at hw
      refine .cyclicMutLoan rfl (hb.toCompat hD hw.2.2.1).symm ?_ rfl
      intro τ hτ
      exact (hw.2.1.mem_subtype (List.mem_cons_of_mem _ hτ)).toCompat hD hw.2.2.1
termination_by sizeOf v

theorem CyclicReprList.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs ws : List Value}
    (h : CyclicReprList D Δ Γ vs ws) (hD : D.WellFormed)
    (hv : Values.WeakWellFormed D Δ vs)
    (hw : Values.WellFormed D Δ Γ Α ws allowDead) :
    EqModCompList D vs ws := by
  cases vs with
  | nil =>
      cases ws with
      | nil => exact .nil rfl rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [Values.WellFormed] at hw
          exact .cons rfl (h.1.toRaw hD hv.1 hw.1) (h.2.toRaw hD hv.2 hw.2) rfl
termination_by sizeOf vs

theorem CyclicReprOpt.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Option Value}
    (h : CyclicReprOpt D Δ Γ v w) (hD : D.WellFormed)
    (hv : ∀ v₀, v = some v₀ → v₀.WeakWellFormed D Δ)
    (hw : ∀ w₀, w = some w₀ → w₀.WellFormed D Δ Γ Α allowDead) :
    EqModCompOpt D v w := by
  cases v with
  | none =>
      cases w with
      | none => exact .none rfl rfl
      | some w => cases h
  | some v =>
      cases w with
      | none => cases h
      | some w => exact .some rfl (CyclicRepr.toRaw h hD (hv v rfl) (hw w rfl)) rfl
termination_by sizeOf v
end

theorem CyclicRepr.invert_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) :
    match w with
    | .lit l => v = .lit l
    | .var x d => ∃ c, v = .var x c ∧ CyclicRepr D Δ Γ c d
    | .tuple ds => ∃ cs, v = .tuple cs ∧ CyclicReprList D Δ Γ cs ds
    | .box d => ∃ c, v = .box c ∧ CyclicRepr D Δ Γ c d
    | .mutLoan vis ℓ α₀ α τ_f τs => v = .mutLoan vis ℓ α₀ α τ_f τs
    | .mutBorrow ℓ α₀ α τ d =>
        ∃ c, v = .mutBorrow ℓ α₀ α τ c ∧ CyclicRepr D Δ Γ c d
    | .deadMutBorrow α τ_p τ_c d =>
        ∃ c, v = .deadMutBorrow α τ_p τ_c c ∧ CyclicReprOpt D Δ Γ c d
    | .cyclicMutBorrow ℓ α τ_p τ_c d =>
        ∃ c, v = .cyclicMutBorrow ℓ α τ_p τ_c c ∧ CyclicRepr D Δ Γ c d
    | .virtualMutLoan α₀ α d τ_f τs =>
        ∃ c, v = .virtualMutLoan α₀ α c τ_f τs ∧ CyclicRepr D Δ Γ c d
    | .fakeMutLoan α d => ∃ c, v = .fakeMutLoan α c ∧ CyclicRepr D Δ Γ c d
    | .shrLoan vis ℓ α d => ∃ c, v = .shrLoan vis ℓ α c ∧ CyclicRepr D Δ Γ c d
    | .shrBorrow ℓ P α₀ τ₀ α τ =>
        ∃ τ', v = .shrBorrow ℓ P α₀ τ₀ α τ' ∧ BC.SharedSubtype D Δ.toBC Γ τ τ'
    | .deadShrBorrow α τ d =>
        ∃ c, v = .deadShrBorrow α τ c ∧ CyclicReprOpt D Δ Γ c d
    | .bot d τ => ∃ c, v = .bot c τ ∧ CyclicReprOpt D Δ Γ c d
    | .adt T n q' αs τs ds =>
        ∃ q αs₀ cs, v = .adt T n q αs₀ τs cs ∧
          ((q' = q ∧ αs = αs₀) ∨ (q = false ∧ q' = true ∧ αs = none)) ∧
          CyclicReprList D Δ Γ cs ds
    | .cyclicMutLoan vis ℓ α σ_f σs =>
        ∃ τ_f τs, v = .cyclicMutLoan vis ℓ α τ_f τs ∧
          BC.SharedSubtype D Δ.toBC Γ σ_f τ_f ∧
          List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs τs := by
  unfold CyclicRepr at h
  split at h
  case h_1 => cases h; rfl
  case h_2 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_3 | h_4 => exact ⟨_, rfl, h⟩
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ := h
      exact ⟨_, rfl, hs⟩
  case h_6 | h_8 | h_9 =>
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_7 | h_11 =>
      obtain ⟨rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_10 | h_14 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_13 => obtain ⟨rfl, rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_15 =>
      obtain ⟨rfl, rfl, rfl, hq, hc⟩ := h
      exact ⟨_, _, _, rfl, hq, hc⟩
  case h_16 =>
      obtain ⟨rfl, rfl, rfl, hb, hs⟩ := h
      exact ⟨_, _, rfl, hb, hs⟩
  case h_17 => cases h

theorem CyclicRepr.ids {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) :
    (w.loanId, w.mutBorrowId) = (v.loanId, v.mutBorrowId) := by
  unfold CyclicRepr at h
  split at h
  case h_1 | h_2 | h_3 | h_4 | h_7 | h_9 | h_10 | h_12 | h_13 | h_14 | h_15 => rfl
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_6 | h_8 => obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := h; rfl
  case h_16 => obtain ⟨rfl, rfl, rfl, hb, hs⟩ := h; rfl
  case h_11 => obtain ⟨rfl, rfl, rfl, hc⟩ := h; rfl
  case h_17 => cases h

theorem CyclicRepr.childAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) (e : PathElem) :
    Option.Rel (CyclicRepr D Δ Γ) (v.childAt e) (w.childAt e) := by
  unfold CyclicRepr at h
  split at h
  case h_1 | h_5 | h_12 | h_16 =>
      cases e with
      | var | deref | loan | cycle | bot | field => exact .none
  case h_2 =>
      cases e with
      | var => exact .some h.2
      | deref | loan | cycle | bot | field => exact .none
  case h_3 =>
      cases e with
      | field i => exact h.getElem? i
      | var | deref | loan | cycle | bot => exact .none
  case h_4 =>
      cases e with
      | deref => exact .some h
      | var | loan | cycle | bot | field => exact .none
  case h_6 =>
      cases e with
      | deref => exact .some h.2.2.2.2
      | var | loan | cycle | bot | field => exact .none
  case h_7 =>
      cases h.2.2.2.optionRel with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field => exact .none
      | some hc =>
          cases e with
          | bot => exact .some hc
          | var | deref | loan | cycle | field => exact .none
  case h_8 =>
      cases e with
      | cycle => exact .some h.2.2.2.2
      | var | deref | loan | bot | field => exact .none
  case h_9 =>
      cases e with
      | loan => exact .some h.2.2.2.2
      | var | deref | cycle | bot | field => exact .none
  case h_10 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field => exact .none
  case h_11 =>
      cases e with
      | loan => exact .some h.2.2.2
      | var | deref | cycle | bot | field => exact .none
  case h_13 =>
      cases h.2.2.optionRel with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field => exact .none
      | some hc =>
          cases e with
          | bot => exact .some hc
          | var | deref | loan | cycle | field => exact .none
  case h_14 =>
      cases h.2.optionRel with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field => exact .none
      | some hc =>
          cases e with
          | bot => exact .some hc
          | var | deref | loan | cycle | field => exact .none
  case h_15 =>
      cases e with
      | field i => exact h.2.2.2.2.getElem? i
      | var | deref | loan | cycle | bot => exact .none
  case h_17 => cases h

theorem CyclicRepr.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w r : Value} {P : PathElems} (h : CyclicRepr D Δ Γ v w)
    (hr : Read v P r) : ∃ s, Read w P s ∧ CyclicRepr D Δ Γ r s := by
  induction P generalizing v w with
  | nil =>
      have heq := hr.det (.base rfl rfl)
      subst r
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      have hp := h.childAt e
      rw [hc] at hp
      cases hd : w.childAt e with
      | none =>
          rw [hd] at hp
          cases hp
      | some d =>
          rw [hd] at hp
          cases hp with
          | some hrel =>
              obtain ⟨s, hs, hrel⟩ := ih hrel hr
              exact ⟨s, Read.cons_iff.mpr ⟨d, hd, hs⟩, hrel⟩

theorem CyclicRepr.read_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w s : Value} {P : PathElems} (h : CyclicRepr D Δ Γ v w)
    (hs : Read w P s) : ∃ r, Read v P r ∧ CyclicRepr D Δ Γ r s := by
  induction P generalizing v w with
  | nil =>
      have heq := hs.det (.base rfl rfl)
      subst s
      exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨d, hd, hs⟩ := Read.cons_iff.mp hs
      have hp := h.childAt e
      rw [hd] at hp
      cases hc : v.childAt e with
      | none =>
          rw [hc] at hp
          cases hp
      | some c =>
          rw [hc] at hp
          cases hp with
          | some hrel =>
              obtain ⟨r, hr, hrel⟩ := ih hrel hs
              exact ⟨r, Read.cons_iff.mpr ⟨c, hc, hr⟩, hrel⟩

end BorrowCheck.LLBCA

end
