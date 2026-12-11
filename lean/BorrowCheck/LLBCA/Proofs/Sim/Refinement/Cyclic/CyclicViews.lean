module

public import BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement
public import BorrowCheck.LLBCA.CyclicRefinement
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

theorem ViewExt.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {b : BC.Ty}
    {τs : List BC.Ty} : ViewExt D Δ Γ b τs τs :=
  ⟨[], by simp, .refl⟩

theorem List.forall₂_sharedSubtype_refl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (τs : List BC.Ty) : List.Forall₂ (BC.SharedSubtype D Δ Γ) τs τs := by
  induction τs with
  | nil => exact .nil
  | cons τ τs ih => exact .cons (.refl) ih

/-- An extension keeps every old view and the base. -/
theorem ViewExt.mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {b τ : BC.Ty}
    {τs τs' : List BC.Ty} (h : ViewExt D Δ Γ b τs τs') (hτ : τ ∈ b :: τs) :
    τ ∈ b :: τs' := by
  obtain ⟨xs, rfl, -⟩ := h
  rcases List.mem_cons.mp hτ with rfl | hτ
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hτ)

theorem ViewExt.shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {b : BC.Ty}
    {τs τs' : List BC.Ty} (h : ViewExt D Δ Γ b τs τs') :
    (latestFuture b τs').shape = (latestFuture b τs).shape := by
  obtain ⟨xs, -, hle⟩ := h
  exact hle.toShape

mutual
theorem CyclicRepr.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (v : Value) : CyclicRepr D Δ Γ v v := by
  cases v with
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      exact ⟨rfl, ts, List.forall₂_sharedSubtype_refl ts, ViewExt.refl⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact ⟨rfl, .refl, ts, List.forall₂_sharedSubtype_refl ts, ViewExt.refl⟩
  | resLoan res ℓ a₀ α p c vis b₀ β f ts
  | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      exact ⟨rfl, ViewExt.refl, CyclicRepr.refl c⟩
  | activatedResLoan α p t β f c =>
      exact ⟨rfl, .inl rfl, CyclicRepr.refl c⟩
  | activatedResBorrow α p β f c =>
      exact ⟨rfl, .refl, CyclicRepr.refl c⟩
  | lit q l => exact ⟨rfl, rfl⟩
  | fnPtr f τs τ_fn τ_fn_0 => exact ⟨rfl, rfl, rfl, rfl⟩
  | var x v => exact ⟨rfl, CyclicRepr.refl v⟩
  | tuple vs => exact CyclicReprList.refl vs
  | box v => exact CyclicRepr.refl v
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨rfl, rfl, rfl, rfl, rfl, ViewExt.refl⟩
  | mutBorrow ℓ α₀ α τ₀ τ v => exact ⟨rfl, rfl, rfl, rfl, rfl, CyclicRepr.refl v⟩
  | virtualMutLoan α₀ α v τ_f τs => exact ⟨rfl, rfl, rfl, ViewExt.refl, CyclicRepr.refl v⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ v =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, CyclicRepr.refl v⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ v =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, CyclicRepr.refl v⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v => exact ⟨rfl, rfl, rfl, rfl, rfl, CyclicReprOpt.refl v⟩
  | fakeMutLoan α v => exact ⟨rfl, CyclicRepr.refl v⟩
  | shrLoan vis ℓ α v => exact ⟨Or.inl rfl, rfl, rfl, CyclicRepr.refl v⟩
  | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨rfl, rfl, rfl, rfl, .refl⟩
  | deadShrBorrow α τ₀ τ v => exact ⟨rfl, rfl, rfl, CyclicReprOpt.refl v⟩
  | bot v τ => exact ⟨rfl, CyclicReprOpt.refl v⟩
  | adt T n q αs τs vs =>
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, CyclicReprList.refl vs, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | variants T n τs vs V => exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩, CyclicReprList.refl vs⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      exact ⟨rfl, rfl, rfl, rfl, .refl, τs, List.forall₂_sharedSubtype_refl τs,
        ViewExt.refl⟩
  | ifThenElse s b v τ_i_0 τ => exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩, CyclicRepr.refl v⟩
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

/-- An erasure of a set of variants extends to the sets with the same variant set at
    any position (left unchanged by the erasure). -/
theorem _root_.BorrowCheck.BC.SnapErasure.variants_set {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {F : BC.LftSet} {T : String} {τs : List BC.Ty} {V V' : List (Option (List BC.Ty))}
    (h : BC.SnapErasure D Γ F (.variants T τs V) (.variants T τs V')) (n : Nat)
    (x : Option (List BC.Ty)) :
    BC.SnapErasure D Γ F (.variants T τs (V.set n x)) (.variants T τs (V'.set n x)) := by
  obtain ⟨W, hW, hlen, hnone, hlens, hpt⟩ := h.inv_variants
  obtain ⟨-, -, rfl⟩ := BC.Ty.variants.inj hW
  by_cases hn : n < V.length
  · have hn' : n < V'.length := hlen ▸ hn
    refine .variants (by simp only [List.length_set, hlen]) (fun m => ?_)
      (fun m υs υs' hm hm' => ?_) (fun m υs υs' hm hm' => ?_)
    · by_cases hmn : m = n
      · subst hmn
        rw [BC.Variants.lookup_set_self hn, BC.Variants.lookup_set_self hn']
      · rw [BC.Variants.lookup_set_ne hmn, BC.Variants.lookup_set_ne hmn]
        exact hnone m
    · by_cases hmn : m = n
      · subst hmn
        rw [BC.Variants.lookup_set_self hn] at hm
        rw [BC.Variants.lookup_set_self hn', hm] at hm'
        cases hm'
        rfl
      · rw [BC.Variants.lookup_set_ne hmn] at hm hm'
        exact hlens m υs υs' hm hm'
    · intro k hk hk'
      by_cases hmn : m = n
      · subst hmn
        rw [BC.Variants.lookup_set_self hn] at hm
        rw [BC.Variants.lookup_set_self hn', hm] at hm'
        cases hm'
        exact .refl
      · rw [BC.Variants.lookup_set_ne hmn] at hm hm'
        exact hpt m υs υs' hm hm' k hk hk'
  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
    exact .variants hlen hnone hlens hpt

/-- Complete constructor inversion, retaining the direction of the base bound. -/
theorem CyclicRepr.invert {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) :
    match v with
    | .lit q l => w = .lit q l
    | .var x c => ∃ d, w = .var x d ∧ CyclicRepr D Δ Γ c d
    | .tuple cs => ∃ ds, w = .tuple ds ∧ CyclicReprList D Δ Γ cs ds
    | .box c => ∃ d, w = .box d ∧ CyclicRepr D Δ Γ c d
    | .mutLoan vis ℓ α₀ α τ_f τs =>
        ∃ τs', w = .mutLoan vis ℓ α₀ α τ_f τs' ∧ ViewExt D Δ Γ τ_f τs τs'
    | .mutBorrow ℓ α₀ α τ₀ τ c =>
        ∃ d, w = .mutBorrow ℓ α₀ α τ₀ τ d ∧ CyclicRepr D Δ Γ c d
    | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
        ∃ d, w = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c d ∧ CyclicReprOpt D Δ Γ c d
    | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
        ∃ d, w = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c d ∧ CyclicRepr D Δ Γ c d
    | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
        ∃ d, w = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c d ∧ CyclicRepr D Δ Γ c d
    | .virtualMutLoan α₀ α c τ_f τs =>
        ∃ d τs', w = .virtualMutLoan α₀ α d τ_f τs' ∧ ViewExt D Δ Γ τ_f τs τs' ∧
          CyclicRepr D Δ Γ c d
    | .fakeMutLoan α c => ∃ d, w = .fakeMutLoan α d ∧ CyclicRepr D Δ Γ c d
    | .shrLoan vis ℓ α c =>
        ∃ vis' d, w = .shrLoan vis' ℓ α d ∧ (vis' = vis ∨ vis' = false) ∧
          CyclicRepr D Δ Γ c d
    | .shrBorrow ℓ α₀ τ₀ α τ =>
        ∃ τ', w = .shrBorrow ℓ α₀ τ₀ α τ' ∧ BC.SharedSubtype D Δ.toBC Γ τ' τ
    | .deadShrBorrow α τ₀ τ c => ∃ d, w = .deadShrBorrow α τ₀ τ d ∧ CyclicReprOpt D Δ Γ c d
    | .bot c τ => ∃ d, w = .bot d τ ∧ CyclicReprOpt D Δ Γ c d
    | .adt T n q αs τs cs ηs ζ φ =>
        ∃ q' αs' ds ζ' φ', w = .adt T n q' αs' τs ds ηs ζ' φ' ∧
          ((q' = q ∧ αs' = αs) ∨ (q = false ∧ q' = true ∧ αs' = none ∧
            ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [])) ∧
          CyclicReprList D Δ Γ cs ds ∧ (q' = false → ζ' = ζ ∧ φ' = φ)
    | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        ∃ σ_f σs, w = .cyclicMutLoan vis ℓ Α_c α σ_f σs ∧
          BC.SharedSubtype D Δ.toBC Γ σ_f τ_f ∧
          ∃ σs₀, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs₀ τs ∧
            ViewExt D Δ Γ σ_f σs₀ σs
    | .resLoan res ℓ a₀ α p c vis b₀ β f ts =>
        ∃ d ts', w = .resLoan res ℓ a₀ α p d vis b₀ β f ts' ∧ ViewExt D Δ Γ f ts ts' ∧
          CyclicRepr D Δ Γ c d
    | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
        ∃ ts', w = .resBorrow res_b ℓ a₀ α p ts' b₀ β f₀ f ∧
          ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs ts ∧ ViewExt D Δ Γ p σs ts'
    | .activatedResLoan α p c β f v =>
        ∃ d f', w = .activatedResLoan α p c β f' d ∧
          (f' = f ∨ BC.Subtype D Δ.toBC Γ ∅ f' f) ∧ CyclicRepr D Δ Γ v d
    | .activatedResBorrow α p β f v =>
        ∃ d p', w = .activatedResBorrow α p' β f d ∧
          BC.Subtype D Δ.toBC Γ ∅ p' p ∧ CyclicRepr D Δ Γ v d
    | .cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
        ∃ d ts', w = .cyclicResLoan vis ℓ Α_c b₀ β f ts' d ∧ ViewExt D Δ Γ f ts ts' ∧
          CyclicRepr D Δ Γ c d
    | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
        ∃ p' ts', w = .cyclicResBorrow ℓ Α_c b₀ β f₀ f p' ts' ∧
          BC.Subtype D Δ.toBC Γ ∅ p' p ∧
          ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs ts ∧ ViewExt D Δ Γ p' σs ts'
    | .ifThenElse s b c τ_i_0 τ =>
        ∃ d τ', w = .ifThenElse s b d τ_i_0 τ' ∧ (∃ F, BC.SnapErasure D Γ F τ τ') ∧
          CyclicRepr D Δ Γ c d
    | .fnPtr f τs τ_fn τ_fn_0 => w = .fnPtr f τs τ_fn τ_fn_0
    | .variants T n τs cs V =>
        (∃ ds V', w = .variants T n τs ds V' ∧
          (∃ F, BC.SnapErasure D Γ F (.variants T τs V) (.variants T τs V')) ∧
          CyclicReprList D Δ Γ cs ds) ∨
        (∃ ds, w = .adt T n true none τs ds [] none false ∧ CyclicReprList D Δ Γ cs ds) := by
  unfold CyclicRepr at h
  split at h
  case h_1 => obtain ⟨rfl, rfl⟩ := h; rfl
  case h_2 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_3 | h_4 => exact ⟨_, rfl, h⟩
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, hx⟩ := h; exact ⟨_, rfl, hx⟩
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, hs⟩ := h
      exact ⟨_, rfl, hs⟩
  case h_6 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hx, hc⟩ := h
      exact ⟨_, _, rfl, hx, hc⟩
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_11 =>
      obtain ⟨hvis, rfl, rfl, hc⟩ := h
      exact ⟨_, _, rfl, hvis, hc⟩
  case h_10 | h_14 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_13 => obtain ⟨rfl, rfl, rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_15 =>
      obtain ⟨rfl, rfl, rfl, hq, hc, rfl, hζ⟩ := h
      exact ⟨_, _, _, _, _, rfl, hq, hc, hζ⟩
  case h_16 =>
      obtain ⟨rfl, rfl, rfl, rfl, hb, hs⟩ := h
      exact ⟨_, _, rfl, hb, hs⟩
  case h_17 | h_21 =>
      obtain ⟨he, hx, hc⟩ := h
      cases he
      exact ⟨_, _, rfl, hx, hc⟩
  case h_19 | h_20 =>
      obtain ⟨he, hf, hc⟩ := h
      cases he
      exact ⟨_, _, rfl, hf, hc⟩
  case h_18 =>
      obtain ⟨he, hs⟩ := h
      cases he
      exact ⟨_, rfl, hs⟩
  case h_22 =>
      obtain ⟨he, hp, hs⟩ := h
      cases he
      exact ⟨_, _, rfl, hp, hs⟩
  case h_23 =>
      obtain ⟨rfl, rfl, rfl, hτ, hc⟩ := h
      exact ⟨_, _, rfl, hτ, hc⟩
  case h_24 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_25 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_26 => obtain ⟨rfl, rfl, rfl, hV, hc⟩ := h; exact .inl ⟨_, _, rfl, hV, hc⟩
  case h_27 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc, rfl, rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, hc⟩
  case h_28 => cases h

private theorem bot_annot_weakWf {D : BC.DeclCtx} {Δ : TyVarCtx} {o : Option Value}
    {τ : BC.Ty} (h : (Value.bot o τ).WeakWellFormed D Δ) :
    BC.Ty.WellFormed D Δ.toBC τ := by
  cases o with
  | none => exact h
  | some v => exact h.2.2

/-- The variants-to-variants case of `CyclicRepr.toRaw`, given the raw relation of the
    fields. -/
private theorem variants_toRaw_of_fields {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : BC.LftSet} {T : String} {n : Nat} {τs : List BC.Ty} {vs ws : List Value}
    {V V' : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (hF : BC.SnapErasure D Γ F (.variants T τs V) (.variants T τs V'))
    (hv : (Value.variants T n τs vs V).WeakWellFormed D Δ)
    (hnew : BC.Variants.lookup V' n = none)
    (hraw : EqModCompList D vs ws) :
    EqModComp D (.variants T n τs vs V) (.variants T n τs ws V') := by
  obtain ⟨V'', heq, hlenV, hnoneV, hlensV, hfV⟩ := hF.inv_variants
  simp only [BC.Ty.variants.injEq, true_and] at heq
  subst heq
  obtain ⟨T_d, hd, -, hV, -⟩ := hv.2.1
  obtain ⟨-, ⟨T_d', hd', harity, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hVlen
  have hfwf : ∀ m μs, BC.Variants.lookup V m = some μs →
      ∀ l (hl : l < μs.length), μs[l].WellFormed D Δ.toBC := by
    intro m μs hm
    have hmn : m ≠ n := by
      rintro rfl
      rw [hv.1] at hm
      cases hm
    exact hV.variants_inv.2 m μs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm)
  exact .variants rfl rfl hd rfl harity.symm (fun _ _ => .refl) hlenV (by omega) hnew
    (fun m hm e => hm ((hnoneV m).mpr e)) (fun m μs μs' h => hlensV m μs μs' h.1 h.2)
    (fun m μs μs' h l hl hl' =>
      (hfV m μs μs' h.1 h.2 l hl hl').compat (Δ := Δ.toBC) hD (hfwf m μs h.1 l hl)) rfl
    (fun m μs' h => absurd ((hnoneV m).mp h.1) (by simp [h.2]))
    (fun m μs' h => absurd ((hnoneV m).mp h.1) (by simp [h.2]))
    hraw

mutual
/-- Translate checked view bounds at the same runtime endpoints. Source weak
    WF excludes malformed ADT flag/metadata pairs not excluded by the raw relation. -/
theorem CyclicRepr.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value}
    (h : CyclicRepr D Δ Γ v w) (hD : D.WellFormed)
    (hv : v.WeakWellFormed D Δ)
    (hw : w.WellFormed D Δ Γ Α allowDead) : EqModComp D v w := by
  cases v with
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, ts', rfl, -, hc⟩ := h.invert
      obtain ⟨-, -, -, hcw, -, -, hseq, -, -, -, hfw, -⟩ := hw
      exact .resLoan rfl rfl (.refl) (.refl)
        (fun t ht => (hseq.mem_subtype (List.mem_cons_of_mem _ ht)).toCompatRec hD hfw.toL)
        (hc.toRaw hD hv.1 hcw)
  | resBorrow =>
      obtain ⟨ts', rfl, hviews⟩ := h.invert
      exact .resBorrow rfl rfl (.refl) (.refl)
        (fun τ hτ => ((hw.weak hD).2.2.2.2.2 τ hτ).2)
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      obtain ⟨p', ts', rfl, hp, hviews⟩ := h.invert
      have hpW := hw.2.2.2.2.2.2.1
      exact .cyclicResBorrow rfl rfl ((hp.toCompatRec hD hpW.toL).symm) (.refl)
        (fun τ hτ => ((hw.weak hD).2.2.2.2.2 τ hτ).2)
  | activatedResLoan α p c β f v =>
      obtain ⟨w, f', rfl, hf, hc⟩ := h.invert
      have hsource := hv.1
      have htarget := hw.2.1
      rw [BC.Ty.WellFormed.resLoan_iff] at hsource htarget
      exact .activatedResLoan rfl rfl (.refl) (.refl)
        (hsource.2.1.symm.trans htarget.2.1)
        (hc.toRaw hD hv.2.1 hw.2.2.1)
  | activatedResBorrow α p β f v =>
      obtain ⟨w, p', rfl, hp, hc⟩ := h.invert
      have hsource := hv.1
      have htarget := hw.1
      rw [BC.Ty.WellFormed.resBorrow_iff] at hsource htarget
      exact .activatedResBorrow rfl rfl (hp.toCompatRec_target hD hsource.2.1.toL).symm
        (.refl) (hc.toRaw hD hv.2.1 hw.2.1)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      obtain ⟨d, ts', rfl, -, hc⟩ := h.invert
      obtain ⟨-, -, hseq, hcw, -, hfw, htsw⟩ := hw
      exact .cyclicResLoan rfl rfl (.refl)
        (fun t ht => (hseq.mem_subtype (List.mem_cons_of_mem _ ht)).toCompatRec hD hfw.toL)
        (hc.toRaw hD hv.1 hcw)
  | lit q l =>
      rw [show w = .lit q l from h.invert]
      exact .lit rfl rfl
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain rfl : w = .fnPtr f τs τ_fn τ_fn_0 := h.invert
      obtain ⟨_, _, _, _, _, _, _, _, _, hwfn, -⟩ := hw
      exact .fnPtr rfl (.refl) rfl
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
      obtain ⟨τs', rfl, -⟩ := h.invert
      simp only [Value.WellFormed] at hw
      refine .mutLoan rfl (.refl) ?_ rfl
      intro τ hτ
      exact (hw.2.2.1.mem_subtype (List.mem_cons_of_mem _ hτ)).toCompatRec hD hw.2.2.2.1.toL
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .mutBorrow rfl (.refl) (hc.toRaw hD hv.2.1 hw.2.2.2.1) rfl
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      refine .deadMutBorrow rfl (.refl) (.refl)
        (hc.toRaw (Α := Α) (allowDead := allowDead) hD ?_ ?_) rfl
      · intro u he
        subst v
        exact hv.2.2.2.2.2.2.2.2
      · intro u he
        subst w
        simp only [Value.WellFormed] at hw
        exact hw.2.2.2.2.2.2.2.2.2
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .cyclicMutBorrow rfl (.refl) (.refl)
        (hc.toRaw hD hv.2.2.1 hw.2.2.2.1) rfl
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .pinnedMutBorrow rfl (.reflOld rfl) (.reflOld rfl)
        (hc.toRaw hD hv.2.2.1 hw.2.2.2.1) rfl
  | virtualMutLoan α₀ α v τ_f τs =>
      obtain ⟨w, τs', rfl, -, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      refine .virtualMutLoan rfl (hc.toRaw hD hv.1 hw.1) (.refl) ?_
        rfl
      intro τ hτ
      exact (hw.2.2.2.1.mem_subtype (List.mem_cons_of_mem _ hτ)).toCompatRec hD hw.2.2.2.2.2.1.toL
  | fakeMutLoan α v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .fakeMutLoan rfl (hc.toRaw hD hv hw) rfl
  | shrLoan vis ℓ α v =>
      obtain ⟨vis', w, rfl, -, hc⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .shrLoan rfl (hc.toRaw hD hv hw.2) rfl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨τ', rfl, hs⟩ := h.invert
      simp only [Value.WellFormed] at hw
      exact .shrBorrow rfl (.refl) (hs.toCompatRec hD hw.2.2.2.toL).symm rfl
  | deadShrBorrow α τ₀ τ v =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      refine .deadShrBorrow rfl (.refl)
        (hc.toRaw (Α := Α) (allowDead := allowDead) hD ?_ ?_) rfl
      · intro u he
        subst v
        exact hv.2.2.2.2
      · intro u he
        subst w
        simp only [Value.WellFormed] at hw
        exact hw.2.2.2.2.2.2
  | bot v τ =>
      obtain ⟨w, rfl, hc⟩ := h.invert
      refine .bot rfl (.refl) (hc.toRaw (Α := Α) (allowDead := allowDead) hD ?_ ?_) rfl
      · intro u he
        subst v
        exact hv.2.1
      · intro u he
        subst w
        simp only [Value.WellFormed] at hw
        exact hw.2.2.1
  | adt T n q αs τs vs ηs ζ φ =>
      obtain ⟨q', αs', ws, ζ', φ', rfl, hq, hc, hζ⟩ := h.invert
      simp only [Value.WellFormed] at hw
      obtain ⟨Td, hd, hshape, harity, -, -, hcons, -, -, -, -, hwvs, -⟩ := hw
      obtain ⟨⟨Td₀, hd₀, hshape₀, harity₀, -⟩, hvvs, -⟩ := hv
      refine .adt rfl hshape₀ hshape ?_ ?_ rfl
        (fun _ _ => .refl) (hc.toRaw hD hvvs hwvs) (fun _ _ => rfl) ?_ ?_ ?_ ?_ rfl
      · intro βs hβs γs θ hγs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hβs
        rcases hβs with rfl | rfl
        · exact ⟨Td₀, hd₀, (harity₀ γs θ hγs).1⟩
        · exact ⟨Td, hd, (harity γs θ hγs).1⟩
      · intro γs θ γs' θ' hγs hγs'
        rcases hq with ⟨_, he⟩ | ⟨_, _, he, -⟩
        · exact Option.some.inj (hγs.symm.trans (he.symm.trans hγs'))
        · rw [he] at hγs'
          cases hγs'
      · intro hne
        rcases hq with ⟨rfl, -⟩ | ⟨hq₀, -, -, hex⟩
        · exact absurd rfl hne
        · exact ⟨hq₀, hex⟩
      · intro hη
        cases q' with
        | true => exact absurd (hcons rfl).1 hη
        | false =>
            rcases hq with ⟨rfl, -⟩ | ⟨-, h, -⟩
            · exact ⟨rfl, rfl⟩
            · cases h
      · cases q' with
        | true => simp [(hcons rfl).2.2]
        | false => simp [(hζ rfl).2]
      · cases q' with
        | true => simp [(hcons rfl).2.1]
        | false => simp [(hζ rfl).1]
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨σ_f, σs, rfl, hb, hs⟩ := h.invert
      simp only [Value.WellFormed] at hw
      refine .cyclicMutLoan rfl (hb.toCompatRec hD hw.2.2.2.1.toL).symm ?_
        rfl
      intro τ hτ
      exact (hw.2.2.1.mem_subtype (List.mem_cons_of_mem _ hτ)).toCompatRec hD hw.2.2.2.1.toL
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, τ', rfl, hτ, hc⟩ := h.invert
      obtain ⟨F, hF⟩ := hτ
      exact .ifThenElse rfl rfl (hc.toRaw hD hv.1 hw.1) (hF.compat (Δ := Δ.toBC) hD hv.2.1)
  | variants T n τs vs V =>
      rcases h.invert with ⟨ws, V', he, ⟨F, hF⟩, hc⟩ | ⟨ws, he, hc⟩
      · subst he
        simp only [Value.WellFormed] at hw
        exact variants_toRaw_of_fields hD hF hv hw.1 (hc.toRaw hD hv.2.2 hw.2.2)
      · subst he
        exact .variantsCons rfl rfl rfl (fun _ _ => .refl) (hc.toRaw hD hv.2.2 hw.adt_values)
termination_by sizeOf v
decreasing_by
  all_goals
    subst_vars
    simp_wf <;> omega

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
    | .lit q l => v = .lit q l
    | .var x d => ∃ c, v = .var x c ∧ CyclicRepr D Δ Γ c d
    | .tuple ds => ∃ cs, v = .tuple cs ∧ CyclicReprList D Δ Γ cs ds
    | .box d => ∃ c, v = .box c ∧ CyclicRepr D Δ Γ c d
    | .mutLoan vis ℓ α₀ α τ_f σs =>
        ∃ τs, v = .mutLoan vis ℓ α₀ α τ_f τs ∧ ViewExt D Δ Γ τ_f τs σs
    | .mutBorrow ℓ α₀ α τ₀ τ d =>
        ∃ c, v = .mutBorrow ℓ α₀ α τ₀ τ c ∧ CyclicRepr D Δ Γ c d
    | .pinnedMutBorrow ℓ α₀ β_c τ₀ τ τc d =>
        ∃ c, v = .pinnedMutBorrow ℓ α₀ β_c τ₀ τ τc c ∧ CyclicRepr D Δ Γ c d
    | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c d =>
        ∃ c, v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c ∧ CyclicReprOpt D Δ Γ c d
    | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c d =>
        ∃ c, v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c ∧ CyclicRepr D Δ Γ c d
    | .virtualMutLoan α₀ α d τ_f σs =>
        ∃ c τs, v = .virtualMutLoan α₀ α c τ_f τs ∧ ViewExt D Δ Γ τ_f τs σs ∧
          CyclicRepr D Δ Γ c d
    | .fakeMutLoan α d => ∃ c, v = .fakeMutLoan α c ∧ CyclicRepr D Δ Γ c d
    | .shrLoan vis' ℓ α d =>
        ∃ vis c, v = .shrLoan vis ℓ α c ∧ (vis' = vis ∨ vis' = false) ∧
          CyclicRepr D Δ Γ c d
    | .shrBorrow ℓ α₀ τ₀ α τ =>
        ∃ τ', v = .shrBorrow ℓ α₀ τ₀ α τ' ∧ BC.SharedSubtype D Δ.toBC Γ τ τ'
    | .deadShrBorrow α τ₀ τ d => ∃ c, v = .deadShrBorrow α τ₀ τ c ∧ CyclicReprOpt D Δ Γ c d
    | .bot d τ => ∃ c, v = .bot c τ ∧ CyclicReprOpt D Δ Γ c d
    | .adt T n q' αs τs ds ηs ζ' φ' =>
        (∃ q αs₀ cs ζ φ, v = .adt T n q αs₀ τs cs ηs ζ φ ∧
          ((q' = q ∧ αs = αs₀) ∨ (q = false ∧ q' = true ∧ αs = none ∧
            ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [])) ∧
          CyclicReprList D Δ Γ cs ds ∧ (q' = false → ζ' = ζ ∧ φ' = φ)) ∨
        (∃ cs V, v = .variants T n τs cs V ∧ q' = true ∧ αs = none ∧
          CyclicReprList D Δ Γ cs ds ∧ ηs = [] ∧ ζ' = none ∧ φ' = false)
    | .cyclicMutLoan vis ℓ Α_c α σ_f σs =>
        ∃ τ_f τs, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs ∧
          BC.SharedSubtype D Δ.toBC Γ σ_f τ_f ∧
          ∃ σs₀, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs₀ τs ∧
            ViewExt D Δ Γ σ_f σs₀ σs
    | .resLoan res ℓ a₀ α p d vis b₀ β f ts =>
        ∃ c ts₀, v = .resLoan res ℓ a₀ α p c vis b₀ β f ts₀ ∧ ViewExt D Δ Γ f ts₀ ts ∧
          CyclicRepr D Δ Γ c d
    | .resBorrow res_b ℓ a₀ α p ts b₀ β fpin f =>
        ∃ ts₀, v = .resBorrow res_b ℓ a₀ α p ts₀ b₀ β fpin f ∧
          ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs ts₀ ∧ ViewExt D Δ Γ p σs ts
    | .activatedResLoan α p c β f w =>
        ∃ d f₀, v = .activatedResLoan α p c β f₀ d ∧
          (f = f₀ ∨ BC.Subtype D Δ.toBC Γ ∅ f f₀) ∧ CyclicRepr D Δ Γ d w
    | .activatedResBorrow α p β f w =>
        ∃ d p₀, v = .activatedResBorrow α p₀ β f d ∧
          BC.Subtype D Δ.toBC Γ ∅ p p₀ ∧ CyclicRepr D Δ Γ d w
    | .cyclicResLoan vis ℓ Α_c b₀ β f ts d =>
        ∃ c ts₀, v = .cyclicResLoan vis ℓ Α_c b₀ β f ts₀ c ∧ ViewExt D Δ Γ f ts₀ ts ∧
          CyclicRepr D Δ Γ c d
    | .cyclicResBorrow ℓ Α_c b₀ β fpin f p ts =>
        ∃ p₀ ts₀, v = .cyclicResBorrow ℓ Α_c b₀ β fpin f p₀ ts₀ ∧
          BC.Subtype D Δ.toBC Γ ∅ p p₀ ∧
          ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs ts₀ ∧ ViewExt D Δ Γ p σs ts
    | .ifThenElse s b d τ_i_0 τ =>
        ∃ c τ₀, v = .ifThenElse s b c τ_i_0 τ₀ ∧ (∃ F, BC.SnapErasure D Γ F τ₀ τ) ∧
          CyclicRepr D Δ Γ c d
    | .fnPtr f τs τ_fn τ_fn_0 => v = .fnPtr f τs τ_fn τ_fn_0
    | .variants T n τs ds V' =>
        ∃ cs V, v = .variants T n τs cs V ∧
          (∃ F, BC.SnapErasure D Γ F (.variants T τs V) (.variants T τs V')) ∧
          CyclicReprList D Δ Γ cs ds := by
  unfold CyclicRepr at h
  split at h
  case h_1 => obtain ⟨rfl, rfl⟩ := h; rfl
  case h_2 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_3 | h_4 => exact ⟨_, rfl, h⟩
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, hx⟩ := h; exact ⟨_, rfl, hx⟩
  case h_12 =>
      obtain ⟨rfl, rfl, rfl, rfl, hs⟩ := h
      exact ⟨_, rfl, hs⟩
  case h_6 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hx, hc⟩ := h
      exact ⟨_, _, rfl, hx, hc⟩
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_11 =>
      obtain ⟨hvis, rfl, rfl, hc⟩ := h
      exact ⟨_, _, rfl, hvis, hc⟩
  case h_10 | h_14 => obtain ⟨rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_13 => obtain ⟨rfl, rfl, rfl, hc⟩ := h; exact ⟨_, rfl, hc⟩
  case h_15 =>
      obtain ⟨rfl, rfl, rfl, hq, hc, rfl, hζ⟩ := h
      exact .inl ⟨_, _, _, _, _, rfl, hq, hc, hζ⟩
  case h_16 =>
      obtain ⟨rfl, rfl, rfl, rfl, hb, hs⟩ := h
      exact ⟨_, _, rfl, hb, hs⟩
  case h_17 | h_21 =>
      obtain ⟨he, hx, hc⟩ := h
      cases he
      exact ⟨_, _, rfl, hx, hc⟩
  case h_19 | h_20 =>
      obtain ⟨he, hf, hc⟩ := h
      cases he
      exact ⟨_, _, rfl, hf, hc⟩
  case h_18 =>
      obtain ⟨he, hs⟩ := h
      cases he
      exact ⟨_, rfl, hs⟩
  case h_22 =>
      obtain ⟨he, hp, hs⟩ := h
      cases he
      exact ⟨_, _, rfl, hp, hs⟩
  case h_23 =>
      obtain ⟨rfl, rfl, rfl, hτ, hc⟩ := h
      exact ⟨_, _, rfl, hτ, hc⟩
  case h_24 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_25 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact ⟨_, rfl, hc⟩
  case h_26 => obtain ⟨rfl, rfl, rfl, hV, hc⟩ := h; exact ⟨_, _, rfl, hV, hc⟩
  case h_27 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc, rfl, rfl, rfl⟩ := h
      exact .inr ⟨_, _, rfl, rfl, rfl, hc, rfl, rfl, rfl⟩
  case h_28 => cases h

theorem CyclicRepr.ids {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) :
    (w.loanId, w.mutBorrowId) = (v.loanId, v.mutBorrowId) := by
  unfold CyclicRepr at h
  split at h
  case h_1 | h_2 | h_3 | h_4 | h_7 | h_9 | h_10 | h_12 | h_13 | h_14 | h_15 => rfl
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl
  case h_6 | h_8 => obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := h; rfl
  case h_16 => obtain ⟨rfl, rfl, rfl, hb, hs⟩ := h; rfl
  case h_11 => obtain ⟨-, rfl, rfl, hc⟩ := h; rfl
  case h_17 | h_19 | h_20 | h_21 => cases h.1; rfl
  case h_18 | h_22 => cases h.1; rfl
  case h_23 => rfl
  case h_24 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_25 => obtain ⟨rfl, -⟩ := h; rfl
  case h_26 => obtain ⟨rfl, rfl, rfl, -, -⟩ := h; rfl
  case h_27 => obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl
  case h_28 => cases h

theorem CyclicRepr.childAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) (e : PathElem) :
    Option.Rel (CyclicRepr D Δ Γ) (v.childAt e) (w.childAt e) := by
  unfold CyclicRepr at h
  split at h
  case h_1 | h_5 | h_12 | h_16 =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_2 =>
      cases e with
      | var => exact .some h.2
      | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_3 =>
      cases e with
      | field i => exact h.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_4 =>
      cases e with
      | deref => exact .some h
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_6 =>
      cases e with
      | deref => exact .some h.2.2.2.2.2
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_7 =>
      cases h.2.2.2.2.2.optionRel with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
      | some hc =>
          cases e with
          | bot => exact .some hc
          | var | deref | loan | cycle | field | ifThenElse => exact .none
  case h_13 =>
      cases h.2.2.2.optionRel with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
      | some hc =>
          cases e with
          | bot => exact .some hc
          | var | deref | loan | cycle | field | ifThenElse => exact .none
  case h_8 =>
      cases e with
      | cycle => exact .some h.2.2.2.2.2.2.2
      | var | deref | loan | bot | field | ifThenElse => exact .none
  case h_9 =>
      cases e with
      | loan => exact .some h.2.2.2.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_10 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_11 =>
      cases e with
      | loan => exact .some h.2.2.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_14 =>
      cases h.2.optionRel with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
      | some hc =>
          cases e with
          | bot => exact .some hc
          | var | deref | loan | cycle | field | ifThenElse => exact .none
  case h_15 =>
      cases e with
      | field i => exact h.2.2.2.2.1.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_17 | h_21 =>
      cases e with
      | loan => exact .some h.2.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_19 | h_20 =>
      cases e with
      | loan => exact .some h.2.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_18 | h_22 =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_23 =>
      cases e with
      | ifThenElse => exact .some h.2.2.2.2
      | var | deref | loan | cycle | bot | field => exact .none
  case h_24 =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_25 =>
      cases e with
      | deref => exact .some h.2.2.2.2.2.2
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_26 =>
      cases e with
      | field i => exact h.2.2.2.2.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_27 =>
      cases e with
      | field i => exact h.2.2.2.2.2.1.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_28 => cases h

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
