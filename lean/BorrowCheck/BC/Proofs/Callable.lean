/-
  BorrowCheck.BC.Proofs.Callable — monotonicity of callability and of
  endability.

  `Value.CallableAt` is monotone in its two liveness predicates. Endability is
  preserved by a context weakening that kills no lifetime (dead lifetimes of
  the weaker context are already dead): its premises only read deadness, the
  subtyping judgement and the forgettable judgement.
-/
module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Endable
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.EndContext

@[expose] public section

namespace BorrowCheck.BC

/-- Callability is monotone in the liveness predicates. -/
theorem Value.CallableAt.mono {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : Option Lifetime → Prop} {allLive allLive' : Value → Prop}
    (hl : ∀ α, live α → live' α) (ha : ∀ τ, allLive τ → allLive' τ) :
    ∀ (τ : Value), τ.CallableAt D Δ live allLive → τ.CallableAt D Δ live' allLive' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.CallableAt]
  | var => intro h; simpa only [Value.CallableAt] using h
  | tuple τs ih =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hl _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hl _ h.1, ih h.2⟩
  | box τ ih =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      obtain ⟨T_d, hT, hC, hα, hall, hτ⟩ := h
      exact ⟨T_d, hT, hC, fun α hα' => hl _ (hα α hα'), fun τ hτ' => ha _ (hall τ hτ'),
        fun j hj hc => ih _ (List.getElem_mem hj) (hτ j hj hc)⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | mutLoan =>
      intro h
      simp only [Value.CallableAt] at h
  | shrLoan =>
      intro h
      simp only [Value.CallableAt] at h
  | resLoan =>
      intro h
      simp only [Value.CallableAt] at h
  | resBorrow =>
      intro h
      simp only [Value.CallableAt] at h
  | bot =>
      intro h
      simp only [Value.CallableAt] at h
  | symbolic =>
      intro h
      simp only [Value.CallableAt] at h
  | ifThenElse =>
      intro h
      simp only [Value.CallableAt] at h

/-- `EndableSel` is preserved entrywise. -/
theorem Values.EndableSel.map {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τs : List Value} {bs : List Bool}
    (hf : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Γ')
    (h : Values.EndableSel D Δ Γ τs bs) :
    Values.EndableSel D Δ Γ' τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => hf τ (by simp) (h.1 hb),
            ih (fun σ hσ => hf σ (by simp [hσ])) h.2⟩

/-- `EndableAll` is preserved entrywise. -/
theorem Values.EndableAll.map {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τs : List Value}
    (hf : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Γ')
    (h : Values.EndableAll D Δ Γ τs) :
    Values.EndableAll D Δ Γ' τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨hf τ (by simp) h.1, ih (fun σ hσ => hf σ (by simp [hσ])) h.2⟩

/-- Endability is preserved by a context weakening that kills no lifetime. -/
theorem Value.Endable.mono_deadBack {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hDeadBack : ∀ α : Option Lifetime, LftDead Γ' α → LftDead Γ α) :
    ∀ (τ : Value), τ.Endable D Δ Γ → τ.Endable D Δ Γ' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.Endable]
  | var => intro _; simp only [Value.Endable]
  | tuple τs ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact Values.EndableAll.map ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨fun hd => (h.1 (hDeadBack _ hd)).mono hΓΓ', ihc h.2⟩
  | shrBorrow => intro _; simp only [Value.Endable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ihc h.1, ihf h.2.1, fun hd => (h.2.2 (hDeadBack _ hd)).mono hΓΓ'⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ihp h.1, fun hd => (h.2 (hDeadBack _ hd)).mono hΓΓ'⟩
  | box τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      obtain ⟨T_d, hT, h⟩ := h
      refine ⟨T_d, hT, ?_⟩
      by_cases hp : AdtLftPending Γ' αs
      · have hp₀ : AdtLftPending Γ αs := by
          obtain ⟨i, hi, hd⟩ := hp
          exact ⟨i, hi, hDeadBack _ hd⟩
        rw [if_pos hp₀] at h
        rw [if_pos hp]
        exact h.mono hΓΓ'
      · have hp₀ : ¬ AdtLftPending Γ αs := by
          rintro ⟨i, hi, hd⟩
          exact hp ⟨i, hi, hΓΓ'.lftDead hd⟩
        rw [if_neg hp₀] at h
        rw [if_neg hp]
        exact Values.EndableSel.map ih h
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact Values.EndableAll.map ihυ h
  | bot => intro _; simp only [Value.Endable]
  | fnPtr => intro _; simp only [Value.Endable]
  | symbolic => intro _; simp only [Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

theorem Values.allValid_iff {Γ : LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]

theorem LftLiveOpt.live_of_mem {Γ : LftCtx} {α : Lifetime} {β : Option Lifetime}
    (h : BC.LftLiveOpt Γ β) (hm : α ∈ β.toList.toFinset) : BC.LftLive Γ α := by
  cases β with
  | none => simp at hm
  | some β =>
      have he : α = β := by simpa using hm
      subst he
      exact h

/-- Every lifetime of a type with valid lifetimes is live. -/
theorem Value.AllValidLifetimes.live_of_mem {Γ : LftCtx} {α : Lifetime} :
    ∀ (τ : BC.Value), τ.AllValidLifetimes Γ → α ∈ τ.lifetimes → BC.LftLive Γ α := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => intro _ hm; simp [BC.Value.lifetimes] at hm
  | bot τ ih => intro _ hm; simp [BC.Value.lifetimes] at hm
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact ih₀ h.1 hm
      · exact ih₁ h.2 hm
  | tuple τs ih =>
      intro h hm
      simp only [BC.Value.lifetimes] at hm
      rcases BC.Values.mem_foldl_lifetimes_iff.mp hm with hm | ⟨τ, hτ, hm⟩
      · simp at hm
      · exact ih τ hτ (BC.Values.allValid_iff.mp h τ hτ) hm
  | mutBorrow β τ_p τ_c ihp ihc =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with (hm | hm) | hm
      · exact BC.LftLiveOpt.live_of_mem h.1 hm
      · exact ihp h.2.1 hm
      · exact ihc h.2.2 hm
  | shrBorrow β τ ih | mutLoan β τ ih | shrLoan β τ ih =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact BC.LftLiveOpt.live_of_mem h.1 hm
      · exact ih h.2 hm
  | resLoan β τ_p τ_c γ τ_f ihp ihc ihf =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with (((hm | hm) | hm) | hm) | hm
      · exact BC.LftLiveOpt.live_of_mem h.1 hm
      · exact ihp h.2.2.1 hm
      · exact ihc h.2.2.2.1 hm
      · exact BC.LftLiveOpt.live_of_mem h.2.1 hm
      · exact ihf h.2.2.2.2 hm
  | resBorrow β τ_p γ τ_f ihp ihf =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact BC.LftLiveOpt.live_of_mem h.1 hm
      · exact ihp h.2.2.1 hm
      · exact BC.LftLiveOpt.live_of_mem h.2.1 hm
      · exact ihf h.2.2.2 hm
  | box τ ih =>
      intro h hm
      simp only [BC.Value.lifetimes] at hm
      exact ih h hm
  | adt T αs τs ih =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with hm | hm
      · simp only [List.mem_toFinset, List.mem_flatMap] at hm
        obtain ⟨β, hβ, hm⟩ := hm
        exact BC.LftLiveOpt.live_of_mem (h.1 β hβ) (by simpa using hm)
      · rcases BC.Values.mem_foldl_lifetimes_iff.mp hm with hm | ⟨τ, hτ, hm⟩
        · simp at hm
        · exact ih τ hτ (BC.Values.allValid_iff.mp h.2 τ hτ) hm
  | cons T n τs υs ihτ ihυ =>
      intro h hm
      simp only [BC.Value.lifetimes] at hm
      rcases BC.Values.mem_foldl_lifetimes_iff.mp hm with hm | ⟨υ, hυ, hm⟩
      · simp at hm
      · exact ihυ υ hυ (BC.Values.allValid_iff.mp h υ hυ) hm
  | fnPtr τs τ ihs ih =>
      intro h hm
      simp only [BC.Value.lifetimes, Finset.mem_union] at hm
      rcases hm with hm | hm
      · rcases BC.Values.mem_foldl_lifetimes_iff.mp hm with hm | ⟨τ', hτ', hm⟩
        · simp at hm
        · exact ihs τ' hτ' (BC.Values.allValid_iff.mp h.1 τ' hτ') hm
      · exact ih h.2 hm

/-- The signature instantiated at valid lifetimes and valid type arguments has
    valid lifetimes: instantiation only introduces the lifetimes it is given. -/
theorem FunDecl.sig_allValidLifetimes {Γ : LftCtx} {f_d : FunDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α)
    (hτv : ∀ τ_j ∈ τs, Value.AllValidLifetimes Γ τ_j) :
    (f_d.sig αs τs).type.AllValidLifetimes Γ := by
  apply Value.AllValidLifetimes.of_lifetimes_subset
  intro α hα
  have hsrc : ∀ τ : Value, α ∈ (τ.substDecl f_d.binders αs τs).lifetimes →
      LftLive Γ α := by
    intro τ hm
    rcases Value.mem_substDecl_lifetimes τ hm with hm | ⟨v, hv, hm⟩
    · exact hαs (some α) hm
    · exact Value.AllValidLifetimes.live_of_mem v (hτv v hv) hm
  simp only [FunDecl.sig, Value.lifetimes, Finset.mem_union] at hα
  rcases hα with hα | hα
  · rcases Values.mem_foldl_lifetimes_iff.mp hα with hα | ⟨τ, hτ, hα⟩
    · simp at hα
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      exact hsrc _ hα
  · exact hsrc _ hα

/-- The instantiated signature of a function pointer has valid lifetimes. -/
theorem DeclCtx.fnSig_allValidLifetimes {D : DeclCtx} {Γ : LftCtx} {f : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α)
    (hτv : ∀ τ_j ∈ τs, Value.AllValidLifetimes Γ τ_j) :
    (D.fnSig f αs τs).type.AllValidLifetimes Γ := by
  unfold DeclCtx.fnSig
  split
  · exact FunDecl.sig_allValidLifetimes hαs hτv
  · have hdef : (default : Value) = .lit .bool := rfl
    rw [hdef]
    trivial

/-- The type arguments related by the premises of `SharedSubtype-Adt` (regular
    subtyping for the arguments marked as callable, shared subtyping for the
    others) have the same shapes. -/
theorem TypeDecl.splitArgs_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simpa using hlen) fun j hj _ => ?_
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  cases hc : T_d.callableClause j with
  | true => exact (hτc j hj hc).toShape
  | false => exact (hτ j hj hc).toShape

/-- The premises of `SharedSubtype-Adt` give shared subtyping for every type
    argument (from a well-formed source). -/
theorem TypeDecl.splitArgs_shared {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hwf : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)) := by
  intro j hj
  cases hc : T_d.callableClause j with
  | true => exact (hτc j hj hc).toShared hD (hwf _ (List.getElem_mem hj))
  | false => exact hτ j hj hc

/-- Valid lifetimes survive a lifetime map that sends valid lifetimes to valid
    lifetimes (`⊥` annotations and constructor layout arguments are not
    inspected). -/
theorem Value.AllValidLifetimes.mapOpt {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' (g α)) :
    ∀ (τ : Value), τ.AllValidLifetimes Γ → (τ.mapOptLifetimes g).AllValidLifetimes Γ' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | var => intro _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ (h σ hσ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, hg _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, hg _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact hg _ (h.1 β hβ)
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact ih σ hσ (h.2 σ hσ)
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro υ hυ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
      exact ihυ σ hσ (h σ hσ)
  | bot => intro _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨fun τ' hτ' => ?_, ih h.2⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact ihs σ hσ (h.1 σ hσ)
  | symbolic => intro _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Value.AllValidLifetimes.mapOpt` for the map leaving layout annotations. -/
theorem Value.AllValidLifetimes.mapOptNoLayout {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' (g α)) :
    ∀ (τ : Value), τ.AllValidLifetimes Γ → (τ.mapOptLifetimesNoLayout g).AllValidLifetimes Γ' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | var => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ (h σ hσ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, hg _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨hg _ h.1, hg _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact hg _ (h.1 β hβ)
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact ih σ hσ (h.2 σ hσ)
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro υ hυ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
      exact ihυ σ hσ (h σ hσ)
  | bot => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨fun τ' hτ' => ?_, ih h.2⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact ihs σ hσ (h.1 σ hσ)
  | symbolic => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Replacing the dead lifetimes of `Ξ` by `∅` keeps the lifetimes valid. -/
theorem Value.AllValidLifetimes.endDead {Γ Γ' Ξ : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Ξ α → LftLive Γ' α) {τ : Value}
    (h : τ.AllValidLifetimes Γ) : (τ.endDeadLifetimes Ξ).AllValidLifetimes Γ' := by
  refine Value.AllValidLifetimes.mapOptNoLayout (fun α hα => ?_) τ h
  by_cases hd : LftDead Ξ α
  · simp only [if_pos hd]
    trivial
  · simp only [if_neg hd]
    cases α with
    | none => trivial
    | some a => exact hmap a hα (by simpa using hd)

/-- Renaming lifetimes commutes with instantiating a signature. -/
theorem DeclCtx.fnSig_substLifetimes {D : DeclCtx} {f : String}
    {αs : List (Option Lifetime)} {τs : List Value} (σ : Lifetime → Lifetime) :
    (D.fnSig f αs τs).type.substLifetimes σ =
      (D.fnSig f (αs.map (Option.map σ)) (τs.map (Value.substLifetimes σ))).type := by
  unfold DeclCtx.fnSig
  split
  · simp only [FunDecl.sig, Value.substLifetimes, List.map_map, Function.comp_def,
      Value.substDecl_substLifetimes]
  · have hdef : (default : Value) = .lit .bool := rfl
    rw [hdef]
    simp only [Value.substLifetimes]

/-- Well-formedness only depends on the names of the type-variable context. -/
theorem Value.WellFormed.names_congr {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : Value) :
    v.WellFormed D Δ ↔ v.WellFormed D Δ' := by
  apply Value.rec
    (motive_1 := fun v => v.WellFormed D Δ ↔ v.WellFormed D Δ')
    (motive_2 := fun vs =>
      (∀ v ∈ vs, v.WellFormed D Δ) ↔ (∀ v ∈ vs, v.WellFormed D Δ'))
    (t := v)
  case lit | symbolic =>
    intros
    simp only [Value.WellFormed]
  case var =>
    intro a
    simp only [Value.WellFormed, hn]
  case tuple =>
    intro vs ih
    simpa only [Value.WellFormed] using ih
  case mutBorrow | resBorrow =>
    intros
    simp_all only [Value.WellFormed]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    simp_all only [Value.WellFormed]
  case resLoan =>
    intros
    simp_all only [Value.WellFormed]
  case adt =>
    intros
    simp_all only [Value.WellFormed]
  case cons =>
    intros
    simp_all only [Value.WellFormed]
  case ifThenElse =>
    intros
    simp_all only [Value.WellFormed]
  case fnPtr =>
    intros
    simp_all only [Value.WellFormed.fnPtr_iff]
  case nil => simp only [List.not_mem_nil, false_implies, implies_true]
  case cons =>
    intro v vs ih ihs
    simp only [List.forall_mem_cons, ih, ihs]

theorem Values.allLive_iff {Γ : LftCtx} {τs : List Value} :
    Values.AllLiveLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllLiveLifetimes Γ := by
  induction τs with
  | nil => simp [Values.AllLiveLifetimes]
  | cons τ τs ih => simp [Values.AllLiveLifetimes, ih]

theorem LftLiveNonempty.liveOpt {Γ : LftCtx} {α : Option Lifetime}
    (h : LftLiveNonempty Γ α) : LftLiveOpt Γ α := by
  cases α with
  | none => exact h.elim
  | some a => exact h

/-- Live lifetimes stay live in a context with more live lifetimes. -/
theorem Value.AllLiveLifetimes.monoLive {Γ Γ' : LftCtx}
    (hlive : ∀ α, LftLive Γ α → LftLive Γ' α) :
    ∀ (τ : Value), τ.AllLiveLifetimes Γ → τ.AllLiveLifetimes Γ' := by
  have hne : ∀ α, LftLiveNonempty Γ α → LftLiveNonempty Γ' α := by
    intro α h
    cases α with
    | none => exact h.elim
    | some a => exact hlive a h
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.AllLiveLifetimes]
  | var => intro _; simp only [Value.AllLiveLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ h.1, hne _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ h.1, hne _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact ⟨fun α hα => hne _ (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _; simp only [Value.AllLiveLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | symbolic => intro _; simp only [Value.AllLiveLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Live lifetimes do not depend on symbol names. -/
theorem Value.AllLiveLifetimes.substSymbols_iff {Γ : LftCtx} (ρ : SymbolId → SymbolId) :
    ∀ (τ : Value), (τ.substSymbols ρ).AllLiveLifetimes Γ ↔ τ.AllLiveLifetimes Γ := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs,
      ((τ.substSymbols ρ).AllLiveLifetimes Γ ↔ τ.AllLiveLifetimes Γ)) →
      (Values.AllLiveLifetimes Γ (τs.map (Value.substSymbols ρ)) ↔
        Values.AllLiveLifetimes Γ τs) := by
    intro τs ih
    rw [Values.allLive_iff, Values.allLive_iff]
    constructor
    · intro h τ hτ
      exact (ih τ hτ).mp (h _ (List.mem_map_of_mem hτ))
    · intro h τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact (ih τ hτ).mpr (h τ hτ)
  intro τ
  induction τ using Value.induct with
  | lit => simp only [Value.substSymbols]
  | var => simp only [Value.substSymbols]
  | tuple τs ih =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      exact hlist τs ih
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | mutLoan α τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | shrLoan α τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ihp, ihc, ihf]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ihp, ihf]
  | box τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      rw [hlist τs ih]
  | cons T n τs υs _ ihυ =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      exact hlist υs ihυ
  | bot => simp only [Value.substSymbols]
  | fnPtr τs τ ihs ih =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      rw [hlist τs ihs, ih]
  | symbolic => simp only [Value.substSymbols, Value.AllLiveLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ih₀, ih₁]

/-- Live lifetimes are valid. -/
theorem Value.AllLiveLifetimes.allValid {Γ : LftCtx} :
    ∀ (τ : Value), τ.AllLiveLifetimes Γ → τ.AllValidLifetimes Γ := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.AllValidLifetimes]
  | var => intro _; simp only [Value.AllValidLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.liveOpt, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.liveOpt, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.liveOpt, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.liveOpt, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.liveOpt, h.2.1.liveOpt, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.liveOpt, h.2.1.liveOpt, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact ⟨fun α hα => (h.1 α hα).liveOpt, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _; simp only [Value.AllValidLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | symbolic => intro _; simp only [Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Γ ⊢ live(τ)` implies `endable(𝒟, Δ, Γ, τ)` for a well-formed `τ`: every
    guard of `endable` asks for a dead (or empty) lifetime, which `live`
    excludes. Well-formedness supplies the declaration lookup of the ADT case.
    This is why `Rv-FnPtr` and `Eval-Call` need no endability premise on their
    type arguments (`doc/BC/10-rvalue.typ`, `doc/BC/13-statements.typ`). -/
theorem Value.AllLiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (τ : Value), τ.WellFormed D Δ → τ.AllLiveLifetimes Γ → τ.Endable D Δ Γ := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.Endable]
  | var => intro _ _; simp only [Value.Endable]
  | tuple τs ih =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      simp only [Value.Endable]
      exact Values.EndableAll.of_mem fun τ hτ => ih τ hτ (hw τ hτ) (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨fun hd => absurd hd h.1.not_dead, ihc hw.2.2 h.2.2⟩
  | shrBorrow => intro _ _; simp only [Value.Endable]
  | mutLoan α τ ih =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h.2
  | shrLoan α τ ih =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h.2
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ihc hw.2.2.2.1 h.2.2.2.1, ihf hw.2.2.2.2 h.2.2.2.2,
        fun hd => absurd hd h.1.not_dead⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ihp hw.2.1 h.2.2.1, fun hd => absurd hd h.2.1.not_dead⟩
  | box τ ih =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h
  | adt T αs τs ih =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      obtain ⟨⟨T_d, hT, -, -⟩, hwτ⟩ := hw
      have hnp : ¬ AdtLftPending Γ αs := by
        rintro ⟨i, hi, hd⟩
        exact (h.1 _ (List.getElem_mem hi)).not_dead hd
      simp only [Value.Endable]
      exact ⟨T_d, hT, by
        rw [if_neg hnp]
        exact Values.EndableSel.of_mem fun τ hτ => ih τ hτ (hwτ τ hτ) (h.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      simp only [Value.Endable]
      exact Values.EndableAll.of_mem fun υ hυ => ihυ υ hυ (hw.2.2 υ hυ) (h υ hυ)
  | bot => intro _ _; simp only [Value.Endable]
  | fnPtr => intro _ _; simp only [Value.Endable]
  | symbolic => intro _ _; simp only [Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw h
      simp only [Value.WellFormed] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ih₀ hw.2.1 h.1, ih₁ hw.2.2 h.2⟩

/-- List version of `Value.AllLiveLifetimes.endable`. -/
theorem Values.AllLiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ) : Values.Endable D Δ Γ τs :=
  fun τ hτ => Value.AllLiveLifetimes.endable τ (hw τ hτ) (h τ hτ)

/-- Callability implies callability where `∅` is considered live. -/
theorem Value.Callable.callableAtValid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value}
    (h : τ.Callable D Δ Γ) :
    τ.CallableAt D Δ (LftLiveOpt Γ) (Value.AllValidLifetimes Γ) :=
  Value.CallableAt.mono (fun _ hα => LftLiveNonempty.liveOpt hα)
    (fun τ hτ => Value.AllLiveLifetimes.allValid τ hτ) τ h

/-- The instantiated signature of a declared function at well-formed type
    arguments is well formed. -/
theorem FunDecl.sig_wellFormed {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlτ : τs.length = f_d.typeVars.length) (hτw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (f_d.sig αs τs).type.WellFormed D Δ := by
  have hfw := hD.2 f f_d hf
  have hwdecl := hfw.2.2.2.2.2.2.2.2.2.2.1
  have hnames : f_d.tyVarCtx.names = f_d.binders.boundTyVarCtx.names := by
    ext a
    simp only [FunDecl.tyVarCtx, TypeDecl.boundTyVarCtx, FunDecl.binders,
      TypeDecl.boundTypeVars, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
    simp
  have hlen : f_d.binders.typeVars.length = τs.length := by
    simpa only [FunDecl.binders, List.length_map] using hlτ.symm
  have hone : ∀ τ : Value, τ.WellFormed D f_d.tyVarCtx →
      (τ.substDecl f_d.binders αs τs).WellFormed D Δ := by
    intro τ hτ
    exact Value.WellFormed.substDecl hD hlen hτw ((Value.WellFormed.names_congr hnames τ).mp hτ)
      (Value.WellFormed.arityOk hτ)
  simp only [FunDecl.sig]
  rw [Value.WellFormed.fnPtr_iff]
  refine ⟨fun τ hτ => ?_, hone _ (hwdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact hone _ (hwdecl _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨p, List.mem_append_left _ hp, rfl⟩)))

/-- The instantiated signature of a declared function. -/
theorem DeclCtx.HasFunDecl.fnSig_eq {D : DeclCtx} {f : String} {f_d : FunDecl}
    (h : D.HasFunDecl f f_d) (αs : List (Option Lifetime)) (τs : List Value) :
    D.fnSig f αs τs = f_d.sig αs τs := by
  unfold DeclCtx.HasFunDecl at h
  simp only [DeclCtx.fnSig, h]

/-- The instantiated constraints of a signature hold exactly when every
    declared constraint holds for the instantiated lifetimes. -/
theorem FunDecl.satisfies_sig_iff {Γ : LftCtx} {f_d : FunDecl}
    {αs : List (Option Lifetime)} {τs : List Value} :
    Γ.Satisfies (f_d.sig αs τs).constraints ↔
      ∀ c ∈ f_d.lifetimeConstraints,
        LftLe Γ (f_d.binders.lftArg αs c.shorter) (f_d.binders.lftArg αs c.longer) := by
  constructor
  · intro h c hc
    exact h _ ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    exact h c hc

/-- At present lifetime arguments, the lifetime substitution of a declaration
    agrees with its binder instantiation. -/
theorem FunDecl.lftSubst_eq_lftArg (f_d : FunDecl) (αs : List Lifetime) (α : Lifetime) :
    f_d.lftSubst αs α = f_d.binders.lftArg (αs.map some) α := by
  simp only [FunDecl.lftSubst, FunDecl.binders, TypeDecl.lftArg,
    List.findIdx?_map, Function.comp_def]
  cases f_d.lifetimes.findIdx? (fun β => β = α) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => rfl
      | some β => rfl

/-- `FunDecl.satisfies_sig_iff` at present lifetime arguments, through
    `FunDecl.lftSubst`. -/
theorem FunDecl.satisfies_sig_map_some_iff {Γ : LftCtx} {f_d : FunDecl}
    {αs : List Lifetime} {τs : List Value} :
    Γ.Satisfies (f_d.sig (αs.map some) τs).constraints ↔
      ∀ c ∈ f_d.lifetimeConstraints,
        LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer) := by
  simp only [FunDecl.satisfies_sig_iff, FunDecl.lftSubst_eq_lftArg]


/-- The type heads reachable by shared subtyping from a function-pointer type:
    function pointers, `⊥` and type-level (mutable, shared or reserved) loans
    around them. -/
def Value.FnReachable : Value → Prop
  | .fnPtr _ _ => True
  | .bot _ => True
  | .mutLoan _ τ => τ.FnReachable
  | .shrLoan _ τ => τ.FnReachable
  | .resLoan _ _ _ _ τ_f => τ_f.FnReachable
  | _ => False

/-- Shared subtyping out of a function-pointer type only reaches function
    pointers, `⊥` and type-level loans around them. -/
theorem SharedSubtype.fnReachable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnReachable → τ'.FnReachable := by
  refine @SharedSubtype.rec D Δ
      (fun _ τ τ' _ => τ.FnReachable → τ'.FnReachable)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ _ ih hr
    subst he he'
    exact ih hr
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ _ ih hr
    subst he he'
    exact ih hr
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' _ _ _ _ _ _ ih hr
    subst he he'
    exact ih hr
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intro Γ v₀ v₁ τs τs' τ τ' _ he' _ _ _ _ _ _
    subst he'
    trivial
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnReachable]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- The shared views of a function-pointer type, relative to a lifetime
    context: function pointers, `⊥`, and type-level loans around them, where a
    mutable loan is only entered once its lifetime is dead and a reserved loan's
    reservation is dead (so BC cannot enter its current type). -/
def Value.FnView (Γ : LftCtx) : Value → Prop
  | .fnPtr _ _ => True
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → τ.FnView Γ
  | .shrLoan _ τ => τ.FnView Γ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → τ_f.FnView Γ)
  | _ => False

/-- Shared subtyping out of a function-pointer view stays a function-pointer
    view. -/
theorem SharedSubtype.fnView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnView Γ → τ'.FnView Γ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => τ.FnView Γ → τ'.FnView Γ)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih hr
    subst he he'
    intro hd
    exact ih (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih hr
    subst he he'
    exact ih (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intro Γ v₀ v₁ τs τs' τ τ' _ he' _ _ _ _ _ _
    subst he'
    trivial
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnView]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- The shared views of a function-pointer type `φ` that keep track of the
    regular subtyping relation: as `Value.FnView`, where every reachable
    function-pointer head is a regular supertype of `φ` (at `Α = ∅`). -/
def Value.FnSubView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (φ : Value) : Value → Prop
  | .fnPtr τs τ => Subtype D Δ Γ ∅ φ (.fnPtr τs τ)
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → Value.FnSubView D Δ Γ φ τ
  | .shrLoan _ τ => Value.FnSubView D Δ Γ φ τ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → Value.FnSubView D Δ Γ φ τ_f)
  | _ => False

/-- Shared subtyping out of a function-pointer view stays a function-pointer
    view, and the reachable function-pointer heads stay regular supertypes. -/
theorem SharedSubtype.fnSubView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    ∀ φ, Value.FnSubView D Δ Γ φ τ → Value.FnSubView D Δ Γ φ τ' := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => ∀ φ, Value.FnSubView D Δ Γ φ τ → Value.FnSubView D Δ Γ φ τ')
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he φ hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ φ hr
    exact ih₂ φ (ih₁ φ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih φ hr
    subst he he'
    intro hd
    exact ih φ (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih φ hr
    subst he he'
    exact ih φ hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih φ hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih φ (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ φ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ φ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih φ hr
    subst he he'
    exact ih φ (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih φ hr
    subst he he'
    exact ih φ hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih φ hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih φ hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih φ hr
    subst he he'
    exact ih φ hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ φ _
    subst he'
    trivial
  case sFnPtr =>
    intro Γ v₀ v₁ τs τs' τ τ' he he' hlen hargs hout _ _ φ hr
    subst he he'
    exact .transRule hr (.fnPtr rfl rfl hlen hargs hout)
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnSubView]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- Copying a function-pointer view yields a function-pointer type that is a
    regular supertype of the viewed function-pointer type. -/
theorem Copy.fnSubView {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {φ τ τ' : Value}
    (hc : Copy Δ' τ τ') (hv : Value.FnSubView D Δ Γ φ τ) :
    (∃ τs τ_o, τ' = .fnPtr τs τ_o) ∧ Subtype D Δ Γ ∅ φ τ' := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | tuple hs ht | symbolic hs ht | ifThenElse hs ht =>
      subst hs
      simp only [Value.FnSubView] at hv
  | shrLoan hs _ ih =>
      subst hs
      exact ih hv
  | fnPtr hs ht =>
      subst hs ht
      exact ⟨⟨_, _, rfl⟩, hv⟩

/-- A lifetime renaming is the lifetime map of its option lift. -/
theorem Value.substLifetimes_eq_mapOpt (σ : Lifetime → Lifetime) :
    ∀ τ : Value, τ.substLifetimes σ = τ.mapOptLifetimes (Option.map σ) := by
  intro τ
  induction τ using Value.induct with
  | lit => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | var => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | mutLoan α τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | shrLoan α τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihf]
  | box τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left ih]
  | cons T n τs υs iht ihυ =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left iht, List.map_congr_left ihυ]
  | bot τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | fnPtr τs τ ihs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
      rw [List.map_congr_left ihs]
  | symbolic => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih₀, ih₁]

/-- Moveability is preserved by a lifetime map that fixes `∅`. -/
theorem Value.isMoveable.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Value, τ.isMoveable D Δ → (τ.mapOptLifetimes g).isMoveable D Δ := by
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimes g).isMoveable D Δ) →
      Values.isMoveable D Δ τs → Values.isMoveable D Δ (τs.map (Value.mapOptLifetimes g)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool), (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimes g).isMoveable D Δ) →
      Values.isMoveableSel D Δ τs bs →
      Values.isMoveableSel D Δ (τs.map (Value.mapOptLifetimes g)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | var => intro h; simpa only [Value.mapOptLifetimes, Value.isMoveable] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact hall τs ih h
  | mutBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | shrBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg, by rw [h.2.1]; exact hg, ihf h.2.2⟩
  | resBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | box => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := h
      exact ⟨T_d, C, hd, hC, hsel τs C ih hs⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | fnPtr => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | symbolic => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Value.isMoveable.mapOpt` for the map leaving layout annotations. -/
theorem Value.isMoveable.mapOptNoLayout {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Value, τ.isMoveable D Δ → (τ.mapOptLifetimesNoLayout g).isMoveable D Δ := by
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimesNoLayout g).isMoveable D Δ) →
      Values.isMoveable D Δ τs → Values.isMoveable D Δ (τs.map (Value.mapOptLifetimesNoLayout g)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool), (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimesNoLayout g).isMoveable D Δ) →
      Values.isMoveableSel D Δ τs bs →
      Values.isMoveableSel D Δ (τs.map (Value.mapOptLifetimesNoLayout g)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | var => intro h; simpa only [Value.mapOptLifetimesNoLayout, Value.isMoveable] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact hall τs ih h
  | mutBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | shrBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg, by rw [h.2.1]; exact hg, ihf h.2.2⟩
  | resBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | box => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := h
      exact ⟨T_d, C, hd, hC, hsel τs C ih hs⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | fnPtr => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | symbolic => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Callability is transported along a lifetime map that transports both
    liveness predicates. -/
theorem Value.CallableAt.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : Option Lifetime → Prop} {allLive allLive' : Value → Prop}
    {g : Option Lifetime → Option Lifetime}
    (hlive : ∀ α, live α → live' (g α))
    (hall : ∀ τ, allLive τ → allLive' (τ.mapOptLifetimes g)) :
    ∀ τ : Value, τ.CallableAt D Δ live allLive →
      (τ.mapOptLifetimes g).CallableAt D Δ live' allLive' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimes, Value.CallableAt]
  | var => intro h; simpa only [Value.mapOptLifetimes, Value.CallableAt] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      intro τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτ (h τ hτ)
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      exact ⟨hlive α h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      exact ⟨hlive α h.1, ih h.2⟩
  | box τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      obtain ⟨T_d, hd, hc, hα, hτ, hsel⟩ := h
      refine ⟨T_d, hd, hc, ?_, ?_, ?_⟩
      · intro α' hα'
        obtain ⟨α, hαm, rfl⟩ := List.mem_map.mp hα'
        exact hlive α (hα α hαm)
      · intro τ' hτ'
        obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hτ'
        exact hall τ (hτ τ hτm)
      · intro j hj hcl
        have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hj') (hsel j hj' hcl)
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      intro υ' hυ'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      refine ⟨?_, ih h.2⟩
      intro τ' hτ'
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ihs τ₀ hτ₀ (h.1 τ₀ hτ₀)
  | mutLoan | shrLoan | resLoan | resBorrow | bot | symbolic | ifThenElse =>
      intro h
      simp only [Value.CallableAt] at h

theorem Value.WellFormed.cons_transport {D : DeclCtx} {δ : TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List Value} (hD : D.WellFormed)
    (hw : (Value.cons T n ts vs).WellFormed D δ)
    (hh : List.Forall₂ (Compat D) ts ts')
    (hv : List.Forall₂ (Compat D) vs vs') :
    (Value.cons T n ts' vs').WellFormed D δ := by
  obtain ⟨hargs, ⟨T_d, hd, ht, hn, hlen, hfields⟩, hvalues⟩ :=
    Value.WellFormed.cons_iff.mp hw
  have hargs' : ∀ t ∈ ts', t.WellFormed D δ := by
    intro t hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ts.length := by simpa only [hh.length_eq] using hi
    exact ((hh.get hi' hi).wellFormed_iff hD).mp (hargs _ (List.getElem_mem hi'))
  have hheader : (Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormed D δ :=
    Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht⟩, hargs⟩
  have hheader' : (Value.adt T (List.replicate T_d.lifetimes.length none) ts').WellFormed D δ :=
    Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht.trans hh.length_eq⟩, hargs'⟩
  have hshape : ts.map Value.shape = ts'.map Value.shape := by
    apply List.ext_getElem
    · simpa only [List.length_map] using hh.length_eq
    · intro i hi hi'
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hh.get (by simpa only [List.length_map] using hi)
          (by simpa only [List.length_map] using hi')).toShape
  have hlen' : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length =
      vs'.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hlen.trans hv.length_eq
  apply Value.WellFormed.cons_iff.mpr
  refine ⟨hargs', ⟨T_d, hd, ht.trans hh.length_eq, hn, hlen', ?_⟩, ?_⟩
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [hv.length_eq] using hi'
    have hif : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := by omega
    have ht := TypeDecl.fieldTypes_compat hD hd hheader hheader' hshape i hif hi
    exact ht.symm.trans ((hfields i hif hiv).trans (hv.get hiv hi'))
  · intro v hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have hi₀ : i < vs.length := by simpa only [hv.length_eq] using hi
    exact (Compat.wellFormed_iff hD (hv.get hi₀ hi)).mp
      (hvalues _ (List.getElem_mem hi₀))

/-- A lifetime map preserves compatibility. -/
theorem Value.compat_mapOptLifetimes {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormed D δ) : Compat D τ (τ.mapOptLifetimes σ) := by
  induction τ using Value.induct with
  | lit l => exact .refl (by simp [Value.mapOptLifetimes])
  | symbolic s l => exact .refl (by simp [Value.mapOptLifetimes])
  | fnPtr ts t ihs ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro i hi
      simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi) (hw.1 _ (List.getElem_mem hi))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      have hw := Value.WellFormed.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      simp only [Value.mapOptLifetimes]
      exact (Compat.ifThenElse rfl h₀ (hw.1.symm.trans h₀)).trans
        (Compat.ifThenElse rfl (.refl rfl)
          (h₁.symm.trans (hw.1.symm.trans h₀))).symm
  | var a => exact .refl (by simp [Value.mapOptLifetimes])
  | tuple ts ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hpc, hp, hc⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := Value.WellFormed.resBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := Value.WellFormed.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      simp only [Value.mapOptLifetimes]
      exact (Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih hw)
  | adt T αs ts ih =>
      have hargs := (Value.WellFormed.adt_iff.mp hw).2
      simp only [Value.mapOptLifetimes]
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      obtain ⟨hargs, hfields, hvalues⟩ := Value.WellFormed.cons_iff.mp hw
      have hheader : List.Forall₂ (Compat D) ts (ts.map (Value.mapOptLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          iht _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
      have hv : List.Forall₂ (Compat D) vs (vs.map (Value.mapOptLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi) (hvalues _ (List.getElem_mem hi))
      have hw' := Value.WellFormed.cons_transport hD hw hheader hv
      have hshape : (Value.cons T n ts vs).shape =
          (Value.cons T n
            (ts.map (Value.mapOptLifetimes σ)) (vs.map (Value.mapOptLifetimes σ))).shape := by
        simp only [Value.shape]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          have hit : i < ts.length := by simpa only [List.length_map] using hi
          simpa only [List.getElem_map] using
            (iht _ (List.getElem_mem hit) (hargs _ (List.getElem_mem hit))).toShape
      simpa only [Value.mapOptLifetimes] using Compat.ofShape hw hw' hshape
  | bot τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.bot rfl (ih hw)).trans (Compat.bot rfl (.refl rfl)).symm


/-- `Value.compat_mapOptLifetimes` for the map leaving layout annotations. -/
theorem Value.compat_mapOptLifetimesNoLayout {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormed D δ) : Compat D τ (τ.mapOptLifetimesNoLayout σ) := by
  induction τ using Value.induct with
  | lit l => exact .refl (by simp [Value.mapOptLifetimesNoLayout])
  | symbolic s l => exact .refl (by simp [Value.mapOptLifetimesNoLayout])
  | fnPtr ts t ihs ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro i hi
      simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi) (hw.1 _ (List.getElem_mem hi))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      have hw := Value.WellFormed.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.ifThenElse rfl h₀ (hw.1.symm.trans h₀)).trans
        (Compat.ifThenElse rfl (.refl rfl)
          (h₁.symm.trans (hw.1.symm.trans h₀))).symm
  | var a => exact .refl (by simp [Value.mapOptLifetimesNoLayout])
  | tuple ts ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hpc, hp, hc⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := Value.WellFormed.resBorrow_iff.mp hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := Value.WellFormed.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [Value.WellFormed] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact .box rfl rfl (ih hw)
  | adt T αs ts ih =>
      have hargs := (Value.WellFormed.adt_iff.mp hw).2
      simp only [Value.mapOptLifetimesNoLayout]
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      obtain ⟨hargs, hfields, hvalues⟩ := Value.WellFormed.cons_iff.mp hw
      have hheader : List.Forall₂ (Compat D) ts ts := by
        apply List.forall₂_of_length_eq_of_get rfl
        intro i hi hi'
        exact .refl rfl
      have hv : List.Forall₂ (Compat D) vs (vs.map (Value.mapOptLifetimesNoLayout σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi) (hvalues _ (List.getElem_mem hi))
      have hw' := Value.WellFormed.cons_transport hD hw hheader hv
      have hshape : (Value.cons T n ts vs).shape =
          (Value.cons T n ts (vs.map (Value.mapOptLifetimesNoLayout σ))).shape := by
        simp only [Value.shape]
      simpa only [Value.mapOptLifetimesNoLayout] using Compat.ofShape hw hw' hshape
  | bot τ _ =>
      exact .refl (by simp only [Value.mapOptLifetimesNoLayout])

/-- Replacing the dead lifetimes of a well-formed type by `∅` is an ending of
    its lifetimes (`End`): every rule is structural, the layout annotations of
    bottoms and constructor applications are compatible with their images. -/
theorem Value.EndLifetimes.endDead {D : DeclCtx} {Γ : LftCtx} :
    ∀ τ : Value, τ.EndLifetimes D Γ (τ.endDeadLifetimes Γ) := by
  have hlive : ∀ {α : Option Lifetime}, ¬ LftDead Γ α → LftLiveNonempty Γ α := by
    intro α hd
    by_contra hl
    exact hd (LftDead.iff_not_liveNonempty.mpr hl)
  let g : Option Lifetime → Option Lifetime := fun α => if LftDead Γ α then none else α
  have hgd : ∀ {α : Option Lifetime}, LftDead Γ α → g α = none := by
    intro α hd
    simp only [g, if_pos hd]
  have hgl : ∀ {α : Option Lifetime}, ¬ LftDead Γ α → g α = α := by
    intro α hd
    simp only [g, if_neg hd]
  intro τ
  show τ.EndLifetimes D Γ (τ.mapOptLifetimesNoLayout g)
  induction τ using Value.induct with
  | lit l => exact .lit rfl (by simp only [Value.mapOptLifetimesNoLayout])
  | var a => exact .var rfl (by simp only [Value.mapOptLifetimesNoLayout])
  | symbolic s l => exact .symbolic rfl (by simp only [Value.mapOptLifetimesNoLayout])
  | tuple τs ih =>
      refine .tuple (τs' := τs.map (Value.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout]) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi)
  | mutBorrow α p c ihp ihc =>
      by_cases hd : LftDead Γ α
      · refine .mutBorrowDead rfl ?_ hd ihp ihc
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .mutBorrowLive rfl ?_ (hlive hd) ihp ihc
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | shrBorrow α τ ih =>
      by_cases hd : LftDead Γ α
      · refine .shrBorrowDead rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .shrBorrowLive rfl ?_ (hlive hd) ih
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | mutLoan α τ ih =>
      by_cases hd : LftDead Γ α
      · refine .mutLoanDead rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .mutLoanLive rfl ?_ (hlive hd) ih
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | shrLoan α τ ih =>
      by_cases hd : LftDead Γ α
      · refine .shrLoanDead rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .shrLoanLive rfl ?_ (hlive hd) ih
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | resLoan α p c β f ihp ihc ihf =>
      exact .resLoan rfl (by simp only [Value.mapOptLifetimesNoLayout, g]) rfl rfl ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      exact .resBorrow rfl (by simp only [Value.mapOptLifetimesNoLayout, g]) rfl rfl ihp ihf
  | box τ ih => exact .box rfl (by simp only [Value.mapOptLifetimesNoLayout]) ih
  | adt T αs τs ih =>
      refine .adt (τs' := τs.map (Value.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout, endLftArgs, g]) (by simp) ?_
      intro j hj
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hj)
  | cons T n τs υs _ ihυ =>
      refine .cons (τs' := τs) (υs' := υs.map (Value.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout]) rfl (fun _ _ => .refl rfl) (by simp) ?_
      intro k hk
      simpa only [List.getElem_map] using ihυ _ (List.getElem_mem hk)
  | bot τ _ => exact .bot (τ'₀ := τ) rfl (by simp only [Value.mapOptLifetimesNoLayout]) (.refl rfl)
  | fnPtr τs τ ihs ih =>
      refine .fnPtr (τs' := τs.map (Value.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout]) (by simp) ?_ ih
      intro k hk
      simpa only [List.getElem_map] using ihs _ (List.getElem_mem hk)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => exact .ifThenElse rfl (by simp only [Value.mapOptLifetimesNoLayout]) ih₀ ih₁

private theorem TypeDecl.tyArg_mapOpt {T_d : TypeDecl} {τs : List Value}
    {g : Option Lifetime → Option Lifetime} {a : String} :
    ((T_d.tyArg τs a).getD (.var a)).mapOptLifetimes g =
      (T_d.tyArg (τs.map (Value.mapOptLifetimes g)) a).getD (.var a) := by
  cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, hidx, Value.mapOptLifetimes]
  | some j =>
      by_cases hj : j < τs.length
      · simp only [TypeDecl.tyArg, hidx, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (show j < (τs.map (Value.mapOptLifetimes g)).length by
            simpa using hj),
          Option.getD_some, List.getElem_map]
      · have hge : τs.length ≤ j := by omega
        simp [TypeDecl.tyArg, hidx, List.getElem?_eq_none hge, Value.mapOptLifetimes]

/-- Declaration instantiation commutes with a lifetime map fixing `∅`. -/
theorem Value.substDecl_mapOpt {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value} {g : Option Lifetime → Option Lifetime}
    (hg : g none = none) :
    ∀ τ : Value,
      (τ.substDecl T_d αs τs).mapOptLifetimes g =
        τ.substDecl T_d (αs.map g) (τs.map (Value.mapOptLifetimes g)) := by
  have hopt : ∀ {a : Option Lifetime},
      g (a.bind (T_d.lftArg αs)) = a.bind (T_d.lftArg (αs.map g)) := by
    intro a
    cases a with
    | none => exact hg
    | some α => exact TypeDecl.lftArg_map hg
  have hmap : ∀ vs : List Value,
      (∀ v ∈ vs, (v.substDecl T_d αs τs).mapOptLifetimes g =
        v.substDecl T_d (αs.map g) (τs.map (Value.mapOptLifetimes g))) →
      (vs.map (Value.substDecl T_d αs τs)).map (Value.mapOptLifetimes g) =
        vs.map (Value.substDecl T_d (αs.map g) (τs.map (Value.mapOptLifetimes g))) := by
    intro vs ih
    simp only [List.map_map]
    exact List.map_congr_left (fun v hv => ih v hv)
  intro τ
  induction τ using Value.induct with
  | lit => simp only [Value.substDecl, Value.mapOptLifetimes]
  | var a =>
      simpa only [Value.substDecl] using
        TypeDecl.tyArg_mapOpt (T_d := T_d) (τs := τs) (g := g) (a := a)
  | symbolic => simp only [Value.substDecl, Value.mapOptLifetimes]
  | tuple vs ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      exact congrArg Value.tuple (hmap vs ih)
  | mutBorrow a p c ihp ihc =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hopt, ihp, ihc]
  | shrBorrow a τ ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hopt, ih]
  | mutLoan a τ ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hopt, ih]
  | shrLoan a τ ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hopt, ih]
  | resLoan a p c b f ihp ihc ihf =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hopt, hopt, ihp, ihc, ihf]
  | resBorrow a p b f ihp ihf =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hopt, hopt, ihp, ihf]
  | box τ ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [ih]
  | bot τ ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [ih]
  | adt T as vs ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes, Value.adt.injEq, true_and]
      refine ⟨?_, hmap vs ih⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun a _ => hopt)
  | cons T n vs υs ihτ ihυ =>
      simp only [Value.substDecl, Value.mapOptLifetimes, Value.cons.injEq, true_and]
      exact ⟨hmap vs ihτ, hmap υs ihυ⟩
  | fnPtr vs τ ihs ih =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [hmap vs ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substDecl, Value.mapOptLifetimes]
      rw [ih₀, ih₁]

/-- The type-argument lookup commutes with mapping the arguments. -/
private theorem TypeDecl.tyArg_map {T_d : TypeDecl} {τs : List Value} {e : Value → Value}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

/-- Ending the lifetimes of an instantiated declared type: instantiating with
    the ended lifetime arguments and the type arguments whose dead lifetimes
    are replaced by `∅` is an ending of the original instantiation. The layout
    annotations are related through the compatibility of their own endings. -/
theorem Value.substDecl_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value} :
    ∀ τ : Value, (τ.substDecl T_d αs τs).WellFormed D δ →
      (τ.substDecl T_d αs τs).EndLifetimes D Γ
        (τ.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))) := by
  have hlive : ∀ {α : Option Lifetime}, ¬ LftDead Γ α → LftLiveNonempty Γ α := by
    intro α hd
    by_contra hl
    exact hd (LftDead.iff_not_liveNonempty.mpr hl)
  have hx : ∀ b : Option Lifetime, b.bind (T_d.lftArg (endLftArgs Γ αs)) =
      if LftDead Γ (b.bind (T_d.lftArg αs)) then none else b.bind (T_d.lftArg αs) := by
    intro b
    cases b with
    | none => simp [LftDead.empty]
    | some α =>
        have hg : (fun α : Option Lifetime => if LftDead Γ α then none else α) none = none := by
          simp [LftDead.empty]
        simp only [endLftArgs, Option.bind_some]
        exact (TypeDecl.lftArg_map (f := fun α => if LftDead Γ α then none else α) hg).symm
  have hcomp : ∀ {σ σ' : Value}, σ.EndLifetimes D Γ σ' → σ.WellFormed D δ → Compat D σ σ' :=
    fun he hw => (he.wellFormed_compat hD).2 hw
  intro τ
  induction τ using Value.induct with
  | lit l =>
      intro _
      exact .lit (l := l) (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
  | symbolic s l =>
      intro _
      exact .symbolic (s := s) (τ_lit := l) (by simp only [Value.substDecl])
        (by simp only [Value.substDecl])
  | var a =>
      intro _
      simp only [Value.substDecl, TypeDecl.tyArg_map]
      cases T_d.tyArg τs a with
      | none => exact .var rfl rfl
      | some τ_j => exact Value.EndLifetimes.endDead τ_j
  | tuple vs ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed.tuple_iff] at hw
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simpa only [List.getElem_map] using
        ih _ (List.getElem_mem hi') (hw _ (List.mem_map_of_mem (List.getElem_mem hi')))
  | mutBorrow a p c ihp ihc =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨-, hp, hc⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      rw [hx a]
      by_cases hd : LftDead Γ (a.bind (T_d.lftArg αs))
      · rw [if_pos hd]
        exact .mutBorrowDead rfl rfl hd (ihp hp) (ihc hc)
      · rw [if_neg hd]
        exact .mutBorrowLive rfl rfl (hlive hd) (ihp hp) (ihc hc)
  | shrBorrow a τ ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed] at hw
      rw [hx a]
      by_cases hd : LftDead Γ (a.bind (T_d.lftArg αs))
      · rw [if_pos hd]
        exact .shrBorrowDead rfl rfl hd (ih hw)
      · rw [if_neg hd]
        exact .shrBorrowLive rfl rfl (hlive hd) (ih hw)
  | mutLoan a τ ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed] at hw
      rw [hx a]
      by_cases hd : LftDead Γ (a.bind (T_d.lftArg αs))
      · rw [if_pos hd]
        exact .mutLoanDead rfl rfl hd (ih hw)
      · rw [if_neg hd]
        exact .mutLoanLive rfl rfl (hlive hd) (ih hw)
  | shrLoan a τ ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed] at hw
      rw [hx a]
      by_cases hd : LftDead Γ (a.bind (T_d.lftArg αs))
      · rw [if_pos hd]
        exact .shrLoanDead rfl rfl hd (ih hw)
      · rw [if_neg hd]
        exact .shrLoanLive rfl rfl (hlive hd) (ih hw)
  | resLoan a p c b f ihp ihc ihf =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨-, -, hp, hc, hf⟩ := Value.WellFormed.resLoan_iff.mp hw
      rw [hx a, hx b]
      exact .resLoan rfl rfl rfl rfl (ihp hp) (ihc hc) (ihf hf)
  | resBorrow a p b f ihp ihf =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨-, hp, hf⟩ := Value.WellFormed.resBorrow_iff.mp hw
      rw [hx a, hx b]
      exact .resBorrow rfl rfl rfl rfl (ihp hp) (ihf hf)
  | box τ ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed] at hw
      exact .box rfl rfl (ih hw)
  | bot τ ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed] at hw
      exact .bot rfl rfl (hcomp (ih hw) hw)
  | adt U βs υs ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      have hargs := (Value.WellFormed.adt_iff.mp hw).2
      refine .adt
        (τs' := υs.map (Value.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))))
        rfl ?_ (by simp) ?_
      · simp only [endLftArgs, List.map_map]
        congr 1
        apply List.map_congr_left
        intro b _
        exact hx b
      · intro j hj
        have hj' : j < υs.length := by simpa using hj
        simpa only [List.getElem_map] using
          ih _ (List.getElem_mem hj') (hargs _ (List.mem_map_of_mem (List.getElem_mem hj')))
  | cons U n υs ws ihυ ihw =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨hargs, -, hvalues⟩ := Value.WellFormed.cons_iff.mp hw
      refine .cons
        (τs' := υs.map (Value.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))))
        (υs' := ws.map (Value.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))))
        rfl rfl (by simp) ?_ (by simp) ?_
      · intro j hj
        have hj' : j < υs.length := by simpa using hj
        have hwj := hargs _ (List.mem_map_of_mem (List.getElem_mem hj'))
        simpa only [List.getElem_map] using hcomp (ihυ _ (List.getElem_mem hj') hwj) hwj
      · intro k hk
        have hk' : k < ws.length := by simpa using hk
        simpa only [List.getElem_map] using
          ihw _ (List.getElem_mem hk') (hvalues _ (List.mem_map_of_mem (List.getElem_mem hk')))
  | fnPtr vs τ ihs ih =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormed.fnPtr_iff] at hw
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro k hk
      have hk' : k < vs.length := by simpa using hk
      simpa only [List.getElem_map] using
        ihs _ (List.getElem_mem hk') (hw.1 _ (List.mem_map_of_mem (List.getElem_mem hk')))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw
      simp only [Value.substDecl] at hw ⊢
      have hw := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw.2.1) (ih₁ hw.2.2)

/-- Ending lifetimes in an instantiated signature: the signature instantiated
    with the ended lifetime arguments and the type arguments whose dead
    lifetimes are replaced by `∅` (`EndValue-FnPtr`) is an ending of the
    original instantiated signature. -/
theorem DeclCtx.fnSig_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {δ : TyVarCtx}
    {Γ : LftCtx} {f : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hw : (D.fnSig f αs τs).type.WellFormed D δ) :
    (D.fnSig f αs τs).type.EndLifetimes D Γ
      (D.fnSig f (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))).type := by
  unfold DeclCtx.fnSig at hw ⊢
  cases hf : D.funs f with
  | some f_d =>
    simp only [hf, FunDecl.sig] at hw ⊢
    rw [Value.WellFormed.fnPtr_iff] at hw
    refine .fnPtr rfl rfl (by simp) ?_ (Value.substDecl_endLifetimes hD _ hw.2)
    intro k hk
    have hk' : k < f_d.inputs.length := by simpa using hk
    simpa only [List.getElem_map] using
      Value.substDecl_endLifetimes hD _
        (hw.1 _ (List.mem_map_of_mem (f := fun p => Value.substDecl f_d.binders αs τs p.2)
          (List.getElem_mem hk')))
  | none => exact .lit rfl rfl

/-- Transport of a pointwise property along index-wise related lists. -/
theorem List.forall_mem_of_getElem_rel {α β : Type} {P : α → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), P xs[i] → Q (ys[i]'(hlen ▸ hi)))
    (hx : ∀ x ∈ xs, P x) : ∀ y ∈ ys, Q y := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < xs.length := by omega
  exact h i hi' (hx _ (List.getElem_mem hi'))

/-- Ending lifetimes keeps the lifetimes valid (a dead lifetime becomes `∅`). -/
theorem Value.AllValidLifetimes.endLifetimes {D : DeclCtx} {Γ Γ' Ξ : LftCtx}
    (hlive : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' α) {τ τ' : Value}
    (he : τ.EndLifetimes D Ξ τ') : τ.AllValidLifetimes Γ → τ'.AllValidLifetimes Γ' := by
  have hite : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' (if LftDead Ξ α then none else α) := by
    intro α hα
    by_cases hd : LftDead Ξ α
    · rw [if_pos hd]
      trivial
    · rw [if_neg hd]
      exact hlive α hα
  induction he with
  | lit he he' => intro _; subst he'; trivial
  | var he he' => intro _; subst he'; trivial
  | symbolic he he' => intro _; subst he'; trivial
  | bot he he' _ => intro _; subst he'; trivial
  | tuple he he' hlen _ ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact List.forall_mem_of_getElem_rel hlen ih h
  | adt he he' hlen _ ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      refine ⟨?_, List.forall_mem_of_getElem_rel hlen ih h.2⟩
      intro α hα
      simp only [endLftArgs, List.mem_map] at hα
      obtain ⟨α₀, hα₀, rfl⟩ := hα
      exact hite α₀ (h.1 α₀ hα₀)
  | cons he he' _ _ hlenυ _ ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact List.forall_mem_of_getElem_rel hlenυ ih h
  | fnPtr he he' hlen _ _ ihs ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact ⟨List.forall_mem_of_getElem_rel hlen ihs h.1, ih h.2⟩
  | mutBorrowDead he he' _ _ _ ihp ihc =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨trivial, ihp h.2.1, ihc h.2.2⟩
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hlive _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrowDead he he' _ _ ih | mutLoanDead he he' _ _ ih | shrLoanDead he he' _ _ ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨trivial, ih h.2⟩
  | shrBorrowLive he he' _ _ ih | mutLoanLive he he' _ _ ih | shrLoanLive he he' _ _ ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hlive _ h.1, ih h.2⟩
  | resBorrow he he' hα hβ _ _ ihp ihf =>
      intro h
      subst he he' hα hβ
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hite _ h.1, hite _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan he he' hα hβ _ _ _ ihp ihc ihf =>
      intro h
      subst he he' hα hβ
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hite _ h.1, hite _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | box he he' _ ih =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ih h
  | ifThenElse he he' _ _ ih₀ ih₁ =>
      intro h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Ending lifetimes keeps callability "with `∅` as live". -/
theorem Value.CallableAt.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx}
    (hlive : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' α) {τ τ' : Value}
    (he : τ.EndLifetimes D Ξ τ') :
    τ.CallableAt D Δ (LftLiveOpt Γ) (Value.AllValidLifetimes Γ) →
      τ'.CallableAt D Δ (LftLiveOpt Γ') (Value.AllValidLifetimes Γ') := by
  have hite : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' (if LftDead Ξ α then none else α) := by
    intro α hα
    by_cases hd : LftDead Ξ α
    · rw [if_pos hd]
      trivial
    · rw [if_neg hd]
      exact hlive α hα
  induction he with
  | lit he he' => intro _; subst he'; simp only [Value.CallableAt]
  | var he he' =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact h
  | symbolic he he' => intro h; subst he; simp only [Value.CallableAt] at h
  | bot he he' _ => intro h; subst he; simp only [Value.CallableAt] at h
  | tuple he he' hlen _ ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact List.forall_mem_of_getElem_rel hlen ih h
  | adt he he' hlen hτs ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      obtain ⟨T_d, hd, hc, hα, hτ, hsel⟩ := h
      refine ⟨T_d, hd, hc, ?_, ?_, ?_⟩
      · intro α hαm
        simp only [endLftArgs, List.mem_map] at hαm
        obtain ⟨α₀, hα₀, rfl⟩ := hαm
        exact hite α₀ (hα α₀ hα₀)
      · exact List.forall_mem_of_getElem_rel hlen
          (fun i hi hv => Value.AllValidLifetimes.endLifetimes hlive (hτs i hi) hv) hτ
      · intro j hj hcl
        have hj' : j < _ := hlen ▸ hj
        exact ih j hj' (hsel j hj' hcl)
  | cons he he' _ _ hlenυ _ ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact List.forall_mem_of_getElem_rel hlenυ ih h
  | fnPtr he he' hlen _ _ ihs ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨List.forall_mem_of_getElem_rel hlen ihs h.1, ih h.2⟩
  | mutBorrowDead he he' _ _ _ ihp ihc =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨trivial, ihp h.2.1, ihc h.2.2⟩
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hlive _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrowDead he he' _ _ ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨trivial, ih h.2⟩
  | shrBorrowLive he he' _ _ ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hlive _ h.1, ih h.2⟩
  | mutLoanDead he he' | mutLoanLive he he' | shrLoanDead he he' | shrLoanLive he he'
  | resBorrow he he' | resLoan he he' | ifThenElse he he' =>
      intro h
      subst he
      simp only [Value.CallableAt] at h
  | box he he' _ ih =>
      intro h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ih h

/-- Two types related by a lifetime map `g`, read everywhere except in the
    layout annotations (the type of a bottom and the type arguments of a
    constructor application), which are unconstrained. Proof-only. -/
inductive Value.LftMapRel (g : Option Lifetime → Option Lifetime) : Value → Value → Prop
  | lit (l : Literal.Ty) : LftMapRel g (.lit l) (.lit l)
  | var (a : String) : LftMapRel g (.var a) (.var a)
  | symbolic (s : SymbolId) (l : Literal.Ty) : LftMapRel g (.symbolic s l) (.symbolic s l)
  | tuple {τs τs' : List Value} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.tuple τs) (.tuple τs')
  | mutBorrow {α : Option Lifetime} {p c p' c' : Value} :
      LftMapRel g p p' → LftMapRel g c c' →
      LftMapRel g (.mutBorrow α p c) (.mutBorrow (g α) p' c')
  | shrBorrow {α : Option Lifetime} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.shrBorrow α τ) (.shrBorrow (g α) τ')
  | mutLoan {α : Option Lifetime} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.mutLoan α τ) (.mutLoan (g α) τ')
  | shrLoan {α : Option Lifetime} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.shrLoan α τ) (.shrLoan (g α) τ')
  | resBorrow {α β : Option Lifetime} {p f p' f' : Value} :
      LftMapRel g p p' → LftMapRel g f f' →
      LftMapRel g (.resBorrow α p β f) (.resBorrow (g α) p' (g β) f')
  | resLoan {α β : Option Lifetime} {p c f p' c' f' : Value} :
      LftMapRel g p p' → LftMapRel g c c' → LftMapRel g f f' →
      LftMapRel g (.resLoan α p c β f) (.resLoan (g α) p' c' (g β) f')
  | box {τ τ' : Value} : LftMapRel g τ τ' → LftMapRel g (.box τ) (.box τ')
  | adt {T : String} {αs : List (Option Lifetime)} {τs τs' : List Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.adt T αs τs) (.adt T (αs.map g) τs')
  | cons {T : String} {n : Nat} {τs τs₂ υs υs' : List Value}
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length), LftMapRel g υs[i] (υs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.cons T n τs υs) (.cons T n τs₂ υs')
  | bot {τ τ' : Value} : LftMapRel g (.bot τ) (.bot τ')
  | fnPtr {τs τs' : List Value} {τ τ' : Value} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g τ τ' → LftMapRel g (.fnPtr τs τ) (.fnPtr τs' τ')
  | ifThenElse {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value} :
      LftMapRel g τ₀ τ'₀ → LftMapRel g τ₁ τ'₁ →
      LftMapRel g (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)

/-- The layout-preserving lifetime map is an instance of the relation. -/
theorem Value.LftMapRel.noLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, Value.LftMapRel g τ (τ.mapOptLifetimesNoLayout g) := by
  intro τ
  induction τ using Value.induct with
  | lit l => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.lit l
  | var a => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.var a
  | symbolic s l => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.symbolic s l
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .tuple (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutBorrow ihp ihc
  | shrBorrow α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .shrBorrow ih
  | mutLoan α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .mutLoan ih
  | shrLoan α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .shrLoan ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resLoan ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resBorrow ihp ihf
  | box τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .box ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .adt (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .cons (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihυ _ (List.getElem_mem hi))
  | bot τ _ => simp only [Value.mapOptLifetimesNoLayout]; exact .bot
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .fnPtr (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .ifThenElse ih₀ ih₁

/-- Instantiating a declared type with mapped arguments is related to the
    original instantiation. -/
theorem Value.LftMapRel.substDecl {g : Option Lifetime → Option Lifetime} (hg : g none = none)
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value} :
    ∀ τ : Value, Value.LftMapRel g (τ.substDecl T_d αs τs)
      (τ.substDecl T_d (αs.map g) (τs.map (Value.mapOptLifetimesNoLayout g))) := by
  have hopt : ∀ a : Option Lifetime,
      a.bind (T_d.lftArg (αs.map g)) = g (a.bind (T_d.lftArg αs)) := by
    intro a
    cases a with
    | none => exact hg.symm
    | some α => exact (TypeDecl.lftArg_map hg).symm
  intro τ
  induction τ using Value.induct with
  | lit l => simpa only [Value.substDecl] using Value.LftMapRel.lit (g := g) l
  | symbolic s l => simpa only [Value.substDecl] using Value.LftMapRel.symbolic (g := g) s l
  | var a =>
      simp only [Value.substDecl, TypeDecl.tyArg_map]
      cases T_d.tyArg τs a with
      | none => exact .var a
      | some τ_j => exact Value.LftMapRel.noLayout g τ_j
  | tuple vs ih =>
      simp only [Value.substDecl]
      exact .tuple (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi'))
  | mutBorrow a p c ihp ihc =>
      simp only [Value.substDecl, hopt]
      exact .mutBorrow ihp ihc
  | shrBorrow a τ ih => simp only [Value.substDecl, hopt]; exact .shrBorrow ih
  | mutLoan a τ ih => simp only [Value.substDecl, hopt]; exact .mutLoan ih
  | shrLoan a τ ih => simp only [Value.substDecl, hopt]; exact .shrLoan ih
  | resLoan a p c b f ihp ihc ihf =>
      simp only [Value.substDecl, hopt]
      exact .resLoan ihp ihc ihf
  | resBorrow a p b f ihp ihf =>
      simp only [Value.substDecl, hopt]
      exact .resBorrow ihp ihf
  | box τ ih => simp only [Value.substDecl]; exact .box ih
  | bot τ _ => simp only [Value.substDecl]; exact .bot
  | adt U βs υs ih =>
      simp only [Value.substDecl]
      have hβ : βs.map (fun β => β.bind (T_d.lftArg (αs.map g))) =
          (βs.map (fun β => β.bind (T_d.lftArg αs))).map g := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro b _
        exact hopt b
      rw [hβ]
      exact .adt (by simp) (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi'))
  | cons U n υs ws _ ihw =>
      simp only [Value.substDecl]
      exact .cons (by simp) (fun i hi => by
        have hi' : i < ws.length := by simpa using hi
        simpa only [List.getElem_map] using ihw _ (List.getElem_mem hi'))
  | fnPtr vs τ ihs ih =>
      simp only [Value.substDecl]
      exact .fnPtr (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi')) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.substDecl]; exact .ifThenElse ih₀ ih₁

/-- Valid lifetimes are transported along a lifetime map. -/
theorem Value.AllValidLifetimes.lftMapRel {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' (g α)) {τ τ' : Value}
    (h : Value.LftMapRel g τ τ') : τ.AllValidLifetimes Γ → τ'.AllValidLifetimes Γ' := by
  induction h with
  | lit | var | symbolic | bot => intro _; simp only [Value.AllValidLifetimes]
  | tuple hlen _ ih =>
      intro hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      exact List.forall_mem_of_getElem_rel hlen ih hv
  | adt hlen _ ih =>
      intro hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      refine ⟨?_, List.forall_mem_of_getElem_rel hlen ih hv.2⟩
      intro α hα
      obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
      exact hg α₀ (hv.1 α₀ hα₀)
  | cons hlen _ ih =>
      intro hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      exact List.forall_mem_of_getElem_rel hlen ih hv
  | fnPtr hlen _ _ ihs ih =>
      intro hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      exact ⟨List.forall_mem_of_getElem_rel hlen ihs hv.1, ih hv.2⟩
  | mutBorrow _ _ ihp ihc =>
      intro hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hg _ hv.1, ihp hv.2.1, ihc hv.2.2⟩
  | shrBorrow _ ih | mutLoan _ ih | shrLoan _ ih =>
      intro hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hg _ hv.1, ih hv.2⟩
  | resBorrow _ _ ihp ihf =>
      intro hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hg _ hv.1, hg _ hv.2.1, ihp hv.2.2.1, ihf hv.2.2.2⟩
  | resLoan _ _ _ ihp ihc ihf =>
      intro hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hg _ hv.1, hg _ hv.2.1, ihp hv.2.2.1, ihc hv.2.2.2.1, ihf hv.2.2.2.2⟩
  | box _ ih =>
      intro hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ih hv
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨ih₀ hv.1, ih₁ hv.2⟩

/-- Callability is transported along a lifetime map. -/
theorem Value.CallableAt.lftMapRel {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : Option Lifetime → Prop} {allLive allLive' : Value → Prop}
    {g : Option Lifetime → Option Lifetime}
    (hlive : ∀ α, live α → live' (g α))
    (hall : ∀ τ τ', Value.LftMapRel g τ τ' → allLive τ → allLive' τ') {τ τ' : Value}
    (h : Value.LftMapRel g τ τ') :
    τ.CallableAt D Δ live allLive → τ'.CallableAt D Δ live' allLive' := by
  induction h with
  | lit => intro _; simp only [Value.CallableAt]
  | var => intro hc; simpa only [Value.CallableAt] using hc
  | symbolic | bot | mutLoan | shrLoan | resBorrow | resLoan | ifThenElse =>
      intro hc
      simp only [Value.CallableAt] at hc
  | tuple hlen _ ih =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      exact List.forall_mem_of_getElem_rel hlen ih hc
  | adt hlen hrel ih =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      obtain ⟨T_d, hd, hcl, hα, hτ, hsel⟩ := hc
      refine ⟨T_d, hd, hcl, ?_, ?_, ?_⟩
      · intro α hαm
        obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hαm
        exact hlive α₀ (hα α₀ hα₀)
      · exact List.forall_mem_of_getElem_rel hlen (fun i hi => hall _ _ (hrel i hi)) hτ
      · intro j hj hcj
        have hj' : j < _ := hlen ▸ hj
        exact ih j hj' (hsel j hj' hcj)
  | cons hlen _ ih =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      exact List.forall_mem_of_getElem_rel hlen ih hc
  | fnPtr hlen _ _ ihs ih =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      exact ⟨List.forall_mem_of_getElem_rel hlen ihs hc.1, ih hc.2⟩
  | mutBorrow _ _ ihp ihc =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      exact ⟨hlive _ hc.1, ihp hc.2.1, ihc hc.2.2⟩
  | shrBorrow _ ih =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      exact ⟨hlive _ hc.1, ih hc.2⟩
  | box _ ih =>
      intro hc
      simp only [Value.CallableAt] at hc ⊢
      exact ih hc

/-- An instantiated signature is related to its instantiation with mapped
    arguments. -/
theorem FunDecl.sig_lftMapRel {g : Option Lifetime → Option Lifetime} (hg : g none = none)
    (f_d : FunDecl) (αs : List (Option Lifetime)) (τs : List Value) :
    Value.LftMapRel g (f_d.sig αs τs).type
      (f_d.sig (αs.map g) (τs.map (Value.mapOptLifetimesNoLayout g))).type := by
  simp only [FunDecl.sig]
  refine .fnPtr (by simp) (fun i hi => ?_) (Value.LftMapRel.substDecl hg _)
  simpa only [List.getElem_map] using Value.LftMapRel.substDecl hg (f_d.inputs[i]'(by simpa using hi)).2

/-- Composition of layout-preserving lifetime maps. -/
theorem Value.mapOptLifetimesNoLayout_comp (g₁ g₂ : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimesNoLayout g₂ =
      τ.mapOptLifetimesNoLayout (g₂ ∘ g₁) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, Function.comp_apply]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, ih, Function.comp_apply]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, ihf, Function.comp_apply]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihf, Function.comp_apply]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- A layout-preserving lifetime map fixing every valid lifetime fixes a type
    with valid lifetimes. -/
theorem Value.mapOptLifetimesNoLayout_eq_self {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α, LftLiveOpt Γ α → g α = α) :
    ∀ τ : Value, τ.AllValidLifetimes Γ → τ.mapOptLifetimesNoLayout g = τ := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => intro _; simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout]
      congr 1
      exact (List.map_congr_left (fun τ hτ => ih τ hτ (h τ hτ))).trans (List.map_id _)
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ihp h.2.1, ihc h.2.2, hg α h.1]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h.2, hg α h.1]
  | box τ ih =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2,
        hg α h.1, hg β h.2.1]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ihp h.2.2.1, ihf h.2.2.2, hg α h.1, hg β h.2.1]
  | adt T αs τs ih =>
      intro h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout]
      congr 1
      · exact (List.map_congr_left (fun α hα => hg α (h.1 α hα))).trans (List.map_id _)
      · exact (List.map_congr_left (fun τ hτ => ih τ hτ (h.2 τ hτ))).trans (List.map_id _)
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout]
      congr 1
      exact (List.map_congr_left (fun τ hτ => ihυ τ hτ (h τ hτ))).trans (List.map_id _)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h.2]
      congr 1
      exact (List.map_congr_left (fun τ hτ => ihs τ hτ (h.1 τ hτ))).trans (List.map_id _)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih₀ h.1, ih₁ h.2]

/-- A layout-preserving map after a full lifetime map commutes, when the two
    lifetime maps commute. -/
theorem Value.mapOptLifetimesNoLayout_mapOpt {g₁ g₂ h : Option Lifetime → Option Lifetime}
    (hc : ∀ α, g₂ (h α) = h (g₁ α)) :
    ∀ τ : Value, (τ.mapOptLifetimes h).mapOptLifetimesNoLayout g₂ =
      (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes h := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | bot τ _ => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihc, hc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih, hc]
  | box τ ih => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihc, ihf, hc]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihf, hc]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      · exact List.map_congr_left (fun α _ => hc α)
      · exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- Mapping a symbol-preserving function over a list preserves the folded
    symbols. -/
theorem Values.foldl_symbols_map {h : Value → Value} :
    ∀ (τs : List Value) (acc : Finset SymbolId), (∀ τ ∈ τs, (h τ).symbols = τ.symbols) →
      (τs.map h).foldl (fun acc τ => acc ∪ τ.symbols) acc =
        τs.foldl (fun acc τ => acc ∪ τ.symbols) acc := by
  intro τs
  induction τs with
  | nil => intro _ _; rfl
  | cons τ τs ih =>
      intro acc hτ
      simp only [List.map_cons, List.foldl_cons]
      rw [hτ τ (by simp)]
      exact ih _ (fun υ hυ => hτ υ (by simp [hυ]))

/-- A layout-preserving lifetime map does not change the symbols. -/
theorem Value.symbols_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g).symbols = τ.symbols := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihf]
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih₀, ih₁]

/-- A lifetime map does not change the symbols. -/
theorem Value.symbols_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).symbols = τ.symbols := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes]
  | bot τ _ => simp only [Value.mapOptLifetimes, Value.symbols]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihf]
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.symbols, ih₀, ih₁]

/-- The folded symbols of a list are empty iff those of every element are. -/
theorem Values.foldl_symbols_eq_empty :
    ∀ (τs : List Value) (acc : Finset SymbolId),
      τs.foldl (fun acc τ => acc ∪ τ.symbols) acc = ∅ ↔
        acc = ∅ ∧ ∀ τ ∈ τs, τ.symbols = ∅ := by
  intro τs
  induction τs with
  | nil => intro acc; simp
  | cons τ τs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Finset.union_eq_empty, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Renaming the symbols of a symbol-free type changes nothing. -/
theorem Value.substSymbols_eq_self_of_symbols {η : SymbolId → SymbolId} :
    ∀ τ : Value, τ.symbols = ∅ → τ.substSymbols η = τ := by
  have hl : ∀ τs : List Value, (∀ τ ∈ τs, τ.symbols = ∅ → τ.substSymbols η = τ) →
      (∀ τ ∈ τs, τ.symbols = ∅) → τs.map (Value.substSymbols η) = τs := by
    intro τs ih h
    exact (List.map_congr_left (fun τ hτ => ih τ hτ (h τ hτ))).trans (List.map_id _)
  intro τ
  induction τ using Value.induct with
  | lit | var => intro _; simp only [Value.substSymbols]
  | bot τ _ => intro _; simp only [Value.substSymbols]
  | symbolic s l => intro h; simp [Value.symbols] at h
  | ifThenElse s τ₀ τ₁ _ _ => intro h; simp [Value.symbols] at h
  | tuple τs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ih h.2]
  | adt T αs τs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ih h.2]
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl υs ihυ h.2]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1, ihc h.2]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro h
      simp only [Value.symbols] at h
      simp only [Value.substSymbols, ih h]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1, ihf h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1.1, ihc h.1.2, ihf h.2]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ihs h.1.2, ih h.2]

/-- Instantiating a symbol-free type with symbol-free arguments is symbol free. -/
theorem Value.symbols_substDecl_empty {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} (hτs : ∀ τ ∈ τs, τ.symbols = ∅) :
    ∀ τ : Value, τ.symbols = ∅ → (τ.substDecl T_d αs τs).symbols = ∅ := by
  have hl : ∀ vs : List Value, (∀ v ∈ vs, v.symbols = ∅ → (v.substDecl T_d αs τs).symbols = ∅) →
      (∀ v ∈ vs, v.symbols = ∅) →
      (vs.map (Value.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.symbols) ∅ = ∅ := by
    intro vs ih h
    rw [Values.foldl_symbols_eq_empty]
    refine ⟨rfl, fun v hv => ?_⟩
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀ (h v₀ hv₀)
  intro τ
  induction τ using Value.induct with
  | lit | symbolic => intro h; simpa only [Value.substDecl] using h
  | var a =>
      intro _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp [Value.symbols]
        | some τ_j =>
            simp only [Option.getD_some]
            exact hτs τ_j (List.mem_of_getElem? hj)
      · simp [Value.symbols]
  | bot τ _ => intro _; simp only [Value.substDecl, Value.symbols]
  | ifThenElse s τ₀ τ₁ _ _ => intro h; simp [Value.symbols] at h
  | tuple vs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl vs ih h.2
  | adt T βs vs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl vs ih h.2
  | cons T n vs ws _ ihw =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl ws ihw h.2
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp h.1, ihc h.2, Finset.union_empty]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro h
      simp only [Value.symbols] at h
      simp only [Value.substDecl, Value.symbols, ih h]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp h.1, ihf h.2, Finset.union_empty]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp h.1.1, ihc h.1.2, ihf h.2,
        Finset.union_empty]
  | fnPtr vs τ ihs ih =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ih h.2, Finset.union_empty]
      exact hl vs ihs h.1.2

/-- The instantiated signature of a well-formed function at symbol-free type
    arguments is symbol free. -/
theorem FunDecl.sig_symbols {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    {αs : List (Option Lifetime)} {τs : List Value} (hτs : ∀ τ ∈ τs, τ.symbols = ∅) :
    (f_d.sig αs τs).type.symbols = ∅ := by
  have hdecl := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [FunDecl.sig, Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty]
  refine ⟨⟨trivial, fun τ hτ => ?_⟩, Value.symbols_substDecl_empty hτs _
    (hdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact Value.symbols_substDecl_empty hτs _
    (hdecl _ (List.mem_append_left _ (List.mem_map_of_mem hp)))

end BorrowCheck.BC

end
