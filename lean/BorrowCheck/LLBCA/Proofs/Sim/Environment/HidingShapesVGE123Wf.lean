module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123

@[expose] public section

/-! # VGE: hidden lifetimes, validity, well-formedness (round m123D)

Proof-only (`reports/bc3-wD-m123.md`). A VGE keeps the hidden lifetimes (`Value.hidden`), the
validity of every lifetime (in any context) and the strict well-formedness at its index.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## Stored views -/

theorem latestFuture_mem_m123D : ∀ (τ₀ : BC.Ty) (τs : List BC.Ty),
    latestFuture τ₀ τs = τ₀ ∨ latestFuture τ₀ τs ∈ τs
  | _, [] => .inl rfl
  | _, τ :: τs => by
      simp only [latestFuture, List.mem_cons]
      rcases latestFuture_mem_m123D τ τs with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem latestFuture_of_m123D {P : BC.Ty → Prop} {τ₀ : BC.Ty} {τs : List BC.Ty} (h₀ : P τ₀)
    (hs : ∀ τ ∈ τs, P τ) : P (latestFuture τ₀ τs) := by
  rcases latestFuture_mem_m123D τ₀ τs with h | h
  · rw [h]
    exact h₀
  · exact hs _ h

namespace StoredErase_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- The extended sequence stays well formed. -/
theorem wf (hD : D.WellFormed) {τ₀ : BC.Ty} {τs τs' : List BC.Ty}
    (h : StoredErase_m123D D Γ τ₀ τs τs') (h₀ : τ₀.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC := by
  rcases h with rfl | ⟨τ', X, rfl, hE⟩
  · exact hs
  · intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact hs τ hτ
    · rw [List.mem_singleton.mp hτ]
      exact hE.wellFormed hD (latestFuture_of_m123D h₀ hs)

/-- The extended sequence stays valid. -/
theorem valid {Γ' : BC.LftCtx} {τ₀ : BC.Ty} {τs τs' : List BC.Ty}
    (h : StoredErase_m123D D Γ τ₀ τs τs') (h₀ : τ₀.ValidLifetimes Γ')
    (hs : ∀ τ ∈ τs, τ.ValidLifetimes Γ') : ∀ τ ∈ τs', τ.ValidLifetimes Γ' := by
  rcases h with rfl | ⟨τ', X, rfl, hE⟩
  · exact hs
  · intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact hs τ hτ
    · rw [List.mem_singleton.mp hτ]
      exact hE.allValidLifetimes Γ' (latestFuture_of_m123D h₀ hs)

/-- The latest view moves to a compatible one. -/
theorem compat (hD : D.WellFormed) {τ₀ : BC.Ty} {τs τs' : List BC.Ty}
    (h : StoredErase_m123D D Γ τ₀ τs τs') (h₀ : τ₀.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    BC.Compat D (latestFuture τ₀ τs) (latestFuture τ₀ τs') := by
  rcases h with rfl | ⟨τ', X, rfl, hE⟩
  · exact BC.Compat.reflOld rfl
  · rw [latestFuture_append_m123D]
    exact hE.compat (Δ := Δ.toBC) hD (latestFuture_of_m123D h₀ hs)

end StoredErase_m123D

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **The hidden lifetimes are those of the source** (VGE unfolds only ADTs with no hidden
    lifetime). -/
theorem hidden_eq {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.hidden = v.hidden := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.hidden, ih]
  | resLoan _ _ _ _ _ _ _ ih => simp only [Value.hidden, ih]
  | tuple hlen _ ih =>
      simp only [Value.hidden]
      exact Values.fold_eq_m123D Values.hidden Value.hidden (· ++ ·)
        (fun _ _ => by simp [Values.hidden]) _ _ hlen fun i hi _ => ih i hi
  | cons hlen _ ih | unfold hlen _ _ _ ih =>
      simp only [Value.hidden, List.nil_append]
      exact Values.fold_eq_m123D Values.hidden Value.hidden (· ++ ·)
        (fun _ _ => by simp [Values.hidden]) _ _ hlen fun i hi _ => ih i hi
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.hidden]
      | some w => simp [Value.hidden]
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.hidden]

theorem hiddenLive {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    {Γ' : BC.LftCtx} (hHL : v.HiddenLive Γ') : v'.HiddenLive Γ' :=
  fun η hη => hHL η (by rw [← h.hidden_eq]; exact hη)

/-- **Validity is kept**, in every context. -/
theorem valid {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    ∀ {Γ' : BC.LftCtx}, v.AllValidLifetimes Γ' → v'.AllValidLifetimes Γ' := by
  induction h with
  | refl => exact id
  | hide _ _ ih | shrLoan _ _ ih | fakeMutLoan _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hv.1, ih hv.2⟩
  | box _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ih hv
  | mutBorrow _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      exact ⟨h1, h2, h3, h4, ih h5⟩
  | ifThenElse _ hτ _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3⟩ := hv
      obtain ⟨X, hE⟩ := hτ
      exact ⟨ih h1, h2, hE.allValidLifetimes Γ' h3⟩
  | resLoan _ hse _ _ _ _ _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
      exact ⟨h1, h2, h3, h4, ih h5, h6, h7, hse.valid h7 h8⟩
  | mutLoan hse _ _ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hv
      exact ⟨h1, h2, h3, hse.valid h3 h4⟩
  | cyclicMutLoan hse _ _ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hv
      exact ⟨h1, h2, h3, hse.valid h3 h4⟩
  | virtualMutLoan hse _ _ _ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      exact ⟨h1, h2, h3, h4, hse.valid h4 h5⟩
  | cyclicResLoan hse _ _ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
      exact ⟨h1, h2, h3, h4, h5, hse.valid h5 h6⟩
  | resBorrow hse _ _ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
      exact ⟨h1, h2, h3, h4, h5, h6, h7, hse.valid h5 h8⟩
  | cyclicResBorrow hse _ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
      exact ⟨h1, h2, h3, h4, h5, h6, hse.valid h6 h7⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? hτ _ =>
      intro Γ' hv
      obtain ⟨X, hE⟩ := hτ
      cases v? with
      | none =>
          simp only [Value.AllValidLifetimes] at hv ⊢
          obtain ⟨h1, h2, h3, h4, h5⟩ := hv
          exact ⟨h1, h2, h3, h4, hE.allValidLifetimes Γ' h5⟩
      | some w =>
          simp only [Value.AllValidLifetimes] at hv ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
          exact ⟨h1, h2, h3, h4, hE.allValidLifetimes Γ' h5, h6⟩
  | cyclicMutBorrow hτ _ =>
      intro Γ' hv
      obtain ⟨X, hE⟩ := hτ
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
      exact ⟨h1, h2, h3, h4, h5, hE.allValidLifetimes Γ' h6, h7⟩
  | pinnedMutBorrow hτ _ =>
      intro Γ' hv
      obtain ⟨X, hE⟩ := hτ
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
      exact ⟨h1, h2, h3, h4, hE.allValidLifetimes Γ' h5, h6⟩
  | activatedResBorrow hτ _ _ =>
      intro Γ' hv
      obtain ⟨X, hE⟩ := hτ
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      exact ⟨h1, h2, h3, hE.allValidLifetimes Γ' h4, h5⟩
  | activatedResLoan hc hf _ _ _ =>
      intro Γ' hv
      obtain ⟨X, hEc⟩ := hc
      obtain ⟨Y, hEf⟩ := hf
      simp only [Value.AllValidLifetimes] at hv ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
      exact ⟨h1, h2, h3, h4, hEc.allValidLifetimes Γ' h5, hEf.allValidLifetimes Γ' h6⟩
  | tuple hlen _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact Values.all_imp_m123D (Values.AllValidLifetimes Γ') (Value.AllValidLifetimes Γ')
        (Value.AllValidLifetimes Γ') (Values.AllValidLifetimes Γ')
        (fun _ _ => by simp [Values.AllValidLifetimes])
        (fun _ _ => by simp [Values.AllValidLifetimes]) trivial _ _ hlen
        (fun i hi _ => ih i hi) hv
  | cons hlen _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨.inl rfl, Values.all_imp_m123D (Values.AllValidLifetimes Γ') (Value.AllValidLifetimes Γ')
        (Value.AllValidLifetimes Γ') (Values.AllValidLifetimes Γ')
        (fun _ _ => by simp [Values.AllValidLifetimes])
        (fun _ _ => by simp [Values.AllValidLifetimes]) trivial _ _ hlen
        (fun i hi _ => ih i hi) hv.2⟩
  | unfold hlen _ _ _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨.inl rfl, Values.all_imp_m123D (Values.AllValidLifetimes Γ') (Value.AllValidLifetimes Γ')
        (Value.AllValidLifetimes Γ') (Values.AllValidLifetimes Γ')
        (fun _ _ => by simp [Values.AllValidLifetimes])
        (fun _ _ => by simp [Values.AllValidLifetimes]) trivial _ _ hlen
        (fun i hi _ => ih i hi) hv.2.2.2.2⟩

end Value.VGE_m123D

theorem Values.wf_of_get_m123D {Δ : TyVarCtx} {Γ : BC.LftCtx} {A : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, (∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ A ad) →
      Values.WellFormed D Δ Γ A vs ad
  | [], _ => trivial
  | v :: vs, h => ⟨h 0 (by simp), Values.wf_of_get_m123D fun i hi =>
      h (i + 1) (by simp; omega)⟩

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- The view moves to a compatible one. -/
theorem compat (hD : D.WellFormed) {A : BC.LftSet} {v v' : Value}
    (h : Value.VGE_m123D D Δ Γ A v v') {A' : BC.LftSet} (hwf : v.WellFormed D Δ Γ A') :
    BC.Compat D v.toBC v'.toBC :=
  (Subtype.weak_compat (h.subtype ∅) hD (hwf.weak hD)).2

theorem tyErase_shared (hD : D.WellFormed) {τ τ' : BC.Ty} (h : TyErase_m123D D Γ τ τ')
    (hw : τ.WellFormed D Δ.toBC) : BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  obtain ⟨X, hE⟩ := h
  exact (hE.sound hD hw).toShared

theorem tyErase_compat (hD : D.WellFormed) {τ τ' : BC.Ty} (h : TyErase_m123D D Γ τ τ')
    (hw : τ.WellFormed D Δ.toBC) : BC.Compat D τ τ' := by
  obtain ⟨X, hE⟩ := h
  exact hE.compat (Δ := Δ.toBC) hD hw

theorem tyErase_wf (hD : D.WellFormed) {τ τ' : BC.Ty} (h : TyErase_m123D D Γ τ τ')
    (hw : τ.WellFormed D Δ.toBC) : τ'.WellFormed D Δ.toBC := by
  obtain ⟨X, hE⟩ := h
  exact hE.wellFormed hD hw

/-- **Strict well-formedness is kept at the index** (round m123D). -/
theorem wf (hD : D.WellFormed) {A : BC.LftSet} {v v' : Value}
    (h : Value.VGE_m123D D Δ Γ A v v') :
    v.WellFormed D Δ Γ A → v.HiddenLive Γ → v'.WellFormed D Δ Γ A := by
  induction h with
  | refl => exact fun h _ => h
  | @hide A ℓ δ w w' hs hv ih =>
      intro hwf hHL
      have hHLw : w.HiddenLive Γ := fun η hη => hHL η (by simpa [Value.hidden] using hη)
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨γ, hγ, hδγ, hγd⟩ := hs
      refine ⟨fun _ => .inr ⟨γ, hγ, hδγ, hγd⟩, ih ?_ hHLw⟩
      refine Value.WellFormed.retarget (by simpa using hwf.2) (fun β hβ => ?_) hHLw
      rcases Finset.mem_insert.mp hβ with rfl | hβ
      · exact .inr ⟨γ, hγ, hδγ⟩
      · exact .inr ⟨β, hβ, .refl⟩
  | @shrLoan A vis ℓ δ w w' hvis hv ih =>
      intro hwf hHL
      have hHLw : w.HiddenLive Γ := fun η hη => hHL η (by simpa [Value.hidden] using hη)
      simp only [Value.WellFormed] at hwf ⊢
      exact ⟨hwf.1, ih hwf.2 hHLw⟩
  | box hv ih =>
      intro hwf hHL
      simp only [Value.WellFormed] at hwf ⊢
      exact ih hwf (fun η hη => hHL η (by simpa [Value.hidden] using hη))
  | fakeMutLoan hv ih =>
      intro hwf hHL
      simp only [Value.WellFormed] at hwf ⊢
      exact ih hwf (fun η hη => hHL η (by simpa [Value.hidden] using hη))
  | @mutBorrow A ℓ α₀ α τ_p_0 τ_p w w' hv ih =>
      intro hwf hHL
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwf
      exact ⟨h1, BC.Compat.trans (BC.Compat.symm (hv.compat hD h4)) h2, h3,
        ih h4 (fun η hη => hHL η (by simpa [Value.hidden] using hη)), h5⟩
  | @ifThenElse A s b w w' τ_i_0 τ τ' hv hτ hτA ih =>
      intro hwf hHL
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwf
      exact ⟨ih h1 (fun η hη => hHL η (by simpa [Value.hidden] using hη)),
        tyErase_wf hD hτ h2,
        BC.Compat.trans (BC.Compat.symm (hv.compat hD h1))
          (BC.Compat.trans h3 (tyErase_compat hD hτ h2)),
        BC.SubtypeM.trans h4 (tyErase_shared hD hτ h2), h5⟩
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' hv hse hseq hd hfg hg hvis ih =>
      intro hwf hHL
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩ := hwf
      refine ⟨h1, h2, h3, ih h4 (fun η hη => hHL η (by simpa [Value.hidden] using hη)),
        BC.Compat.trans (BC.Compat.symm (hv.compat hD h4)) h5, h6, hseq,
        fun hr => ⟨hd hr, hg hr, hfg hr⟩, h9, h10, h11, hse.wf hD h11 h12⟩
  | @mutLoan A vis ℓ α₀ α τ_f τs τs' hse hseq hvis =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, -, h4, h5⟩ := hwf
      exact ⟨h1, h2, hseq, h4, hse.wf hD h4 h5⟩
  | @cyclicMutLoan A vis ℓ Α_c α τ_f τs τs' hse hseq hvis =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, -, h4, h5⟩ := hwf
      exact ⟨h1, h2, hseq, h4, hse.wf hD h4 h5⟩
  | @virtualMutLoan A α₀ α w τ_f τs τs' hse hseq hty hfg =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := hwf
      exact ⟨h1, h2, h3, hseq, h5, h6, hse.wf hD h6 h7⟩
  | @cyclicResLoan A vis ℓ Α_c β₀ β τ_f τs τs' w hse hseq hvis =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := hwf
      exact ⟨h1, h2, hseq, h4, h5, h6, hse.wf hD h6 h7⟩
  | @resBorrow A res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs τs' hse hseq hres =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9, h10⟩ := hwf
      exact ⟨h1, h2, h3, h4, hseq,
        BC.Compat.trans (BC.Compat.symm (hse.compat hD h8 h10)) h6, h7, h8, h9,
        hse.wf hD h8 h10⟩
  | @cyclicResBorrow A ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs τs' hse hseq =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, -, h6, h7, h8⟩ := hwf
      exact ⟨h1, h2, BC.Compat.trans h3 (hse.compat hD h7 h8), h4, hseq, h6, h7,
        hse.wf hD h7 h8⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? hτ hc =>
      intro hwf _
      cases v? with
      | none =>
          simp only [Value.WellFormed] at hwf ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hwf
          exact ⟨BC.Compat.trans h1 (tyErase_compat hD hτ h4), h2, h3, tyErase_wf hD hτ h4, h5,
            BC.SubtypeM.trans h6 (tyErase_shared hD hτ h4), h7, trivial⟩
      | some w =>
          simp only [Value.WellFormed] at hwf ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hwf
          exact ⟨BC.Compat.trans h1 (tyErase_compat hD hτ h4), h2, h3, tyErase_wf hD hτ h4, h5,
            BC.SubtypeM.trans h6 (tyErase_shared hD hτ h4), h7, h8,
            BC.Compat.trans h9 (.mutBorrow rfl rfl (BC.Compat.reflOld rfl)
              (tyErase_compat hD hτ h4)), h10⟩
  | @cyclicMutBorrow A ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ_c' w hτ hc =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwf
      exact ⟨BC.Compat.trans h1 (tyErase_compat hD hτ h6), h2, .trans h3 hc, h4, h5,
        tyErase_wf hD hτ h6, h7, BC.SubtypeM.trans h8 (tyErase_shared hD hτ h6), h9⟩
  | @pinnedMutBorrow A ℓ α₀ β τ_p_0 τ_p τ_c τ_c' w hτ hc =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hwf
      exact ⟨h1, BC.Compat.trans h2 (tyErase_compat hD hτ h6), .trans h3 hc, h4, h5,
        tyErase_wf hD hτ h6, h7⟩
  | @activatedResBorrow A α β τ_p τ_p' τ_f w hτ hrb hb =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, -⟩ := hwf
      obtain ⟨c1, c2, c3, c4, c5⟩ := BC.Ty.WellFormed.resBorrow_iff.mp h1
      exact ⟨BC.Ty.WellFormed.resBorrow_iff.mpr ⟨BC.Compat.trans
          (BC.Compat.symm (tyErase_compat hD hτ c2)) c1, tyErase_wf hD hτ c2, c3, c4, c5⟩,
        h2, hb⟩
  | @activatedResLoan A α β τ_p τ_c τ_c' τ_f τ_f' w hc hf hrl hd hl =>
      intro hwf _
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨h1, h2, h3, -⟩ := hwf
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := BC.Ty.WellFormed.resLoan_iff.mp h2
      exact ⟨h1, BC.Ty.WellFormed.resLoan_iff.mpr ⟨BC.Compat.trans c1 (tyErase_compat hD hc c4),
          BC.Compat.trans c2 (tyErase_compat hD hf c5), c3, tyErase_wf hD hc c4,
          tyErase_wf hD hf c5, c6, c7⟩, h3, hl⟩
  | @tuple A vs vs' hlen hv ih =>
      intro hwf hHL
      have hHLi : ∀ i (hi : i < vs.length), vs[i].HiddenLive Γ := fun i hi η hη =>
        hHL η (by simp only [Value.hidden]; exact Values.hidden_mem_m123D hi hη)
      simp only [Value.WellFormed] at hwf ⊢
      exact Values.wf_of_get_m123D fun i hi =>
        ih i (by omega) (hwf.get i (by omega)) (hHLi i (by omega))
  | @cons A T n τs vs vs' ζ φ hlen hv ih =>
      intro hwf hHL
      have hHLi : ∀ i (hi : i < vs.length), vs[i].HiddenLive Γ := fun i hi η hη =>
        hHL η (by simp only [Value.hidden, List.nil_append]; exact Values.hidden_mem_m123D hi hη)
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨T_d, hT, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := hwf
      obtain ⟨-, rfl, rfl⟩ := h5 trivial
      refine ⟨T_d, hT, h1, h2, h3, h4, (by simp), h6, (by rw [← hlen]; exact h7),
        fun k hk hk' => ?_, (fun h => by cases h), Values.wf_of_get_m123D fun i hi =>
          ih i (by omega) (h10.get i (by omega)) (hHLi i (by omega)), h11⟩
      exact BC.Compat.trans (BC.Compat.symm ((hv k (by omega)).compat hD (h10.get k (by omega))))
        (h8 k (by omega) hk')
  | @unfold A T n hh τs vs vs' ζ φ hlen hT hv _ ih =>
      intro hwf hHL
      have hHLi : ∀ i (hi : i < vs.length), vs[i].HiddenLive Γ := fun i hi η hη =>
        hHL η (by simp only [Value.hidden, List.nil_append]; exact Values.hidden_mem_m123D hi hη)
      simp only [Value.WellFormed] at hwf ⊢
      obtain ⟨T_d, hT, -, -, h3, h4, -, -, h7, h8, -, h10, h11⟩ := hwf
      refine ⟨T_d, hT, (by simp), (by simp), h3, h4, (by simp), (fun h => by cases h),
        (by rw [BC.TypeDecl.length_fieldTypesExists] at h7 ⊢; omega),
        fun k hk hk' => ?_, (fun h => by cases h), Values.wf_of_get_m123D fun i hi =>
          ih i (by omega) (h10.get i (by omega)) (hHLi i (by omega)), h11⟩
      have hk₀ : k < vs.length := by omega
      have hkf := h8 k hk₀ (by rw [BC.TypeDecl.length_fieldTypesExists] at h7 hk' ⊢; omega)
      exact BC.Compat.trans (BC.Compat.symm ((hv k hk₀).compat hD (h10.get k hk₀)))
        (BC.Compat.trans hkf (BC.TypeDecl.fieldTypesExists_compat hD hT h3.symm
          (fun τ hτ => (h11 τ hτ).toLayout) k _ hk'))

end Value.VGE_m123D

end BorrowCheck.LLBCA

end
