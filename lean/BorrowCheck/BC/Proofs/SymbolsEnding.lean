module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.BC

theorem Value.EndLifetimes.substSymbols {D : DeclCtx} {Γ : LftCtx}
    {v w : Value} (h : EndLifetimes D Γ v w) (ρ : SymbolId → SymbolId) :
    EndLifetimes D Γ (v.substSymbols ρ) (w.substSymbols ρ) := by
  induction h with
  | lit hv hw =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .lit rfl rfl
  | var hv hw =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .var rfl rfl
  | symbolic hv hw =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .symbolic rfl rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hv hw hfr hΓ' hlen hlen' _ hcl _ hcl₀ hC
      ihs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .fnPtr (τs'' := τs''.map (Value.substSymbols ρ)) (τ''₀ := τ''₀.substSymbols ρ) rfl rfl ?_ hΓ'
        (by simpa only [List.length_map] using hlen)
        (by simpa only [List.length_map] using hlen') ?_ ?_ ?_ ?_ hC
      · have he : Value.fnPtr n C (τs.map (Value.substSymbols ρ)) (τ₀.substSymbols ρ) =
            (Value.fnPtr n C τs τ₀).substSymbols ρ := by simp only [Value.substSymbols]
        rw [he, Value.allLifetimes_substSymbols]
        exact hfr
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_map, Value.substSymbols_openBody] using ihs k hk'
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        simp only [List.getElem_map, hcl k hk', Value.substSymbols_closeBody]
      · simpa only [Value.substSymbols_openBody] using ih
      · rw [hcl₀, Value.substSymbols_closeBody]
  | @adt _ _ _ _ _ _ τs τs' hv hw hlenα hα hlen hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .adt rfl rfl hlenα hα (by simpa only [List.length_map] using hlen) ?_
      intro j hj
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_map] using ih j hj'
  | cons hv hw hlenτ hc hlenυ hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .cons rfl rfl hlenτ hc
        (by simpa only [List.length_map] using hlenυ) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrowDead hv hw hd hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .mutBorrowDead rfl rfl hd ihp ihc
  | mutBorrowLive hv hw hl hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .mutBorrowLive rfl rfl hl ihp ihc
  | shrBorrowDead hv hw hd hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .shrBorrowDead rfl rfl hd ih
  | shrBorrowLive hv hw hl hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .shrBorrowLive rfl rfl hl ih
  | mutLoanDead hv hw hd hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .mutLoanDead rfl rfl hd ih
  | mutLoanLive hv hw hl hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .mutLoanLive rfl rfl hl ih
  | shrLoanDead hv hw hd hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .shrLoanDead rfl rfl hd ih
  | shrLoanLive hv hw hl hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .shrLoanLive rfl rfl hl ih
  | resBorrow hv hw ha hb hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .resBorrow rfl rfl ha hb ihp ihf
  | resLoan hv hw ha hb hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .resLoan rfl rfl ha hb ihp ihc ihf
  | box hv hw hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .box rfl rfl ih
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .bot rfl rfl hc
  | ifThenElse hv hw ht hf iht ihf =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .ifThenElse rfl rfl iht ihf

theorem Env.EndLifetimes.substSymbols {D : DeclCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EndLifetimes D Γ Ω Ω') (ρ : SymbolId → SymbolId) :
    EndLifetimes D Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold EndLifetimes Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.substSymbols ρ⟩ ih

private theorem endableAll_map {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} (ρ : SymbolId → SymbolId)
    (ih : ∀ v ∈ vs, v.Endable D Δ Γ → (v.substSymbols ρ).Endable D Δ Γ)
    (h : Values.EndableAll D Δ Γ vs) :
    Values.EndableAll D Δ Γ (vs.map (Value.substSymbols ρ)) := by
  induction vs with
  | nil => trivial
  | cons v vs iht =>
      exact ⟨ih v (List.mem_cons_self ..) h.1,
        iht (fun w hw => ih w (List.mem_cons_of_mem _ hw)) h.2⟩

private theorem endableSel_map {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {bs : List Bool} (ρ : SymbolId → SymbolId)
    (ih : ∀ v ∈ vs, v.Endable D Δ Γ → (v.substSymbols ρ).Endable D Δ Γ)
    (h : Values.EndableSel D Δ Γ vs bs) :
    Values.EndableSel D Δ Γ (vs.map (Value.substSymbols ρ)) bs := by
  induction vs generalizing bs with
  | nil => trivial
  | cons v vs iht =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => ih v (List.mem_cons_self ..) (h.1 hb),
            iht (fun w hw => ih w (List.mem_cons_of_mem _ hw)) h.2⟩

theorem Value.Endable.substSymbolsRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} (h : v.Endable D Δ Γ) (hD : D.WellFormed)
    (hw : v.WellFormedL D Δ) (hc : v.LCv []) (ρ : SymbolId → SymbolId) :
    (v.substSymbols ρ).Endable D Δ Γ := by
  induction v using Value.induct with
  | lit | var | symbolic | bot | shrBorrow | fnPtr =>
      simp only [Value.substSymbols, Value.Endable]
  | tuple vs ih =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.tuple_iff] at hw
      simp only [Value.LCv, Values.LCv_iff] at hc
      exact endableAll_map ρ (fun v hv he => ih v hv he (hw v hv) (hc v hv)) h
  | mutBorrow α p c ihp ihc =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.LCv] at hc
      exact ⟨fun hd => (h.1 hd).substSymbols_of_compatRec hD
        (fun hw => hw.compat_substSymbols ρ) hw.2.2 hc.2.2 hc.2.1, ihc h.2 hw.2.2 hc.2.2⟩
  | mutLoan α v ih =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.LCv] at hc
      exact ih h hw hc.2
  | shrLoan α v ih =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.LCv] at hc
      exact ih h hw hc.2
  | box v ih =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.LCv] at hc
      exact ih h hw hc
  | resBorrow α p β f ihp ihf =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.LCv] at hc
      exact ⟨ihp h.1 hw.2.1 hc.2.1, fun hd => (h.2 hd).substSymbols_of_compatRec hD
        (fun hw => hw.compat_substSymbols ρ) hw.2.1 hc.2.1 hc.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.LCv] at hc
      refine ⟨ihc h.1 hw.2.2.2.1 hc.2.2.1, ihf h.2.1 hw.2.2.2.2 hc.2.2.2.2, ?_⟩
      intro hd
      have hwm : (Value.mutBorrow α p c).WellFormedL D Δ :=
        Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
      have hcm : (Value.mutBorrow α p c).LCv [] := by
        simp only [Value.LCv]
        exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
      have hf := Forgettable.of_subtypeRecV (inside := false) hD hwm hcm (h.2.2 hd) (.bot rfl)
      have hf' := hf.substSymbols_of_compatRec hD (fun hw => hw.compat_substSymbols ρ) hwm hcm
      simp only [Value.substSymbols] at hf'
      exact .bot rfl rfl hf' (.refl rfl)
  | adt T αs vs ih =>
      simp only [Value.substSymbols, Value.Endable]
      obtain ⟨T_d, hT, he⟩ := h
      refine ⟨T_d, hT, ?_⟩
      by_cases hp : AdtLftPending Γ αs
      · simp only [if_pos hp] at he ⊢
        simpa only [Value.substSymbols] using
          he.substSymbols_of_compatRec hD (fun hw => hw.compat_substSymbols ρ) hw hc
      · simp only [if_neg hp] at he ⊢
        exact endableSel_map ρ
          (fun v hv he => ih v hv he ((Value.WellFormedL.adt_iff.mp hw).2 v hv)
            (Values.LCv_iff.mp hc.2 v hv)) he
  | cons T n ts vs iht ihv =>
      simp only [Value.substSymbols, Value.Endable]
      exact endableAll_map ρ
        (fun v hv he => ihv v hv he ((Value.WellFormedL.cons_iff.mp hw).2.2 v hv)
          (Values.LCv_iff.mp hc v hv)) h
  | ifThenElse s t f iht ihf =>
      simp only [Value.substSymbols, Value.Endable]
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.LCv] at hc
      exact ⟨iht h.1 hw.2.1 hc.1, ihf h.2 hw.2.2 hc.2⟩

theorem Value.Endable.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} (h : v.Endable D Δ Γ) (hD : D.WellFormed)
    (hw : v.WellFormed D Δ) (ρ : SymbolId → SymbolId) :
    (v.substSymbols ρ).Endable D Δ Γ :=
  h.substSymbolsRec hD hw.toL (Value.ClosedIn.toLCv hw.closed) ρ

theorem Endable.substSymbolsRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Endable D Δ Γ Ω) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ) (hc : ∀ p ∈ Ω.bindings, p.2.LCv [])
    (ρ : SymbolId → SymbolId) :
    Endable D Δ Γ (Ω.substSymbols ρ) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).substSymbolsRec hD (hw q hq) (hc q hq) ρ

theorem Endable.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Endable D Δ Γ Ω) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (ρ : SymbolId → SymbolId) :
    Endable D Δ Γ (Ω.substSymbols ρ) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).substSymbols hD (hw q hq) ρ

end BorrowCheck.BC
