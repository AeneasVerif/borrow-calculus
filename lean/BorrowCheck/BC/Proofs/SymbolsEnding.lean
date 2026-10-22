module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.BC

theorem Value.EndLifetimes.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : EndLifetimes D Δ Γ v w) (ρ : SymbolId → SymbolId) :
    EndLifetimes D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ) := by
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
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hv hw hfr hΓ' hlen hlen' _ hcl _ hcl₀ hclC hC
      ihs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .fnPtr (τs'' := τs''.map (Value.substSymbols ρ)) (τ''₀ := τ''₀.substSymbols ρ) rfl rfl ?_ hΓ'
        (by simpa only [List.length_map] using hlen)
        (by simpa only [List.length_map] using hlen') ?_ ?_ ?_ ?_ hclC hC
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
  | cons hv hw hlenτ hc hwT hlenυ hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .cons rfl rfl hlenτ hc hwT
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
  | bot hv hw hc hwT =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .bot rfl rfl hc hwT
  | ifThenElse hv hw ht hf iht ihf =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .ifThenElse rfl rfl iht ihf

theorem Env.EndLifetimes.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EndLifetimes D Δ Γ Ω Ω') (ρ : SymbolId → SymbolId) :
    EndLifetimes D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold EndLifetimes Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.substSymbols ρ⟩ ih

theorem Value.Endable.substSymbolsRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} (h : v.Endable D Δ Γ) (hD : D.WellFormed)
    (hw : v.WellFormedL D Δ) (hc : v.Closed) (hcs : v.WellFormedCS D Δ)
    (ρ : SymbolId → SymbolId) :
    (v.substSymbols ρ).Endable D Δ Γ := by
  have hρ : ∀ {Δ : TyVarCtx} {τ : Value}, τ.WellFormedL D Δ → τ.LCv [] →
      Compat D τ (τ.substSymbols ρ) := fun hw hl => hw.compat_substSymbols hl ρ
  induction h with
  | lit hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .lit rfl
  | var hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .var rfl
  | @tuple v τs hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.tuple_iff] at hw
      simp only [Value.WellFormedCS.tuple_iff] at hcs
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.substSymbols]
      refine .tuple rfl fun i hi => ?_
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hi' (hw _ (List.getElem_mem hi')) (hc _ (List.getElem_mem hi'))
          (hcs _ (List.getElem_mem hi'))
  | mutBorrow hv hd hs ih =>
      subst hv
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.WellFormedCS.mutBorrow_iff] at hcs
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .mutBorrow rfl
        (fun hdead => (hd hdead).substSymbols_of_compatRec hD hρ hw.2.2 hc.2.2 hc.2.1)
        (ih hw.2.2 hc.2.2 hcs.2)
  | shrBorrow hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .shrBorrow rfl
  | mutLoan hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      simp only [Value.WellFormedCS.mutLoan_iff] at hcs
      exact .mutLoan rfl (ih hw hc.2 hcs)
  | shrLoan hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      simp only [Value.WellFormedCS.shrLoan_iff] at hcs
      exact .shrLoan rfl (ih hw hc.2 hcs)
  | resBorrow hv hp hd ih =>
      subst hv
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      simp only [Value.WellFormedCS.resBorrow_iff] at hcs
      exact .resBorrow rfl (ih hw.2.1 hc.2.1 hcs.1)
        (fun hdead => (hd hdead).substSymbols_of_compatRec hD hρ hw.2.1 hc.2.1 hc.2.2.2)
  | @resLoan v α β τ_p τ_c τ_f hv hsc hsf hd ihc ihf =>
      subst hv
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedCS.resLoan_iff] at hcs
      simp only [Value.substSymbols]
      refine .resLoan rfl (ihc hw.2.2.2.1 hc.2.2.1 hcs.2.1) (ihf hw.2.2.2.2 hc.2.2.2.2 hcs.2.2) ?_
      intro hdead
      have hwm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
        Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
      have hcm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
        ⟨hc.1, hc.2.1, hc.2.2.1⟩
      have hf := Forgettable.of_subtypeRecV (inside := false) hD hwm hcm (hd hdead) (.bot rfl)
      have hf' := hf.substSymbols_of_compatRec hD hρ hwm hcm
      simp only [Value.substSymbols] at hf'
      have hwf := (hwm.toWF hcm (Value.WellFormedCS.mutBorrow_iff.mpr ⟨hcs.1, hcs.2.1⟩)).substSymbols ρ
      simp only [Value.substSymbols] at hwf
      exact .bot rfl rfl hf' (.refl rfl) hwf
  | box hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      simp only [Value.WellFormedCS.box_iff] at hcs
      exact .box rfl (ih hw hc hcs)
  | bot hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .bot rfl
  | fnPtr hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .fnPtr rfl
  | adtPending hv hd hp hf =>
      subst hv
      simp only [Value.substSymbols]
      exact .adtPending rfl hd hp (by
        simpa only [Value.substSymbols] using hf.substSymbols_of_compatRec hD hρ hw hc)
  | @adt v T T_d αs τs hv hd hnp hsel ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .adt rfl hd hnp fun j hj hfj => ?_
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_map] using
        ih j hj' hfj ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj'))
          (Values.LC_iff.mp hc.2 _ (List.getElem_mem hj'))
          ((Value.WellFormedCS.adt_iff.mp hcs).2 _ (List.getElem_mem hj'))
  | @cons v T n τs υs hv hs ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .cons rfl fun k hk => ?_
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using
        ih k hk' ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk'))
          (Values.LC_iff.mp hc.2 _ (List.getElem_mem hk'))
          ((Value.WellFormedCS.cons_iff.mp hcs).2 _ (List.getElem_mem hk'))
  | symbolic hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .symbolic rfl
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      simp only [Value.WellFormedCS.ifThenElse_iff] at hcs
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1 hcs.1) (ih₁ hw.2.2 hc.2 hcs.2)

theorem Value.Endable.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} (h : v.Endable D Δ Γ) (hD : D.WellFormed)
    (hw : v.WellFormed D Δ) (ρ : SymbolId → SymbolId) :
    (v.substSymbols ρ).Endable D Δ Γ :=
  h.substSymbolsRec hD hw.toL hw.closed hw.toCS ρ

theorem Endable.substSymbolsRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Endable D Δ Γ Ω) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ) (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hcs : ∀ p ∈ Ω.bindings, p.2.WellFormedCS D Δ) (ρ : SymbolId → SymbolId) :
    Endable D Δ Γ (Ω.substSymbols ρ) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).substSymbolsRec hD (hw q hq) (hc q hq) (hcs q hq) ρ

theorem Endable.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Endable D Δ Γ Ω) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (ρ : SymbolId → SymbolId) :
    Endable D Δ Γ (Ω.substSymbols ρ) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).substSymbols hD (hw q hq) ρ

end BorrowCheck.BC
