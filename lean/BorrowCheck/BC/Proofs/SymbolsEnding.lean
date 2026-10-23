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

/-- `v` is a bottom `⊥ y` under a stack of loans. Proof-only. -/
inductive Value.BotUnderLoans (y : Value) : Value → Prop
  | bot : BotUnderLoans y (.bot y)
  | mutLoan {α : Option LftVar} {σ : Value} : BotUnderLoans y σ → BotUnderLoans y (.mutLoan α σ)
  | shrLoan {α : Option LftVar} {σ : Value} : BotUnderLoans y σ → BotUnderLoans y (.shrLoan α σ)
  | resLoan {α β : Option LftVar} {p c f : Value} :
      BotUnderLoans y f → BotUnderLoans y (.resLoan α p c β f)

/-- A subtyping into a bottom `⊥ y` under loans either goes through `Subtype-Bot`, which
    asks `y` to be `well_formed`, or starts from such a bottom. -/
theorem SubtypeM.botUnderLoans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v₀ v₁ y : Value} (h : SubtypeM D Δ Γ Α m v₀ v₁)
    (hy : Value.BotUnderLoans y v₁) :
    y.WellFormed D Δ ∨ Value.BotUnderLoans y v₀ :=
  match h with
  | .refl he => by
      subst he
      exact .inr hy
  | .transRule h₁ h₂ => by
      rcases SubtypeM.botUnderLoans h₂ hy with hw | hb
      · exact .inl hw
      · exact SubtypeM.botUnderLoans h₁ hb
  | .bot _ hv₁ _ _ hwf => by
      subst hv₁
      cases hy with
      | bot => exact .inl hwf
  | .mutLoan hv₀ hv₁ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | mutLoan hσ =>
          rcases ih hσ with hw | hb
          · exact .inl hw
          · exact .inr (.mutLoan hb)
  | .shrLoan hv₀ hv₁ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | shrLoan hσ =>
          rcases ih hσ with hw | hb
          · exact .inl hw
          · exact .inr (.shrLoan hb)
  | .resLoan hv₀ hv₁ _ _ _ _ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | resLoan hσ =>
          rcases ih hσ with hw | hb
          · exact .inl hw
          · exact .inr (.resLoan hb)
  | .resLoanActivate hv₀ hv₁ .. => by
      subst hv₀ hv₁
      cases hy with
      | mutLoan hσ => exact .inr (.resLoan hσ)
  | .resLoanDeadRight hv₀ hv₁ .. => by
      subst hv₀ hv₁
      cases hy with
      | resLoan hσ => exact .inr (.mutLoan hσ)
  | .shrLoanSubsumed hv₀ hv₁ _ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      rcases ih hy with hw | hb
      · exact .inl hw
      · exact .inr (.shrLoan hb)
  | .mutLoanDeadLeft hv₀ hv₁ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      rcases ih hy with hw | hb
      · exact .inl hw
      · exact .inr (.mutLoan hb)
  | .shrLoanDeadLeft hv₀ hv₁ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      rcases ih hy with hw | hb
      · exact .inl hw
      · exact .inr (.shrLoan hb)
  | .mutLoanRight hv₀ hv₁ hs _ => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | mutLoan hσ => exact ih hσ
  | .mutLoanSame hv₀ hv₁ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | mutLoan hσ => exact ih hσ
  | .shrLoanRight hv₀ hv₁ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | shrLoan hσ => exact ih hσ
  | .literalValue _ hv₁ | .mutBorrow _ hv₁ .. | .shrBorrow _ hv₁ .. | .resBorrow _ hv₁ ..
  | .resBorrowActivate _ hv₁ .. | .resBorrowRight _ hv₁ .. | .box _ hv₁ ..
  | .tuple _ hv₁ .. | .adt _ hv₁ .. | .cons _ hv₁ .. | .consAdt _ hv₁ ..
  | .adtStruct _ hv₁ .. | .symbolicElim _ hv₁ | .symbolicSubtype _ hv₁ ..
  | .ifThenElse _ hv₁ .. => by
      subst hv₁
      cases hy
  | .sharedBot _ _ hv₁ _ hwf => by
      subst hv₁
      cases hy with
      | bot => exact .inl hwf
  | .sharedShrLoanLeft _ hv₀ hv₁ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      rcases ih hy with hw | hb
      · exact .inl hw
      · exact .inr (.shrLoan hb)
  | .sharedMutLoanRight _ hv₀ hv₁ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | mutLoan hσ => exact ih hσ
  | .sharedResLoan _ hv₀ hv₁ _ _ _ _ _ hs => by
      have ih := fun hy' => SubtypeM.botUnderLoans (y := y) hs hy'
      subst hv₀ hv₁
      cases hy with
      | resLoan hσ =>
          rcases ih hσ with hw | hb
          · exact .inl hw
          · exact .inr (.resLoan hb)
  | .sharedResLoanActivate _ hv₀ hv₁ .. => by
      subst hv₀ hv₁
      cases hy with
      | mutLoan hσ => exact .inr (.resLoan hσ)
  | .fnPtr _ _ _ _ _ _ hr .. => by
      cases hy with
      | bot => simp only [Value.replaceDead, Value.mapOptLifetimes, reduceCtorEq] at hr
      | mutLoan => simp only [Value.replaceDead, Value.mapOptLifetimes, reduceCtorEq] at hr
      | shrLoan => simp only [Value.replaceDead, Value.mapOptLifetimes, reduceCtorEq] at hr
      | resLoan => simp only [Value.replaceDead, Value.mapOptLifetimes, reduceCtorEq] at hr

/-- A subtyping into a bottom `⊥ y` under loans either goes through `Subtype-Bot`, which
    asks `y` to be `well_formed`, or starts from such a bottom. -/
theorem Subtype.botUnderLoans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ y : Value} (h : Subtype D Δ Γ Α v₀ v₁) (hy : Value.BotUnderLoans y v₁) :
    y.WellFormed D Δ ∨ Value.BotUnderLoans y v₀ :=
  SubtypeM.botUnderLoans h hy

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
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.substSymbols]
      refine .tuple rfl fun i hi => ?_
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hi' (hw _ (List.getElem_mem hi')) (hc _ (List.getElem_mem hi')) (by cs_close)
  | mutBorrow hv hd hs ih =>
      subst hv
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .mutBorrow rfl
        (fun hdead => (hd hdead).substSymbols_of_compatRec hD hρ hw.2.2 hc.2.2 hc.2.1 (by cs_close))
        (ih hw.2.2 hc.2.2 (by cs_close))
  | shrBorrow hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .shrBorrow rfl
  | mutLoan hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .mutLoan rfl (ih hw hc.2 (by cs_close))
  | shrLoan hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .shrLoan rfl (ih hw hc.2 (by cs_close))
  | resBorrow hv hp hd ih =>
      subst hv
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .resBorrow rfl (ih hw.2.1 hc.2.1 (by cs_close))
        (fun hdead => (hd hdead).substSymbols_of_compatRec hD hρ hw.2.1 hc.2.1 hc.2.2.2 (by cs_close))
  | @resLoan v α β τ_p τ_c τ_f hv hsc hsf hd ihc ihf =>
      subst hv
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      refine .resLoan rfl (ihc hw.2.2.2.1 hc.2.2.1 (by cs_close)) (ihf hw.2.2.2.2 hc.2.2.2.2 (by cs_close)) ?_
      intro hdead
      have hwm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
        Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
      have hcm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
        ⟨hc.1, hc.2.1, hc.2.2.1⟩
      have hwfm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormed D Δ :=
        ((hd hdead).botUnderLoans .bot).resolve_right (fun hb => by cases hb)
      have hf := Forgettable.of_subtype (inside := false) hD hwfm (hd hdead) (.bot rfl)
      have hf' := hf.substSymbols_of_compatRec hD hρ hwm hcm hwfm.toCS
      simp only [Value.substSymbols] at hf'
      have hwf := hwfm.substSymbols ρ
      simp only [Value.substSymbols] at hwf
      exact .bot rfl rfl hf' (.refl rfl) hwf
  | box hv hs ih =>
      subst hv
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .box rfl (ih hw hc (by cs_close))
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
        simpa only [Value.substSymbols] using hf.substSymbols_of_compatRec hD hρ hw hc hcs)
  | @adt v T T_d αs τs hv hd hnp hsel ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .adt rfl hd hnp fun j hj hfj => ?_
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_map] using
        ih j hj' hfj ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj'))
          (Values.LC_iff.mp hc.2 _ (List.getElem_mem hj')) (by cs_close)
  | @cons v T n τs υs hv hs ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .cons rfl fun k hk => ?_
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using
        ih k hk' ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk'))
          (Values.LC_iff.mp hc.2 _ (List.getElem_mem hk')) (by cs_close)
  | symbolic hv =>
      subst hv
      simp only [Value.substSymbols]
      exact .symbolic rfl
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substSymbols]
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1 (by cs_close)) (ih₁ hw.2.2 hc.2 (by cs_close))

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
