module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.BC


/-! ### Endability of lists of type arguments -/

theorem Values.EndableAll.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ) :
    Values.EndableAll D Δ Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

private theorem Values.EndableAll.mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value}
    (h : Values.EndableAll D Δ Γ τs) :
    ∀ τ ∈ τs, τ.Endable D Δ Γ := by
  induction τs with
  | nil => intro τ hτ; simp at hτ
  | cons σ τs ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 τ hmem

theorem Values.EndableAll.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value}
    (h : Values.EndableAll D Δ Γ τs)
    (i : Nat) (hi : i < τs.length) :
    τs[i].Endable D Δ Γ :=
  h.mem _ (List.getElem_mem hi)

theorem Values.EndableSel.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ) :
    Values.EndableSel D Δ Γ τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun _ => h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

/-- The selected entries of an `EndableSel` list, by index. -/
theorem Values.EndableSel.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} {bs : List Bool}
    (h : Values.EndableSel D Δ Γ τs bs)
    (i : Nat) (hi : i < τs.length) (hb : bs[i]? = some true) :
    τs[i].Endable D Δ Γ := by
  induction τs generalizing bs i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
              exact h.1 hb
          | succ i =>
              simp only [List.getElem?_cons_succ] at hb
              exact ih h.2 i (by simpa using hi) hb

/-! ### Composing ADT rules with the lifetime-ending judgements

The delicate point for the results below is that `Subtype-Cons-Adt` and
`SharedSubtype-Cons-Adt` compare the field values against the *instantiated
declared* field types
`subst({T_d.lifetimes[i] ↦ α'?_i, T_d.typeVars[j] ↦ τ'_j}, T_d.C_n.fields)`,
which come from `𝒟` and are unrelated to the size of either compared value, and
that transporting those premises along `End-Adt`/`StrongEnd-Adt` (which rewrite
the lifetime arguments through `endLftArgs`) needs the soundness of the declared
variances (`WfVariance`, doc/BC/14-adt.typ). See the header of
`BC/Proofs/Subtyping.lean`.

`Value.EndLifetimes.refl_of_noLifetime` avoids both: `noLifetimeFor` lists an
ADT's lifetime arguments, so on a value it holds of, `endLftArgs` is the
identity (`endLftArgs_eq_self`) and no variance reasoning is needed. -/

/-- An endpoint of a constraint of `C` whose free lifetimes are all live is
    kept by ending. -/
private theorem endLifetime_eq_self_of_mem_lifetimes {Γ : LftCtx}
    {C : List LftVarConstraint} (hlive : ∀ α ∈ LftVarConstraint.lifetimes C, LftLive Γ α)
    {γ : Option LftVar} (hγ : ∀ α ∈ LftVar.freeLifetimes γ, α ∈ LftVarConstraint.lifetimes C) :
    LftCtx.endLft Γ γ = γ := by
  rcases γ with _ | ⟨α⟩ | b
  · exact LftCtx.endLft_none Γ
  · exact LftCtx.endLft_eq_self (hlive α (hγ α (by simp [LftVar.freeLifetimes, LftVar.toFree?])))
  · exact LftCtx.endLft_bound Γ b

/-- `end_Γ(C) = C` when the free lifetimes of `C` are live. -/
theorem endConstraints_eq_self {Γ : LftCtx} {C : List LftVarConstraint}
    (hlive : ∀ α ∈ LftVarConstraint.lifetimes C, LftLive Γ α) :
    endConstraints Γ C = C := by
  change C.map (fun c => (⟨LftCtx.endLft Γ c.shorter, LftCtx.endLft Γ c.longer⟩ :
      LftVarConstraint)) = C
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left (fun c hc => ?_)
  rw [endLifetime_eq_self_of_mem_lifetimes hlive
      (fun α hα => LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hα⟩),
    endLifetime_eq_self_of_mem_lifetimes hlive
      (fun α hα => LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hα⟩)]
  rfl

theorem Value.EndLifetimes.refl_of_noLifetime
    {Γ : LftCtx} :
    ∀ {τ : Value}, τ.noLifetimeFor Γ →
      τ.EndLifetimes D Γ τ := by
  intro τ hnone
  induction τ using Value.induct_open generalizing Γ with
  | lit l => exact .lit rfl rfl
  | symbolic s l => exact .symbolic rfl rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.noLifetimeFor] at hnone
      exact .ifThenElse rfl rfl (ih₀ hnone.1) (ih₁ hnone.2)
  | var name => exact .var rfl rfl
  | tuple τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      exact .tuple rfl rfl rfl (fun i hi =>
        ihs τs[i] (List.getElem_mem hi)
          (hnone τs[i] (List.getElem_mem hi)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none =>
          exact .mutBorrowDead rfl rfl .empty (ihp hnone.2.1) (ihc hnone.2.2)
      | some α =>
          exact .mutBorrowLive rfl rfl hnone.1.liveNonempty (ihp hnone.2.1) (ihc hnone.2.2)
  | shrBorrow α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .shrBorrowDead rfl rfl .empty (ih hnone.2)
      | some α => exact .shrBorrowLive rfl rfl hnone.1.liveNonempty (ih hnone.2)
  | mutLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .mutLoanDead rfl rfl .empty (ih hnone.2)
      | some α => exact .mutLoanLive rfl rfl hnone.1.liveNonempty (ih hnone.2)
  | shrLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      cases α with
      | none => exact .shrLoanDead rfl rfl .empty (ih hnone.2)
      | some α => exact .shrLoanLive rfl rfl hnone.1.liveNonempty (ih hnone.2)
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.noLifetimeFor] at hnone
      exact .resLoan rfl rfl (LftCtx.endLft_eq_self hnone.1).symm
        (LftCtx.endLft_eq_self hnone.2.1).symm
        (ihp hnone.2.2.1) (ihc hnone.2.2.2.1) (ihf hnone.2.2.2.2)
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.noLifetimeFor] at hnone
      exact .resBorrow rfl rfl (LftCtx.endLft_eq_self hnone.1).symm
        (LftCtx.endLft_eq_self hnone.2.1).symm
        (ihp hnone.2.2.1) (ihf hnone.2.2.2)
  | box τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      exact .box rfl rfl (ih hnone)
  | adt T αs τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      exact .adt rfl rfl rfl
        (fun i hi => (LftCtx.endLft_eq_self (hnone.1 _ (List.getElem_mem hi))).symm) rfl
        (fun j hj => ihs τs[j] (List.getElem_mem hj) (hnone.2 τs[j] (List.getElem_mem hj)))
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.noLifetimeFor] at hnone
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) rfl
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hnone υs[k] (List.getElem_mem hk)))
  | bot τ => exact .bot rfl rfl (Compat.refl rfl)
  | fnPtr n C τs τ _ _ ihop =>
      rw [Value.noLifetimeFor] at hnone
      obtain ⟨βs, hfr, hC, hτs, hτ⟩ := hnone
      have hnd := hfr.2.1
      have hβ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ).allLifetimes := fun β hβ =>
        hfr.not_mem_right hβ
      obtain ⟨hCl, hτsl, hτl⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ)
      refine .fnPtr (τs'' := τs.map (·.openBody (βs.map some))) rfl rfl hfr rfl (by simp) rfl
        (fun k hk => ?_) (fun k hk => ?_) ((ihop 0 (βs.map some)).2 hτ)
        (Value.closeBody_openBody hnd fun β hβ' h' => hβ β hβ' (hτl β h')).symm ?_
      · rw [List.getElem_map]
        exact (ihop 0 (βs.map some)).1 _ (List.getElem_mem hk) (hτs _ (List.getElem_mem hk))
      · simp only [List.getElem_map]
        exact (Value.closeBody_openBody hnd fun β hβ' h' =>
          hβ β hβ' (hτsl _ (List.getElem_mem hk) β h')).symm
      · rw [endConstraints_eq_self, LftVarConstraint.closeBody_openBody hnd
          fun β hβ' h' => hβ β hβ' (hCl β h')]
        intro α hα
        obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
        rcases hm with hm | hm
        · have := (hC c hc).1
          rw [LftVar.mem_freeLifetimes.mp hm] at this
          exact this
        · have := (hC c hc).2
          rw [LftVar.mem_freeLifetimes.mp hm] at this
          exact this

/-- The free lifetimes of ended constraints are live. -/
theorem endConstraints_live {Γ : LftCtx} {C : List LftVarConstraint} :
    ∀ α ∈ LftVarConstraint.lifetimes (endConstraints Γ C), LftLive Γ α := by
  have hend : ∀ (γ : Option LftVar) (α : Lifetime),
      α ∈ LftVar.freeLifetimes (LftCtx.endLft Γ γ) → LftLive Γ α := by
    intro γ α hα
    rcases γ with _ | ⟨γ⟩ | b
    · rw [LftCtx.endLft_none] at hα
      simp [LftVar.freeLifetimes, LftVar.toFree?] at hα
    swap
    · rw [LftCtx.endLft_bound] at hα
      simp [LftVar.freeLifetimes, LftVar.toFree?] at hα
    have hv := LftCtx.endLft_valid Γ (some (.free γ)) trivial
    rcases hγ : LftCtx.endLft Γ (some (.free γ)) with _ | ⟨β⟩ | b
    · simp [hγ, LftVar.freeLifetimes, LftVar.toFree?] at hα
    · rw [hγ] at hα hv
      simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at hα
      subst hα
      exact hv
    · simp [hγ, LftVar.freeLifetimes, LftVar.toFree?] at hα
  intro α hα
  obtain ⟨c, hc, hmem⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  rcases hmem with hmem | hmem
  · exact hend _ α hmem
  · exact hend _ α hmem

/-- Ending lifetimes makes every lifetime outside the layout annotations valid,
    and keeps the value closed outside its layout annotations. -/
private theorem Value.EndLifetimes.noLifetimeFor_closed
    {Γ : LftCtx} :
    ∀ {τ τ' : Value}, τ.EndLifetimes D Γ τ' → τ.eraseLayout.ClosedIn [] →
      τ'.noLifetimeFor Γ ∧ τ'.eraseLayout.ClosedIn [] := by
  intro τ τ' hend hlc
  induction hend with
  | symbolic he he' =>
      subst_vars; simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, and_self]
  | lit he he' =>
      subst_vars; simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, and_self]
  | var he he' =>
      subst_vars; simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, and_self]
  | bot he he' =>
      subst_vars
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, Values.ClosedIn, and_self]
  | ifThenElse he he' _ _ ih₀ ih₁ =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨(ih₀ hlc.1).1, (ih₁ hlc.2).1⟩, (ih₀ hlc.1).2, (ih₁ hlc.2).2⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨LftCtx.endLft_valid _ _ hlc.1, LftCtx.endLft_valid _ _ hlc.2.2.2.1,
        (ihp hlc.2.1).1, (ihc hlc.2.2.1).1, (ihf hlc.2.2.2.2).1⟩,
        LftVar.LC_endLifetime hlc.1, (ihp hlc.2.1).2, (ihc hlc.2.2.1).2,
        LftVar.LC_endLifetime hlc.2.2.2.1, (ihf hlc.2.2.2.2).2⟩
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨LftCtx.endLft_valid _ _ hlc.1, LftCtx.endLft_valid _ _ hlc.2.2.1,
        (ihp hlc.2.1).1, (ihf hlc.2.2.2).1⟩,
        LftVar.LC_endLifetime hlc.1, (ihp hlc.2.1).2, LftVar.LC_endLifetime hlc.2.2.1,
        (ihf hlc.2.2.2).2⟩
  | tuple hτ hτ' hlen _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_map]
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (hlc _ (List.getElem_mem hk))
      refine ⟨fun out hmem => ?_, fun out hmem => ?_⟩
      · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (hk k (by omega)).1
      · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (hk k (by omega)).2
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨trivial, (ihp hlc.2.1).1, (ihc hlc.2.2).1⟩, trivial, (ihp hlc.2.1).2,
        (ihc hlc.2.2).2⟩
  | mutBorrowLive hτ hτ' hnot _ _ ihp ihc =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨LftLiveNonempty.liveOpt hnot, (ihp hlc.2.1).1, (ihc hlc.2.2).1⟩, hlc.1,
        (ihp hlc.2.1).2, (ihc hlc.2.2).2⟩
  | shrBorrowDead hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨trivial, (ih hlc.2).1⟩, trivial, (ih hlc.2).2⟩
  | shrBorrowLive hτ hτ' hnot _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨LftLiveNonempty.liveOpt hnot, (ih hlc.2).1⟩, hlc.1, (ih hlc.2).2⟩
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨trivial, (ih hlc.2).1⟩, trivial, (ih hlc.2).2⟩
  | mutLoanLive hτ hτ' hnot _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨LftLiveNonempty.liveOpt hnot, (ih hlc.2).1⟩, hlc.1, (ih hlc.2).2⟩
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨trivial, (ih hlc.2).1⟩, trivial, (ih hlc.2).2⟩
  | shrLoanLive hτ hτ' hnot _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ⟨⟨LftLiveNonempty.liveOpt hnot, (ih hlc.2).1⟩, hlc.1, (ih hlc.2).2⟩
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn]
      exact ih hlc
  | adt hτ hτ' hlenα hαs hlen _ ih =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_map]
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (hlc.2 _ (List.getElem_mem hk))
      refine ⟨⟨fun α hα => ?_, fun out hmem => ?_⟩, fun α hα => ?_, fun out hmem => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
        rw [hαs i (by omega)]
        exact LftCtx.endLft_valid _ _ (hlc.1 _ (List.getElem_mem _))
      · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (hk k (by omega)).1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
        rw [hαs i (by omega)]
        exact LftVar.LC_endLifetime (hlc.1 _ (List.getElem_mem _))
      · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (hk k (by omega)).2
  | cons hτ hτ' _ _ hlenυ _ ihυ =>
      subst_vars
      simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map] at hlc
      simp only [Value.noLifetimeFor, Value.eraseLayout, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_map, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
      have hk : ∀ k (hk : k < _), _ := fun k hk => ihυ k hk (hlc.2 _ (List.getElem_mem hk))
      refine ⟨fun out hmem => ?_, fun out hmem => ?_⟩
      · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (hk k (by omega)).1
      · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (hk k (by omega)).2
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΓ' hlen hlen' _ hcl _ hcl₀
      hC' ihs ih =>
      subst hτ hτ' hΓ' hcl₀ hC'
      simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map] at hlc
      obtain ⟨hlcC, hlcτs, hlcτ⟩ := hlc
      have hβlen : βs.length = n := hfr.1
      have hβ : (βs.map some).length = n := by simp [hβlen]
      have hsrc : ∀ v : Value, v.eraseLayout.ClosedIn [n] →
          (v.openBody (βs.map some)).eraseLayout.ClosedIn [] := by
        intro v hv
        rw [Value.openBody, Value.eraseLayout_openLft]
        exact Value.LC_openLft hβ _ [] hv
      have hks : ∀ k (hk : k < τs.length),
          τs''[k].noLifetimeFor (Γ.addLives βs) ∧ τs''[k].eraseLayout.ClosedIn [] :=
        fun k hk => ihs k hk (hsrc _ (hlcτs _ (List.getElem_mem hk)))
      have h₀ := ih (hsrc _ hlcτ)
      have hOcl : ∀ c ∈ LftVarConstraint.openBody (βs.map some) C,
          LftVar.ClosedIn [] c.shorter ∧ LftVar.ClosedIn [] c.longer := by
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact ⟨LftVar.LC_openLft (A := []) hβ (hlcC c₀ hc₀).1,
          LftVar.LC_openLft (A := []) hβ (hlcC c₀ hc₀).2⟩
      have hEcl := endConstraints_LC (Γ := Γ.addLives βs) hOcl
      have hopenclose : ∀ X : Value, X.eraseLayout.ClosedIn [] →
          X.noLifetimeFor (Γ.addLives βs) →
          ((X.closeBody βs).openBody (βs.map some)).noLifetimeFor (Γ.addLives βs) := by
        intro X hX hnl
        rw [← Value.noLifetimeFor_eraseLayout_iff, Value.openBody, Value.eraseLayout_openLft,
          Value.closeBody, Value.eraseLayout_closeLft]
        have := Value.openLft_closeLft βs X.eraseLayout [] hX
        simp only [List.length_nil] at this
        rw [this]
        exact (Value.noLifetimeFor_eraseLayout_iff X).mpr hnl
      have hfr' : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n (LftVarConstraint.closeBody βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C)))
          τs' (τ''₀.closeBody βs)).allLifetimes) := by
        refine Fresh.of_forall hβlen hfr.2.1 fun β hβ' hx => ?_
        simp only [Value.allLifetimes, Finset.mem_union] at hx
        rcases hx with hx | (hx | hx) | hx
        · exact hfr.not_mem hβ' (Finset.mem_union_left _ hx)
        · exact LftVarConstraint.not_mem_lifetimes_closeLft hβ' _ hx
        · obtain ⟨v, hv, hxv⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
            (Finset.notMem_empty β)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
          rw [hcl k (by omega)] at hxv
          exact Value.not_mem_allLifetimes_closeLft hβ' _ 0 hxv
        · exact Value.not_mem_allLifetimes_closeLft hβ' _ 0 hx
      refine ⟨?_, ?_⟩
      · rw [Value.noLifetimeFor]
        refine ⟨βs, hfr', ?_, fun τ' hτ' => ?_, hopenclose τ''₀ h₀.2 h₀.1⟩
        · rw [LftVarConstraint.openBody_closeBody βs hEcl]
          intro c hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          exact ⟨LftCtx.endLft_valid _ _ (hOcl c₀ hc₀).1, LftCtx.endLft_valid _ _ (hOcl c₀ hc₀).2⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ'
          rw [hcl k (by omega)]
          exact hopenclose _ (hks k (by omega)).2 (hks k (by omega)).1
      · simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
        refine ⟨?_, fun τ' hτ' => ?_, ?_⟩
        · have := LftVarConstraint.closedIn_closeLft (A := []) βs hEcl
          simp only [List.nil_append, hβlen] at this
          exact this
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ'
          rw [hcl k (by omega), Value.closeBody, Value.eraseLayout_closeLft]
          have := Value.closedIn_closeLft βs _ [] (hks k (by omega)).2
          simp only [List.nil_append, List.length_nil, hβlen] at this
          exact this
        · rw [Value.closeBody, Value.eraseLayout_closeLft]
          have := Value.closedIn_closeLft βs _ [] h₀.2
          simp only [List.nil_append, List.length_nil, hβlen] at this
          exact this

private theorem Value.EndLifetimes.noLifetimeFor_right
    {Γ : LftCtx} :
    ∀ {τ τ' : Value}, τ.EndLifetimes D Γ τ' → τ.Closed →
      τ'.noLifetimeFor Γ := fun hend hlc =>
  (hend.noLifetimeFor_closed (Value.closedIn_eraseLayout _ [] hlc)).1

/-- Variant of `noLifetimeFor_right` assuming validity of the source (in any
    context) instead of its local closure. -/
private theorem Value.EndLifetimes.noLifetimeFor_right_of_valid
    {Γ Γ₀ : LftCtx} :
    ∀ {τ τ' : Value}, τ.EndLifetimes D Γ τ' → τ.AllValidLifetimes Γ₀ →
      τ'.noLifetimeFor Γ := fun hend hv =>
  (hend.noLifetimeFor_closed (Value.AllValidLifetimes.closed_eraseLayout _ hv)).1

private theorem allValid_get {Γ : LftCtx} {τs : List Value}
    (h : Values.AllValidLifetimes Γ τs) {τ : Value} (hτ : τ ∈ τs) :
    τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp at hτ
  | cons υ υs ih =>
      simp only [Values.AllValidLifetimes] at h
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h.1
      · exact ih h.2 hτ

private theorem allValid_list_of_forall {Γ : LftCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ) :
    Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => simp only [Values.AllValidLifetimes]
  | cons τ τs ih =>
      simp only [Values.AllValidLifetimes]
      exact ⟨h τ (by simp), ih (fun υ hυ => h υ (by simp [hυ]))⟩

private theorem liveOpt_mono {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α)
    {α : Option LftVar} (h : LftLiveOpt Γ α) :
    LftLiveOpt Γ' α := by
  rcases α with _ | ⟨α⟩ | b
  · trivial
  · exact hmap α h
  · exact h

private theorem allValid_of_noLifetime_mono {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Value} (h : τ.noLifetimeFor Γ) :
    τ.AllValidLifetimes Γ' := by
  revert Γ Γ'
  refine Value.induct_open (motive := fun τ => ∀ {Γ Γ' : LftCtx},
      (∀ α, LftLive Γ α → LftLive Γ' α) → τ.noLifetimeFor Γ → τ.AllValidLifetimes Γ')
    ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit => intros; simp only [Value.AllValidLifetimes]
  case var => intros; simp only [Value.AllValidLifetimes]
  case symbolic => intros; simp only [Value.AllValidLifetimes]
  case bot => intros; simp only [Value.AllValidLifetimes]
  case resLoan =>
      intro _ _ _ _ _ ihp ihc ihf Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, liveOpt_mono hmap h.2.1,
        ihp hmap h.2.2.1, ihc hmap h.2.2.2.1, ihf hmap h.2.2.2.2⟩
  case resBorrow =>
      intro _ _ _ _ ihp ihf Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, liveOpt_mono hmap h.2.1,
        ihp hmap h.2.2.1, ihf hmap h.2.2.2⟩
  case ifThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ hmap h.1, ih₁ hmap h.2⟩
  case tuple =>
      intro τs ih Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact allValid_list_of_forall (fun τ hτ => ih τ hτ hmap (h τ hτ))
  case mutBorrow =>
      intro α τ_p τ_c ihp ihc Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ihp hmap h.2.1, ihc hmap h.2.2⟩
  case shrBorrow =>
      intro α τ ih Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ih hmap h.2⟩
  case mutLoan =>
      intro α τ ih Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ih hmap h.2⟩
  case shrLoan =>
      intro α τ ih Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨liveOpt_mono hmap h.1, ih hmap h.2⟩
  case box =>
      intro τ ih Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ih hmap h
  case adt =>
      intro T αs τs ih Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact ⟨fun α hα => liveOpt_mono hmap (h.1 α hα),
        allValid_list_of_forall (fun τ hτ => ih τ hτ hmap (h.2 τ hτ))⟩
  case cons =>
      intro T n τs υs _ ihυ Γ Γ' hmap h
      simp only [Value.noLifetimeFor, Value.AllValidLifetimes] at h ⊢
      exact allValid_list_of_forall (fun υ hυ => ihυ υ hυ hmap (h υ hυ))
  case fnPtr =>
      intro n C τs τ _ _ ihop Γ Γ' hmap h
      obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Γ'.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) n
      obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
      have hmap' : ∀ α, LftLive (Γ.addLives βs) α → LftLive (Γ'.addLives βs) α := by
        intro α hα
        rcases LftLive.addLives_iff.mp hα with hα | hα
        · exact LftLive.addLives_iff.mpr (Or.inl (hmap α hα))
        · exact LftLive.addLives_iff.mpr (Or.inr hα)
      rw [Value.AllValidLifetimes]
      refine ⟨βs, hfr.mono Finset.subset_union_right,
        fun c hc => ⟨liveOpt_mono hmap' (hC c hc).1, liveOpt_mono hmap' (hC c hc).2⟩, ?_,
        (ihop 0 (βs.map some)).2 hmap' hτ⟩
      refine allValid_list_of_forall fun x hx => ?_
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact (ihop 0 (βs.map some)).1 τ' hτ' hmap' (hτs τ' hτ')

theorem Value.noLifetimeFor.allValid {Γ : LftCtx} {τ : Value}
    (h : τ.noLifetimeFor Γ) : τ.AllValidLifetimes Γ :=
  allValid_of_noLifetime_mono (fun _ ha => ha) h

/-- Ending normalizes every non-layout lifetime, even in an arbitrary
    previously nonlive binder annotation. No source validity is required, only
    that the bound lifetimes of the source refer to enclosing binders. -/
theorem Value.EndLifetimes.allValid_right {Γ : LftCtx} {τ τ' : Value}
    (h : τ.EndLifetimes D Γ τ') (hlc : τ.Closed) : τ'.AllValidLifetimes Γ :=
  (h.noLifetimeFor_right hlc).allValid

/-- Ending makes every lifetime valid, provided the source was valid in some
    context (which closes its inspected bound lifetimes). -/
theorem Value.EndLifetimes.allValid_right_of_valid {Γ Γ₀ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') (hv : τ.AllValidLifetimes Γ₀) :
    τ'.AllValidLifetimes Γ :=
  (h.noLifetimeFor_right_of_valid hv).allValid

theorem Value.EndLifetimes.allValid_mono {Γ Γ' : LftCtx} {τ τ' : Value}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) (h : τ.EndLifetimes D Γ τ') (hlc : τ.Closed) :
    τ'.AllValidLifetimes Γ' :=
  allValid_of_noLifetime_mono hmap (h.noLifetimeFor_right hlc)

theorem Value.EndLifetimes.shape {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    τ'.shape = τ.shape := by
  induction h with
  | symbolic he he' => subst_vars; rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst_vars
      simpa only [Value.shape] using ih₀
  | resLoan hτ hτ' _ _ _ _ _ _ ihc _ =>
      subst hτ; subst hτ'
      simpa only [Value.shape] using ihc
  | resBorrow hτ hτ' _ _ _ _ ihp ihf =>
      subst hτ; subst hτ'
      simp only [Value.shape, ihp, ihf]
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi')
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ _ ih
  | shrBorrowLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | mutLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | shrLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | adt hτ hτ' _ _ hlen _ ih =>
      subst_vars
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj')
  | cons hτ hτ' hlenτ hcompat _ _ _ =>
      subst_vars
      -- `Value.shape` sends a constructor application to the shape of its ADT
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompat j (by simpa using hj')).toShape.symm
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' hc =>
      subst_vars
      simpa only [Value.shape] using hc.toShape.symm
  | fnPtr hτ hτ' _ _ _ hlen' _ hcl _ hcl₀ _ ihs ih =>
      subst_vars
      simp only [Value.shape, Shape.fnPtr.injEq]
      refine ⟨List.ext_getElem (by simpa using hlen'.symm) fun k hk hk' => ?_, ?_⟩
      · simp only [List.getElem_map]
        rw [hcl k (by simpa using hk'), Value.shape_closeBody, ihs k (by simpa using hk'),
          Value.shape_openBody]
      · rw [Value.shape_closeBody, ih, Value.shape_openBody]

private theorem LftLiveOpt.not_dead_some {Γ : LftCtx} {α : LftVar}
    (h : LftLiveOpt Γ (some α)) : ¬ LftDead Γ (some α) := by
  rcases α with α | b
  · exact fun hd => hd.not_live h
  · exact h.elim

/-- Optional validity preserves the field, including the legal empty field. -/
theorem Value.EndLifetimes.mutBorrow_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ_p τ_c τ'_p τ'_c : Value}
    (hα : LftLiveOpt Γ α) (hp : τ_p.EndLifetimes D Γ τ'_p)
    (hc : τ_c.EndLifetimes D Γ τ'_c) :
    (Value.mutBorrow α τ_p τ_c).EndLifetimes D Γ (.mutBorrow α τ'_p τ'_c) := by
  cases α with
  | none => exact .mutBorrowDead rfl rfl .empty hp hc
  | some α =>
    cases α with
    | free a => exact .mutBorrowLive rfl rfl hα hp hc
    | bound b => exact hα.elim

theorem Value.EndLifetimes.shrBorrow_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ τ' : Value}
    (hα : LftLiveOpt Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Value.shrBorrow α τ).EndLifetimes D Γ (.shrBorrow α τ') := by
  cases α with
  | none => exact .shrBorrowDead rfl rfl .empty h
  | some α =>
    cases α with
    | free a => exact .shrBorrowLive rfl rfl hα h
    | bound b => exact hα.elim

theorem Value.EndLifetimes.mutLoan_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ τ' : Value}
    (hα : LftLiveOpt Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Value.mutLoan α τ).EndLifetimes D Γ (.mutLoan α τ') := by
  cases α with
  | none => exact .mutLoanDead rfl rfl .empty h
  | some α =>
    cases α with
    | free a => exact .mutLoanLive rfl rfl hα h
    | bound b => exact hα.elim

theorem Value.EndLifetimes.shrLoan_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ τ' : Value}
    (hα : LftLiveOpt Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Value.shrLoan α τ).EndLifetimes D Γ (.shrLoan α τ') := by
  cases α with
  | none => exact .shrLoanDead rfl rfl .empty h
  | some α =>
    cases α with
    | free a => exact .shrLoanLive rfl rfl hα h
    | bound b => exact hα.elim

/-- **Ending is deterministic up to compatibility.**

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal; but ending
    preserves the memory layout (`Value.EndLifetimes.shape`), so they are always
    compatible. -/
theorem Value.EndLifetimes.mutBorrow_inv {Γ : LftCtx}
    {α : Option LftVar} {τ_p τ_c out : Value}
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes D Γ out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (LftCtx.endLft Γ α) τ'_p τ'_c ∧
      τ_p.EndLifetimes D Γ τ'_p ∧
      τ_c.EndLifetimes D Γ τ'_c := by
  cases h with
  | mutBorrowDead hτ hτ' hmem hp hc =>
      injection hτ
      subst_vars
      exact ⟨_, _, by simp [LftCtx.endLft, hmem], hp, hc⟩
  | mutBorrowLive hτ hτ' hnot hp hc =>
      injection hτ
      subst_vars
      exact ⟨_, _, by simp [LftCtx.endLft, LftLiveNonempty.not_dead hnot], hp, hc⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.lit_inv {Γ : LftCtx}
    {l : Literal.Ty} {out : Value}
    (h : (Value.lit l).EndLifetimes D Γ out) :
    out = .lit l := by
  cases h with
  | lit hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.var_inv {Γ : LftCtx}
    {name : String} {out : Value}
    (h : (Value.var name).EndLifetimes D Γ out) :
    out = .var name := by
  cases h with
  | var hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.tuple_inv {Γ : LftCtx}
    {τs : List Value} {out : Value}
    (h : (Value.tuple τs).EndLifetimes D Γ out) :
    ∃ τe, out = .tuple τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ i (hi : i < τs.length),
          τs[i].EndLifetimes D Γ (τe[i]'(by omega)) := by
  cases h with
  | tuple hsource hout hlen hcomponents =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hlen, hcomponents⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.fnPtr_inv {Γ : LftCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ out : Value}
    (h : (Value.fnPtr n C τs τ).EndLifetimes D Γ out) :
    ∃ C' τe τ', out = .fnPtr n C' τe τ' ∧ τs.length = τe.length := by
  cases h with
  | fnPtr hsource hout _ _ _ hlen' =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlen'⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.box_inv {Γ : LftCtx}
    {τ out : Value}
    (h : (Value.box τ).EndLifetimes D Γ out) :
    ∃ τ', out = .box τ' ∧ τ.EndLifetimes D Γ τ' := by
  cases h with
  | box hsource hout hinner =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.bot_inv {Γ : LftCtx}
    {τ out : Value}
    (h : (Value.bot τ).EndLifetimes D Γ out) :
    ∃ τ', out = .bot τ' ∧ Compat D τ τ' := by
  cases h with
  | bot hsource hout hcompat =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hcompat⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.shrBorrow_inv {Γ : LftCtx}
    {α : Option LftVar} {τ out : Value}
    (h : (Value.shrBorrow α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .shrBorrow (LftCtx.endLft Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | shrBorrowDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, hmem], hinner⟩
  | shrBorrowLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, LftLiveNonempty.not_dead hnot], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.mutLoan_inv {Γ : LftCtx}
    {α : Option LftVar} {τ out : Value}
    (h : (Value.mutLoan α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .mutLoan (LftCtx.endLft Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | mutLoanDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, hmem], hinner⟩
  | mutLoanLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, LftLiveNonempty.not_dead hnot], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.shrLoan_inv {Γ : LftCtx}
    {α : Option LftVar} {τ out : Value}
    (h : (Value.shrLoan α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .shrLoan (LftCtx.endLft Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | shrLoanDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, hmem], hinner⟩
  | shrLoanLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, LftLiveNonempty.not_dead hnot], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.adt_inv {Γ : LftCtx}
    {T : String} {αs : List (Option LftVar)} {τs : List Value} {out : Value}
    (h : (Value.adt T αs τs).EndLifetimes D Γ out) :
    ∃ τe, out = .adt T (endLftArgs Γ αs) τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ j (hj : j < τs.length),
          τs[j].EndLifetimes D Γ (τe[j]'(by omega)) := by
  cases h with
  | adt hsource hout hlenα hαs hlen hargs =>
      injection hsource with hT hα hτ
      subst_vars
      exact ⟨_, by rw [endLftArgs_of_pointwise hlenα hαs], hlen, hargs⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.cons_inv {Γ : LftCtx}
    {T : String} {n : Nat}
    {τs υs : List Value} {out : Value}
    (h : (Value.cons T n τs υs).EndLifetimes D Γ out) :
    ∃ τe υe, out = .cons T n τe υe ∧
      ∃ _hlenτ : τs.length = τe.length,
      ∃ _hlenυ : υs.length = υe.length,
        (∀ j (hj : j < τs.length),
          Compat D τs[j] (τe[j]'(by omega))) ∧
        ∀ k (hk : k < υs.length),
          υs[k].EndLifetimes D Γ (υe[k]'(by omega)) := by
  cases h with
  | cons hsource hout hlenτ hargs hlenυ hfields =>
      injection hsource with hT hn hτ hυ
      subst_vars
      exact ⟨_, _, rfl, hlenτ, hlenυ, hargs, hfields⟩
  | _ => simp only [reduceCtorEq] at *

/-- The folded-ADT WF step, shared by ordinary and strong ending. -/
private theorem adtEnd_wellFormedL_iff {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {αs αs' : List (Option LftVar)} (hlenα₀ : αs.length = αs'.length)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (ih : ∀ j (hj : j < τs.length), τs[j].WellFormedL D Δ ↔ τs'[j].WellFormedL D Δ) :
    (Value.adt T αs τs).WellFormedL D Δ ↔
      (Value.adt T αs' τs').WellFormedL D Δ := by
  simp only [Value.WellFormedL.adt_iff]
  constructor
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))

private theorem consEnd_wellFormedL_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (ih : ∀ k (hk : k < υs.length),
      (υs[k].WellFormedL D Δ ↔ υs'[k].WellFormedL D Δ) ∧
        (υs[k].WellFormedL D Δ → Compat D υs[k] υs'[k])) :
    ((Value.cons T n τs υs).WellFormedL D Δ ↔
      (Value.cons T n τs' υs').WellFormedL D Δ) ∧
      ((Value.cons T n τs υs).WellFormedL D Δ →
        Compat D (.cons T n τs υs) (.cons T n τs' υs')) := by
  have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, hfields⟩ :=
      Value.WellFormedL.cons_iff.mp hw
    apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs)
    · exact .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
        hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm)
    · apply Compat.symm
      refine .consAdt rfl rfl hd (by simp) hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hn rfl (by omega) ?_
      intro k hk
      exact ((ih k (by omega)).2 (hfields _ (List.getElem_mem (by omega)))).symm.trans
        (hlayout k (by omega) (by omega)).symm
  have bwd : (Value.cons T n τs' υs').WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, hfields⟩ :=
      Value.WellFormedL.cons_iff.mp hw
    apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs')
    · refine .consAdt rfl rfl hd (by simp) hlenτ hτ hn rfl (by omega) ?_
      intro k hk
      have hwk := (ih k hk).1.mpr (hfields _ (List.getElem_mem (by omega)))
      exact ((ih k hk).2 hwk).trans (hlayout k (by omega) (by omega)).symm
    · exact Compat.symm (.consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
        hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm))
  exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩

private theorem resLoanEnd_wellFormedL_compat {D : DeclCtx} {Δ : TyVarCtx}
    {α α' β β' : Option LftVar} {p p' c c' f f' : Value}
    (ihp : (p.WellFormedL D Δ ↔ p'.WellFormedL D Δ) ∧ (p.WellFormedL D Δ → Compat D p p'))
    (ihc : (c.WellFormedL D Δ ↔ c'.WellFormedL D Δ) ∧ (c.WellFormedL D Δ → Compat D c c'))
    (ihf : (f.WellFormedL D Δ ↔ f'.WellFormedL D Δ) ∧ (f.WellFormedL D Δ → Compat D f f')) :
    ((Value.resLoan α p c β f).WellFormedL D Δ ↔
      (Value.resLoan α' p' c' β' f').WellFormedL D Δ) ∧
    ((Value.resLoan α p c β f).WellFormedL D Δ →
      Compat D (.resLoan α p c β f) (.resLoan α' p' c' β' f')) := by
  refine ⟨?_, ?_⟩
  · simp only [Value.WellFormedL.resLoan_iff]
    constructor
    · intro hw
      exact ⟨(ihp.2 hw.2.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2.2.1)),
        (ihp.2 hw.2.2.1).symm.trans (hw.2.1.trans (ihf.2 hw.2.2.2.2)),
        ihp.1.mp hw.2.2.1, ihc.1.mp hw.2.2.2.1, ihf.1.mp hw.2.2.2.2⟩
    · intro hw
      exact ⟨(ihp.2 (ihp.1.mpr hw.2.2.1)).trans
          (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2.2.1)).symm),
        (ihp.2 (ihp.1.mpr hw.2.2.1)).trans
          (hw.2.1.trans (ihf.2 (ihf.1.mpr hw.2.2.2.2)).symm),
        ihp.1.mpr hw.2.2.1, ihc.1.mpr hw.2.2.2.1, ihf.1.mpr hw.2.2.2.2⟩
  · intro hw
    have h := Value.WellFormedL.resLoan_iff.mp hw
    have hp := ihp.2 h.2.2.1
    have hc := ihc.2 h.2.2.2.1
    have hf := ihf.2 h.2.2.2.2
    have hpc := hp.symm.trans (h.1.trans hc)
    have hcf := hc.symm.trans ((h.1.symm.trans h.2.1).trans hf)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      (hc.trans (.symm (.resLoan rfl hpc hcf (.refl rfl))))

private theorem resBorrowEnd_wellFormedL_compat {D : DeclCtx} {Δ : TyVarCtx}
    {α α' β β' : Option LftVar} {p p' f f' : Value}
    (ihp : (p.WellFormedL D Δ ↔ p'.WellFormedL D Δ) ∧ (p.WellFormedL D Δ → Compat D p p'))
    (ihf : (f.WellFormedL D Δ ↔ f'.WellFormedL D Δ) ∧ (f.WellFormedL D Δ → Compat D f f')) :
    ((Value.resBorrow α p β f).WellFormedL D Δ ↔
      (Value.resBorrow α' p' β' f').WellFormedL D Δ) ∧
    ((Value.resBorrow α p β f).WellFormedL D Δ →
      Compat D (.resBorrow α p β f) (.resBorrow α' p' β' f')) := by
  refine ⟨?_, ?_⟩
  · simp only [Value.WellFormedL.resBorrow_iff]
    constructor
    · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihf.2 hw.2.2)),
        ihp.1.mp hw.2.1, ihf.1.mp hw.2.2⟩
    · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
        (hw.1.trans (ihf.2 (ihf.1.mpr hw.2.2)).symm),
        ihp.1.mpr hw.2.1, ihf.1.mpr hw.2.2⟩
  · intro hw
    have hw' := Value.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf.2 hw'.2.2) (ihp.2 hw'.2.1)).trans
      (.symm (.resBorrow rfl (.refl rfl))))

/-- **Lifetime ending preserves well-formedness and compatibility.**
Constructor annotations are compared by compatibility; only fields are ended.
The simultaneous induction supplies field compatibility at strict sub-derivations,
and the constructor case routes through its declared empty-lifetime layout. -/
theorem Value.EndLifetimes.wellFormedL_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
      (τ.WellFormedL D Δ → Compat D τ τ') := by
  induction h with
  | symbolic he he' => subst_vars; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | @ifThenElse _ τ τ' τ₀ τ₁ τ'₀ τ'₁ s he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      have hw : (Value.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
          (Value.ifThenElse s τ'₀ τ'₁).WellFormedL D Δ := by
        simp only [Value.WellFormedL.ifThenElse_iff]
        constructor
        · intro hw
          exact ⟨(ih₀.2 hw.2.1).symm.trans (hw.1.trans (ih₁.2 hw.2.2)),
            ih₀.1.mp hw.2.1, ih₁.1.mp hw.2.2⟩
        · intro hw
          exact ⟨(ih₀.2 (ih₀.1.mpr hw.2.1)).trans
              (hw.1.trans (ih₁.2 (ih₁.1.mpr hw.2.2)).symm),
            ih₀.1.mpr hw.2.1, ih₁.1.mpr hw.2.2⟩
      refine ⟨hw, fun h => Compat.ofShapeRec h (hw.mp h) ?_⟩
      simpa only [Value.shape] using h₀.shape.symm
  | resLoan he he' _ _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      exact resLoanEnd_wellFormedL_compat ihp ihc ihf
  | resBorrow he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      exact resBorrowEnd_wellFormedL_compat ihp ihf
  | lit he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | var he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | @adt _ _ _ T αs αs' τs τs' he he' hlenα _ hlen _ ih =>
      subst he; subst he'
      exact ⟨adtEnd_wellFormedL_iff hlenα hlen (fun j hj => (ih j hj).1),
        fun hw => .adt rfl rfl hlenα hlen (fun j hj =>
          (ih j hj).2 ((Value.WellFormedL.adt_iff.mp hw).2 τs[j]
            (List.getElem_mem hj)))⟩
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      exact consEnd_wellFormedL_compat hD hlenτ hτ hlenυ ihυ
  | mutBorrowDead he he' _ _ _ ihp ihc | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormedL.mutBorrow_iff]
        constructor
        · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2)),
            ihp.1.mp hw.2.1, ihc.1.mp hw.2.2⟩
        · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
            (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2)).symm),
            ihp.1.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormedL.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 hw.2.1) (ihc.2 hw.2.2)
  | shrBorrowDead he he' _ _ ih | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormedL.shrBorrow_iff.mp hw))⟩
  | mutLoanDead he he' _ _ ih | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanDead he he' _ _ ih | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | box he he' _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedL.box_iff.mp hw))⟩
  | bot he he' hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormedL.bot_iff] using Compat.wellFormedL_iff hD hc,
        fun _ => (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm⟩
  | fnPtr =>
      -- TODO(port): The ended pointer is closed back at the fresh `β⃗`: relating its
      -- well-formedness to that of the ended opened components needs
      -- `WellFormedL` to be invariant under `open(β⃗, close(β⃗, ·))` on the
      -- ended components, which `End-Bottom` (arbitrary compatible annotations)
      -- does not obviously preserve. Not yet ported.
      sorry

/-- Well-formedness is preserved by lifetime ending. -/
theorem Value.EndLifetimes.wellFormedL_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ :=
  (h.wellFormedL_compat hD).1

/-- Strong ending preserves a well-formed source and its compatibility class.
    Source WF is necessary: reserved activation discards unchecked annotations. -/
theorem Value.StrongEndLifetimes.wellFormedL_compat (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Γ τ') (hw : τ.WellFormedL D Δ) :
    (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
      (τ.WellFormedL D Δ → Compat D τ τ') := by
  suffices hc : Compat D τ τ' from ⟨Compat.wellFormedL_iff hD hc, fun _ => hc⟩
  induction h with
  | symbolic he he' => subst_vars; exact .refl rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      rename_i τ₀ τ₁ τ'₀ τ'₁ s
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      have hc₀ := ih₀ hr.2.1
      have hc₁ := ih₁ hr.2.2
      have htarget := Compat.ifThenElse (s := s) rfl (Compat.refl rfl)
        (hc₁.symm.trans (hr.1.symm.trans hc₀))
      exact .ifThenElse rfl (hc₀.trans htarget.symm)
        ((hr.1.symm.trans hc₀).trans htarget.symm)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hp := ihp hr.2.2.1
      have hc := ihc hr.2.2.2.1
      have hf := ihf hr.2.2.2.2
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        (hc.trans (.symm (.resLoan rfl
          (hp.symm.trans (hr.1.trans hc))
          (hc.symm.trans ((hr.1.symm.trans hr.2.1).trans hf)) (.refl rfl))))
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hr.2.2) (ihp hr.2.1)).trans
        (.symm (.resBorrow rfl (.refl rfl))))
  | resLoanActivate he hd hinner ih =>
      subst he
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hc := ih (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2)
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        ((hr.1.symm.trans hr.2.1).trans (Compat.mutLoan_left hc))
  | resBorrowActivate he _ _ ih =>
      subst he
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
  | lit he he' => subst he; subst he'; exact .refl rfl
  | var he he' => subst he; subst he'; exact .refl rfl
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Value.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))
  | box he he' _ ih =>
      subst he; subst he'
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw))
  | @adt _ _ _ T αs τs τs' he he' _ hlen _ ih =>
      subst he; subst he'
      exact .adt rfl rfl rfl hlen (fun j hj =>
        ih j hj ((Value.WellFormedL.adt_iff.mp hw).2 τs[j] (List.getElem_mem hj)))
  | adtDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | resBorrowDead he he' _ _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      have hfields := (Value.WellFormedL.cons_iff.mp hw).2.2
      exact (consEnd_wellFormedL_compat hD hlenτ hτ hlenυ
        (fun k hk => ⟨Compat.wellFormedL_iff hD (ihυ k hk (hfields _ (List.getElem_mem hk))),
          ihυ k hk⟩)).2 hw
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (ihp hr.2.1) (ihc hr.2.2)
  | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrBorrow rfl rfl (ih (Value.WellFormedL.shrBorrow_iff.mp hw))
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw))
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw))
  | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl ((ih (Value.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl ((ih (Value.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | bot he he' hc =>
      subst he; subst he'
      exact (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm
  | fnPtrDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | fnPtrLive =>
      -- TODO(port): As for `Value.EndLifetimes.wellFormedL_compat`: relating the
      -- closed-back pointer to its ended opened components is not yet ported.
      sorry
theorem Compat.endLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw.toL).symm
    (h.trans ((h₁.wellFormedL_compat hD (Δ := Δ)).2
      ((Compat.wellFormedL_iff hD h).mp hw.toL)))

namespace Reorg

private theorem refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg D Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

private theorem trans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg D Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg D Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

private theorem single {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.BC

end
