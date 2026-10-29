module

public import BorrowCheck.BC.Proofs.ExtExpand
public import BorrowCheck.BC.Proofs.SymbolsSubtyping

@[expose] public section

/-!
# Extended subtyping and symbol renaming

The counterparts, for extended subtyping and extended forgettability, of
`Subtype.substSymbols_of_compatRec` and `Forgettable.substSymbols_of_compatRec`, by the
induction behind `ExtSubtype.expandRec`: renaming does not enter the layout annotations, so the
endpoints are the types `ExpandRel`-related to the renamed ones.
-/

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

section Infra

variable {D : DeclCtx} {Δ : TyVarCtx} (ζ : SymbolId → SymbolId)

/-! ### Renamed types -/


theorem Value.compat_substSymbolsRec' (v : Value) (hw : v.WellFormedL D Δ) (hlc : v.LCv []) :
    Compat D (v.substSymbols ζ) v :=
  (hw.compat_substSymbols hlc ζ).symm

theorem Value.ClosedIn.substSymbols' {A : List Nat} {v : Value} (hv : v.ClosedIn A) :
    (v.substSymbols ζ).ClosedIn A :=
  Value.closedIn_substSymbols ζ v A hv

theorem Value.allLifetimes_substSymbols' (τ : Value) :
    ∀ x ∈ (τ.substSymbols ζ).allLifetimes, x ∈ τ.allLifetimes := by
  intro x hx
  rwa [Value.allLifetimes_substSymbols] at hx

theorem ExtLftCtx.NoForbidden.substSymbols {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ) :
    Γ.NoForbidden (τ.substSymbols ζ) :=
  h.of_subset fun x hx => by rwa [Value.lifetimes_substSymbols] at hx

theorem Value.WellFormedL.substSymbols' (_hD : D.WellFormed) {v : Value} (hw : v.WellFormedL D Δ)
    (hc : v.Closed) : (v.substSymbols ζ).WellFormedL D Δ :=
  hw.substSymbols (Value.ClosedIn.toLCv hc) ζ

theorem Value.shape_substSymbols' {v : Value} (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    (v.substSymbols ζ).shape = v.shape :=
  (Value.compat_substSymbolsRec' ζ v hw (Value.ClosedIn.toLCv hc)).toShape

/-- Endpoints of renamed compatible types are compatible. -/
theorem ExpandRel.compat_ofSym {Γ Γ' : ExtLftCtx} {a b a' b' : Value}
    (ha : ExpandRel D Δ Γ (a.substSymbols ζ) a') (hb : ExpandRel D Δ Γ' (b.substSymbols ζ) b')
    (hab : Compat D a b) (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) (hca : a.Closed)
    (hcb : b.Closed) (hD : D.WellFormed) : Compat D a' b' :=
  Compat.ofShapeRec (ha.wf (Value.WellFormedL.substSymbols' ζ hD hwa hca))
    (hb.wf (Value.WellFormedL.substSymbols' ζ hD hwb hcb))
    (ha.closed (Value.ClosedIn.substSymbols' ζ hca)) (hb.closed (Value.ClosedIn.substSymbols' ζ hcb))
    (ha.shape_eq.symm.trans ((Value.shape_substSymbols' ζ hwa hca).trans (hab.toShape.trans
      ((Value.shape_substSymbols' ζ hwb hcb).symm.trans hb.shape_eq))))




variable {Γ : ExtLftCtx}

theorem ExpandRel.compat_selfSym {a a' : Value} (h : ExpandRel D Δ Γ (a.substSymbols ζ) a')
    (hw : a.WellFormedL D Δ) (hc : a.Closed) (hD : D.WellFormed) : Compat D a a' :=
  (Value.compat_substSymbolsRec' ζ a hw (Value.ClosedIn.toLCv hc)).symm.trans
    (h.compat (Value.WellFormedL.substSymbols' ζ hD hw hc) (Value.ClosedIn.substSymbols' ζ hc))

/-- The field types of a constructor at endpoints of the renamed type arguments are
    endpoints of the renamed field types, in every premise context in which the arguments
    are not forbidden. -/
theorem ExpandRel.fieldTypesSym (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} (hn : n < T_d.constructors.length)
    {αs γs : List (Option Lifetime)} {τs τs₁ : List Value}
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed)
    (hlen : τs₁.length = τs.length)
    (h₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
      ExpandRel D Δ Γ (τs[j].substSymbols ζ) τs₁[j])
    (hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ) {Γk : ExtLftCtx} (hFk : Γk.forbidden ⊆ Γ.forbidden)
    (hnα : ∀ a, some a ∈ αs → a ∉ Γk.forbidden) (hnγ : ∀ a, some a ∈ γs → a ∉ Γk.forbidden)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (hk₁ : k < (T_d.fieldTypes n αs τs₁ γs).length) :
    ExpandRel D Δ Γk ((T_d.fieldTypes n αs τs γs)[k].substSymbols ζ)
      (T_d.fieldTypes n αs τs₁ γs)[k] := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hu
  have hwe : ∀ v ∈ τs.map (Value.substSymbols ζ), v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.substSymbols' ζ hD (hargs u hu) (hc u hu)
  have hce : ∀ v ∈ τs.map (Value.substSymbols ζ), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.ClosedIn.substSymbols' ζ (hc u hu)
  have hw₁ : ∀ v ∈ τs₁, v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (h₁ j hj (by omega)).wf (Value.WellFormedL.substSymbols' ζ hD
      (hargs _ (List.getElem_mem _)) (hc _ (List.getElem_mem _)))
  have hc₁ : ∀ v ∈ τs₁, v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (h₁ j hj (by omega)).closed (Value.ClosedIn.substSymbols' ζ (hc _ (List.getElem_mem _)))
  have hn₁ : ∀ v ∈ τs₁, Γk.NoForbidden v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ((h₁ j hj (by omega)).noForbidden
      ((hnτ _ (List.getElem_mem (by omega))).substSymbols ζ)).mono hFk
  have hok₀ : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ζ)) := by
    refine ⟨hD, hlenτ, by simpa using hlenτ, hargs, hwe, ?_, hc, hce⟩
    rw [List.map_map]
    exact List.map_congr_left fun v hv =>
      (Value.shape_substSymbols' ζ (hargs v hv) (hc v hv)).symm
  have hok₁ : SubstWfOk D T_d Δ (τs.map (Value.substSymbols ζ)) τs₁ := by
    refine ⟨hD, by simpa using hlenτ, by omega, hwe, hw₁, ?_, hce, hc₁⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    simp only [List.getElem_map]
    exact (h₁ i (by simpa using hi') (by simpa using hi)).shape_eq
  have hl : ∀ i (hi : i < (τs.map (Value.substSymbols ζ)).length) (hi' : i < τs₁.length),
      Value.LayoutEquivalent D (τs.map (Value.substSymbols ζ))[i] τs₁[i] := by
    intro i hi hi'
    simp only [List.getElem_map]
    exact (h₁ i hi' (by simpa using hi)).layout
  have L₁ := TypeDecl.fieldTypes_substSymbols_layoutEquivalent (αs := αs) (γs := γs) ζ hok₀ hd hn
    k hk
  have L₂ := TypeDecl.fieldTypes_layoutEquivalent (αs := αs) (γs := γs) hok₁ hl hd hn k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  refine Or.inr ⟨L₁.trans L₂, ?_, ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hn₁ k hk₁,
    TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hc₁) k hk₁,
    TypeDecl.fieldTypes_wellFormedL hD hd
      (Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, by omega⟩, hw₁⟩) k hk₁
      (Values.LC_iff.mpr hc₁)⟩
  exact (ExtLftCtx.NoForbidden.fieldTypes hnα hnγ
    (fun v hv => (hnτ v hv).mono hFk) k hk).substSymbols ζ

end Infra

/-- The motive of the induction behind `ExtSubtype.substSymbolsRec`, for extended subtyping.
    Proof-only. -/
abbrev RenameSymSubMotive (D : DeclCtx) (Δ : TyVarCtx) (ζ : SymbolId → SymbolId)
    (Γ : ExtLftCtx) (Α : LftSet) (m : ExtSubtypeMode) (v w : Value) : Prop :=
  Γ.exists ∩ Γ.consumed = ∅ → v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
    ∀ v' w', ExpandRel D Δ Γ (v.substSymbols ζ) v' → ExpandRel D Δ Γ (w.substSymbols ζ) w' →
      ExtSubtype D Δ Γ Α m v' w'

/-- The motive of the induction behind `ExtSubtype.substSymbolsRec`, for the variance-indexed
    judgement. Proof-only. -/
abbrev RenameSymSubVMotive (D : DeclCtx) (Δ : TyVarCtx) (ζ : SymbolId → SymbolId)
    (Γ : ExtLftCtx) (m : ExtSubtypeMode) (p : Variance) (v w : Value) : Prop :=
  Γ.exists ∩ Γ.consumed = ∅ → v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
    ∀ v' w', ExpandRel D Δ Γ (v.substSymbols ζ) v' → ExpandRel D Δ Γ (w.substSymbols ζ) w' →
      ExtSubtypeV D Δ Γ m p v' w'

/-- The motive of the induction behind `ExtSubtype.substSymbolsRec`, for extended forgettability.
    Proof-only. -/
abbrev RenameSymForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (ζ : SymbolId → SymbolId)
    (Γ : ExtLftCtx) (α : Option Lifetime) (Α : LftSet) (inside : Bool) (v : Value) : Prop :=
  Γ.exists ∩ Γ.consumed = ∅ → v.WellFormedL D Δ → v.Closed →
    ∀ v', ExpandRel D Δ Γ (v.substSymbols ζ) v' → ExtForgettable D Δ Γ α Α inside v'

/-- Proven together: the judgements are mutually defined. -/
private theorem renameSymbolsBlock {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (ζ : SymbolId → SymbolId) :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value},
      ExtSubtype D Δ Γ Α m v w → RenameSymSubMotive D Δ ζ Γ Α m v w) ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {v : Value},
      ExtForgettable D Δ Γ α Α inside v → RenameSymForgetMotive D Δ ζ Γ α Α inside v) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m v w _ => RenameSymSubMotive D Δ ζ Γ Α m v w)
      (fun Γ m p v w _ => RenameSymSubVMotive D Δ ζ Γ m p v w)
      (fun Γ α Α inside v _ => RenameSymForgetMotive D Δ ζ Γ α Α inside v)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m v w _ => RenameSymSubMotive D Δ ζ Γ Α m v w)
      (fun Γ m p v w _ => RenameSymSubVMotive D Δ ζ Γ m p v w)
      (fun Γ α Α inside v _ => RenameSymForgetMotive D Δ ζ Γ α Α inside v)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ hnf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    have hnfe := hnf.substSymbols ζ
    have hwe := Value.WellFormedL.substSymbols' ζ hD hwv hcv
    have hce := Value.ClosedIn.substSymbols' ζ hcv
    exact .transRule (hv'.layoutBoth hD hw' hnfe hwe hce rfl Γ.seal_forbidden_subset Α m)
      (.refl rfl rfl ((hw'.noForbidden hnfe).mono Γ.seal_forbidden_subset))
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [Literal.Val.toType, Value.substSymbols] at hv' hw'
    rw [hv'.inv_lit, hw'.inv_lit]
    exact .literalValue rfl rfl
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hX hwv hww hcv hcw v' w' hv' hw'
    have hw₁ := (h₀.wellFormedL_iff hD hcv).mp hwv
    have hc₁ := (h₀.closed_iff hD).mp hcv
    exact .transRule
      (ih₀ (ExtLftCtx.disj_seal Γ) hwv hw₁ hcv hc₁ v' _ (hv'.mono Γ.seal_forbidden_subset)
        (ExpandRel.self _))
      (ih₁ (ExtLftCtx.disj_seal Γ) hw₁ hww hc₁ hcw _ w' (ExpandRel.self _)
        (hw'.mono Γ.seal_forbidden_subset))
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge hnf _ _ ihp ihc hX hwv hww hcv hcw v' w'
      hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, c₁, rfl, hp₁, hc₁⟩ := hv'.inv_mutBorrow
    obtain ⟨p₂, c₂, rfl, hp₂, hc₂⟩ := hw'.inv_mutBorrow
    exact .mutBorrow rfl rfl hge hnf
      (ihp (ExtLftCtx.disj_seal Γ) hww.2.1 hwv.2.1 hcw.2.1 hcv.2.1 p₂ p₁
        (hp₂.mono Γ.seal_forbidden_subset) (hp₁.mono Γ.seal_forbidden_subset))
      (ihc hX hwv.2.2 hww.2.2 hcv.2.2 hcw.2.2 c₁ c₂ hc₁ hc₂)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrBorrow
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_shrBorrow
    exact .shrBorrow rfl rfl hge hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv.2 hcw.2 τ₁ τ₂ (h₁.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .mutLoan rfl rfl hle hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv.2 hcw.2 τ₁ τ₂ (h₁.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hle hge hnf _ _ ihp ihf hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
    obtain ⟨p₂, f₂, rfl, hp₂, hf₂⟩ := hw'.inv_resBorrow
    exact .resBorrow rfl rfl hle hge hnf
      (ihp (ExtLftCtx.disj_seal Γ) hwv.2.1 hww.2.1 hcv.2.1 hcw.2.1 p₁ p₂
        (hp₁.mono Γ.seal_forbidden_subset) (hp₂.mono Γ.seal_forbidden_subset))
      (ihf (ExtLftCtx.disj_seal Γ) hww.2.2 hwv.2.2 hcw.2.2.2 hcv.2.2.2 f₂ f₁
        (hf₂.mono Γ.seal_forbidden_subset) (hf₁.mono Γ.seal_forbidden_subset))
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hne hdead hnf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [Value.substSymbols] at hv' hw'
    have key : (v' = .resBorrow (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ) (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ) ∧
        w' = .mutBorrow (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ) (τ_p.substSymbols ζ)) ∨
        (Γ.NoForbidden (τ_p.substSymbols ζ) ∧ Γ.NoForbidden (τ_f.substSymbols ζ)) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₂.mutBorrow_parts.2.2, h₂.mutBorrow_parts.2.1⟩
      · exact Or.inr ⟨h₁.resBorrow_parts.2.1, h₁.resBorrow_parts.2.2.2⟩
    rcases key with ⟨rfl, rfl⟩ | ⟨hnp, hnf'⟩
    · exact .resBorrowActivate rfl rfl hne hdead hnf
    · obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
      obtain ⟨f₂, p₂, rfl, hf₂, hp₂⟩ := hw'.inv_mutBorrow
      have hwp := Value.WellFormedL.substSymbols' ζ hD hwv.2.1 hcv.2.1
      have hwf := Value.WellFormedL.substSymbols' ζ hD hwv.2.2 hcv.2.2.2
      have hnX := ExtLftCtx.NoForbidden.mutBorrow_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf) hnf' hnp
      have hwX : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ)
          (τ_p.substSymbols ζ)).WellFormedL D Δ := by
        rw [Value.WellFormedL.mutBorrow_iff]
        exact ⟨(ExpandRel.self (Γ := Γ) _).compat_ofSym ζ (ExpandRel.self (Γ := Γ) _) hwv.1.symm
          hwv.2.2 hwv.2.1 hcv.2.2.2 hcv.2.1 hD, hwf, hwp⟩
      have hcX : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ)
          (τ_p.substSymbols ζ)).Closed :=
        ⟨hcv.2.2.1, Value.ClosedIn.substSymbols' ζ hcv.2.2.2, Value.ClosedIn.substSymbols' ζ hcv.2.1⟩
      exact .transRule
        (.resBorrowActivate rfl rfl hne hdead (hnf.mono Γ.seal_forbidden_subset))
        ((ExpandRel.mutBorrow_congr hnX hwX hcX hf₁ hp₁).layoutBoth hD
          (ExpandRel.mutBorrow_congr hnX hwX hcX hf₂ hp₂) hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hnf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [Value.substSymbols] at hv' hw'
    have key : (v' = .mutBorrow (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ) (τ_p.substSymbols ζ) ∧
        w' = .resBorrow (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ) (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ)) ∨
        (Γ.NoForbidden (τ_p.substSymbols ζ) ∧ Γ.NoForbidden (τ_f.substSymbols ζ)) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₂.resBorrow_parts.2.1, h₂.resBorrow_parts.2.2.2⟩
      · exact Or.inr ⟨h₁.mutBorrow_parts.2.2, h₁.mutBorrow_parts.2.1⟩
    rcases key with ⟨rfl, rfl⟩ | ⟨hnp, hnf'⟩
    · exact .resBorrowRight rfl rfl hnf
    · obtain ⟨f₁, p₁, rfl, hf₁, hp₁⟩ := hv'.inv_mutBorrow
      obtain ⟨p₂, f₂, rfl, hp₂, hf₂⟩ := hw'.inv_resBorrow
      have hwp := Value.WellFormedL.substSymbols' ζ hD hww.2.1 hcw.2.1
      have hwf := Value.WellFormedL.substSymbols' ζ hD hww.2.2 hcw.2.2.2
      have hnX := ExtLftCtx.NoForbidden.resBorrow_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf.1) hnp
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf.2) hnf'
      have hwX : (Value.resBorrow (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ)
          (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ)).WellFormedL D Δ := by
        rw [Value.WellFormedL.resBorrow_iff]
        exact ⟨(ExpandRel.self (Γ := Γ) _).compat_ofSym ζ (ExpandRel.self (Γ := Γ) _) hww.1
          hww.2.1 hww.2.2 hcw.2.1 hcw.2.2.2 hD, hwp, hwf⟩
      have hcX : (Value.resBorrow (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ)
          (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ)).Closed :=
        ⟨hcw.1, Value.ClosedIn.substSymbols' ζ hcw.2.1, hcw.2.2.1,
          Value.ClosedIn.substSymbols' ζ hcw.2.2.2⟩
      exact .transRule
        (.resBorrowRight rfl rfl
          ⟨hnf.1.mono Γ.seal_forbidden_subset, hnf.2.mono Γ.seal_forbidden_subset⟩)
        ((ExpandRel.resBorrow_congr hnX hwX hcX hp₁ hf₁).layoutBoth hD
          (ExpandRel.resBorrow_congr hnX hwX hcX hp₂ hf₂) hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf
      hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
    obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
    exact .resLoan rfl rfl hge hle hnf
      (ihp (ExtLftCtx.disj_seal Γ) hww.2.2.1 hwv.2.2.1 hcw.2.1 hcv.2.1 p₂ p₁
        (hp₂.mono Γ.seal_forbidden_subset) (hp₁.mono Γ.seal_forbidden_subset))
      (ihc hX hwv.2.2.2.1 hww.2.2.2.1 hcv.2.2.1 hcw.2.2.1 c₁ c₂ hc₁ hc₂)
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww.2.2.2.2 hcv.2.2.2.2 hcw.2.2.2.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf hX hwv
      hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    have hwm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
      Value.WellFormedL.mutBorrow_iff.mpr ⟨hwv.1, hwv.2.2.1, hwv.2.2.2.1⟩
    have hcm : (Value.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
      ⟨hcv.1, hcv.2.1, hcv.2.2.1⟩
    have hwme := Value.WellFormedL.substSymbols' ζ hD hwm hcm
    have hcme := Value.ClosedIn.substSymbols' ζ hcm
    simp only [Value.substSymbols] at hwme hcme
    obtain ⟨f₂, rfl, hf₂⟩ := hw'.inv_mutLoan
    have hrel : ∃ p₁ c₁ f₁, v' = .resLoan (α >>= fun a => pure (LftVar.free a)) p₁ c₁ (β >>= fun a => pure (LftVar.free a)) f₁ ∧
        ExpandRel D Δ Γ (.mutBorrow (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ)
          (τ_c.substSymbols ζ)) (.mutBorrow (α >>= fun a => pure (LftVar.free a)) p₁ c₁) ∧
        ExpandRel D Δ Γ (τ_c.substSymbols ζ) c₁ ∧ ExpandRel D Δ Γ (τ_f.substSymbols ζ) f₁ := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · exact ⟨_, _, _, h₁, ExpandRel.self _, ExpandRel.self _, ExpandRel.self _⟩
      · obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
        obtain ⟨hα, hnp, hnc, -, -⟩ := h₁.resLoan_parts
        exact ⟨p₁, c₁, f₁, rfl, ExpandRel.mutBorrow_congr
          (ExtLftCtx.NoForbidden.mutBorrow_of hα hnp hnc) hwme hcme hp₁ hc₁, hc₁, hf₁⟩
    obtain ⟨p₁, c₁, f₁, rfl, hm₁, hc₁, hf₁⟩ := hrel
    exact .resLoanActivate rfl rfl hne hdead hle hnf
      (hc₁.compat_ofSym ζ hf₁ hcf hwv.2.2.2.1 hwv.2.2.2.2 hcv.2.2.1 hcv.2.2.2.2 hD)
      (ihF hX hwm hcm _ (by simpa only [Value.substSymbols] using hm₁))
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww hcv.2.2.2.2 hcw.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf hX hwv hww hcv
      hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    have hpc' := (ExpandRel.self (Γ := Γ) _).compat_ofSym ζ (ExpandRel.self (Γ := Γ) _) hpc hww.2.2.1
      hww.2.2.2.1 hcw.2.1 hcw.2.2.1 hD
    have hcf' := (ExpandRel.self (Γ := Γ) _).compat_ofSym ζ (ExpandRel.self (Γ := Γ) _) hcf hww.2.2.2.1
      hww.2.2.2.2 hcw.2.2.1 hcw.2.2.2.2 hD
    have key : (v' = .mutLoan (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ) ∧
        w' = .resLoan (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ) (τ_c.substSymbols ζ) (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ)) ∨
        Γ.NoForbidden (τ_f.substSymbols ζ) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr h₂.resLoan_parts.2.2.2.2
      · exact Or.inr h₁.mutLoan_parts.2
    rcases key with ⟨rfl, rfl⟩ | hnf'
    · exact .resLoanDeadRight rfl rfl hne hdead hnf (hnfp.substSymbols ζ) (hnfc.substSymbols ζ)
        hpc' hcf'
    · obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
      have hnX := ExtLftCtx.NoForbidden.mutLoan_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf) hnf'
      have hwX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ)).WellFormedL D Δ := by
        rw [Value.WellFormedL.mutLoan_iff]
        exact Value.WellFormedL.substSymbols' ζ hD hwv hcv.2
      have hcX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ)).Closed := ⟨hcv.1, Value.ClosedIn.substSymbols' ζ hcv.2⟩
      exact .transRule
        (hv'.layoutBoth hD (ExpandRel.mutLoan_congr hnX hwX hcX hf₂) hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
        (.resLoanDeadRight rfl rfl hne hdead (hnf.mono Γ.seal_forbidden_subset)
          ((hp₂.noForbidden (hnfp.substSymbols ζ)).mono Γ.seal_forbidden_subset)
          ((hc₂.noForbidden (hnfc.substSymbols ζ)).mono Γ.seal_forbidden_subset)
          (hp₂.compat_ofSym ζ hc₂ hpc hww.2.2.1 hww.2.2.2.1 hcw.2.1 hcw.2.2.1 hD)
          (hc₂.compat_ofSym ζ hf₂ hcf hww.2.2.2.1 hww.2.2.2.2 hcw.2.2.1 hcw.2.2.2.2 hD))
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_shrLoan
    exact .shrLoan rfl rfl hle hnf
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw.2 τ₁ τ₂
        (h₁.mono (Γ.restrict_forbidden_subset α)) (h₂.mono (Γ.restrict_forbidden_subset α)))
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hne hβ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .shrLoanSubsumed rfl rfl hne hβ hle hnf
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw τ₁ w'
        (h₁.mono (Γ.restrict_forbidden_subset α)) (hw'.mono (Γ.restrict_forbidden_subset α)))
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_box
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_box
    exact .box rfl rfl (ih hX hwv hww hcv hcw τ₁ τ₂ h₁ h₂)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ _ hc hfn ihF hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [Value.substSymbols] at hw'
    obtain ⟨b₂, rfl, hb₂⟩ := hw'.inv_bot
    have hcomp : Compat D v₀ v' :=
      (Value.compat_substSymbolsRec' ζ v₀ hwv (Value.ClosedIn.toLCv hcv)).symm.trans
        (hv'.compat (Value.WellFormedL.substSymbols' ζ hD hwv hcv)
          (Value.ClosedIn.substSymbols' ζ hcv))
    refine .bot rfl rfl (ihF hX hwv hcv v' hv') (hb₂.symm.trans (hc.trans hcomp)) ?_
    intro hm
    obtain ⟨τ'', rfl⟩ := hfn hm
    simp only [Value.substSymbols] at hv'
    obtain ⟨b, rfl, -⟩ := hv'.inv_bot
    exact ⟨b, rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hne hdead _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    exact .mutLoanDeadLeft rfl rfl hne hdead (ih hX hwv hww hcv.2 hcw τ₁ w' h₁ hw')
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hne hdead _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .shrLoanDeadLeft rfl rfl hne hdead
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw τ₁ w'
        (h₁.mono (Γ.restrict_forbidden_subset α)) (hw'.mono (Γ.restrict_forbidden_subset α)))
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hne hnf _ _ ih ihF hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [Value.substSymbols] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .mutLoanRight rfl rfl hne hnf
      (ih (ExtLftCtx.disj_kill (ExtLftCtx.disj_seal Γ) α) hwv hww hcv hcw.2 v' τ₂
        (hv'.mono (Γ.sealKill_forbidden_subset α)) (h₂.mono (Γ.sealKill_forbidden_subset α)))
      (ihF hX hwv hcv v' hv')
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [Value.substSymbols] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .mutLoanSame rfl rfl hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv hcw.2 v' τ₂ (hv'.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [Value.substSymbols] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_shrLoan
    exact .shrLoanRight rfl rfl hnf
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv hcw.2 v' τ₂
        (hv'.mono (Γ.restrict_forbidden_subset α)) (h₂.mono (Γ.restrict_forbidden_subset α)))
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_tuple
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_tuple
    simp only [List.length_map] at hlen₁ hlen₂
    refine .tuple rfl rfl (by omega) hsplit (by omega) (fun i hi => ?_)
    have hi₀ : i < τs.length := by omega
    have hi₂ : i < τs₂.length := by omega
    have hF := hsplit.forbidden_subset i (by omega)
    have e₁ := h₁ i hi
    have e₂ := h₂ i hi₂
    simp only [List.getElem_map] at e₁ e₂
    exact ih i hi₀ (ExtLftCtx.disj_split hX hsplit i (by omega)) (hwv _ (List.getElem_mem hi₀))
      (hww _ (List.getElem_mem _)) (hcv _ (List.getElem_mem hi₀)) (hcw _ (List.getElem_mem _))
      _ _ (e₁.mono hF) (e₂.mono hF)
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_adt
    simp only [List.length_map] at hlen₁ hlen₂
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ (τs[j].substSymbols ζ) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have e₂ : ∀ j (hj : j < τs₂.length) (hj' : j < τs'.length),
        ExpandRel D Δ Γ (τs'[j].substSymbols ζ) τs₂[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₂ j hj
    refine .adt rfl rfl hd hlenα (by omega) hcomp hnfα (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_)
    · exact (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).1.substSymbols ζ)
    · exact (e₂ j (by omega) (by omega)).noForbidden ((hnfτ j (by omega)).2.substSymbols ζ)
    · have hj₀ : j < τs.length := by omega
      have hj₂ : j < τs'.length := by omega
      exact ih j hj₀ (ExtLftCtx.disj_seal Γ) (hwv.2 _ (List.getElem_mem hj₀))
        (hww.2 _ (List.getElem_mem hj₂)) (hcv.2 _ (List.getElem_mem hj₀))
        (hcw.2 _ (List.getElem_mem hj₂)) _ _
        ((e₁ j hj hj₀).mono Γ.seal_forbidden_subset)
        ((e₂ j (by omega) hj₂).mono Γ.seal_forbidden_subset)
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, ht₁⟩, hlen₁, h₁⟩ := hv'.inv_cons
    obtain ⟨ts₂, υs₂, rfl, ⟨hlt₂, ht₂⟩, hlen₂, h₂⟩ := hw'.inv_cons
    simp only [List.length_map] at hlen₁ hlen₂
    refine .cons rfl rfl (by omega) (fun j hj => ?_) (by omega) hsplit (by omega)
      (fun k hk => ?_)
    · exact (ht₁ j hj).symm.trans ((hc j (by omega)).trans (ht₂ j (by omega)))
    · have hk₀ : k < υs.length := by omega
      have hk₂ : k < υs₂.length := by omega
      have hF := hsplit.forbidden_subset k (by omega)
      have f₁ := h₁ k hk
      have f₂ := h₂ k hk₂
      simp only [List.getElem_map] at f₁ f₂
      exact ih k hk₀ (ExtLftCtx.disj_split hX hsplit k (by omega))
        (hwv.2.2 _ (List.getElem_mem hk₀)) (hww.2.2 _ (List.getElem_mem _))
        (hcv.2 _ (List.getElem_mem hk₀)) (hcw.2 _ (List.getElem_mem _)) _ _ (f₁.mono hF)
        (f₂.mono hF)
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub
      hnodup hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwwA := hww
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, ht₁⟩, hlen₁, h₁⟩ := hv'.inv_cons
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_adt
    simp only [List.length_map] at hlen₁ hlen₂
    have e₂ : ∀ j (hj : j < τs₂.length) (hj' : j < τs'.length),
        ExpandRel D Δ Γ (τs'[j].substSymbols ζ) τs₂[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₂ j hj
    have hnτ : ∀ τ ∈ τs', Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hX₁ := ExtLftCtx.disj_withExists hX
      (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset))
    have hF : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk =>
      (hsplit.forbidden_subset k hk).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ γs.toFinset)
    have hFγ : ∀ k (hk : k < Γs.length), ∀ a, some a ∈ γs.map some → a ∉ Γs[k].forbidden := by
      intro k hk a ha hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      cases he
      exact ExtLftCtx.not_mem_forbidden_withExists_sdiff hX hsub hb
        (hsplit.forbidden_subset k hk hm)
    refine .consAdt rfl rfl hd hlenα (by omega) (fun j hj => ?_) hn hlenγ hsub hnodup hnfα
      (fun j hj => ?_) rfl (by omega) hsplit (by omega) (fun k hk hk' => ?_)
    · have hj₂ : j < τs'.length := by omega
      exact (ht₁ j hj).symm.trans ((hc j (by omega)).trans
        ((e₂ j (by omega) hj₂).compat_selfSym ζ (hww.2 _ (List.getElem_mem hj₂))
          (hcw.2 _ (List.getElem_mem hj₂)) hD))
    · exact (e₂ j hj (by omega)).noForbidden ((hnfτ j (by omega)).substSymbols ζ)
    · have hk₀ : k < υs.length := by omega
      have hkΓ : k < Γs.length := by omega
      have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      have f₁ := h₁ k hk
      simp only [List.getElem_map] at f₁
      exact ih k hk₀ hkf (ExtLftCtx.disj_split hX₁ hsplit k hkΓ)
        (hwv.2.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_wellFormedL hD hd hwwA k hkf (Values.LC_iff.mpr hcw.2))
        (hcv.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hcw.2) k hkf)
        _ _ (f₁.mono (hF k hkΓ))
        (ExpandRel.fieldTypesSym ζ hD hd hn hwwA hcw.2 (by omega) e₂ hnτ (hF k hkΓ)
          (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF k hkΓ hm))
          (hFγ k hkΓ) k hkf hk')
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub
      hnodup hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwvA := hwv
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    obtain ⟨ts₂, υs₂, rfl, ⟨hlt₂, ht₂⟩, hlen₂, h₂⟩ := hw'.inv_cons
    simp only [List.length_map] at hlen₁ hlen₂
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ (τs[j].substSymbols ζ) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hX₁ := ExtLftCtx.disj_withExists hX
      (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset))
    have hF : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk =>
      (hsplit.forbidden_subset k hk).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ γs.toFinset)
    have hFγ : ∀ k (hk : k < Γs.length), ∀ a, some a ∈ γs.map some → a ∉ Γs[k].forbidden := by
      intro k hk a ha hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      cases he
      exact ExtLftCtx.not_mem_forbidden_withExists_sdiff hX hsub hb
        (hsplit.forbidden_subset k hk hm)
    refine .adtStruct rfl rfl hd hlenα hctor (by omega) (fun j hj => ?_) hlenγ hsub hnodup hnfα
      (fun j hj => ?_) rfl (by omega) hsplit (by omega) (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by omega
      exact ((e₁ j hj hj₀).compat_selfSym ζ (hwv.2 _ (List.getElem_mem hj₀))
        (hcv.2 _ (List.getElem_mem hj₀)) hD).symm.trans ((hc j hj₀).trans (ht₂ j (by omega)))
    · exact (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).substSymbols ζ)
    · have hk₀ : k < υs.length := by omega
      have hkΓ : k < Γs.length := by omega
      have hkf : k < (T_d.fieldTypes 0 αs τs (γs.map some)).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      have f₂ := h₂ k hk
      simp only [List.getElem_map] at f₂
      exact ih k hk₀ hkf (ExtLftCtx.disj_split hX₁ hsplit k hkΓ)
        (TypeDecl.fieldTypes_wellFormedL hD hd hwvA k hkf (Values.LC_iff.mpr hcv.2))
        (hww.2.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hcv.2) k hkf)
        (hcw.2 _ (List.getElem_mem hk₀)) _ _
        (ExpandRel.fieldTypesSym ζ hD hd (by omega) hwvA hcv.2 (by omega) e₁ hnτ (hF k hkΓ)
          (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF k hkΓ hm))
          (hFγ k hkΓ) k hkf hk')
        (f₂.mono (hF k hkΓ))
  case fnPtr =>
    intro Γ Γ₁ Γ₂ Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret hX hwv hww hcv hcw v' w' hv' hw'
    subst hΓ₁ hΓ₂ hΓ₃
    unfold Value.replaceDead at hv₀ hv₁
    have hcm := (Value.closedIn_mapOptLifetimes_iff (Γ.ctx.substDead γ) τ_fn).mpr hcv
    have hcm' := (Value.closedIn_mapOptLifetimes_iff (Γ.ctx.substDead γ) τ'_fn).mpr hcw
    have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD τ_fn (Γ.ctx.substDead γ) hcv).mpr hwv
    have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD τ'_fn (Γ.ctx.substDead γ) hcw).mpr hww
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Value.ClosedIn, Values.LC_iff] at hcm hcm'
    have hsub : ∀ X : Finset Lifetime, ∀ x, x ∈ X ∪ (τ_fn.substSymbols ζ).allLifetimes ∪
        (τ'_fn.substSymbols ζ).allLifetimes → x ∈ X ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := by
      intro X x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Value.allLifetimes_substSymbols' ζ _ x hx))
      · exact Or.inr (Value.allLifetimes_substSymbols' ζ _ x hx)
    have hX₃ : (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).exists ∩
        (((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).consumed = ∅ := by
      simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
    have hargs : ∀ k (hk : k < (τs.map (Value.substSymbols ζ)).length),
        ExtSubtype D Δ (((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
          (((τs'.map (Value.substSymbols ζ))[k]'(by simp only [List.length_map] at hk ⊢; omega)).openBody
            (βs.map some))
          ((τs.map (Value.substSymbols ζ))[k].openBody (ιs.map some)) := by
      intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, Value.openBody, ← Value.substSymbols_openLft]
      exact ihargs k hk hX₃ (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk))) _ _ (ExpandRel.self _)
        (ExpandRel.self _)
    have hret : ExtSubtype D Δ (((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
          ((τ.substSymbols ζ).openBody (ιs.map some)) ((τ'.substSymbols ζ).openBody (βs.map some)) := by
      simp only [Value.openBody, ← Value.substSymbols_openLft]
      exact ihret hX₃ hw₀ hw₀' (Value.LC_openBody hι hcm.2.2) (Value.LC_openBody hβ hcm'.2.2) _ _
        (ExpandRel.self _) (ExpandRel.self _)
    have hrule : ∀ Γx : ExtLftCtx, Ctx.Le Γ.ctx Γx.ctx → Γx.forbidden ⊆ Γ.forbidden →
        ExtSubtype D Δ Γx Α m (τ_fn.substSymbols ζ) (τ'_fn.substSymbols ζ) := fun Γx hle hF =>
      ExtSubtype.fnPtr_transfer (hnf₀.substSymbols ζ) (hnf₁.substSymbols ζ)
        (fun hx => hγ (hsub _ _ hx)) rfl
        (by unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₀]
            simp only [Value.substSymbols])
        (by unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₁]
            simp only [Value.substSymbols])
        (by simpa only [List.length_map] using hlen) (hfr.mono (hsub _)) hC' rfl
        (fun hx => hδ (hsub _ _ hx)) rfl hιlen hιlive hC hsat hargs hret hle hF Α m
    have hwe₀ := Value.WellFormedL.substSymbols' ζ hD hwv hcv
    have hwe₁ := Value.WellFormedL.substSymbols' ζ hD hww hcw
    have hce₀ := Value.ClosedIn.substSymbols' ζ hcv
    have hce₁ := Value.ClosedIn.substSymbols' ζ hcw
    have hFs : Γ.seal.seal.forbidden ⊆ Γ.forbidden := by
      rw [ExtLftCtx.seal_seal]
      exact Γ.seal_forbidden_subset
    exact .transRule
      (hv'.layoutBoth hD (ExpandRel.self _) (hnf₀.substSymbols ζ) hwe₀ hce₀ rfl
        Γ.seal_forbidden_subset Α m)
      (.transRule (hrule _ (Ctx.Le.refl _) hFs)
        ((ExpandRel.self _).layoutBoth hD hw' (hnf₁.substSymbols ζ) hwe₁ hce₁ rfl hFs Α m))
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ hne hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [Value.substSymbols] at hv' hw'
    rw [hv'.inv_symbolic, hw'.inv_lit]
    exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ hne h _ hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [Value.substSymbols] at hv' hw'
    rw [hv'.inv_symbolic, hw'.inv_symbolic]
    exact .symbolicSubtype rfl rfl hne h
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨a₀, a₁, rfl, h₀, h₁⟩ := hv'.inv_ifThenElse
    obtain ⟨b₀, b₁, rfl, h₀', h₁'⟩ := hw'.inv_ifThenElse
    exact .ifThenElse rfl rfl (ih₀ hX hwv.2.1 hww.2.1 hcv.1 hcw.1 a₀ b₀ h₀ h₀')
      (ih₁ hX hwv.2.2 hww.2.2 hcv.2 hcw.2 a₁ b₁ h₁ h₁')
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hsh _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv
    simp only [Value.Closed, Value.ClosedIn] at hcv
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .sharedShrLoanLeft rfl rfl hsh
      (ih (ExtLftCtx.disj_restrict hX α) hwv hww hcv.2 hcw τ₁ w'
        (h₁.mono (Γ.restrict_forbidden_subset α)) (hw'.mono (Γ.restrict_forbidden_subset α)))
  case sharedBot =>
    intro Γ Α m v₀ v₁ τ τ_p he₀ he₁ hsh hc hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    simp only [Value.substSymbols] at hw'
    obtain ⟨b₂, rfl, hb₂⟩ := hw'.inv_bot
    have hcomp : Compat D v₀ v' :=
      (Value.compat_substSymbolsRec' ζ v₀ hwv (Value.ClosedIn.toLCv hcv)).symm.trans
        (hv'.compat (Value.WellFormedL.substSymbols' ζ hD hwv hcv)
          (Value.ClosedIn.substSymbols' ζ hcv))
    exact .sharedBot rfl rfl hsh (hcomp.symm.trans (hc.trans hb₂))
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hsh hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hww
    simp only [Value.Closed, Value.ClosedIn] at hcw
    simp only [Value.substSymbols] at hw'
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .sharedMutLoanRight rfl rfl hsh hnf
      (ih (ExtLftCtx.disj_kill (ExtLftCtx.disj_seal Γ) α) hwv hww hcv hcw.2 v' τ₂
        (hv'.mono (Γ.sealKill_forbidden_subset α)) (h₂.mono (Γ.sealKill_forbidden_subset α)))
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf
      hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
    obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
    exact .sharedResLoan rfl rfl hsh hge hle hnf
      (hp₁.compat_ofSym ζ hp₂ hp hwv.2.2.1 hww.2.2.1 hcv.2.1 hcw.2.1 hD)
      (ihc hX hwv.2.2.2.1 hww.2.2.2.1 hcv.2.2.1 hcw.2.2.1 c₁ c₂ hc₁ hc₂)
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww.2.2.2.2 hcv.2.2.2.2 hcw.2.2.2.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hsh hdead hnf hpc hcf hX hwv hww hcv hcw v' w'
      hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    have key : (v' = .resLoan (α >>= fun a => pure (LftVar.free a)) (τ_p.substSymbols ζ) (τ_c.substSymbols ζ) (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ) ∧
        w' = .mutLoan (β >>= fun a => pure (LftVar.free a)) (τ_f.substSymbols ζ)) ∨ Γ.NoForbidden (τ_f.substSymbols ζ) := by
      rcases hv'.eq_or_noForbidden with h₁ | h₁
      · rcases hw'.eq_or_noForbidden with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr h₂.mutLoan_parts.2
      · exact Or.inr h₁.resLoan_parts.2.2.2.2
    rcases key with ⟨rfl, rfl⟩ | hnf'
    · exact .sharedResLoanActivate rfl rfl hsh hdead hnf
        ((ExpandRel.self (Γ := Γ) _).compat_ofSym ζ (ExpandRel.self (Γ := Γ) _) hpc hwv.2.2.1
          hwv.2.2.2.1 hcv.2.1 hcv.2.2.1 hD)
        ((ExpandRel.self (Γ := Γ) _).compat_ofSym ζ (ExpandRel.self (Γ := Γ) _) hcf hwv.2.2.2.1
          hwv.2.2.2.2 hcv.2.2.1 hcv.2.2.2.2 hD)
    · obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
      have hnX := ExtLftCtx.NoForbidden.mutLoan_of
        (ExtLftCtx.NoForbidden.notForbidden_bind hnf) hnf'
      have hwX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ)).WellFormedL D Δ := by
        rw [Value.WellFormedL.mutLoan_iff]
        exact Value.WellFormedL.substSymbols' ζ hD hwv.2.2.2.2 hcv.2.2.2.2
      have hcX : (Value.mutLoan (β >>= fun a => pure (LftVar.free a))
          (τ_f.substSymbols ζ)).Closed := ⟨hcv.2.2.2.1, Value.ClosedIn.substSymbols' ζ hcv.2.2.2.2⟩
      exact .transRule
        (.sharedResLoanActivate rfl rfl hsh hdead (hnf.mono Γ.seal_forbidden_subset)
          (hp₁.compat_ofSym ζ hc₁ hpc hwv.2.2.1 hwv.2.2.2.1 hcv.2.1 hcv.2.2.1 hD)
          (hc₁.compat_ofSym ζ hf₁ hcf hwv.2.2.2.1 hwv.2.2.2.2 hcv.2.2.1 hcv.2.2.2.2 hD))
        ((ExpandRel.mutLoan_congr hnX hwX hcX hf₁).layoutBoth hD hw' hnX hwX hcX rfl
          Γ.seal_forbidden_subset Α m)
  case mutBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hmρ hge hnf hcp _ ihc hX hwv hww hcv hcw
      v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, c₁, rfl, hp₁, hc₁⟩ := hv'.inv_mutBorrow
    obtain ⟨p₂, c₂, rfl, hp₂, hc₂⟩ := hw'.inv_mutBorrow
    exact .mutBorrowExists rfl rfl hmρ hge hnf
      (hp₁.compat_ofSym ζ hp₂ hcp hwv.2.1 hww.2.1 hcv.2.1 hcw.2.1 hD)
      (ihc hX hwv.2.2 hww.2.2 hcv.2.2 hcw.2.2 c₁ c₂ hc₁ hc₂)
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hmρ hle hnf _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    obtain ⟨τ₂, rfl, h₂⟩ := hw'.inv_mutLoan
    exact .sharedMutLoanExists rfl rfl hmρ hle hnf
      (ih (ExtLftCtx.disj_seal Γ) hwv hww hcv.2 hcw.2 τ₁ τ₂ (h₁.mono Γ.seal_forbidden_subset)
        (h₂.mono Γ.seal_forbidden_subset))
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hmρ hge hle hnf hcp _ _ ihc
      ihf hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
    obtain ⟨p₂, c₂, f₂, rfl, hp₂, hc₂, hf₂⟩ := hw'.inv_resLoan
    exact .sharedResLoanExists rfl rfl hmρ hge hle hnf
      (hp₁.compat_ofSym ζ hp₂ hcp hwv.2.2.1 hww.2.2.1 hcv.2.1 hcw.2.1 hD)
      (ihc hX hwv.2.2.2.1 hww.2.2.2.1 hcv.2.2.1 hcw.2.2.1 c₁ c₂ hc₁ hc₂)
      (ihf (ExtLftCtx.disj_seal Γ) hwv.2.2.2.2 hww.2.2.2.2 hcv.2.2.2.2 hcw.2.2.2.2 f₁ f₂
        (hf₁.mono Γ.seal_forbidden_subset) (hf₂.mono Γ.seal_forbidden_subset))
  case sharedResBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hmρ hle hge hnf hcp hcf hX hwv hww
      hcv hcw v' w' hv' hw'
    subst he₀ he₁
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
    obtain ⟨p₂, f₂, rfl, hp₂, hf₂⟩ := hw'.inv_resBorrow
    exact .sharedResBorrowExists rfl rfl hmρ hle hge hnf
      (hp₁.compat_ofSym ζ hp₂ hcp hwv.2.1 hww.2.1 hcv.2.1 hcw.2.1 hD)
      (hf₁.compat_ofSym ζ hf₂ hcf hwv.2.2 hww.2.2 hcv.2.2.2 hcw.2.2.2 hD)
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ T T_d αs τs τf he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf hX hwv
      hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwe := Value.WellFormedL.substSymbols' ζ hD hwv hcv
    have hce := Value.ClosedIn.substSymbols' ζ hcv
    have hwX := Value.WellFormedL.substSymbols' ζ hD hww hcw
    have hcX := Value.ClosedIn.substSymbols' ζ hcw
    have hwvA := hwv
    simp only [Value.substSymbols] at hv' hw' hwe hce hwX hcX
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    simp only [List.length_map] at hlen₁
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ (τs[j].substSymbols ζ) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hnα : ∀ a, some a ∈ αs → a ∉ Γ.forbidden := ExtLftCtx.not_mem_of_notForbidden hnfα
    have hnγ : ∀ a, some a ∈ T_d.existsArgs 0 ρ → a ∉ Γ.forbidden :=
      ExtLftCtx.not_mem_forbidden_existsArgs hnfρ
    have hA : ExtSubtype D Δ Γ.seal Α m (.adt T (αs.map LftVar.ofOpt) τs₁)
        (.cons T 0 τs₁ (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ))) :=
      .sharedAdtStructView rfl rfl hmρ hd hctor hsv hlenα (by omega)
        (fun i hi => (hnfα i hi).mono Γ.seal_forbidden_subset)
        (fun j hj => ((e₁ j hj (by omega)).noForbidden
          ((hnfτ j (by omega)).substSymbols ζ)).mono Γ.seal_forbidden_subset)
        (hnfρ.mono Γ.seal_forbidden_subset) rfl
    have hw₁ := hv'.wf hwe
    have hc₁ := hv'.closed hce
    have hwb := (hA.wellFormedL_iff hD hc₁).mp hw₁
    have hcb := (hA.closed_iff hD).mp hc₁
    have hf : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length)
        (hk₁ : k < (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ)).length),
        ExpandRel D Δ Γ ((T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ))[k].substSymbols ζ)
          (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ))[k] := fun k hk hk₁ =>
      ExpandRel.fieldTypesSym ζ hD hd (by omega) hwvA hcv.2 (by omega) e₁ hnτ subset_rfl hnα hnγ
        k hk hk₁
    have hnX : Γ.NoForbidden (.cons T 0 τs ((T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).map
        (Value.substSymbols ζ))) := by
      refine ExtLftCtx.NoForbidden.cons_of fun υ hυ => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hυ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      exact (ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hnτ k hk).substSymbols ζ
    have hn₁ : ∀ τ ∈ τs₁, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).substSymbols ζ)
    have hXb : ExpandRel D Δ Γ (.cons T 0 τs ((T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).map
        (Value.substSymbols ζ))) (.cons T 0 τs₁ (T_d.fieldTypes 0 αs τs₁ (T_d.existsArgs 0 ρ))) := by
      refine Or.inr ⟨.cons rfl rfl (by omega) (fun i hi => ?_) (by simp [TypeDecl.fieldTypes])
        (fun k hk => ?_), hnX, ExtLftCtx.NoForbidden.cons_of fun υ hυ => ?_, hcb, hwb⟩
      · exact (e₁ i (by omega) hi).compat_selfSym ζ
          ((Value.WellFormedL.adt_iff.mp hwvA).2 _ (List.getElem_mem hi))
          (hcv.2 _ (List.getElem_mem hi)) hD
      · have hk' : k < (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length := by
          simpa using hk
        simp only [List.getElem_map]
        exact (hf k hk' (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk')).layout
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hn₁ k hk
    exact .transRule hA (hXb.layoutBoth hD hw' hnX hwX hcX rfl Γ.seal_forbidden_subset Α m)
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ
      hnfρ hf hlenυ hsplit hlenΓ _ ih hX hwv hww hcv hcw v' w' hv' hw'
    subst he₀ he₁ hf
    have hwwA := hww
    unfold_wfr hwv hww
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcv hcw
    simp only [Value.substSymbols] at hv' hw'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, ht₁⟩, hlen₁, h₁⟩ := hv'.inv_cons
    obtain ⟨τs₂, rfl, hlen₂, h₂⟩ := hw'.inv_adt
    simp only [List.length_map] at hlen₁ hlen₂
    have e₂ : ∀ j (hj : j < τs₂.length) (hj' : j < τs'.length),
        ExpandRel D Δ Γ (τs'[j].substSymbols ζ) τs₂[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₂ j hj
    have hnτ : ∀ τ ∈ τs', Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    refine .sharedConsAdtView rfl rfl hmρ hd hn hlenα (by omega) (fun j hj => ?_) hnfα
      (fun j hj => ?_) hnfρ rfl (by omega) hsplit (by omega) (fun k hk hk' => ?_)
    · have hj₂ : j < τs'.length := by omega
      exact (ht₁ j hj).symm.trans ((hc j (by omega)).trans
        ((e₂ j (by omega) hj₂).compat_selfSym ζ (hww.2 _ (List.getElem_mem hj₂))
          (hcw.2 _ (List.getElem_mem hj₂)) hD))
    · exact (e₂ j hj (by omega)).noForbidden ((hnfτ j (by omega)).substSymbols ζ)
    · have hk₀ : k < υs.length := by omega
      have hkΓ : k < Γs.length := by omega
      have hkf : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      have hF := hsplit.forbidden_subset k hkΓ
      have f₁ := h₁ k hk
      simp only [List.getElem_map] at f₁
      exact ih k hk₀ hkf (ExtLftCtx.disj_split hX hsplit k hkΓ)
        (hwv.2.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_wellFormedL hD hd hwwA k hkf (Values.LC_iff.mpr hcw.2))
        (hcv.2 _ (List.getElem_mem hk₀))
        (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hcw.2) k hkf)
        _ _ (f₁.mono hF)
        (ExpandRel.fieldTypesSym ζ hD hd hn hwwA hcw.2 (by omega) e₂ hnτ hF
          (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF hm))
          (fun a ha hm => ExtLftCtx.not_mem_forbidden_existsArgs hnfρ a ha (hF hm)) k hkf hk')
  case covariant =>
    intro Γ m τ τ' _ ih hX hwv hww hcv hcw v' w' hv' hw'
    exact .covariant (ih hX hwv hww hcv hcw v' w' hv' hw')
  case contravariant =>
    intro Γ m τ τ' _ ih hX hwv hww hcv hcw v' w' hv' hw'
    exact .contravariant (ih hX hww hwv hcw hcv w' v' hw' hv')
  case invariant =>
    intro Γ m τ τ' _ _ ih₁ ih₂ hX hwv hww hcv hcw v' w' hv' hw'
    exact .invariant (ih₁ hX hwv hww hcv hcw v' w' hv' hw') (ih₂ hX hww hwv hcw hcv w' v' hw' hv')
  case fVar =>
    intro Γ α Α inside v a hv htv hX hw hc v' hv'
    subst hv
    simp only [Value.substSymbols] at hv'
    rw [hv'.inv_var]
    exact .var rfl htv
  case fBox =>
    intro Γ α Α inside v τ hv _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_box
    exact .box rfl (ih hX hw hc τ₁ h₁)
  case fLit =>
    intro Γ α Α inside v τ_lit hv hX hw hc v' hv'
    subst hv
    simp only [Value.substSymbols] at hv'
    rw [hv'.inv_lit]
    exact .lit rfl
  case fShrBorrow =>
    intro Γ α Α inside v β τ hv hnf hX hw hc v' hv'
    subst hv
    have hnf' := hv'.noForbidden (hnf.substSymbols ζ)
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, -⟩ := hv'.inv_shrBorrow
    exact .shrBorrow rfl hnf'
  case fBot =>
    intro Γ α Α inside v τ hv hX hw hc v' hv'
    subst hv
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, -⟩ := hv'.inv_bot
    exact .bot rfl
  case fFnPtr =>
    intro Γ α Α inside v n C τs τ hv hnf hX hw hc v' hv'
    subst hv
    have hnf' := hv'.noForbidden (hnf.substSymbols ζ)
    simp only [Value.substSymbols] at hv'
    obtain ⟨τs₁, τ₁, rfl⟩ := hv'.inv_fnPtr
    exact .fnPtr rfl hnf'
  case fTuple =>
    intro Γ α Α inside v τs Γs hv hsplit hlenΓ _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_tuple
    simp only [List.length_map] at hlen₁
    refine .tuple rfl hsplit (by omega) (fun i hi => ?_)
    have hi₀ : i < τs.length := by omega
    have hF := hsplit.forbidden_subset i (by omega)
    have e₁ := h₁ i hi
    simp only [List.getElem_map] at e₁
    exact ih i hi₀ (ExtLftCtx.disj_split hX hsplit i (by omega)) (hw _ (List.getElem_mem hi₀))
      (hc _ (List.getElem_mem hi₀)) _ (e₁.mono hF)
  case fMutLoan =>
    intro Γ α Α inside v β τ hv hnf _ hor ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_mutLoan
    exact .mutLoan rfl hnf (ih (ExtLftCtx.disj_seal Γ) hw hc.2 τ₁ (h₁.mono Γ.seal_forbidden_subset))
      hor
  case fShrLoan =>
    intro Γ α Α inside v β τ hv hnf _ hor ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨τ₁, rfl, h₁⟩ := hv'.inv_shrLoan
    exact .shrLoan rfl hnf
      (ih (ExtLftCtx.disj_restrict hX β) hw hc.2 τ₁ (h₁.mono (Γ.restrict_forbidden_subset β))) hor
  case fMutBorrow =>
    intro Γ α Α inside v β τ_p τ_c hv hnf _ _ ihs ihf hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨p₁, c₁, rfl, hp₁, hc₁⟩ := hv'.inv_mutBorrow
    exact .mutBorrow rfl hnf
      (ihs (ExtLftCtx.disj_kill hX β) hw.2.2 hw.2.1 hc.2.2 hc.2.1 c₁ p₁
        (hc₁.mono (ExtLftCtx.forbidden_kill Γ β)) (hp₁.mono (ExtLftCtx.forbidden_kill Γ β)))
      (ihf hX hw.2.2 hc.2.2 c₁ hc₁)
  case fResBorrow =>
    intro Γ α Α inside v α' β τ_p τ_f hv _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    have hwm : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p).WellFormedL D Δ :=
      Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
    have hcm : (Value.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p).Closed :=
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    have hwme := Value.WellFormedL.substSymbols' ζ hD hwm hcm
    have hcme := Value.ClosedIn.substSymbols' ζ hcm
    simp only [Value.substSymbols] at hwme hcme
    rcases hv'.eq_or_noForbidden with h₁ | h₁
    · subst h₁
      exact .resBorrow rfl (ih hX hwm hcm _ (by simp only [Value.substSymbols]; exact ExpandRel.self _))
    · obtain ⟨p₁, f₁, rfl, hp₁, hf₁⟩ := hv'.inv_resBorrow
      obtain ⟨-, hnp, hβ, hnf⟩ := h₁.resBorrow_parts
      exact .resBorrow rfl (ih hX hwm hcm _ (by
        simpa only [Value.substSymbols] using ExpandRel.mutBorrow_congr
          (ExtLftCtx.NoForbidden.mutBorrow_of hβ hnf hnp) hwme hcme hf₁ hp₁))
  case fResLoan =>
    intro Γ α Α inside v α' β τ_p τ_c τ_f hv _ _ ih₁ ih₂ hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    have hwm : (Value.mutBorrow (α' >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
      Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
    have hcm : (Value.mutBorrow (α' >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hwl : (Value.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f).WellFormedL D Δ :=
      Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2
    have hcl : (Value.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f).Closed :=
      ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    have hwme := Value.WellFormedL.substSymbols' ζ hD hwm hcm
    have hcme := Value.ClosedIn.substSymbols' ζ hcm
    have hwle := Value.WellFormedL.substSymbols' ζ hD hwl hcl
    have hcle := Value.ClosedIn.substSymbols' ζ hcl
    simp only [Value.substSymbols] at hwme hcme hwle hcle
    rcases hv'.eq_or_noForbidden with h₁ | h₁
    · subst h₁
      exact .resLoan rfl (ih₁ hX hwm hcm _ (by simp only [Value.substSymbols]; exact ExpandRel.self _))
        (ih₂ hX hwl hcl _ (by simp only [Value.substSymbols]; exact ExpandRel.self _))
    · obtain ⟨p₁, c₁, f₁, rfl, hp₁, hc₁, hf₁⟩ := hv'.inv_resLoan
      obtain ⟨hα, hnp, hnc, hβ, hnf⟩ := h₁.resLoan_parts
      exact .resLoan rfl
        (ih₁ hX hwm hcm _ (by
          simpa only [Value.substSymbols] using ExpandRel.mutBorrow_congr
            (ExtLftCtx.NoForbidden.mutBorrow_of hα hnp hnc) hwme hcme hp₁ hc₁))
        (ih₂ hX hwl hcl _ (by
          simpa only [Value.substSymbols] using ExpandRel.mutLoan_congr
            (ExtLftCtx.NoForbidden.mutLoan_of hβ hnf) hwle hcle hf₁))
  case fAdt =>
    intro Γ α Α inside v T T_d αs' τs hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    simp only [List.length_map] at hlen₁
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ (τs[j].substSymbols ζ) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    refine .adt rfl hd hlenα (by omega) hnfα
      (fun j hj => (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).substSymbols ζ)) hlft
      (fun j hj hf => ?_)
    have hj₀ : j < τs.length := by omega
    exact ih j hj₀ hf (ExtLftCtx.disj_seal Γ) (hw.2 _ (List.getElem_mem hj₀))
      (hc.2 _ (List.getElem_mem hj₀)) _ ((e₁ j hj hj₀).mono Γ.seal_forbidden_subset)
  case fCons =>
    intro Γ α Α inside v T T_d n τs υs Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, -⟩, hlen₁, h₁⟩ := hv'.inv_cons
    simp only [List.length_map] at hlen₁
    refine .cons rfl hd (by omega) hn (by omega) hsplit (by omega) (fun k hk => ?_)
    have hk₀ : k < υs.length := by omega
    have hF := hsplit.forbidden_subset k (by omega)
    have e₁ := h₁ k hk
    simp only [List.getElem_map] at e₁
    exact ih k hk₀ (ExtLftCtx.disj_split hX hsplit k (by omega)) (hw.2.2 _ (List.getElem_mem hk₀))
      (hc.2 _ (List.getElem_mem hk₀)) _ (e₁.mono hF)
  case fConsExists =>
    intro Γ Γ' α Α inside v T T_d n τs υs γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit
      hlenΓ _ ih hX hw hc v' hv'
    subst hv hΓ
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨ts₁, υs₁, rfl, ⟨hlt₁, -⟩, hlen₁, h₁⟩ := hv'.inv_cons
    simp only [List.length_map] at hlen₁
    have hX' := ExtLftCtx.disj_extendC
      (ExtLftCtx.disj_withExists hX (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset)))
      (LftOptConstraint.leEach α γs)
    refine .consExists rfl hd (by omega) hn (by omega) hlenγ hsub hnodup rfl hsplit (by omega)
      (fun k hk => ?_)
    have hk₀ : k < υs.length := by omega
    have hF := (hsplit.forbidden_subset k (by omega)).trans
      (ExtLftCtx.forbidden_withExists_extendC Γ
        (Finset.sdiff_subset (s := Γ.exists) (t := γs.toFinset)) _)
    have e₁ := h₁ k hk
    simp only [List.getElem_map] at e₁
    exact ih k hk₀ (ExtLftCtx.disj_split hX' hsplit k (by omega))
      (hw.2.2 _ (List.getElem_mem hk₀)) (hc.2 _ (List.getElem_mem hk₀)) _ (e₁.mono hF)
  case fStruct =>
    intro Γ α Α inside v T T_d αs' τs τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit
      hlenΓ _ ih hX hw hc v' hv'
    subst hv hf
    have hwA := hw
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨τs₁, rfl, hlen₁, h₁⟩ := hv'.inv_adt
    simp only [List.length_map] at hlen₁
    have e₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
        ExpandRel D Δ Γ (τs[j].substSymbols ζ) τs₁[j] := fun j hj _ => by
      simpa only [List.getElem_map] using h₁ j hj
    have hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ := fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hnfτ j hj
    have hn₀ : 0 < T_d.constructors.length := by omega
    refine .struct rfl hd hlenα (by omega) hone hnoex hnfα
      (fun j hj => (e₁ j hj (by omega)).noForbidden ((hnfτ j (by omega)).substSymbols ζ)) rfl
      hsplit hlenΓ (fun k hk hk' => ?_)
    have hkf : k < (T_d.fieldTypes 0 αs' τs []).length := by
      simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
      exact hk'
    have hF := hsplit.forbidden_subset k hk
    exact ih k hk hkf (ExtLftCtx.disj_split hX hsplit k hk)
      (TypeDecl.fieldTypes_wellFormedL hD hd hwA k hkf (Values.LC_iff.mpr hc.2))
      (TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hc.2) k hkf) _
      (ExpandRel.fieldTypesSym ζ hD hd hn₀ hwA hc.2 (by omega) e₁ hnτ hF
        (fun a ha hm => ExtLftCtx.not_mem_of_notForbidden hnfα a ha (hF hm))
        (fun a ha => absurd ha List.not_mem_nil) k hkf hk')
  case fSymbolic =>
    intro Γ α Α inside v s τ_lit hv hX hw hc v' hv'
    subst hv
    simp only [Value.substSymbols] at hv'
    rw [hv'.inv_symbolic]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ α Α inside v τ₀ τ₁ s hv _ _ ih₀ ih₁ hX hw hc v' hv'
    subst hv
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substSymbols] at hv'
    obtain ⟨a₀, a₁, rfl, h₀, h₁⟩ := hv'.inv_ifThenElse
    exact .ifThenElse rfl (ih₀ hX hw.2.1 hc.1 a₀ h₀) (ih₁ hX hw.2.2 hc.2 a₁ h₁)

/-- **Symbol renaming preserves extended subtyping** between structurally
    well-formed types closed outside their layout annotations, in a context whose bindable
    lifetimes are not consumed (`exists(Γ) ∩ consumed(Γ) = ∅`). -/
theorem ExtSubtype.substSymbolsRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value}
    (ζ : SymbolId → SymbolId)
    (h : ExtSubtype D Δ Γ Α m v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    ExtSubtype D Δ Γ Α m (v.substSymbols ζ) (w.substSymbols ζ) :=
  (renameSymbolsBlock hD ζ).1 h hX hw ((h.wellFormedL_iff hD hcv).mp hw) hcv ((h.closed_iff hD).mp hcv)
    _ _ (ExpandRel.self _) (ExpandRel.self _)

/-- **Symbol renaming preserves extended forgettability** of structurally
    well-formed types closed outside their layout annotations, in a context whose bindable
    lifetimes are not consumed. -/
theorem ExtForgettable.substSymbolsRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool}
    {v : Value} (ζ : SymbolId → SymbolId)
    (h : ExtForgettable D Δ Γ μ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    ExtForgettable D Δ Γ μ Α inside (v.substSymbols ζ) :=
  (renameSymbolsBlock hD ζ).2 h hX hw hc _ (ExpandRel.self _)

end BorrowCheck.BC

end
