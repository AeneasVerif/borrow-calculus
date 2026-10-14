/-
  BorrowCheck.BC.Proofs.HR.ClosedRec — induction on subtyping derivations
  between locally closed values.

  `Subtype-Trans` (and `SharedSubtype-Trans`) may route a derivation between
  locally closed values through a value that is not locally closed, so an
  induction on such a derivation cannot assume that every value it meets is
  locally closed. Sanitizing (`HR/Closing.lean`) is a homomorphism of the
  subtyping judgements whose image only contains locally closed values.

  `subtypeBlock_closedRec` packages this: to prove a property `P` of every
  derivation, it suffices to prove the cases of the recursor of the subtyping
  block for the motives "`P`, when every compared value is well formed and
  locally closed", provided `P` is monotone in the context (for
  `Subtype-FnPtr`, whose sanitized premises live in contexts killing more
  lifetimes) and in the shared-loan index (for the `filterLe` premises), and
  transitive between well-formed, locally closed values (the transitivity
  cases are not asked for). The
  conclusion is `P` of the sanitized endpoints, which are the endpoints
  themselves when they are locally closed. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.Tactics.CasesProp

@[expose] public section

namespace BorrowCheck.BC

/- The minor premises of the recursor of the subtyping block (shared
    subtyping, its variance-indexed form, subtyping, its variance-indexed
    form, forgettability), for given motives, implying `Goal`, except the two
    transitivity cases (`SharedSubtype-Trans`, `Subtype-Trans`), whose
    intermediate value need not be locally closed. Proof-only. -/
derive_cases_prop SubtypeBlock.Cases from SharedSubtype.rec omitting [2, 33]

section ClosedRecHelpers

variable {D : DeclCtx} {Δ : TyVarCtx}

private theorem fin₂ (hD : D.WellFormed) {v w : Value}
    (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    (v.sanitize []).WellFormedRec D Δ ∧ (w.sanitize []).WellFormedRec D Δ ∧
      (v.sanitize []).LC [] ∧ (w.sanitize []).LC [] :=
  ⟨(Value.WellFormedRec.sanitize_iff hD v []).mpr hv,
    (Value.WellFormedRec.sanitize_iff hD w []).mpr hw,
    Value.LC_sanitize v [], Value.LC_sanitize w []⟩

private theorem fin₁ (hD : D.WellFormed) {v : Value} (hv : v.WellFormedRec D Δ) :
    (v.sanitize []).WellFormedRec D Δ ∧ (v.sanitize []).LC [] :=
  ⟨(Value.WellFormedRec.sanitize_iff hD v []).mpr hv, Value.LC_sanitize v []⟩

private theorem ssan (hD : D.WellFormed) {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    SharedSubtype D Δ Γ (v.sanitize []) (w.sanitize []) :=
  (subtypeBlock_sanitize hD).1 h hv hw

private theorem tsan (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    Subtype D Δ Γ (Α.image (LftVar.sanitize [])) (v.sanitize []) (w.sanitize []) :=
  (subtypeBlock_sanitize hD).2.1 h hv hw

private theorem tsan₀ (hD : D.WellFormed) {Γ : LftCtx} {v w : Value}
    (h : Subtype D Δ Γ ∅ v w) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    Subtype D Δ Γ ∅ (v.sanitize []) (w.sanitize []) := by
  simpa only [Finset.image_empty] using tsan hD h hv hw

private theorem fsan (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {v : Value} (h : Forgettable D Δ Γ Α inside v) (hv : v.WellFormedRec D Δ) :
    Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []) :=
  (subtypeBlock_sanitize hD).2.2 h hv

private theorem svsan (hD : D.WellFormed) {Γ : LftCtx} {p : Variance} {v w : Value}
    (h : SharedSubtypeV D Δ Γ p v w) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    SharedSubtypeV D Δ Γ p (v.sanitize []) (w.sanitize []) := by
  cases h with
  | covariant h => exact .covariant (ssan hD h hv hw)
  | contravariant h => exact .contravariant (ssan hD h hw hv)
  | invariant h₀ h₁ => exact .invariant (ssan hD h₀ hv hw) (ssan hD h₁ hw hv)

private theorem tvsan (hD : D.WellFormed) {Γ : LftCtx} {p : Variance} {v w : Value}
    (h : SubtypeV D Δ Γ p v w) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    SubtypeV D Δ Γ p (v.sanitize []) (w.sanitize []) := by
  cases h with
  | covariant h => exact .covariant (tsan₀ hD h hv hw)
  | contravariant h => exact .contravariant (tsan₀ hD h hw hv)
  | invariant h₀ h₁ => exact .invariant (tsan₀ hD h₀ hv hw) (tsan₀ hD h₁ hw hv)

end ClosedRecHelpers

set_option hygiene false in
/-- Sanitized well-formedness and local closure of both endpoints, unfolded. -/
local macro "fin2" : tactic => `(tactic| (
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Value.sanitize] at hws hws' hls hls' ⊢))

set_option hygiene false in
/-- Sanitized well-formedness and local closure of the value, unfolded. -/
local macro "fin1" : tactic => `(tactic| (
    obtain ⟨hws, hls⟩ := fin₁ hD hw
    simp only [Value.sanitize] at hws hls ⊢))

/-- **Induction between locally closed values.** -/
theorem subtypeBlock_closedRec {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (P₁ : LftCtx → Value → Value → Prop)
    (P₂ : LftCtx → Variance → Value → Value → Prop)
    (P₃ : LftCtx → LftSet → Value → Value → Prop)
    (P₄ : LftCtx → Variance → Value → Value → Prop)
    (P₅ : LftCtx → LftSet → Bool → Value → Prop)
    (hΓ₁ : ∀ {Γ Γ' : LftCtx} {v w : Value}, Ctx.Le Γ Γ' → P₁ Γ v w → P₁ Γ' v w)
    (hΓ₃ : ∀ {Γ Γ' : LftCtx} {Α : LftSet} {v w : Value},
      Ctx.Le Γ Γ' → P₃ Γ Α v w → P₃ Γ' Α v w)
    (hΑ₃ : ∀ {Γ : LftCtx} {Α Α' : LftSet} {v w : Value},
      (∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) → P₃ Γ Α v w → P₃ Γ Α' v w)
    (htrans₁ : ∀ {Γ : LftCtx} {u v w : Value},
      u.WellFormedRec D Δ → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      u.LC [] → v.LC [] → w.LC [] → P₁ Γ u v → P₁ Γ v w → P₁ Γ u w)
    (htrans₃ : ∀ {Γ : LftCtx} {Α : LftSet} {u v w : Value},
      u.WellFormedRec D Δ → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      u.LC [] → v.LC [] → w.LC [] → P₃ Γ Α u v → P₃ Γ Α v w → P₃ Γ Α u w) :
    SubtypeBlock.Cases D Δ
      (fun Γ v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        v.LC [] → w.LC [] → P₁ Γ v w)
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        v.LC [] → w.LC [] → P₂ Γ p v w)
      (fun Γ Α v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        v.LC [] → w.LC [] → P₃ Γ Α v w)
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        v.LC [] → w.LC [] → P₄ Γ p v w)
      (fun Γ Α inside v _ => v.WellFormedRec D Δ → v.LC [] → P₅ Γ Α inside v)
      ((∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
          v.WellFormedRec D Δ → w.WellFormedRec D Δ →
          P₁ Γ (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
          v.WellFormedRec D Δ → w.WellFormedRec D Δ →
          P₃ Γ (Α.image (LftVar.sanitize [])) (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
          Forgettable D Δ Γ Α inside v → v.WellFormedRec D Δ →
          P₅ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))) := by
  intro m_sRefl m_sLiteralValue m_sMutBorrow m_sShrBorrow m_sMutLoan
    m_sShrLoan m_sResBorrow m_sResBorrowActivate m_sResBorrowRight m_sResLoan
    m_sResLoanActivate m_sResLoanDeadRight m_sBox m_sTuple m_sBot m_sMutLoanDeadLeft
    m_sShrLoanLeft m_sMutLoanRight m_sShrLoanRight m_sAdt m_sCons m_sConsAdt
    m_sAdtStruct m_sFnPtr m_sSymbolicElim m_sSymbolicSubtype m_sIfThenElse m_sCovariant
    m_sContravariant m_sInvariant m_refl m_literalValue m_mutBorrow
    m_shrBorrow m_mutLoan m_shrLoan m_resBorrow m_resBorrowActivate m_resBorrowRight
    m_resLoan m_resLoanActivate m_resLoanDeadRight m_shrLoanSubsumed m_box m_tuple
    m_bot m_mutLoanDeadLeft m_shrLoanDeadLeft m_mutLoanRight m_mutLoanSame
    m_shrLoanRight m_adt m_cons m_consAdt m_adtStruct m_fnPtr m_symbolicElim
    m_symbolicSubtype m_ifThenElse m_covariant m_contravariant m_invariant m_fVar
    m_fBox m_fTuple m_fLit m_fMutBorrow m_fShrBorrow m_fMutLoan m_fShrLoan m_fResBorrow
    m_fResLoan m_fAdt m_fCons m_fStruct m_fBot m_fFnPtr m_fSymbolic m_fIfThenElse
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₁ Γ (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₂ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₃ Γ (Α.image (LftVar.sanitize [])) (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₄ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedRec D Δ →
        P₅ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
        ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
        ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
        ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
        ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
        ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
        ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan
        ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot
        ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt
        ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
        ?covariant ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
        ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct
        ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₁ Γ (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₂ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₃ Γ (Α.image (LftVar.sanitize [])) (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₄ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedRec D Δ →
        P₅ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
        ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
        ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
        ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
        ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
        ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
        ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan
        ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot
        ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt
        ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
        ?covariant ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
        ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct
        ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse,
    @Forgettable.rec D Δ
      (fun Γ v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₁ Γ (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₂ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₃ Γ (Α.image (LftVar.sanitize [])) (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        P₄ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedRec D Δ →
        P₅ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
        ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
        ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
        ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
        ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
        ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
        ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan
        ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot
        ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt
        ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
        ?covariant ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
        ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct
        ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse⟩
  case sRefl =>
    intro Γ v w he hw hw'
    subst he
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sRefl rfl hws hws' hls hls'
  case sTransRule =>
    intro Γ v u w h₀ _ ih₀ ih₁ hw hw'
    have hwu := (h₀.wellFormedRec_iff hD).mp hw
    obtain ⟨hws, hwus, hls, hlus⟩ := fin₂ hD hw hwu
    obtain ⟨hws', hls'⟩ := fin₁ hD hw'
    exact htrans₁ hws hwus hws' hls hlus hls' (ih₀ hw hwu) (ih₁ hwu hw')
  case sLiteralValue =>
    intro Γ v w lit he₀ he₁ hw hw'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Value.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_sLiteralValue (lit := .bool b) rfl rfl hws hws' hls hls'
    | u32 n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Value.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_sLiteralValue (lit := .u32 n) rfl rfl hws hws' hls hls'
    | i32 n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Value.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_sLiteralValue (lit := .i32 n) rfl rfl hws hws' hls hls'
  case sMutBorrow =>
    intro Γ v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw'
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
    obtain ⟨-, hwp', hwc'⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw'
    fin2
    exact m_sMutBorrow rfl rfl hl.sanitize_nil (ssan hD hp hwp' hwp) (ssan hD hc hwc hwc')
      (fun _ _ _ _ => ihp hwp' hwp) (fun _ _ _ _ => ihc hwc hwc') hws hws' hls hls'
  case sShrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrBorrow_iff.mp hw
    have hwτ' := Value.WellFormedRec.shrBorrow_iff.mp hw'
    fin2
    exact m_sShrBorrow rfl rfl hl.sanitize_nil (ssan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ') hws hws' hls hls'
  case sMutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.mutLoan_iff.mp hw
    have hwτ' := Value.WellFormedRec.mutLoan_iff.mp hw'
    fin2
    exact m_sMutLoan rfl rfl hl.sanitize_nil (ssan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ') hws hws' hls hls'
  case sShrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrLoan_iff.mp hw
    have hwτ' := Value.WellFormedRec.shrLoan_iff.mp hw'
    fin2
    exact m_sShrLoan rfl rfl (ssan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ')
      hws hws' hls hls'
  case sResBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
    obtain ⟨-, hwp', hwf'⟩ := Value.WellFormedRec.resBorrow_iff.mp hw'
    fin2
    exact m_sResBorrow rfl rfl hl₀.sanitize_nil hl₁.sanitize_nil (ssan hD hp hwp hwp')
      (ssan hD hf hwf' hwf) (fun _ _ _ _ => ihp hwp hwp') (fun _ _ _ _ => ihf hwf' hwf)
      hws hws' hls hls'
  case sResBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    fin2
    exact m_sResBorrowActivate rfl rfl hd.sanitize_nil hws hws' hls hls'
  case sResBorrowRight =>
    intro Γ v w α β p f he₀ he₁ hw hw'
    subst he₀; subst he₁
    fin2
    exact m_sResBorrowRight rfl rfl hws hws' hls hls'
  case sResLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihc ihf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, hwf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
    obtain ⟨-, -, -, hwc', hwf'⟩ := Value.WellFormedRec.resLoan_iff.mp hw'
    fin2
    exact m_sResLoan rfl rfl hl₀.sanitize_nil hl₁.sanitize_nil (Compat.sanitize hD hp hwp)
      (ssan hD hc hwc hwc') (ssan hD hf hwf hwf') (fun _ _ _ _ => ihc hwc hwc')
      (fun _ _ _ _ => ihf hwf hwf') hws hws' hls hls'
  case sResLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, -⟩ := Value.WellFormedRec.resLoan_iff.mp hw
    fin2
    exact m_sResLoanActivate rfl rfl hd.sanitize_nil (Compat.sanitize hD hpc hwp)
      (Compat.sanitize hD hcf hwc) hws hws' hls hls'
  case sResLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, -⟩ := Value.WellFormedRec.resLoan_iff.mp hw'
    fin2
    exact m_sResLoanDeadRight rfl rfl hd.sanitize_nil (Compat.sanitize hD hpc hwp)
      (Compat.sanitize hD hcf hwc) hws hws' hls hls'
  case sBox =>
    intro Γ v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.box_iff.mp hw
    have hwτ' := Value.WellFormedRec.box_iff.mp hw'
    fin2
    exact m_sBox rfl rfl (ssan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ') hws hws' hls hls'
  case sTuple =>
    intro Γ v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    have hwv := Value.WellFormedRec.tuple_iff.mp hw
    have hww := Value.WellFormedRec.tuple_iff.mp hw'
    fin2
    refine m_sTuple rfl rfl (by simpa using hlen) (fun i hi => ?_) (fun i hi => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ssan hD (ht i hi) (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi)))
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih i hi (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi)))
  case sBot =>
    intro Γ v w τ τ_p he₀ he₁ hc hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.bot_iff.mp hw'
    fin2
    exact m_sBot rfl rfl (Compat.sanitize hD hc hw) hws hws' hls hls'
  case sMutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.mutLoan_iff.mp hw
    fin2
    exact m_sMutLoanDeadLeft rfl rfl hd.sanitize_nil (ssan hD ht hwτ hw')
      (fun _ _ _ _ => ih hwτ hw') hws hws' hls hls'
  case sShrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrLoan_iff.mp hw
    fin2
    exact m_sShrLoanLeft rfl rfl (ssan hD ht hwτ hw') (fun _ _ _ _ => ih hwτ hw')
      hws hws' hls hls'
  case sMutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ' := Value.WellFormedRec.mutLoan_iff.mp hw'
    fin2
    refine m_sMutLoanRight rfl rfl ?_ ?_ hws hws' hls hls'
    · rw [LftCtx.kill_sanitize_nil]
      exact ssan hD ht hw hwτ'
    · intro _ _ _ _
      rw [LftCtx.kill_sanitize_nil]
      exact ih hw hwτ'
  case sShrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ' := Value.WellFormedRec.shrLoan_iff.mp hw'
    fin2
    exact m_sShrLoanRight rfl rfl (ssan hD ht hw hwτ') (fun _ _ _ _ => ih hw hwτ')
      hws hws' hls hls'
  case sAdt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw'
    subst he₀; subst he₁
    have hwv := (Value.WellFormedRec.adt_iff.mp hw).2
    have hww := (Value.WellFormedRec.adt_iff.mp hw').2
    fin2
    refine m_sAdt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlen)
      (fun j hj => ?_) (fun j hj => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hl i hi).sanitize_nil
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact svsan hD (ht j hj) (hwv _ (List.getElem_mem hj))
        (hww _ (List.getElem_mem (hlen ▸ hj)))
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih j hj (hwv _ (List.getElem_mem hj))
        (hww _ (List.getElem_mem (hlen ▸ hj)))
  case sCons =>
    intro Γ v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    obtain ⟨hwt, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw
    obtain ⟨-, -, hww⟩ := Value.WellFormedRec.cons_iff.mp hw'
    fin2
    refine m_sCons rfl rfl (by simpa using hlent) (fun j hj => ?_) (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj) (hwt _ (List.getElem_mem hj))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hv k hk) (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
  case sConsAdt =>
    intro Γ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    obtain ⟨hwt, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw
    have harity := TypeDecl.fieldTypes_wellFormedRec (n := n) hD hd hw'
    fin2
    refine m_sConsAdt (τf := (T_d.fieldTypes n αs us).map (Value.sanitize [])) rfl rfl hd
      (by simpa using hlenα) (by simpa using hlent) (fun j hj => ?_) hn
      (TypeDecl.sanitize_fieldTypes hD hd n αs us).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj) (hwt _ (List.getElem_mem hj))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hv k hk) (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
  case sAdtStruct =>
    intro Γ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hwt := (Value.WellFormedRec.adt_iff.mp hw).2
    obtain ⟨-, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw'
    have harity := TypeDecl.fieldTypes_wellFormedRec (n := 0) hD hd hw
    fin2
    refine m_sAdtStruct (τf := (T_d.fieldTypes 0 αs ts).map (Value.sanitize [])) rfl rfl hd
      (by simpa using hlenα) hone (by simpa using hlent) (fun j hj => ?_)
      (TypeDecl.sanitize_fieldTypes hD hd 0 αs ts).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj) (hwt _ (List.getElem_mem hj))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hv k hk) (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
  case sFnPtr =>
    intro Γ v w n C C' τs τs' τ τ' he₀ he₁ hlen L hC hs h ihs ih hw hw'
    subst he₀; subst he₁
    obtain ⟨hτs₀, hτ₀⟩ := Value.WellFormedRec.fnPtr_iff.mp hw
    obtain ⟨hτs₁, hτ₁⟩ := Value.WellFormedRec.fnPtr_iff.mp hw'
    fin2
    refine m_sFnPtr rfl rfl (by simpa only [List.length_map] using hlen) L ?_ ?_ ?_ ?_ ?_
      hws hws' hls hls'
    · intro βs hn hnd hβL
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      rw [← LftVarConstraint.sanitize_openBody hβ, ← LftVarConstraint.sanitize_openBody hβ]
      intro c hc
      rw [LftVarConstraint.sanitize_eq_map] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ((Ctx.Le.extend_sanitize Γ βs _).lftLe (hC βs hn hnd hβL c₀ hc₀)).sanitize_nil
    · intro βs hn hnd hβL k hk
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      simp only [List.getElem_map]
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact SharedSubtype.mono (Ctx.Le.extend_sanitize Γ βs _)
        (ssan hD (hs βs hn hnd hβL k hk')
          (Value.WellFormedRec.openBody hD _ (hτs₁ _ (List.getElem_mem (hlen ▸ hk'))))
          (Value.WellFormedRec.openBody hD _ (hτs₀ _ (List.getElem_mem hk'))))
    · intro βs hn hnd hβL
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact SharedSubtype.mono (Ctx.Le.extend_sanitize Γ βs _)
        (ssan hD (h βs hn hnd hβL) (Value.WellFormedRec.openBody hD _ hτ₀)
          (Value.WellFormedRec.openBody hD _ hτ₁))
    · intro βs hn hnd hβL k hk
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      simp only [List.getElem_map]
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact fun _ _ _ _ => hΓ₁ (Ctx.Le.extend_sanitize Γ βs _)
        (ihs βs hn hnd hβL k hk'
          (Value.WellFormedRec.openBody hD _ (hτs₁ _ (List.getElem_mem (hlen ▸ hk'))))
          (Value.WellFormedRec.openBody hD _ (hτs₀ _ (List.getElem_mem hk'))))
    · intro βs hn hnd hβL
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact fun _ _ _ _ => hΓ₁ (Ctx.Le.extend_sanitize Γ βs _)
        (ih βs hn hnd hβL (Value.WellFormedRec.openBody hD _ hτ₀)
          (Value.WellFormedRec.openBody hD _ hτ₁))
  case sSymbolicElim =>
    intro Γ v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    fin2
    exact m_sSymbolicElim rfl rfl hws hws' hls hls'
  case sSymbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hlit := ih (by simp only [Value.WellFormedRec]) (by simp only [Value.WellFormedRec])
    simp only [Value.sanitize] at hlit
    fin2
    exact m_sSymbolicSubtype rfl rfl ht (fun _ _ _ _ => hlit) hws hws' hls hls'
  case sIfThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormedRec.ifThenElse_iff.mp hw
    obtain ⟨-, hw₀', hw₁'⟩ := Value.WellFormedRec.ifThenElse_iff.mp hw'
    fin2
    exact m_sIfThenElse rfl rfl (ssan hD h₀ hw₀ hw₀') (ssan hD h₁ hw₁ hw₁')
      (fun _ _ _ _ => ih₀ hw₀ hw₀') (fun _ _ _ _ => ih₁ hw₁ hw₁') hws hws' hls hls'
  case sCovariant =>
    intro Γ v w ht ih hw hw'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sCovariant (ssan hD ht hw hw') (fun _ _ _ _ => ih hw hw') hws hws' hls hls'
  case sContravariant =>
    intro Γ v w ht ih hw hw'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sContravariant (ssan hD ht hw' hw) (fun _ _ _ _ => ih hw' hw) hws hws' hls hls'
  case sInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sInvariant (ssan hD h₀ hw hw') (ssan hD h₁ hw' hw) (fun _ _ _ _ => ih₀ hw hw')
      (fun _ _ _ _ => ih₁ hw' hw) hws hws' hls hls'
  case refl =>
    intro Γ Α v w he hw hw'
    subst he
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_refl rfl hws hws' hls hls'
  case transRule =>
    intro Γ Α v u w h₀ _ ih₀ ih₁ hw hw'
    have hwu := (h₀.wellFormedRec_iff hD).mp hw
    obtain ⟨hws, hwus, hls, hlus⟩ := fin₂ hD hw hwu
    obtain ⟨hws', hls'⟩ := fin₁ hD hw'
    exact htrans₃ hws hwus hws' hls hlus hls' (ih₀ hw hwu) (ih₁ hwu hw')
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Value.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_literalValue (lit := .bool b) rfl rfl hws hws' hls hls'
    | u32 n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Value.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_literalValue (lit := .u32 n) rfl rfl hws hws' hls hls'
    | i32 n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Value.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_literalValue (lit := .i32 n) rfl rfl hws hws' hls hls'
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw'
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
    obtain ⟨-, hwp', hwc'⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw'
    have ihp' := ihp hwp' hwp
    rw [Finset.image_empty] at ihp'
    fin2
    exact m_mutBorrow rfl rfl hl.sanitize_nil (tsan₀ hD hp hwp' hwp)
      ((tsan hD hc hwc hwc').change_alpha LftSet.filterLe_sanitize)
      (fun _ _ _ _ => ihp') (fun _ _ _ _ => hΑ₃ LftSet.filterLe_sanitize (ihc hwc hwc'))
      hws hws' hls hls'
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrBorrow_iff.mp hw
    have hwτ' := Value.WellFormedRec.shrBorrow_iff.mp hw'
    fin2
    exact m_shrBorrow rfl rfl hl.sanitize_nil (ssan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ') hws hws' hls hls'
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.mutLoan_iff.mp hw
    have hwτ' := Value.WellFormedRec.mutLoan_iff.mp hw'
    fin2
    exact m_mutLoan rfl rfl hl.sanitize_nil (tsan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ') hws hws' hls hls'
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrLoan_iff.mp hw
    have hwτ' := Value.WellFormedRec.shrLoan_iff.mp hw'
    have ht' := tsan hD ht hwτ hwτ'
    have ih' := ih hwτ hwτ'
    rw [Finset.image_insert] at ht' ih'
    fin2
    exact m_shrLoan rfl rfl hl.sanitize_nil ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
    obtain ⟨-, hwp', hwf'⟩ := Value.WellFormedRec.resBorrow_iff.mp hw'
    have ihf' := ihf hwf' hwf
    rw [Finset.image_empty] at ihf'
    fin2
    exact m_resBorrow rfl rfl hl₀.sanitize_nil hl₁.sanitize_nil
      ((tsan hD hp hwp hwp').change_alpha LftSet.filterLe_sanitize) (tsan₀ hD hf hwf' hwf)
      (fun _ _ _ _ => hΑ₃ LftSet.filterLe_sanitize (ihp hwp hwp')) (fun _ _ _ _ => ihf')
      hws hws' hls hls'
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    fin2
    exact m_resBorrowActivate rfl rfl hd.sanitize_nil hws hws' hls hls'
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw'
    subst he₀; subst he₁
    fin2
    exact m_resBorrowRight rfl rfl hws hws' hls hls'
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihp ihc ihf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, hwf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
    obtain ⟨-, -, hwp', hwc', hwf'⟩ := Value.WellFormedRec.resLoan_iff.mp hw'
    have ihp' := ihp hwp' hwp
    rw [Finset.image_empty] at ihp'
    fin2
    exact m_resLoan rfl rfl hl₀.sanitize_nil hl₁.sanitize_nil (tsan₀ hD hp hwp' hwp)
      ((tsan hD hc hwc hwc').change_alpha LftSet.filterLe_sanitize) (tsan hD hf hwf hwf')
      (fun _ _ _ _ => ihp') (fun _ _ _ _ => hΑ₃ LftSet.filterLe_sanitize (ihc hwc hwc'))
      (fun _ _ _ _ => ihf hwf hwf') hws hws' hls hls'
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hc hf ih hw hw'
    subst he₀; subst he₁
    obtain ⟨hpc, -, hwp, hwc, -⟩ := Value.WellFormedRec.resLoan_iff.mp hw
    have hwf := Value.WellFormedRec.mutLoan_iff.mp hw'
    have hwm : (Value.mutBorrow α p c).WellFormedRec D Δ :=
      Value.WellFormedRec.mutBorrow_iff.mpr ⟨hpc, hwp, hwc⟩
    have hf' := fsan hD hf hwm
    have ih' := ih hwm
    simp only [Value.sanitize, Finset.image_empty] at hf' ih'
    fin2
    exact m_resLoanActivate rfl rfl hd.sanitize_nil (Compat.sanitize hD hc hwc) hf'
      (fun _ _ => ih') hws hws' hls hls'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, -⟩ := Value.WellFormedRec.resLoan_iff.mp hw'
    fin2
    exact m_resLoanDeadRight rfl rfl hd.sanitize_nil (Compat.sanitize hD hpc hwp)
      (Compat.sanitize hD hcf hwc) hws hws' hls hls'
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrLoan_iff.mp hw
    fin2
    exact m_shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem) hl.sanitize_nil
      (tsan hD ht hwτ hw') (fun _ _ _ _ => ih hwτ hw') hws hws' hls hls'
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.box_iff.mp hw
    have hwτ' := Value.WellFormedRec.box_iff.mp hw'
    fin2
    exact m_box rfl rfl (tsan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ') hws hws' hls hls'
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    have hwv := Value.WellFormedRec.tuple_iff.mp hw
    have hww := Value.WellFormedRec.tuple_iff.mp hw'
    fin2
    refine m_tuple rfl rfl (by simpa using hlen) (fun i hi => ?_) (fun i hi => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact tsan hD (ht i hi) (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi)))
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih i hi (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hc ih hw hw'
    subst he₀; subst he₁
    have hwb := Value.WellFormedRec.bot_iff.mp hw'
    fin2
    exact m_bot rfl rfl (fsan hD hf hw) (Compat.sanitize hD hc hwb) (fun _ _ => ih hw)
      hws hws' hls hls'
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.mutLoan_iff.mp hw
    fin2
    exact m_mutLoanDeadLeft rfl rfl hd.sanitize_nil (tsan hD ht hwτ hw')
      (fun _ _ _ _ => ih hwτ hw') hws hws' hls hls'
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    have hwτ := Value.WellFormedRec.shrLoan_iff.mp hw
    fin2
    exact m_shrLoanDeadLeft rfl rfl hd.sanitize_nil (tsan hD ht hwτ hw')
      (fun _ _ _ _ => ih hwτ hw') hws hws' hls hls'
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw'
    subst he₀; subst he₁
    have hwτ' := Value.WellFormedRec.mutLoan_iff.mp hw'
    fin2
    refine m_mutLoanRight rfl rfl ?_ (fsan hD hf hw) ?_ (fun _ _ => ihf hw) hws hws' hls hls'
    · rw [LftCtx.kill_sanitize_nil]
      exact tsan hD ht hw hwτ'
    · intro _ _ _ _
      rw [LftCtx.kill_sanitize_nil]
      exact iht hw hwτ'
  case mutLoanSame =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ' := Value.WellFormedRec.mutLoan_iff.mp hw'
    fin2
    exact m_mutLoanSame rfl rfl (tsan hD ht hw hwτ') (fun _ _ _ _ => ih hw hwτ')
      hws hws' hls hls'
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwτ' := Value.WellFormedRec.shrLoan_iff.mp hw'
    have ht' := tsan hD ht hw hwτ'
    have ih' := ih hw hwτ'
    rw [Finset.image_insert] at ht' ih'
    fin2
    exact m_shrLoanRight rfl rfl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw'
    subst he₀; subst he₁
    have hwv := (Value.WellFormedRec.adt_iff.mp hw).2
    have hww := (Value.WellFormedRec.adt_iff.mp hw').2
    fin2
    refine m_adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlen)
      (fun j hj => ?_) (fun j hj => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hl i hi).sanitize_nil
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact tvsan hD (ht j hj) (hwv _ (List.getElem_mem hj))
        (hww _ (List.getElem_mem (hlen ▸ hj)))
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih j hj (hwv _ (List.getElem_mem hj))
        (hww _ (List.getElem_mem (hlen ▸ hj)))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    obtain ⟨hwt, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw
    obtain ⟨-, -, hww⟩ := Value.WellFormedRec.cons_iff.mp hw'
    fin2
    refine m_cons rfl rfl (by simpa using hlent) (fun j hj => ?_) (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj) (hwt _ (List.getElem_mem hj))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hv k hk) (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
  case consAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    obtain ⟨hwt, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw
    have harity := TypeDecl.fieldTypes_wellFormedRec (n := n) hD hd hw'
    fin2
    refine m_consAdt (τf := (T_d.fieldTypes n αs us).map (Value.sanitize [])) rfl rfl hd
      (by simpa using hlenα) (by simpa using hlent) (fun j hj => ?_) hn
      (TypeDecl.sanitize_fieldTypes hD hd n αs us).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj) (hwt _ (List.getElem_mem hj))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hv k hk) (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hwt := (Value.WellFormedRec.adt_iff.mp hw).2
    obtain ⟨-, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw'
    have harity := TypeDecl.fieldTypes_wellFormedRec (n := 0) hD hd hw
    fin2
    refine m_adtStruct (τf := (T_d.fieldTypes 0 αs ts).map (Value.sanitize [])) rfl rfl hd
      (by simpa using hlenα) hone (by simpa using hlent) (fun j hj => ?_)
      (TypeDecl.sanitize_fieldTypes hD hd 0 αs ts).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj) (hwt _ (List.getElem_mem hj))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hv k hk) (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
  case fnPtr =>
    intro Γ Α v w n C C' τs τs' τ τ' he₀ he₁ hlen L hC hs h ihs ih hw hw'
    subst he₀; subst he₁
    obtain ⟨hτs₀, hτ₀⟩ := Value.WellFormedRec.fnPtr_iff.mp hw
    obtain ⟨hτs₁, hτ₁⟩ := Value.WellFormedRec.fnPtr_iff.mp hw'
    fin2
    refine m_fnPtr rfl rfl (by simpa only [List.length_map] using hlen) L ?_ ?_ ?_ ?_ ?_
      hws hws' hls hls'
    · intro βs hn hnd hβL
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      rw [← LftVarConstraint.sanitize_openBody hβ, ← LftVarConstraint.sanitize_openBody hβ]
      intro c hc
      rw [LftVarConstraint.sanitize_eq_map] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ((Ctx.Le.extend_sanitize Γ βs _).lftLe (hC βs hn hnd hβL c₀ hc₀)).sanitize_nil
    · intro βs hn hnd hβL k hk
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      simp only [List.getElem_map]
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact Subtype.mono (Ctx.Le.extend_sanitize Γ βs _)
        (tsan₀ hD (hs βs hn hnd hβL k hk')
          (Value.WellFormedRec.openBody hD _ (hτs₁ _ (List.getElem_mem (hlen ▸ hk'))))
          (Value.WellFormedRec.openBody hD _ (hτs₀ _ (List.getElem_mem hk'))))
    · intro βs hn hnd hβL
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact Subtype.mono (Ctx.Le.extend_sanitize Γ βs _)
        (tsan₀ hD (h βs hn hnd hβL) (Value.WellFormedRec.openBody hD _ hτ₀)
          (Value.WellFormedRec.openBody hD _ hτ₁))
    · intro βs hn hnd hβL k hk
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have ih' := ihs βs hn hnd hβL k hk'
        (Value.WellFormedRec.openBody hD _ (hτs₁ _ (List.getElem_mem (hlen ▸ hk'))))
        (Value.WellFormedRec.openBody hD _ (hτs₀ _ (List.getElem_mem hk')))
      rw [Finset.image_empty] at ih'
      simp only [List.getElem_map]
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact fun _ _ _ _ => hΓ₃ (Ctx.Le.extend_sanitize Γ βs _) ih'
    · intro βs hn hnd hβL
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hn
      have ih' := ih βs hn hnd hβL (Value.WellFormedRec.openBody hD _ hτ₀)
        (Value.WellFormedRec.openBody hD _ hτ₁)
      rw [Finset.image_empty] at ih'
      rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
        ← Value.sanitize_openBody hβ]
      exact fun _ _ _ _ => hΓ₃ (Ctx.Le.extend_sanitize Γ βs _) ih'
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    fin2
    exact m_symbolicElim rfl rfl hws hws' hls hls'
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    have hwl : (Value.lit l).WellFormedRec D Δ := by simp only [Value.WellFormedRec]
    have hwl' : (Value.lit l').WellFormedRec D Δ := by simp only [Value.WellFormedRec]
    have ht' := tsan hD ht hwl hwl'
    have ih' := ih hwl hwl'
    simp only [Value.sanitize] at ht' ih'
    fin2
    exact m_symbolicSubtype rfl rfl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormedRec.ifThenElse_iff.mp hw
    obtain ⟨-, hw₀', hw₁'⟩ := Value.WellFormedRec.ifThenElse_iff.mp hw'
    fin2
    exact m_ifThenElse rfl rfl (tsan hD h₀ hw₀ hw₀') (tsan hD h₁ hw₁ hw₁')
      (fun _ _ _ _ => ih₀ hw₀ hw₀') (fun _ _ _ _ => ih₁ hw₁ hw₁') hws hws' hls hls'
  case covariant =>
    intro Γ v w ht ih hw hw'
    have ih' := ih hw hw'
    rw [Finset.image_empty] at ih'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_covariant (tsan₀ hD ht hw hw') (fun _ _ _ _ => ih') hws hws' hls hls'
  case contravariant =>
    intro Γ v w ht ih hw hw'
    have ih' := ih hw' hw
    rw [Finset.image_empty] at ih'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_contravariant (tsan₀ hD ht hw' hw) (fun _ _ _ _ => ih') hws hws' hls hls'
  case invariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw'
    have ih₀' := ih₀ hw hw'
    have ih₁' := ih₁ hw' hw
    rw [Finset.image_empty] at ih₀' ih₁'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_invariant (tsan₀ hD h₀ hw hw') (tsan₀ hD h₁ hw' hw) (fun _ _ _ _ => ih₀')
      (fun _ _ _ _ => ih₁') hws hws' hls hls'
  case fVar =>
    intro Γ Α inside v name he hf hw
    subst he
    fin1
    exact m_fVar rfl hf hws hls
  case fBox =>
    intro Γ Α inside v τ he hf ih hw
    subst he
    have hwτ := Value.WellFormedRec.box_iff.mp hw
    fin1
    exact m_fBox rfl (fsan hD hf hwτ) (fun _ _ => ih hwτ) hws hls
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw
    subst he
    have hwv := Value.WellFormedRec.tuple_iff.mp hw
    fin1
    refine m_fTuple rfl (fun i hi => ?_) (fun i hi => ?_) hws hls
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fsan hD (hf i hi) (hwv _ (List.getElem_mem hi))
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fun _ _ => ih i hi (hwv _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw
    subst he
    fin1
    exact m_fLit rfl hws hls
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw
    subst he
    obtain ⟨-, hwp, hwc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
    have ht' := tsan₀ hD ht hwc hwp
    have hf' := fsan hD hf hwc
    have iht' := iht hwc hwp
    have ihf' := ihf hwc
    rw [Finset.image_empty] at hf' iht' ihf'
    fin1
    refine m_fMutBorrow rfl ?_ hf' ?_ (fun _ _ => ihf') hws hls
    · rw [LftCtx.kill_sanitize_nil]
      exact ht'
    · intro _ _ _ _
      rw [LftCtx.kill_sanitize_nil]
      exact iht'
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw
    subst he
    fin1
    exact m_fShrBorrow rfl hws hls
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    have hwτ := Value.WellFormedRec.mutLoan_iff.mp hw
    fin1
    exact m_fMutLoan rfl (fsan hD hf hwτ) (hi.imp id (fun hd => hd.sanitize_nil))
      (fun _ _ => ih hwτ) hws hls
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    have hwτ := Value.WellFormedRec.shrLoan_iff.mp hw
    fin1
    exact m_fShrLoan rfl (fsan hD hf hwτ) (hi.imp id (fun hc => hc.imp
      (fun hd => hd.sanitize_nil)
      (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hle.sanitize_nil⟩)))
      (fun _ _ => ih hwτ) hws hls
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw
    subst he
    obtain ⟨hpf, hwp, hwf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
    have hwm : (Value.mutBorrow β f p).WellFormedRec D Δ :=
      Value.WellFormedRec.mutBorrow_iff.mpr ⟨hpf.symm, hwf, hwp⟩
    have hf' := fsan hD hf hwm
    have ih' := ih hwm
    simp only [Value.sanitize] at hf' ih'
    fin1
    exact m_fResBorrow rfl hf' (fun _ _ => ih') hws hls
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw
    subst he
    obtain ⟨hpc, -, hwp, hwc, hwf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
    have hwm : (Value.mutBorrow α p c).WellFormedRec D Δ :=
      Value.WellFormedRec.mutBorrow_iff.mpr ⟨hpc, hwp, hwc⟩
    have hwl : (Value.mutLoan β f).WellFormedRec D Δ := Value.WellFormedRec.mutLoan_iff.mpr hwf
    have hp' := fsan hD hp hwm
    have hf' := fsan hD hf hwl
    have ihp' := ihp hwm
    have ihf' := ihf hwl
    simp only [Value.sanitize] at hp' hf' ihp' ihf'
    fin1
    exact m_fResLoan rfl hp' hf' (fun _ _ => ihp') (fun _ _ => ihf') hws hls
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw
    subst he
    have hwt := (Value.WellFormedRec.adt_iff.mp hw).2
    fin1
    refine m_fAdt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) ?_ (fun j hj hcj => ?_)
      (fun j hj hcj => ?_) hws hls
    · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hl
      refine ⟨T_dβ, hdβ, βs'.map (LftVar.sanitize []),
        by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
      · simp only [List.length_map] at hi
        simpa only [List.getElem_map] using (hcompβ i hi).sanitize_nil
      · have hle := (hconsβ c hc).sanitize_nil
        simpa only [TypeDecl.lftArg_map (f := LftVar.sanitize []) rfl] using hle
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hfj := fsan hD (hf j hj hcj) (hwt _ (List.getElem_mem hj))
      rw [Finset.image_empty] at hfj
      exact hfj
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have ihj := ih j hj hcj (hwt _ (List.getElem_mem hj))
      rw [Finset.image_empty] at ihj
      exact fun _ _ => ihj
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw
    subst he
    obtain ⟨-, -, hwv⟩ := Value.WellFormedRec.cons_iff.mp hw
    fin1
    refine m_fCons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_) (fun k hk => ?_) hws hls
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fsan hD (hf k hk) (hwv _ (List.getElem_mem hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ => ih k hk (hwv _ (List.getElem_mem hk))
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw
    subst he; subst hefields
    have harity := TypeDecl.fieldTypes_wellFormedRec (n := 0) hD hd hw
    fin1
    refine m_fStruct (τf := (T_d.fieldTypes 0 αs ts).map (Value.sanitize [])) rfl hd
      (by simpa only [List.length_map] using hlenα) (by simpa only [List.length_map] using hlenτ)
      hone (TypeDecl.sanitize_fieldTypes hD hd _ _ _).symm (fun k hk => ?_) (fun k hk => ?_)
      hws hls
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fsan hD (hf k hk) (harity k hk)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ => ih k hk (harity k hk)
  case fBot =>
    intro Γ Α inside v τ he hw
    subst he
    fin1
    exact m_fBot rfl hws hls
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw
    subst he
    fin1
    exact m_fFnPtr rfl hws hls
  case fSymbolic =>
    intro Γ Α inside v s l he hw
    subst he
    fin1
    exact m_fSymbolic rfl hws hls
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw
    subst he
    obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormedRec.ifThenElse_iff.mp hw
    fin1
    exact m_fIfThenElse rfl (fsan hD h₀ hw₀) (fsan hD h₁ hw₁) (fun _ _ => ih₀ hw₀)
      (fun _ _ => ih₁ hw₁) hws hls

end BorrowCheck.BC

end
