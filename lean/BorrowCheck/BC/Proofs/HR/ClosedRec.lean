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
  locally closed", provided `P` is transitive between well-formed, locally
  closed values (the transitivity cases are not asked for). The
  conclusion is `P` of the sanitized endpoints, which are the endpoints
  themselves when they are locally closed. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.HR.ClosingFill
public import BorrowCheck.Tactics.CasesProp

@[expose] public section

namespace BorrowCheck.BC

/- The minor premises of the recursor of the subtyping block (shared
    subtyping, its variance-indexed form, subtyping, its variance-indexed
    form, forgettability), for given motives, implying `Goal`, except the two
    transitivity cases (`SharedSubtype-Trans`, `Subtype-Trans`), whose
    intermediate value need not be locally closed. Proof-only. -/
derive_cases_prop SubtypeBlock.Cases from SubtypeBlock.rec
  omitting [2, 11, 12, 14, 17, 19, 20, 23, 24, 48, 87]

section ClosedRecHelpers

variable {D : DeclCtx} {Δ : TyVarCtx}

private theorem fin₂ (hD : D.WellFormed) {v w : Ty}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    (v.sanitize []).WellFormedL D Δ ∧ (w.sanitize []).WellFormedL D Δ ∧
      (v.sanitize []).ClosedIn [] ∧ (w.sanitize []).ClosedIn [] :=
  ⟨Ty.WellFormedL.sanitize hD v hv,
    Ty.WellFormedL.sanitize hD w hw,
    Ty.closedIn_sanitize v [], Ty.closedIn_sanitize w []⟩

private theorem fin₁ (hD : D.WellFormed) {v : Ty} (hv : v.WellFormedL D Δ) :
    (v.sanitize []).WellFormedL D Δ ∧ (v.sanitize []).ClosedIn [] :=
  ⟨Ty.WellFormedL.sanitize hD v hv, Ty.closedIn_sanitize v []⟩

private theorem ssan (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : SubtypeM D Δ Γ Α .shared v w) (_hv : v.WellFormedL D Δ) (_hw : w.WellFormedL D Δ) :
    SubtypeM D Δ Γ Α .shared (v.sanitize []) (w.sanitize []) :=
  h.sanitize hD

private theorem tsan (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : Subtype D Δ Γ Α v w) (_hv : v.WellFormedL D Δ) (_hw : w.WellFormedL D Δ) :
    Subtype D Δ Γ Α (v.sanitize []) (w.sanitize []) :=
  (subtypeBlock_sanitize hD).2.1 h

private theorem tsan₀ (hD : D.WellFormed) {Γ : LftCtx} {v w : Ty}
    (h : Subtype D Δ Γ ∅ v w) (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    Subtype D Δ Γ ∅ (v.sanitize []) (w.sanitize []) :=
  tsan hD h hv hw

private theorem fnsan (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : SubtypeM D Δ Γ Α .fnptr v w) (_hv : v.WellFormedL D Δ) (_hw : w.WellFormedL D Δ) :
    SubtypeM D Δ Γ Α .fnptr (v.sanitize []) (w.sanitize []) :=
  h.sanitize hD

private theorem fsan (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {v : Ty} (h : Forgettable D Δ Γ Α inside v) (_hv : v.WellFormedL D Δ) :
    Forgettable D Δ Γ Α inside (v.sanitize []) :=
  (subtypeBlock_sanitize hD).2.2 h

private theorem svsan (hD : D.WellFormed) {Γ : LftCtx} {p : Variance} {v w : Ty}
    (h : SharedSubtypeV D Δ Γ p v w) (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    SharedSubtypeV D Δ Γ p (v.sanitize []) (w.sanitize []) := by
  cases h with
  | covariant h => exact .covariant (ssan hD h hv hw)
  | contravariant h => exact .contravariant (ssan hD h hw hv)
  | invariant h₀ h₁ => exact .invariant (ssan hD h₀ hv hw) (ssan hD h₁ hw hv)

private theorem tvsan (hD : D.WellFormed) {Γ : LftCtx} {p : Variance} {v w : Ty}
    (h : SubtypeV D Δ Γ p v w) (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    SubtypeV D Δ Γ p (v.sanitize []) (w.sanitize []) := by
  cases h with
  | covariant h => exact .covariant (tsan₀ hD h hv hw)
  | contravariant h => exact .contravariant (tsan₀ hD h hw hv)
  | invariant h₀ h₁ => exact .invariant (tsan₀ hD h₀ hv hw) (tsan₀ hD h₁ hw hv)

private theorem mvsan (hD : D.WellFormed) {Γ : LftCtx} {m : SubtypeMode} {p : Variance}
    {v w : Ty} (h : SubtypeMV D Δ Γ m p v w) :
    SubtypeMV D Δ Γ m p (v.sanitize []) (w.sanitize []) := by
  cases h with
  | covariant h => exact .covariant (h.sanitize hD)
  | contravariant h => exact .contravariant (h.sanitize hD)
  | invariant h₀ h₁ => exact .invariant (h₀.sanitize hD) (h₁.sanitize hD)

private theorem wsan {x : Ty} (h : x.WellFormed D Δ) : (x.sanitize []).WellFormed D Δ := by
  rw [Ty.sanitize_of_LC x [] (h.closed _)]
  exact h

private theorem wsanL {τs : List Ty}
    (h : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) :
    ∀ j (hj : j < (τs.map (·.sanitize [])).length),
      Ty.WellFormed D Δ (τs.map (·.sanitize []))[j] := by
  intro j hj
  simp only [List.getElem_map]
  exact wsan (h j (by simpa using hj))

private theorem wlV {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : (Ty.variants T τs V).WellFormedL D Δ) {n : Nat} {υs : List Ty}
    (hn : Variants.lookup V n = some υs) {k : Nat} (hk : k < υs.length) :
    υs[k].WellFormedL D Δ :=
  (Ty.WellFormedL.variants_iff.mp h).2.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk)

private theorem clV {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : (Ty.variants T τs V).Closed) {n : Nat} {υs : List Ty}
    (hn : Variants.lookup V n = some υs) {k : Nat} (hk : k < υs.length) : υs[k].Closed :=
  Variants.LC_iff.mp h.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk)

end ClosedRecHelpers

set_option hygiene false in
/-- Sanitized well-formedness and local closure of both endpoints, unfolded. -/
local macro "fin2" : tactic => `(tactic| (
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize, LftVar.sanitize_bind_free, LftVar.map_sanitize_ofOpt]
      at hws hws' hls hls' ⊢))

set_option hygiene false in
/-- Sanitized well-formedness and local closure of the value, unfolded. -/
local macro "fin1" : tactic => `(tactic| (
    obtain ⟨hws, hls⟩ := fin₁ hD hw
    simp only [Ty.sanitize, LftVar.sanitize_bind_free, LftVar.map_sanitize_ofOpt]
      at hws hls ⊢))

/-- **Induction between locally closed values**, with the transitivity cases also given
    the (sanitized) derivation of their first half, e.g. to transport a property of the
    source to the intermediate value along it. -/
theorem subtypeBlock_closedRecD {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (P₁ : LftCtx → Ty → Ty → Prop)
    (P₂ : LftCtx → Variance → Ty → Ty → Prop)
    (P₃ : LftCtx → LftSet → Ty → Ty → Prop)
    (P₄ : LftCtx → Variance → Ty → Ty → Prop)
    (P₅ : LftCtx → LftSet → Ty → Ty → Prop)
    (P₆ : LftCtx → Variance → Ty → Ty → Prop)
    (P₇ : LftCtx → LftSet → Bool → Ty → Prop)
    (htrans₁ : ∀ {Γ : LftCtx} {u v w : Ty},
      u.WellFormedL D Δ → v.WellFormedL D Δ → w.WellFormedL D Δ →
      u.ClosedIn [] → v.ClosedIn [] → w.ClosedIn [] → SharedSubtype D Δ Γ u v →
      P₁ Γ u v → P₁ Γ v w → P₁ Γ u w)
    (htrans₃ : ∀ {Γ : LftCtx} {Α : LftSet} {u v w : Ty},
      u.WellFormedL D Δ → v.WellFormedL D Δ → w.WellFormedL D Δ →
      u.ClosedIn [] → v.ClosedIn [] → w.ClosedIn [] → Subtype D Δ Γ Α u v →
      P₃ Γ Α u v → P₃ Γ Α v w → P₃ Γ Α u w)
    (htrans₅ : ∀ {Γ : LftCtx} {Α : LftSet} {u v w : Ty},
      u.WellFormedL D Δ → v.WellFormedL D Δ → w.WellFormedL D Δ →
      u.ClosedIn [] → v.ClosedIn [] → w.ClosedIn [] → SubtypeM D Δ Γ Α .fnptr u v →
      P₅ Γ Α u v → P₅ Γ Α v w → P₅ Γ Α u w) :
    SubtypeBlock.Cases D Δ
      (fun Γ _ v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₁ Γ v w)
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₂ Γ p v w)
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₃ Γ Α v w)
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₄ Γ p v w)
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₅ Γ Α v w)
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₆ Γ p v w)
      (fun Γ Α inside v _ => v.WellFormedL D Δ → v.ClosedIn [] → P₇ Γ Α inside v)
      ((∀ {Γ : LftCtx} {v w : Ty}, SharedSubtype D Δ Γ v w →
          v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
          P₁ Γ (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, Subtype D Δ Γ Α v w →
          v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
          P₃ Γ Α (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, SubtypeM D Δ Γ Α .fnptr v w →
          v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
          P₅ Γ Α (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty},
          Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
          P₇ Γ Α inside (v.sanitize []))) := by
  intro m_sRefl m_sLiteralValue m_sMutBorrow m_sShrBorrow m_sMutLoan m_sShrLoan m_sResBorrow
    m_sResBorrowActivate m_sResBorrowRight m_sResLoanDeadRight m_sBox m_sTuple m_sMutLoanDeadLeft
    m_sMutLoanRight m_sShrLoanRight m_sAdt m_sCons m_sConsAdt m_sAdtStruct m_sFnPtr m_sSymbolicElim
    m_sSymbolicSubtype m_sIfThenElse m_sVariants m_sConsVariants m_sVariantsCons m_sVariantsAdt
    m_sSharedShrLoanLeft m_sSharedBot
    m_sSharedMutBorrowDeadRight m_sSharedShrBorrowDeadRight m_sSharedMutLoanRight
    m_sSharedResLoan m_sSharedResLoanActivate m_sCovariant m_sContravariant m_sInvariant m_refl
    m_literalValue m_mutBorrow m_shrBorrow m_mutLoan m_shrLoan m_resBorrow m_resBorrowActivate
    m_resBorrowRight m_resLoan m_resLoanActivate m_resLoanDeadRight m_shrLoanSubsumed m_box m_tuple
    m_bot m_mutLoanDeadLeft m_shrLoanDeadLeft m_mutLoanRightForget m_mutLoanRight m_shrLoanRight
    m_mutBorrowDeadRight m_shrBorrowDeadRight m_adt
    m_cons m_consAdt m_adtStruct m_fnPtr m_symbolicElim m_symbolicSubtype m_ifThenElse m_variants
    m_consVariants m_variantsCons m_variantsAdt m_covariant
    m_contravariant m_invariant m_fnRefl m_fnLiteralValue m_fnMutBorrow m_fnShrBorrow m_fnMutLoan
        m_fnShrLoan m_fnResBorrow m_fnResBorrowRight m_fnResLoan m_fnBox m_fnTuple m_fnBot
        m_fnMutLoanRight m_fnShrLoanRight m_fnAdt m_fnCons m_fnConsAdt m_fnAdtStruct m_fnFnPtr
        m_fnIfThenElse m_fnVariants m_fnConsVariants m_fnVariantsCons m_fnVariantsAdt m_fnCovariant
            m_fnContravariant m_fnInvariant m_fSubtype m_fVar m_fBox
        m_fTuple m_fLit
        m_fMutBorrow m_fShrBorrow m_fMutLoan
    m_fShrLoan m_fResBorrow m_fResLoan m_fAdt m_fCons m_fStruct m_fBot m_fFnPtr m_fSymbolic
    m_fIfThenElse m_fVariants
  have key := And.intro (@SubtypeBlock.rec D Δ
      (fun Γ _ v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₁ Γ (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₂ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₃ Γ Α (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₄ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₅ Γ Α (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₆ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedL D Δ → v.Closed →
        P₇ Γ Α inside (v.sanitize []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate ?sResLoanDeadRight
      ?sShrLoanSubsumed ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanDeadLeft ?sMutLoanRightForget
      ?sMutLoanRight ?sShrLoanRight ?sMutBorrowDeadRight ?sShrBorrowDeadRight
      ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sVariants ?sConsVariants ?sVariantsCons ?sVariantsAdt
      ?sSharedShrLoanLeft ?sSharedBot
      ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight
      ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnTransRule ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan
      ?fnResBorrow ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight
      ?fnShrLoanRight ?fnAdt ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnVariants
          ?fnConsVariants
      ?fnVariantsCons ?fnVariantsAdt ?fnCovariant
      ?fnContravariant ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple
      ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons
      ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants)
    (@SubtypeBlock.recF D Δ
      (fun Γ _ v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₁ Γ (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₂ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₃ Γ Α (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₄ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₅ Γ Α (v.sanitize []) (w.sanitize []))
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
        P₆ Γ p (v.sanitize []) (w.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedL D Δ → v.Closed →
        P₇ Γ Α inside (v.sanitize []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate ?sResLoanDeadRight
      ?sShrLoanSubsumed ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanDeadLeft ?sMutLoanRightForget
      ?sMutLoanRight ?sShrLoanRight ?sMutBorrowDeadRight ?sShrBorrowDeadRight
      ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sVariants ?sConsVariants ?sVariantsCons ?sVariantsAdt
      ?sSharedShrLoanLeft ?sSharedBot
      ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight
      ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnTransRule ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan
      ?fnResBorrow ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight
      ?fnShrLoanRight ?fnAdt ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnVariants
          ?fnConsVariants
      ?fnVariantsCons ?fnVariantsAdt ?fnCovariant
      ?fnContravariant ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple
      ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons
      ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants)
  refine ⟨fun h => key.1 h, fun h => key.1 h, fun h => key.1 h, fun h => key.2 h⟩
  case sRefl =>
    intro Γ Α v w he hw hw' hcl₀ hcl₁
    subst he
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sRefl (Α := Α) rfl hws hws' hls hls'
  case sTransRule =>
    intro Γ _ v u w h₀ _ ih₀ ih₁ hw hw' hcl₀ hcl₁
    have hwu := (h₀.wellFormedL_iff hD hcl₀).mp hw
    have hcu := (h₀.closed_iff hD).mp hcl₀
    obtain ⟨hws, hwus, hls, hlus⟩ := fin₂ hD hw hwu
    obtain ⟨hws', hls'⟩ := fin₁ hD hw'
    exact htrans₁ hws hwus hws' hls hlus hls' ((ssan hD h₀ hw hwu).shared_change_alpha ∅)
      (ih₀ hw hwu (by lcv_close) (by lcv_close)) (ih₁ hwu hw' (by lcv_close) (by lcv_close))
  case sLiteralValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Ty.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_sLiteralValue (Α := Α) (lit := .bool b) rfl rfl hws hws' hls hls'
    | int τ_int n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Ty.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_sLiteralValue (Α := Α) (lit := .int τ_int n) rfl rfl hws hws' hls hls'
  case sMutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
    obtain ⟨-, hwp', hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
    fin2
    exact m_sMutBorrow (Α := Α) rfl rfl hl (ssan hD hp hwp' hwp) (ssan hD hc hwc hwc')
      (fun _ _ _ _ => ihp hwp' hwp (by lcv_close) (by lcv_close)) (fun _ _ _ _ => ihc hwc hwc' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sShrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrBorrow_iff.mp hw
    have hwτ' := Ty.WellFormedL.shrBorrow_iff.mp hw'
    fin2
    exact m_sShrBorrow (Α := Α) rfl rfl hl (ssan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sMutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.mutLoan_iff.mp hw
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    exact m_sMutLoan (Α := Α) rfl rfl hl (ssan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sShrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hle ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
    fin2
    exact m_sShrLoan (Α := Α) rfl rfl hle (ssan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ'
        (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case sResBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwf⟩ := Ty.WellFormedL.resBorrow_iff.mp hw
    obtain ⟨-, hwp', hwf'⟩ := Ty.WellFormedL.resBorrow_iff.mp hw'
    fin2
    exact m_sResBorrow (Α := Α) rfl rfl hl₀ hl₁ (ssan hD hp hwp hwp')
      (ssan hD hf hwf' hwf) (fun _ _ _ _ => ihp hwp hwp' (by lcv_close) (by lcv_close)) (fun _ _ _
          _ => ihf hwf' hwf (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case sResBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_sResBorrowActivate (Α := Α) rfl rfl hd hws hws' hls hls'
  case sResBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_sResBorrowRight (Α := Α) rfl rfl hws hws' hls hls'
  case sSharedResLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihc ihf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    obtain ⟨-, -, -, hwc', hwf'⟩ := Ty.WellFormedL.resLoan_iff.mp hw'
    fin2
    exact m_sSharedResLoan (Α := Α) rfl rfl hl₀ hl₁ (Compat.sanitize hD hp)
      (ssan hD hc hwc hwc') (ssan hD hf hwf hwf') (fun _ _ _ _ => ihc hwc hwc' (by lcv_close) (by lcv_close))
      (fun _ _ _ _ => ihf hwf hwf' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sSharedResLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, -⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    fin2
    exact m_sSharedResLoanActivate (Α := Α) rfl rfl hd (Compat.sanitize hD hpc)
      (Compat.sanitize hD hcf) hws hws' hls hls'
  case sResLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, -⟩ := Ty.WellFormedL.resLoan_iff.mp hw'
    fin2
    exact m_sResLoanDeadRight (Α := Α) rfl rfl hd (Compat.sanitize hD hpc)
      (Compat.sanitize hD hcf) hws hws' hls hls'
  case sBox =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.box_iff.mp hw
    have hwτ' := Ty.WellFormedL.box_iff.mp hw'
    fin2
    exact m_sBox (Α := Α) rfl rfl (ssan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close)
        (by lcv_close)) hws hws' hls hls'
  case sTuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwv := Ty.WellFormedL.tuple_iff.mp hw
    have hww := Ty.WellFormedL.tuple_iff.mp hw'
    fin2
    refine m_sTuple (Α := Α) rfl rfl (by simpa using hlen) (fun i hi => ?_) (fun i hi => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ssan hD (ht i hi) (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi)))
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih i hi (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi))) (by lcv_close) (by lcv_close)
  case sSharedBot =>
    intro Γ Α v w τ τ_p he₀ he₁ hc hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.bot_iff.mp hw'
    fin2
    exact m_sSharedBot (Α := Α) rfl rfl (Compat.sanitize hD hc) hws hws' hls hls'
  case sSharedMutBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ_p τ_c he₀ he₁ hd hc hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hc' := Compat.sanitize hD hc
    fin2
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hc'
    exact m_sSharedMutBorrowDeadRight (Α := Α) rfl rfl hd hc' hws hws' hls hls'
  case sSharedShrBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ he₀ he₁ hd hc hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hc' := Compat.sanitize hD hc
    fin2
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hc'
    exact m_sSharedShrBorrowDeadRight (Α := Α) rfl rfl hd hc' hws hws' hls hls'
  case sMutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.mutLoan_iff.mp hw
    fin2
    exact m_sMutLoanDeadLeft (Α := Α) rfl rfl hd (ssan hD ht hwτ hw')
      (fun _ _ _ _ => ih hwτ hw' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sSharedShrLoanLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    fin2
    exact m_sSharedShrLoanLeft (Α := Α) rfl rfl (ssan hD ht hwτ hw') (fun _ _ _ _ => ih hwτ hw'
        (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case sSharedMutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    refine m_sSharedMutLoanRight (Α := Α) rfl rfl ?_ ?_ hws hws' hls hls'
    · exact ssan hD ht hw hwτ'
    · intro _ _ _ _
      exact ih hw hwτ' (by lcv_close) (by lcv_close)
  case sShrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
    fin2
    exact m_sShrLoanRight (Α := Α) rfl rfl (ssan hD ht hw hwτ') (fun _ _ _ _ => ih hw hwτ'
        (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case sAdt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwv := (Ty.WellFormedL.adt_iff.mp hw).2
    have hww := (Ty.WellFormedL.adt_iff.mp hw').2
    fin2
    refine m_sAdt (Α := Α) rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlen)
      (fun j hj => ?_) (fun j hj => ?_) hws hws' hls hls'
    · exact hl i hi
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact mvsan hD (ht j hj)
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hwj := hwv _ (List.getElem_mem hj)
      have hwj' := hww _ (List.getElem_mem (hlen ▸ hj))
      refine SubtypeMode.casesOn_map
        (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j) vs[j] (ws[j]'(hlen ▸ hj)))
        (Q' := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j)
          (vs.map (Ty.sanitize []))[j]
          ((ws.map (Ty.sanitize []))[j]'(by simp only [List.length_map]; omega)))
        (ih j hj) ?_ ?_ ?_
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
  case sCons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    obtain ⟨-, -, hww⟩ := Ty.WellFormedL.cons_iff.mp hw'
    fin2
    refine m_sCons (Α := Α) rfl rfl (by simpa using hlent) (fun j hj => ?_)
      (by simpa using hlenv) (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hv k hk) (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk))) (by lcv_close) (by lcv_close)
  case sConsAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hex hw hw' hcl₀
        hcl₁
    subst he₀; subst he₁; subst hf
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    have harity := TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hw'
    fin2
    refine m_sConsAdt (Α := Α) (τf := (T_d.fieldTypes n αs us).map (Ty.sanitize [])) rfl rfl hd
      (by simpa using hlenα) (by simpa using hlent) (fun j hj => ?_)
      hn
      (TypeDecl.sanitize_fieldTypes hD hd n αs us).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) (by simpa using hcar) hex hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hv k hk) (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk)) (by lcv_close) (by lcv_close)
  case sAdtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hex
      hw hw' hcl₀ hcl₁
    subst he₀; subst he₁; subst hf
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw'
    have harity := TypeDecl.fieldTypes_wellFormedL (n := 0) hD hd hw
    fin2
    refine m_sAdtStruct (Α := Α) (τf := (T_d.fieldTypes 0 αs ts).map (Ty.sanitize [])) rfl rfl hd
      (by simpa using hlenα) hone (by simpa using hlent) (fun j hj => ?_)
      (TypeDecl.sanitize_fieldTypes hD hd 0 αs ts).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) (by simpa using hcar) hex hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hv k hk) (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk))) (by lcv_close) (by lcv_close)
  case sFnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih hw hw' hcl₀ hcl₁
    subst hΓ_fb
    unfold Ty.replaceDead at hv₀ hv₁
    subst hΓ' hΓ₃
    rw [Ty.sanitize_of_LC v [] hcl₀, Ty.sanitize_of_LC w [] hcl₁]
    -- the opened components are closed, so sanitizing leaves them unchanged
    exact m_sFnPtr (Α := Α) hγ rfl hv₀ hv₁ hlen hfr hC'cl rfl hδ rfl hιlen hιlive
        hCcl hsat hs h
      (fun k hk hw₁ hw₀ hc₁ hc₀ => by
        have ih' := ihs k hk hw₁ hw₀ hc₁ hc₀
        rwa [Ty.sanitize_of_LC _ [] hc₁, Ty.sanitize_of_LC _ [] hc₀] at ih')
      (fun hw₀ hw₁ hc₀ hc₁ => by
        have ih' := ih hw₀ hw₁ hc₀ hc₁
        rwa [Ty.sanitize_of_LC _ [] hc₀, Ty.sanitize_of_LC _ [] hc₁] at ih')
      hw hw' hcl₀ hcl₁
  case sSymbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_sSymbolicElim (Α := Α) rfl rfl hws hws' hls hls'
  case sSymbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hlit := ih (by simp) (by simp) (by lcv_close) (by lcv_close)
    simp only [Ty.sanitize] at hlit
    fin2
    exact m_sSymbolicSubtype (Α := Α) rfl rfl ht (fun _ _ _ _ => hlit) hws hws' hls hls'
  case sIfThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw
    obtain ⟨-, hw₀', hw₁'⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw'
    fin2
    exact m_sIfThenElse (Α := Α) rfl rfl (ssan hD h₀ hw₀ hw₀') (ssan hD h₁ hw₁ hw₁')
      (fun _ _ _ _ => ih₀ hw₀ hw₀' (by lcv_close) (by lcv_close)) (fun _ _ _ _ => ih₁ hw₁ hw₁' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sCovariant =>
    intro Γ v w ht ih hw hw' hcl₀ hcl₁
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sCovariant (ssan hD ht hw hw') (fun _ _ _ _ => ih hw hw' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sContravariant =>
    intro Γ v w ht ih hw hw' hcl₀ hcl₁
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sContravariant (ssan hD ht hw' hw) (fun _ _ _ _ => ih hw' hw (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hcl₀ hcl₁
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_sInvariant (ssan hD h₀ hw hw') (ssan hD h₁ hw' hw) (fun _ _ _ _ => ih₀ hw hw' (by lcv_close) (by lcv_close))
      (fun _ _ _ _ => ih₁ hw' hw (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case refl =>
    intro Γ Α v w he hw hw' hcl₀ hcl₁
    subst he
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_refl rfl hws hws' hls hls'
  case transRule =>
    intro Γ Α v u w h₀ _ ih₀ ih₁ hw hw' hcl₀ hcl₁
    have hwu := (h₀.wellFormedL_iff hD hcl₀).mp hw
    have hcu := (h₀.closed_iff hD).mp hcl₀
    obtain ⟨hws, hwus, hls, hlus⟩ := fin₂ hD hw hwu
    obtain ⟨hws', hls'⟩ := fin₁ hD hw'
    exact htrans₃ hws hwus hws' hls hlus hls' (tsan hD h₀ hw hwu)
      (ih₀ hw hwu (by lcv_close) (by lcv_close)) (ih₁ hwu hw' (by lcv_close) (by lcv_close))
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Ty.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_literalValue (lit := .bool b) rfl rfl hws hws' hls hls'
    | int τ_int n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Ty.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_literalValue (lit := .int τ_int n) rfl rfl hws hws' hls hls'
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
    obtain ⟨-, hwp', hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
    have ihp' := ihp hwp' hwp (by lcv_close) (by lcv_close)
    fin2
    exact m_mutBorrow rfl rfl hl (tsan₀ hD hp hwp' hwp)
      ((tsan hD hc hwc hwc'))
      (fun _ _ _ _ => ihp') (fun _ _ _ _ => (ihc hwc hwc' (by lcv_close) (by lcv_close)))
      hws hws' hls hls'
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrBorrow_iff.mp hw
    have hwτ' := Ty.WellFormedL.shrBorrow_iff.mp hw'
    fin2
    exact m_shrBorrow rfl rfl hl (ssan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.mutLoan_iff.mp hw
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    exact m_mutLoan rfl rfl hl (tsan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
    have ht' := tsan hD ht hwτ hwτ'
    have ih' := ih hwτ hwτ' (by lcv_close) (by lcv_close)
    fin2
    exact m_shrLoan rfl rfl hl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwf⟩ := Ty.WellFormedL.resBorrow_iff.mp hw
    obtain ⟨-, hwp', hwf'⟩ := Ty.WellFormedL.resBorrow_iff.mp hw'
    have ihf' := ihf hwf' hwf (by lcv_close) (by lcv_close)
    fin2
    exact m_resBorrow rfl rfl hl₀ hl₁
      ((tsan hD hp hwp hwp')) (tsan₀ hD hf hwf' hwf)
      (fun _ _ _ _ => (ihp hwp hwp' (by lcv_close) (by lcv_close))) (fun _ _ _ _ => ihf')
      hws hws' hls hls'
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_resBorrowActivate rfl rfl hd hws hws' hls hls'
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_resBorrowRight rfl rfl hws hws' hls hls'
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihp ihc ihf hw hw'
      hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    obtain ⟨-, -, hwp', hwc', hwf'⟩ := Ty.WellFormedL.resLoan_iff.mp hw'
    have ihp' := ihp hwp' hwp (by lcv_close) (by lcv_close)
    fin2
    exact m_resLoan rfl rfl hl₀ hl₁ (tsan₀ hD hp hwp' hwp)
      ((tsan hD hc hwc hwc')) (tsan hD hf hwf hwf')
      (fun _ _ _ _ => ihp') (fun _ _ _ _ => (ihc hwc hwc' (by lcv_close) (by lcv_close)))
      (fun _ _ _ _ => ihf hwf hwf' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hc hf ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨hpc, -, hwp, hwc, -⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    have hwf := Ty.WellFormedL.mutLoan_iff.mp hw'
    have hwm : (Ty.mutBorrow α p c).WellFormedL D Δ :=
      Ty.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hwp, hwc⟩
    have hf' := fsan hD hf hwm
    have ih' := ih hwm (by lcv_close)
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hf' ih'
    fin2
    exact m_resLoanActivate rfl rfl hd (Compat.sanitize hD hc) hf'
      (fun _ _ => ih') hws hws' hls hls'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, -⟩ := Ty.WellFormedL.resLoan_iff.mp hw'
    fin2
    exact m_resLoanDeadRight rfl rfl hd (Compat.sanitize hD hpc)
      (Compat.sanitize hD hcf) hws hws' hls hls'
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    fin2
    exact m_shrLoanSubsumed rfl rfl hmem hl
      (tsan hD ht hwτ hw') (fun _ _ _ _ => ih hwτ hw' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.box_iff.mp hw
    have hwτ' := Ty.WellFormedL.box_iff.mp hw'
    fin2
    exact m_box rfl rfl (tsan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwv := Ty.WellFormedL.tuple_iff.mp hw
    have hww := Ty.WellFormedL.tuple_iff.mp hw'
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
        (hww _ (List.getElem_mem (hlen ▸ hi))) (by lcv_close) (by lcv_close)
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hc ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwb := Ty.WellFormedL.bot_iff.mp hw'
    fin2
    exact m_bot rfl rfl (fsan hD hf hw) (Compat.sanitize hD hc) (fun _ _ => ih hw (by lcv_close))
      hws hws' hls hls'
  case mutBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ_p τ_c he₀ he₁ hd hf hpc hc ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hc' := Compat.sanitize hD hc
    fin2
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hc'
    exact m_mutBorrowDeadRight rfl rfl hd (fsan hD hf hw) (Compat.sanitize hD hpc)
      hc' (fun _ _ => ih hw (by lcv_close)) hws hws' hls hls'
  case shrBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ he₀ he₁ hd hf hc ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hc' := Compat.sanitize hD hc
    fin2
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hc'
    exact m_shrBorrowDeadRight rfl rfl hd (fsan hD hf hw) hc'
      (fun _ _ => ih hw (by lcv_close)) hws hws' hls hls'
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.mutLoan_iff.mp hw
    fin2
    exact m_mutLoanDeadLeft rfl rfl hd (tsan hD ht hwτ hw')
      (fun _ _ _ _ => ih hwτ hw' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    fin2
    exact m_shrLoanDeadLeft rfl rfl hd (tsan hD ht hwτ hw')
      (fun _ _ _ _ => ih hwτ hw' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case mutLoanRightForget =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    refine m_mutLoanRightForget rfl rfl ?_ (fsan hD hf hw) ?_ (fun _ _ => ihf hw (by lcv_close)) hws hws' hls hls'
    · exact tsan hD ht hw hwτ'
    · intro _ _ _ _
      exact iht hw hwτ' (by lcv_close) (by lcv_close)
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    exact m_mutLoanRight rfl rfl (tsan hD ht hw hwτ') (fun _ _ _ _ => ih hw hwτ' (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
    have ht' := tsan hD ht hw hwτ'
    have ih' := ih hw hwτ' (by lcv_close) (by lcv_close)
    fin2
    exact m_shrLoanRight rfl rfl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwv := (Ty.WellFormedL.adt_iff.mp hw).2
    have hww := (Ty.WellFormedL.adt_iff.mp hw').2
    fin2
    refine m_adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlen)
      (fun j hj => ?_) (fun j hj => ?_) hws hws' hls hls'
    · exact hl i hi
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact mvsan hD (ht j hj)
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hwj := hwv _ (List.getElem_mem hj)
      have hwj' := hww _ (List.getElem_mem (hlen ▸ hj))
      refine SubtypeMode.casesOn_map
        (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j) vs[j] (ws[j]'(hlen ▸ hj)))
        (Q' := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j)
          (vs.map (Ty.sanitize []))[j]
          ((ws.map (Ty.sanitize []))[j]'(by simp only [List.length_map]; omega)))
        (ih j hj) ?_ ?_ ?_
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    obtain ⟨-, -, hww⟩ := Ty.WellFormedL.cons_iff.mp hw'
    fin2
    refine m_cons rfl rfl (by simpa using hlent) (fun j hj => ?_)
      (by simpa using hlenv) (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hv k hk) (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk))) (by lcv_close) (by lcv_close)
  case consAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hex hw hw' hcl₀
        hcl₁
    subst he₀; subst he₁; subst hf
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    have harity := TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hw'
    fin2
    refine m_consAdt (τf := (T_d.fieldTypes n αs us).map (Ty.sanitize [])) rfl rfl hd
      (by simpa using hlenα) (by simpa using hlent) (fun j hj => ?_)
      hn
      (TypeDecl.sanitize_fieldTypes hD hd n αs us).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) (by simpa using hcar) hex hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hv k hk) (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk)) (by lcv_close) (by lcv_close)
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hex
      hw hw' hcl₀ hcl₁
    subst he₀; subst he₁; subst hf
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw'
    have harity := TypeDecl.fieldTypes_wellFormedL (n := 0) hD hd hw
    fin2
    refine m_adtStruct (τf := (T_d.fieldTypes 0 αs ts).map (Ty.sanitize [])) rfl rfl hd
      (by simpa using hlenα) hone (by simpa using hlent) (fun j hj => ?_)
      (TypeDecl.sanitize_fieldTypes hD hd 0 αs ts).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) (by simpa using hcar) hex hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hv k hk) (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk))) (by lcv_close) (by lcv_close)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen
      hfr hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih hw hw' hcl₀ hcl₁
    subst hΓ_fb
    unfold Ty.replaceDead at hv₀ hv₁
    subst hΓ' hΓ₃
    rw [Ty.sanitize_of_LC v [] hcl₀, Ty.sanitize_of_LC w [] hcl₁]
    -- the opened components are closed, so sanitizing leaves them unchanged
    exact m_fnPtr hγ rfl hv₀ hv₁ hlen hfr hC'cl rfl hδ rfl hιlen hιlive hCcl hsat hs h
      (fun k hk hw₁ hw₀ hc₁ hc₀ => by
        have ih' := ihs k hk hw₁ hw₀ hc₁ hc₀
        rwa [Ty.sanitize_of_LC _ [] hc₁, Ty.sanitize_of_LC _ [] hc₀] at ih')
      (fun hw₀ hw₁ hc₀ hc₁ => by
        have ih' := ih hw₀ hw₁ hc₀ hc₁
        rwa [Ty.sanitize_of_LC _ [] hc₀, Ty.sanitize_of_LC _ [] hc₁] at ih')
      hw hw' hcl₀ hcl₁
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_symbolicElim rfl rfl hws hws' hls hls'
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwl : (Ty.lit l).WellFormedL D Δ := by simp
    have hwl' : (Ty.lit l').WellFormedL D Δ := by simp
    have ht' := tsan hD ht hwl hwl'
    have ih' := ih hwl hwl' (by lcv_close) (by lcv_close)
    simp only [Ty.sanitize] at ht' ih'
    fin2
    exact m_symbolicSubtype rfl rfl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw
    obtain ⟨-, hw₀', hw₁'⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw'
    fin2
    exact m_ifThenElse rfl rfl (tsan hD h₀ hw₀ hw₀') (tsan hD h₁ hw₁ hw₁')
      (fun _ _ _ _ => ih₀ hw₀ hw₀' (by lcv_close) (by lcv_close)) (fun _ _ _ _ => ih₁ hw₁ hw₁' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case covariant =>
    intro Γ v w ht ih hw hw' hcl₀ hcl₁
    have ih' := ih hw hw' (by lcv_close) (by lcv_close)
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_covariant (tsan₀ hD ht hw hw') (fun _ _ _ _ => ih') hws hws' hls hls'
  case contravariant =>
    intro Γ v w ht ih hw hw' hcl₀ hcl₁
    have ih' := ih hw' hw (by lcv_close) (by lcv_close)
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_contravariant (tsan₀ hD ht hw' hw) (fun _ _ _ _ => ih') hws hws' hls hls'
  case invariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hcl₀ hcl₁
    have ih₀' := ih₀ hw hw' (by lcv_close) (by lcv_close)
    have ih₁' := ih₁ hw' hw (by lcv_close) (by lcv_close)
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_invariant (tsan₀ hD h₀ hw hw') (tsan₀ hD h₁ hw' hw) (fun _ _ _ _ => ih₀')
      (fun _ _ _ _ => ih₁') hws hws' hls hls'
  case fnRefl =>
    intro Γ Α v w he hw hw' hcl₀ hcl₁
    subst he
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_fnRefl rfl hws hws' hls hls'
  case fnTransRule =>
    intro Γ Α v u w h₀ _ ih₀ ih₁ hw hw' hcl₀ hcl₁
    have hwu := (h₀.wellFormedL_iff hD hcl₀).mp hw
    have hcu := (h₀.closed_iff hD).mp hcl₀
    obtain ⟨hws, hwus, hls, hlus⟩ := fin₂ hD hw hwu
    obtain ⟨hws', hls'⟩ := fin₁ hD hw'
    exact htrans₅ hws hwus hws' hls hlus hls' (fnsan hD h₀ hw hwu)
      (ih₀ hw hwu (by lcv_close) (by lcv_close)) (ih₁ hwu hw' (by lcv_close) (by lcv_close))
  case fnLiteralValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Ty.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_fnLiteralValue (lit := .bool b) rfl rfl hws hws' hls hls'
    | int τ_int n =>
      obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
      simp only [Ty.sanitize, Literal.Val.toType] at hws hws' hls hls' ⊢
      exact m_fnLiteralValue (lit := .int τ_int n) rfl rfl hws hws' hls hls'
  case fnMutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
    obtain ⟨-, hwp', hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
    have ihp' := ihp hwp' hwp (by lcv_close) (by lcv_close)
    fin2
    exact m_fnMutBorrow rfl rfl hl (fnsan hD hp hwp' hwp)
      ((fnsan hD hc hwc hwc'))
      (fun _ _ _ _ => ihp') (fun _ _ _ _ => (ihc hwc hwc' (by lcv_close) (by lcv_close)))
      hws hws' hls hls'
  case fnShrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrBorrow_iff.mp hw
    have hwτ' := Ty.WellFormedL.shrBorrow_iff.mp hw'
    fin2
    exact m_fnShrBorrow rfl rfl hl (fnsan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case fnMutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.mutLoan_iff.mp hw
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    exact m_fnMutLoan rfl rfl hl (fnsan hD ht hwτ hwτ')
      (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case fnShrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
    have ht' := fnsan hD ht hwτ hwτ'
    have ih' := ih hwτ hwτ' (by lcv_close) (by lcv_close)
    fin2
    exact m_fnShrLoan rfl rfl hl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case fnResBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hwp, hwf⟩ := Ty.WellFormedL.resBorrow_iff.mp hw
    obtain ⟨-, hwp', hwf'⟩ := Ty.WellFormedL.resBorrow_iff.mp hw'
    have ihf' := ihf hwf' hwf (by lcv_close) (by lcv_close)
    fin2
    exact m_fnResBorrow rfl rfl hl₀ hl₁
      ((fnsan hD hp hwp hwp')) (fnsan hD hf hwf' hwf)
      (fun _ _ _ _ => (ihp hwp hwp' (by lcv_close) (by lcv_close))) (fun _ _ _ _ => ihf')
      hws hws' hls hls'
  case fnResBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    fin2
    exact m_fnResBorrowRight rfl rfl hws hws' hls hls'
  case fnResLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihp ihc ihf hw hw'
      hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwp, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    obtain ⟨-, -, hwp', hwc', hwf'⟩ := Ty.WellFormedL.resLoan_iff.mp hw'
    have ihp' := ihp hwp' hwp (by lcv_close) (by lcv_close)
    fin2
    exact m_fnResLoan rfl rfl hl₀ hl₁ (fnsan hD hp hwp' hwp)
      ((fnsan hD hc hwc hwc')) (fnsan hD hf hwf hwf')
      (fun _ _ _ _ => ihp') (fun _ _ _ _ => (ihc hwc hwc' (by lcv_close) (by lcv_close)))
      (fun _ _ _ _ => ihf hwf hwf' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case fnBox =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.box_iff.mp hw
    have hwτ' := Ty.WellFormedL.box_iff.mp hw'
    fin2
    exact m_fnBox rfl rfl (fnsan hD ht hwτ hwτ') (fun _ _ _ _ => ih hwτ hwτ' (by lcv_close) (by
        lcv_close)) hws hws' hls hls'
  case fnTuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwv := Ty.WellFormedL.tuple_iff.mp hw
    have hww := Ty.WellFormedL.tuple_iff.mp hw'
    fin2
    refine m_fnTuple rfl rfl (by simpa using hlen) (fun i hi => ?_) (fun i hi => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fnsan hD (ht i hi) (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi)))
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih i hi (hwv _ (List.getElem_mem hi))
        (hww _ (List.getElem_mem (hlen ▸ hi))) (by lcv_close) (by lcv_close)
  case fnBot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hc hbot ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwb := Ty.WellFormedL.bot_iff.mp hw'
    fin2
    refine m_fnBot rfl rfl (fsan hD hf hw) (Compat.sanitize hD hc) (fun hm => ?_)
      (fun _ _ => ih hw (by lcv_close)) hws hws' hls hls'
    obtain ⟨τ'', rfl⟩ := hbot hm
    simp only [Ty.sanitize]
    exact ⟨_, rfl⟩
  case fnMutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    exact m_fnMutLoanRight rfl rfl (fnsan hD ht hw hwτ') (fun _ _ _ _ => ih hw hwτ' (by lcv_close)
        (by lcv_close))
      hws hws' hls hls'
  case fnShrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
    have ht' := fnsan hD ht hw hwτ'
    have ih' := ih hw hwτ' (by lcv_close) (by lcv_close)
    fin2
    exact m_fnShrLoanRight rfl rfl ht' (fun _ _ _ _ => ih') hws hws' hls hls'
  case fnAdt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwv := (Ty.WellFormedL.adt_iff.mp hw).2
    have hww := (Ty.WellFormedL.adt_iff.mp hw').2
    fin2
    refine m_fnAdt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlen)
      (fun j hj => ?_) (fun j hj => ?_) hws hws' hls hls'
    · exact hl i hi
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact mvsan hD (ht j hj)
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hwj := hwv _ (List.getElem_mem hj)
      have hwj' := hww _ (List.getElem_mem (hlen ▸ hj))
      refine SubtypeMode.casesOn_map
        (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j) vs[j] (ws[j]'(hlen ▸ hj)))
        (Q' := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j)
          (vs.map (Ty.sanitize []))[j]
          ((ws.map (Ty.sanitize []))[j]'(by simp only [List.length_map]; omega)))
        (ih j hj) ?_ ?_ ?_
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
      · exact fun _ _ h _ _ _ _ => h hwj hwj' (by lcv_close) (by lcv_close)
  case fnCons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    obtain ⟨-, -, hww⟩ := Ty.WellFormedL.cons_iff.mp hw'
    fin2
    refine m_fnCons rfl rfl (by simpa using hlent) (fun j hj => ?_)
      (by simpa using hlenv) (fun k hk => ?_) (fun k hk => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fnsan hD (hv k hk) (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk))
        (hww _ (List.getElem_mem (hlenv ▸ hk))) (by lcv_close) (by lcv_close)
  case fnConsAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hex hw hw' hcl₀
        hcl₁
    subst he₀; subst he₁; subst hf
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    have harity := TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hw'
    fin2
    refine m_fnConsAdt (τf := (T_d.fieldTypes n αs us).map (Ty.sanitize [])) rfl rfl hd
      (by simpa using hlenα) (by simpa using hlent) (fun j hj => ?_)
      hn
      (TypeDecl.sanitize_fieldTypes hD hd n αs us).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) (by simpa using hcar) hex hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fnsan hD (hv k hk) (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (hwv _ (List.getElem_mem hk)) (harity k (hlenv ▸ hk)) (by
          lcv_close) (by lcv_close)
  case fnAdtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hex
      hw hw' hcl₀ hcl₁
    subst he₀; subst he₁; subst hf
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw'
    have harity := TypeDecl.fieldTypes_wellFormedL (n := 0) hD hd hw
    fin2
    refine m_fnAdtStruct (τf := (T_d.fieldTypes 0 αs ts).map (Ty.sanitize [])) rfl rfl hd
      (by simpa using hlenα) hone (by simpa using hlent) (fun j hj => ?_)
      (TypeDecl.sanitize_fieldTypes hD hd 0 αs ts).symm (by simpa using hlenv)
      (fun k hk => ?_) (fun k hk => ?_) (by simpa using hcar) hex hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (ht j hj)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fnsan hD (hv k hk) (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (harity k hk) (hwv _ (List.getElem_mem (hlenv ▸ hk))) (by
          lcv_close) (by lcv_close)
  case fnFnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen
      hfr hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih hw hw' hcl₀ hcl₁
    subst hΓ_fb
    unfold Ty.replaceDead at hv₀ hv₁
    subst hΓ' hΓ₃
    rw [Ty.sanitize_of_LC v [] hcl₀, Ty.sanitize_of_LC w [] hcl₁]
    -- the opened components are closed, so sanitizing leaves them unchanged
    exact m_fnFnPtr hγ rfl hv₀ hv₁ hlen hfr hC'cl rfl hδ rfl hιlen hιlive hCcl hsat hs h
      (fun k hk hw₁ hw₀ hc₁ hc₀ => by
        have ih' := ihs k hk hw₁ hw₀ hc₁ hc₀
        rwa [Ty.sanitize_of_LC _ [] hc₁, Ty.sanitize_of_LC _ [] hc₀] at ih')
      (fun hw₀ hw₁ hc₀ hc₁ => by
        have ih' := ih hw₀ hw₁ hc₀ hc₁
        rwa [Ty.sanitize_of_LC _ [] hc₀, Ty.sanitize_of_LC _ [] hc₁] at ih')
      hw hw' hcl₀ hcl₁
  case fnIfThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw
    obtain ⟨-, hw₀', hw₁'⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw'
    fin2
    exact m_fnIfThenElse rfl rfl (fnsan hD h₀ hw₀ hw₀') (fnsan hD h₁ hw₁ hw₁')
      (fun _ _ _ _ => ih₀ hw₀ hw₀' (by lcv_close) (by lcv_close)) (fun _ _ _ _ => ih₁ hw₁ hw₁' (by
          lcv_close) (by lcv_close)) hws hws' hls hls'
  case fnCovariant =>
    intro Γ v w ht ih hw hw' hcl₀ hcl₁
    have ih' := ih hw hw' (by lcv_close) (by lcv_close)
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_fnCovariant (fnsan hD ht hw hw') (fun _ _ _ _ => ih') hws hws' hls hls'
  case fnContravariant =>
    intro Γ v w ht ih hw hw' hcl₀ hcl₁
    have ih' := ih hw' hw (by lcv_close) (by lcv_close)
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_fnContravariant (fnsan hD ht hw' hw) (fun _ _ _ _ => ih') hws hws' hls hls'
  case fnInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hcl₀ hcl₁
    have ih₀' := ih₀ hw hw' (by lcv_close) (by lcv_close)
    have ih₁' := ih₁ hw' hw (by lcv_close) (by lcv_close)
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    exact m_fnInvariant (fnsan hD h₀ hw hw') (fnsan hD h₁ hw' hw) (fun _ _ _ _ => ih₀')
      (fun _ _ _ _ => ih₁') hws hws' hls hls'
  case fSubtype =>
    intro Γ Α inside τ τ' ht hf iht ihf hw hcl₀
    have hcl₁ := (ht.closed_iff hD).mp hcl₀
    have hw' := (ht.wellFormedL_iff hD hcl₀).mp hw
    have iht' := iht hw hw' hcl₀ hcl₁
    have ihf' := ihf hw' hcl₁
    obtain ⟨hws, hls⟩ := fin₁ hD hw
    exact m_fSubtype (tsan hD ht hw hw') (fsan hD hf hw') (fun _ _ _ _ => iht')
      (fun _ _ => ihf') hws hls
  case fVar =>
    intro Γ Α inside v name he hf hw hcl₀
    subst he
    fin1
    exact m_fVar rfl hf hws hls
  case fBox =>
    intro Γ Α inside v τ he hf ih hw hcl₀
    subst he
    have hwτ := Ty.WellFormedL.box_iff.mp hw
    fin1
    exact m_fBox rfl (fsan hD hf hwτ) (fun _ _ => ih hwτ (by lcv_close)) hws hls
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw hcl₀
    subst he
    have hwv := Ty.WellFormedL.tuple_iff.mp hw
    fin1
    refine m_fTuple rfl (fun i hi => ?_) (fun i hi => ?_) hws hls
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fsan hD (hf i hi) (hwv _ (List.getElem_mem hi))
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact fun _ _ => ih i hi (hwv _ (List.getElem_mem hi)) (by lcv_close)
  case fLit =>
    intro Γ Α inside v l he hw hcl₀
    subst he
    fin1
    exact m_fLit rfl hws hls
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw hcl₀
    subst he
    obtain ⟨-, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
    have ht' := tsan₀ hD ht hwc hwp
    have hf' := fsan hD hf hwc
    have iht' := iht hwc hwp (by lcv_close) (by lcv_close)
    have ihf' := ihf hwc (by lcv_close)
    fin1
    refine m_fMutBorrow rfl ?_ hf' ?_ (fun _ _ => ihf') hws hls
    · exact ht'
    · intro _ _ _ _
      exact iht'
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw hcl₀
    subst he
    fin1
    exact m_fShrBorrow rfl hws hls
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hcl₀
    subst he
    have hwτ := Ty.WellFormedL.mutLoan_iff.mp hw
    fin1
    exact m_fMutLoan rfl (fsan hD hf hwτ) hi
      (fun _ _ => ih hwτ (by lcv_close)) hws hls
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hcl₀
    subst he
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    fin1
    exact m_fShrLoan rfl (fsan hD hf hwτ) hi
      (fun _ _ => ih hwτ (by lcv_close)) hws hls
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw hcl₀
    subst he
    obtain ⟨hpf, hwp, hwf⟩ := Ty.WellFormedL.resBorrow_iff.mp hw
    have hwm : (Ty.mutBorrow β f p).WellFormedL D Δ :=
      Ty.WellFormedL.mutBorrow_iff.mpr ⟨hpf.symm, hwf, hwp⟩
    have hf' := fsan hD hf hwm
    have ih' := ih hwm (by lcv_close)
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hf' ih'
    fin1
    exact m_fResBorrow rfl hf' (fun _ _ => ih') hws hls
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw hcl₀
    subst he
    obtain ⟨hpc, -, hwp, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    have hwm : (Ty.mutBorrow α p c).WellFormedL D Δ :=
      Ty.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hwp, hwc⟩
    have hwl : (Ty.mutLoan β f).WellFormedL D Δ := Ty.WellFormedL.mutLoan_iff.mpr hwf
    have hp' := fsan hD hp hwm
    have hf' := fsan hD hf hwl
    have ihp' := ihp hwm (by lcv_close)
    have ihf' := ihf hwl (by lcv_close)
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hp' hf' ihp' ihf'
    fin1
    exact m_fResLoan rfl hp' hf' (fun _ _ => ihp') (fun _ _ => ihf') hws hls
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hcl₀
    subst he
    have hwt := (Ty.WellFormedL.adt_iff.mp hw).2
    fin1
    refine m_fAdt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) ?_ (fun j hj hcj => ?_)
      (fun j hj hcj => ?_) hws hls
    · exact hl
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hfj := fsan hD (hf j hj hcj) (hwt _ (List.getElem_mem hj))
      exact hfj
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have ihj := ih j hj hcj (hwt _ (List.getElem_mem hj)) (by lcv_close)
      exact fun _ _ => ihj
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hcl₀
    subst he
    obtain ⟨-, -, hwv⟩ := Ty.WellFormedL.cons_iff.mp hw
    fin1
    refine m_fCons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_) (fun k hk => ?_) hws hls
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fsan hD (hf k hk) (hwv _ (List.getElem_mem hk))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ => ih k hk (hwv _ (List.getElem_mem hk)) (by lcv_close)
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hex hw hcl₀
    subst he; subst hefields
    have harity := TypeDecl.fieldTypes_wellFormedL (n := 0) hD hd hw
    fin1
    refine m_fStruct (τf := (T_d.fieldTypes 0 αs ts).map (Ty.sanitize [])) rfl hd
      (by simpa only [List.length_map] using hlenα) (by simpa only [List.length_map] using hlenτ)
      hone (TypeDecl.sanitize_fieldTypes hD hd _ _ _).symm (fun k hk => ?_) (fun k hk => ?_)
      hex hws hls
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fsan hD (hf k hk) (harity k hk)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ => ih k hk (harity k hk) (by lcv_close)
  case fBot =>
    intro Γ Α inside v τ he hw hcl₀
    subst he
    fin1
    exact m_fBot rfl hws hls
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw hcl₀
    subst he
    fin1
    exact m_fFnPtr rfl hws hls
  case fSymbolic =>
    intro Γ Α inside v s l he hw hcl₀
    subst he
    fin1
    exact m_fSymbolic rfl hws hls
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw hcl₀
    subst he
    obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw
    fin1
    exact m_fIfThenElse rfl (fsan hD h₀ hw₀) (fsan hD h₁ hw₁) (fun _ _ => ih₀ hw₀ (by lcv_close))
      (fun _ _ => ih₁ hw₁ (by lcv_close)) hws hls
  case sShrLoanSubsumed =>
    intro Γ Α v w α _ τ τ' he₀ he₁ _ _ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    fin2
    exact m_sSharedShrLoanLeft (Α := Α) rfl rfl (ssan hD ht hwτ hw') (fun _ _ _ _ => ih hwτ hw'
        (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case sShrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ _ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    fin2
    exact m_sSharedShrLoanLeft (Α := Α) rfl rfl (ssan hD ht hwτ hw') (fun _ _ _ _ => ih hwτ hw'
        (by lcv_close) (by lcv_close))
      hws hws' hls hls'
  case sMutLoanRightForget =>
    intro Γ Α v w α τ τ' he₀ he₁ ht _ ih _ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    refine m_sSharedMutLoanRight (Α := Α) rfl rfl ?_ ?_ hws hws' hls hls'
    · exact ssan hD ht hw hwτ'
    · intro _ _ _ _
      exact ih hw hwτ' (by lcv_close) (by lcv_close)
  case sMutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ' := Ty.WellFormedL.mutLoan_iff.mp hw'
    fin2
    refine m_sMutLoanRight (Α := Α) rfl rfl ?_ ?_ hws hws' hls hls'
    · exact ssan hD ht hw hwτ'
    · intro _ _ _ _
      exact ih hw hwτ' (by lcv_close) (by lcv_close)
  case sBot =>
    intro Γ Α v w τ τ_p he₀ he₁ _ hc _ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hwτ := Ty.WellFormedL.bot_iff.mp hw'
    fin2
    exact m_sSharedBot (Α := Α) rfl rfl (Compat.sanitize hD (Compat.symm hc)) hws hws' hls hls'
  case sMutBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ_p τ_c he₀ he₁ hd _ _ hc _ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hc' := Compat.sanitize hD hc
    fin2
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hc'
    exact m_sSharedMutBorrowDeadRight (Α := Α) rfl rfl hd hc' hws hws' hls hls'
  case sShrBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ he₀ he₁ hd _ hc _ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    have hc' := Compat.sanitize hD hc
    fin2
    simp only [Ty.sanitize, LftVar.sanitize_bind_free] at hc'
    exact m_sSharedShrBorrowDeadRight (Α := Α) rfl rfl hd hc' hws hws' hls hls'
  case sResLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hcf _ _ hw hw' hcl₀ hcl₁
    subst he₀; subst he₁
    obtain ⟨hpc, -, hwp, hwc, -⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    fin2
    exact m_sSharedResLoanActivate (Α := Α) rfl rfl hd (Compat.sanitize hD hpc)
      (Compat.sanitize hD hcf) hws hws' hls hls'
  case sResLoan =>
    intro Γ Α v w α α' β β' τ_p τ'_p c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf _ ihc ihf hw hw' hcl₀
      hcl₁
    subst he₀; subst he₁
    obtain ⟨-, -, -, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    obtain ⟨-, -, hwp', hwc', hwf'⟩ := Ty.WellFormedL.resLoan_iff.mp hw'
    have hcp : Compat D τ'_p τ_p := hp.toCompatRec hD hwp'
    fin2
    exact m_sSharedResLoan (Α := Α) rfl rfl hl₀ hl₁ (Compat.sanitize hD (Compat.symm hcp))
      (ssan hD hc hwc hwc') (ssan hD hf hwf hwf') (fun _ _ _ _ => ihc hwc hwc' (by lcv_close) (by lcv_close))
      (fun _ _ _ _ => ihf hwf hwf' (by lcv_close) (by lcv_close)) hws hws' hls hls'
  case sVariants =>
    intro Γ Α v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ hυ hσ
      hlen'
      hcomp ih hw hw' hcl₀ hcl₁
    subst he₀ he₁ hσ
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hws' hls hls' ⊢
    refine m_sVariants (Α := Α) rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_)
      (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
      (fun n υs' h k hk hk' => ?_) (fun n υs υs' h k hk hk' => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact ssan hD (hυ n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk') (wlV hw h₀ hk) (wlV hw' h₀' hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact Compat.sanitize hD
        (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' (wlV hw h₀ hk) (wlV hw' h₀' hk')
        (clV hcl₀ h₀ hk) (clV hcl₁ h₀' hk')
  case sConsVariants =>
    intro Γ Α v w T T_d n τs υs V he₀ he₁ hd hV hn hnone hw hw' hcl₀ hcl₁
    subst he₀ he₁
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws' hls' ⊢
    simp only [Ty.sanitize] at hws hls ⊢
    refine m_sConsVariants (Α := Α) rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
        hws hws' hls hls'
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case sVariantsCons =>
    intro Γ Α v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ hυ ih hw hw'
      hcl₀ hcl₁
    subst he₀ he₁
    obtain ⟨-, -, hww⟩ := Ty.WellFormedL.cons_iff.mp hw'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hls ⊢
    simp only [Ty.sanitize] at hws' hls' ⊢
    refine m_sVariantsCons (Α := Α) rfl rfl hd (by simpa using hV) (by simpa using hlenτ)
      (fun j hj => ?_)
      ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
      (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_) (fun k hk => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ssan hD (hυ k hk) (wlV hw hn hk) (hww _ (List.getElem_mem (hlenυ ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (wlV hw hn hk) (hww _ (List.getElem_mem (hlenυ ▸ hk)))
        (clV hcl₀ hn hk) (by lcv_close)
  case sVariantsAdt =>
    intro Γ Α v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen hυ ih hw hw'
      hcl₀ hcl₁
    subst he₀ he₁ hσ
    have hfield : ∀ n k (hk' : k < (T_d.ctor n).fields.length),
        (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).WellFormedL D Δ ∧
          (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).Closed := by
      intro n k hk'
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      rw [← TypeDecl.getElem_fieldTypes hkf hk']
      exact ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hkf,
        TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp hcl₁.2) _ (List.getElem_mem hkf)⟩
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hls ⊢
    simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt] at hws' hls' ⊢
    refine m_sVariantsAdt (Α := Α) rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
      (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_)
      (fun n υs h k hk hk' => ?_) (fun n υs h k hk hk' => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact ssan hD (hυ n υs₀ h₀ k hk hk') (wlV hw h₀ hk) (hfield n k hk').1
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact fun _ _ _ _ => ih n υs₀ h₀ k hk hk' (wlV hw h₀ hk) (hfield n k hk').1
        (clV hcl₀ h₀ hk) (hfield n k hk').2
  case variants =>
    intro Γ Α v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ hυ hσ
      hlen'
      hcomp ih hw hw' hcl₀ hcl₁
    subst he₀ he₁ hσ
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hws' hls hls' ⊢
    refine m_variants (Α := Α) rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_)
      (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
      (fun n υs' h k hk hk' => ?_) (fun n υs υs' h k hk hk' => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact tsan hD (hυ n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk') (wlV hw h₀ hk) (wlV hw' h₀' hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact Compat.sanitize hD
        (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' (wlV hw h₀ hk) (wlV hw' h₀' hk')
        (clV hcl₀ h₀ hk) (clV hcl₁ h₀' hk')
  case consVariants =>
    intro Γ Α v w T T_d n τs υs V he₀ he₁ hd hV hn hnone hw hw' hcl₀ hcl₁
    subst he₀ he₁
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws' hls' ⊢
    simp only [Ty.sanitize] at hws hls ⊢
    refine m_consVariants (Α := Α) rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
        hws hws' hls hls'
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case variantsCons =>
    intro Γ Α v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ hυ ih hw hw'
      hcl₀ hcl₁
    subst he₀ he₁
    obtain ⟨-, -, hww⟩ := Ty.WellFormedL.cons_iff.mp hw'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hls ⊢
    simp only [Ty.sanitize] at hws' hls' ⊢
    refine m_variantsCons (Α := Α) rfl rfl hd (by simpa using hV) (by simpa using hlenτ)
      (fun j hj => ?_)
      ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
      (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_) (fun k hk => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact tsan hD (hυ k hk) (wlV hw hn hk) (hww _ (List.getElem_mem (hlenυ ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (wlV hw hn hk) (hww _ (List.getElem_mem (hlenυ ▸ hk)))
        (clV hcl₀ hn hk) (by lcv_close)
  case variantsAdt =>
    intro Γ Α v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen hυ ih hw hw'
      hcl₀ hcl₁
    subst he₀ he₁ hσ
    have hfield : ∀ n k (hk' : k < (T_d.ctor n).fields.length),
        (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).WellFormedL D Δ ∧
          (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).Closed := by
      intro n k hk'
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      rw [← TypeDecl.getElem_fieldTypes hkf hk']
      exact ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hkf,
        TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp hcl₁.2) _ (List.getElem_mem hkf)⟩
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hls ⊢
    simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt] at hws' hls' ⊢
    refine m_variantsAdt (Α := Α) rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
      (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_)
      (fun n υs h k hk hk' => ?_) (fun n υs h k hk hk' => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact tsan hD (hυ n υs₀ h₀ k hk hk') (wlV hw h₀ hk) (hfield n k hk').1
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact fun _ _ _ _ => ih n υs₀ h₀ k hk hk' (wlV hw h₀ hk) (hfield n k hk').1
        (clV hcl₀ h₀ hk) (hfield n k hk').2
  case fnVariants =>
    intro Γ Α v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ hυ hσ
      hlen'
      hcomp ih hw hw' hcl₀ hcl₁
    subst he₀ he₁ hσ
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hws' hls hls' ⊢
    refine m_fnVariants (Α := Α) rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_)
      (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
      (fun n υs' h k hk hk' => ?_) (fun n υs υs' h k hk hk' => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact fnsan hD (hυ n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk') (wlV hw h₀ hk) (wlV hw' h₀' hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact Compat.sanitize hD
        (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' (wlV hw h₀ hk) (wlV hw' h₀' hk')
        (clV hcl₀ h₀ hk) (clV hcl₁ h₀' hk')
  case fnConsVariants =>
    intro Γ Α v w T T_d n τs υs V he₀ he₁ hd hV hn hnone hw hw' hcl₀ hcl₁
    subst he₀ he₁
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws' hls' ⊢
    simp only [Ty.sanitize] at hws hls ⊢
    refine m_fnConsVariants (Α := Α) rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
        hws hws' hls hls'
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case fnVariantsCons =>
    intro Γ Α v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ hυ ih hw hw'
      hcl₀ hcl₁
    subst he₀ he₁
    obtain ⟨-, -, hww⟩ := Ty.WellFormedL.cons_iff.mp hw'
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hls ⊢
    simp only [Ty.sanitize] at hws' hls' ⊢
    refine m_fnVariantsCons (Α := Α) rfl rfl hd (by simpa using hV) (by simpa using hlenτ)
      (fun j hj => ?_)
      ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
      (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_) (fun k hk => ?_)
      hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fnsan hD (hυ k hk) (wlV hw hn hk) (hww _ (List.getElem_mem (hlenυ ▸ hk)))
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ _ _ => ih k hk (wlV hw hn hk) (hww _ (List.getElem_mem (hlenυ ▸ hk)))
        (clV hcl₀ hn hk) (by lcv_close)
  case fnVariantsAdt =>
    intro Γ Α v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen hυ ih hw hw'
      hcl₀ hcl₁
    subst he₀ he₁ hσ
    have hfield : ∀ n k (hk' : k < (T_d.ctor n).fields.length),
        (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).WellFormedL D Δ ∧
          (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).Closed := by
      intro n k hk'
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      rw [← TypeDecl.getElem_fieldTypes hkf hk']
      exact ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hkf,
        TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp hcl₁.2) _ (List.getElem_mem hkf)⟩
    obtain ⟨hws, hws', hls, hls'⟩ := fin₂ hD hw hw'
    simp only [Ty.sanitize_variants] at hws hls ⊢
    simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt] at hws' hls' ⊢
    refine m_fnVariantsAdt (Α := Α) rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
      (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_)
      (fun n υs h k hk hk' => ?_) (fun n υs h k hk hk' => ?_) hws hws' hls hls'
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.sanitize hD (hargs j hj)
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact fnsan hD (hυ n υs₀ h₀ k hk hk') (wlV hw h₀ hk) (hfield n k hk').1
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← TypeDecl.sanitize_subst_field hD hd hk']
      exact fun _ _ _ _ => ih n υs₀ h₀ k hk hk' (wlV hw h₀ hk) (hfield n k hk').1
        (clV hcl₀ h₀ hk) (hfield n k hk').2
  case fVariants =>
    intro Γ Α inside v T T_d τs V he hd hτ hV hlen hf ih hw hcl₀
    subst he
    obtain ⟨hws, hls⟩ := fin₁ hD hw
    simp only [Ty.sanitize_variants] at hws hls ⊢
    refine m_fVariants rfl hd (by simpa using hτ) (by simpa using hV) (fun n υs h => ?_)
      (fun n υs h k hk => ?_) (fun n υs h k hk => ?_) hws hls
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      exact fsan hD (hf n υs₀ h₀ k hk) (wlV hw h₀ hk)
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      exact fun _ _ => ih n υs₀ h₀ k hk (wlV hw h₀ hk) (clV hcl₀ h₀ hk)

/-- **Induction between locally closed values.** -/
theorem subtypeBlock_closedRec {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (P₁ : LftCtx → Ty → Ty → Prop)
    (P₂ : LftCtx → Variance → Ty → Ty → Prop)
    (P₃ : LftCtx → LftSet → Ty → Ty → Prop)
    (P₄ : LftCtx → Variance → Ty → Ty → Prop)
    (P₅ : LftCtx → LftSet → Ty → Ty → Prop)
    (P₆ : LftCtx → Variance → Ty → Ty → Prop)
    (P₇ : LftCtx → LftSet → Bool → Ty → Prop)
    (htrans₁ : ∀ {Γ : LftCtx} {u v w : Ty},
      u.WellFormedL D Δ → v.WellFormedL D Δ → w.WellFormedL D Δ →
      u.ClosedIn [] → v.ClosedIn [] → w.ClosedIn [] →
      P₁ Γ u v → P₁ Γ v w → P₁ Γ u w)
    (htrans₃ : ∀ {Γ : LftCtx} {Α : LftSet} {u v w : Ty},
      u.WellFormedL D Δ → v.WellFormedL D Δ → w.WellFormedL D Δ →
      u.ClosedIn [] → v.ClosedIn [] → w.ClosedIn [] →
      P₃ Γ Α u v → P₃ Γ Α v w → P₃ Γ Α u w)
    (htrans₅ : ∀ {Γ : LftCtx} {Α : LftSet} {u v w : Ty},
      u.WellFormedL D Δ → v.WellFormedL D Δ → w.WellFormedL D Δ →
      u.ClosedIn [] → v.ClosedIn [] → w.ClosedIn [] →
      P₅ Γ Α u v → P₅ Γ Α v w → P₅ Γ Α u w) :
    SubtypeBlock.Cases D Δ
      (fun Γ _ v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₁ Γ v w)
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₂ Γ p v w)
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₃ Γ Α v w)
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₄ Γ p v w)
      (fun Γ Α v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₅ Γ Α v w)
      (fun Γ p v w _ => v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.ClosedIn [] → w.ClosedIn [] → P₆ Γ p v w)
      (fun Γ Α inside v _ => v.WellFormedL D Δ → v.ClosedIn [] → P₇ Γ Α inside v)
      ((∀ {Γ : LftCtx} {v w : Ty}, SharedSubtype D Δ Γ v w →
          v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
          P₁ Γ (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, Subtype D Δ Γ Α v w →
          v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
          P₃ Γ Α (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, SubtypeM D Δ Γ Α .fnptr v w →
          v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
          P₅ Γ Α (v.sanitize []) (w.sanitize [])) ∧
        (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty},
          Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
          P₇ Γ Α inside (v.sanitize []))) :=
  subtypeBlock_closedRecD hD P₁ P₂ P₃ P₄ P₅ P₆ P₇
    (fun hu hv hw hlu hlv hlw _ => htrans₁ hu hv hw hlu hlv hlw)
    (fun hu hv hw hlu hlv hlw _ => htrans₃ hu hv hw hlu hlv hlw)
    (fun hu hv hw hlu hlv hlw _ => htrans₅ hu hv hw hlu hlv hlw)

end BorrowCheck.BC

end
