module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.PinAlias
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedSharedHidden
public import BorrowCheck.BC.Proofs.ExtFieldTypes
public import BorrowCheck.BC.Proofs.ExtSharedVariance
public import BorrowCheck.Tactics.RestrictRec
public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Proofs.Typing.SatBelowMode

@[expose] public section

namespace BorrowCheck.BC

derive_restricted_rec ExtSubtype.recExt from ExtSubtype.rec keeping [1]

attribute [elab_as_elim] ExtSubtype.recExt

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-! ### Contexts and modes reached from `ext(Γ₀)` in a shared mode -/

private theorem ext_restrict (Γ₀ : BC.LftCtx) (α : Option Lifetime) :
    (BC.ExtLftCtx.ext Γ₀).restrict α = .ext Γ₀ := by
  unfold BC.ExtLftCtx.restrict BC.ExtLftCtx.ext
  congr 1

private theorem ext_seal_kill (Γ₀ : BC.LftCtx) (α : Option Lifetime) :
    (BC.ExtLftCtx.ext Γ₀).seal.kill α = .ext (Γ₀.kill α) := by
  simp [BC.ExtLftCtx.kill, BC.ExtLftCtx.seal, BC.ExtLftCtx.ext, BC.ExtLftCtx.forbidden]

private theorem ext_withExists (Γ₀ : BC.LftCtx) (X : Finset Lifetime) :
    (BC.ExtLftCtx.ext Γ₀).withExists (∅ \ X) = .ext Γ₀ := by
  simp [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext]

private theorem ext_split {Γ₀ : BC.LftCtx} {Γs : List BC.ExtLftCtx}
    (h : (BC.ExtLftCtx.ext Γ₀).Split Γs) (k : Nat) (hk : k < Γs.length) :
    Γs[k] = .ext Γ₀ := by
  obtain ⟨hctx, hex, -, hcons⟩ := h
  have hX : ∀ j : Fin Γs.length, Γs[j].exists = ∅ := by
    intro j
    have hsub : Γs[j].exists ⊆ (BC.ExtLftCtx.ext Γ₀).exists :=
      (Finset.subset_biUnion_of_mem (fun j : Fin Γs.length => Γs[j].exists)
        (Finset.mem_univ j)).trans hex
    simpa [BC.ExtLftCtx.ext] using hsub
  have hc : Γs[k].ctx = Γ₀ := hctx ⟨k, hk⟩
  have he : Γs[k].exists = ∅ := hX ⟨k, hk⟩
  have hy : Γs[k].consumed = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hck := hcons ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hck
    rw [hck] at hx
    simp [BC.ExtLftCtx.ext] at hx
  cases hΓ : Γs[k] with
  | mk c x y =>
      rw [hΓ] at hc he hy
      simp only at hc he hy
      subst hc he hy
      rfl

/-- The modes of the BC derivation (`mx`) and of the shared view (`mv`) in the
    induction of `SharedSubtypeVT.trans`: the BC derivation may be in
    `shared-strict` while the view is in another shared mode. -/
private def ModeOk (mx mv : BC.ExtSubtypeMode) : Prop :=
  mv.IsShared ∧ (mx = mv ∨ mx = .sharedStrict)

private theorem ModeOk.mx_shared {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv) :
    mx.IsShared := by
  rcases h with ⟨hmv, heq | heq⟩
  · exact heq ▸ hmv
  · exact Or.inl heq

private theorem ModeOk.strict_eq {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv) :
    mx.strict = mv.strict := by
  rw [h.mx_shared.strict_eq, h.1.strict_eq]

private theorem ModeOk.lift {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv)
    {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (hs : BC.ExtSubtype D Δ Γ Α mx τ τ') : BC.ExtSubtype D Δ Γ Α mv τ τ' := by
  rcases h with ⟨hmv, heq | heq⟩
  · exact heq ▸ hs
  · subst heq
    exact BC.ExtSubtype.strict_to_shared hmv hs

private theorem ModeOk.strict {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv) :
    ModeOk mx.strict mv.strict := by
  refine ⟨?_, Or.inl h.strict_eq⟩
  rw [h.1.strict_eq]
  exact Or.inl rfl

private theorem ModeOk.toStrict {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv) :
    ModeOk mx.strict .sharedStrict := by
  refine ⟨Or.inl rfl, Or.inl ?_⟩
  exact h.mx_shared.strict_eq

/-- A BC step of the induction, transported to the context and mode of the view. -/
private theorem ModeOk.view {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv)
    {Δ : BC.TyVarCtx} {Γ₀ Γ₁ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (hΓ : BC.Ctx.Le Γ₀ Γ₁) (hs : BC.ExtSubtype D Δ (.ext Γ₀) Α mx τ τ') :
    BC.ExtSubtype D Δ (.ext Γ₁) ∅ mv τ τ' :=
  h.lift ((BC.ExtSubtype.shared_change_alpha h.mx_shared hs ∅).mono_ext hD hΓ hw)

/-- The hidden constraints recorded for `v` in every `shared-exists(λ)`, `λ` below the mode `m`,
    hold in `Γ` (`Value.SatBelowMode`; proof-side auxiliary for `SharedSubtypeVT.trans`). -/
private def ShcOk (Γ : LftCtx) (m : BC.ExtSubtypeMode) (v : Value) : Prop :=
  Value.SatBelowMode Γ ∅ m v

private theorem ShcOk.strict {Γ : LftCtx} {v : Value} : ShcOk Γ .sharedStrict v :=
  Value.SatBelowMode.sharedStrict

private theorem ShcOk.sub {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v w : Value}
    (hsub : ∀ m', Value.sharedHiddenConstraints Γ m' w ⊆ Value.sharedHiddenConstraints Γ m' v)
    (h : ShcOk Γ m v) : ShcOk Γ m w :=
  Value.SatBelowMode.sub (fun _ => hsub _) h

private theorem ShcOk.child {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v w : Value}
    (heq : ∀ m', m' ≠ .sharedStrict →
      Value.sharedHiddenConstraints Γ m' v = Value.sharedHiddenConstraints Γ m' w)
    (h : ShcOk Γ m v) : ShcOk Γ m w :=
  Value.SatBelowMode.child (fun _ => heq _ (fun h => by cases h)) h

/-- The recorded constraints of `v` in its own mode. -/
private theorem ShcOk.shc {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} (h : ShcOk Γ m v) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ m v, BC.LftLe Γ (some c.shorter) (some c.longer) :=
  Value.SatBelowMode.shc h

/-- Shared typing with the value and the type as indices (proof-side auxiliary for
    `SharedSubtypeVT.trans`): case analysis then only produces the rules whose
    conclusion matches the shape of the BC step. The rules whose conclusion type is
    unconstrained are grouped as `absorb` (their BC premise absorbs every step) and the
    value-wrapper rules as `skip`. -/
private inductive VTI (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode) :
    Value → BC.Value → Prop where
  | absorb {v : Value} {τ : BC.Value} :
      (∀ {τ' : BC.Value}, BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ τ' →
        SharedSubtypeVT D Δ Γ m v τ') →
      VTI D Δ Γ m v τ
  | skip {v v₀ : Value} {τ : BC.Value} {Γw : LftCtx} {Αw : BC.LftSet} {ad : Bool} :
      SharedSubtypeVT D Δ Γ m v₀ τ →
      sizeOf v₀ < sizeOf v → v₀.WellFormed D Δ Γw Αw ad →
      (ShcOk Γ m v → ShcOk Γ m v₀) →
      (∀ {τ' : BC.Value}, SharedSubtypeVT D Δ Γ m v₀ τ' → SharedSubtypeVT D Δ Γ m v τ') →
      VTI D Δ Γ m v τ
  | lit {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty} :
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.lit (.val lit)) (.lit τ_lit) →
      VTI D Δ Γ m (.lit none ⟨transparent, lit⟩) (.lit τ_lit)
  | var {name : String} {v_inner : Value} :
      Δ.Contains name → VTI D Δ Γ m (.var name v_inner) (.var name)
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      SharedSubtypeVT D Δ Γ m.strict v_c τ'_c →
      VTI D Δ Γ m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (.mutBorrow βv τ'_p τ'_c)
  | mutBorrowExists {ρ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α γ β : Option Lifetime}
      {τ_p_0 τ_p τ''_p τ''_c τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ (some α₀) γ →
      LftGe Γ (some α₀) β →
      BC.Compat D τ_p_0 τ''_p →
      SharedSubtypeVT D Δ Γ (BC.ExtSubtypeMode.cross Γ m γ) v_c τ''_c →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c) →
      VTI D Δ Γ m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (.mutBorrow βv τ'_p τ'_c)
  | cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      VTI D Δ Γ m (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) (.mutBorrow βv τ'_p τ'_c)
  | cyclicMutBorrowExists {ρ : Option Lifetime} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      VTI D Δ Γ m (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) (.mutBorrow βv τ'_p τ'_c)
  | deadMutBorrow {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {ηs : List Lifetime} {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      VTI D Δ Γ m (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) (.mutBorrow βv τ'_p τ'_c)
  | deadMutBorrowExists {ρ : Option Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {ηs : List Lifetime}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      VTI D Δ Γ m (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) (.mutBorrow βv τ'_p τ'_c)
  | shrBorrow {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α β : Option Lifetime}
      {τ_b τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ') →
      VTI D Δ Γ m (.shrBorrow ℓ α₀ τ₀ α τ_b) (.shrBorrow βv τ')
  | deadShrBorrow {α β : Option Lifetime} {τ₀ τ_b τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ') →
      VTI D Δ Γ m (.deadShrBorrow α τ₀ τ_b) (.shrBorrow βv τ')
  | fakeMutLoan {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftLe Γ α β →
      SharedSubtypeVT D Δ Γ m.strict v_inner τ' →
      VTI D Δ Γ m (.fakeMutLoan α v_inner) (.mutLoan βv τ')
  | fakeMutLoanExists {ρ α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      SharedSubtypeVT D Δ Γ .sharedStrict v_inner τ' →
      VTI D Δ Γ m (.fakeMutLoan α v_inner) (.mutLoan βv τ')
  | shrLoan {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      SharedSubtypeVT D Δ Γ m v_inner τ' →
      VTI D Δ Γ m (.shrLoan vis ℓ α v_inner) (.shrLoan βv τ')
  | cyclicResBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β' : Option BC.LftVar) →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ'_c →
      VTI D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) (.mutBorrow βv τ'_f τ'_c)
  | cyclicResBorrowExists {ρ : Option Lifetime} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β β' : Option Lifetime} {τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β' : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow (some β₀) τ_f_0 τ_view) (.mutBorrow β' τ'_f τ'_c) →
      VTI D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) (.mutBorrow βv τ'_f τ'_c)
  | activatedResBorrow {α α' β β' : Option Lifetime} {τ_p τ_f τ'_p τ'_f : BC.Value}
      {v_b : Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α' : Option BC.LftVar) →
      βv = (β' : Option BC.LftVar) →
      SharedSubtypeVT D Δ Γ m v_b (.mutBorrow β' τ'_f τ'_p) →
      VTI D Δ Γ m (.activatedResBorrow α τ_p β τ_f v_b) (.resBorrow αv τ'_p βv τ'_f)
  | resBorrowRight {v : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      βv = (β : Option BC.LftVar) →
      SharedSubtypeVT D Δ Γ m v (.mutBorrow β τ_f τ_p) →
      VTI D Δ Γ m v (.resBorrow αv τ_p βv τ_f)
  | activatedResLoan {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
      {v_l : Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} {ηs : List Lifetime} :
      αv = (α' : Option BC.LftVar) →
      βv = (β' : Option BC.LftVar) →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_c τ'_c →
      SharedSubtypeVT D Δ Γ m v_l (.mutLoan β' τ'_f) →
      VTI D Δ Γ m (.activatedResLoan α τ_p τ_c β τ_f v_l ηs) (.resLoan αv τ'_p τ'_c βv τ'_f)
  | resLoanDeadRight {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      βv = (β : Option BC.LftVar) →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVT D Δ Γ m v (.mutLoan β τ_f) →
      VTI D Δ Γ m v (.resLoan αv τ_p τ_c βv τ_f)
  | box {v_inner : Value} {τ' : BC.Value} :
      SharedSubtypeVT D Δ Γ m v_inner τ' →
      VTI D Δ Γ m (.box v_inner) (.box τ')
  | tuple {vs : List Value} {τs : List BC.Value} :
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), SharedSubtypeVT D Δ Γ m vs[i] τs[i]) →
      VTI D Δ Γ m (.tuple vs) (.tuple τs)
  | fnPtr {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {n : Nat}
      {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value} :
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_fn_0 (.fnPtr n C' τs' τ'_out) →
      VTI D Δ Γ m (.fnPtr f τs τ_fn τ_fn_0) (.fnPtr n C' τs' τ'_out)
  | botBot {v_inner : Option Value} {τ₀ τ_b : BC.Value} :
      BC.Compat D τ₀ τ_b →
      VTI D Δ Γ m (.bot v_inner τ₀) (.bot τ_b)
  | bot {v : Value} {τ_b : BC.Value} :
      CompatType D v τ_b →
      VTI D Δ Γ m v (.bot τ_b)
  | mutLoanRight {v : Value} {α : Option Lifetime} {τ' : BC.Value}
      {αv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      SharedSubtypeVT D Δ (Γ.kill α) .sharedStrict v τ' →
      VTI D Δ Γ m v (.mutLoan αv τ')
  | shrLoanRight {v : Value} {α : Option Lifetime} {τ' : BC.Value}
      {αv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      SharedSubtypeVT D Δ Γ m v τ' →
      VTI D Δ Γ m v (.shrLoan αv τ')
  | mutLoanRightExists {v : Value} {ρ α : Option Lifetime} {τ₁ τ' : BC.Value}
      {αv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      m = .sharedExists ρ →
      SharedSubtypeVT D Δ Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.mutLoan α τ') →
      VTI D Δ Γ m v (.mutLoan αv τ')
  | resBorrowRightExists {v : Value} {ρ α β : Option Lifetime} {τ₁ τ_p τ_f : BC.Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      SharedSubtypeVT D Δ Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.resBorrow α τ_p β τ_f) →
      VTI D Δ Γ m v (.resBorrow αv τ_p βv τ_f)
  | adt {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime}
      {αvs : List (Option BC.LftVar)} :
      αvs = αs'.map BC.LftVar.ofOpt →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      ηs.length = (T_d.ctorExists n).length →
      (∀ ρ, m = .sharedExists ρ → ∀ l (hl : l < ηs.length), LftGe Γ (some ηs[l]) ρ) →
      T_d.fieldTypes n αs' τs' (ηs.map some) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ m vs[k] τf[k]) →
      VTI D Δ Γ m (.adt T n cons αs? τs vs ηs) (.adt T αvs τs')
  | adtView {ρ : Option Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime}
      {αvs : List (Option BC.LftVar)} :
      αvs = αs'.map BC.LftVar.ofOpt →
      m = .sharedExists ρ →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ m vs[k] τf[k]) →
      VTI D Δ Γ m (.adt T n cons αs? τs vs ηs) (.adt T αvs τs')
  | cons {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value} :
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ m vs[k] μs[k]) →
      VTI D Δ Γ m (.adt T n cons αs? τs vs ηs) (.cons T n τs' μs)
  | symbolicElim {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty} :
      SharedSubtypeVT D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      VTI D Δ Γ m (.lit (some (s, vis)) v_lit) (.lit τ_lit)
  | symbolicSubtype {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty} :
      SharedSubtypeVT D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      VTI D Δ Γ m (.lit (some (s, vis)) v_lit) (.symbolic s τ_lit)
  | ifThenElseTrue {v : Value} {τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId} :
      SharedSubtypeVT D Δ Γ m v τ'₀ →
      Pin D Δ (.ext Γ) ∅ m τ_i_0 τ'₁ →
      VTI D Δ Γ m (.ifThenElse s true v τ_i_0 τ) (.ifThenElse s τ'₀ τ'₁)
  | ifThenElseFalse {v : Value} {τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId} :
      Pin D Δ (.ext Γ) ∅ m τ_i_0 τ'₀ →
      SharedSubtypeVT D Δ Γ m v τ'₁ →
      VTI D Δ Γ m (.ifThenElse s false v τ_i_0 τ) (.ifThenElse s τ'₀ τ'₁)

/-- Classification of a shared-typing derivation (see `VTI`). -/
private theorem SharedSubtypeVT.toVTI {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ m v τ) : VTI D Δ Γ m v τ := by
  have hτw : BC.Value.WellFormed D Δ.toBC τ := (h.wellFormed hD hwf).toWF (h.closed hD hwf)
  cases h with
  | lit hv ht hs => subst hv ht; exact .lit hs
  | var hv ht hc => subst hv ht; exact .var hc
  | mutBorrow hv ht hα hp hc => subst hv ht; exact .mutBorrow rfl hα hp hc
  | mutBorrowExists hv ht hm hγ hβ hp hc hs => subst hv ht; exact .mutBorrowExists rfl hm hγ hβ hp hc hs
  | cyclicMutBorrow hv ht hα hp hc => subst hv ht; exact .cyclicMutBorrow rfl hα hp hc
  | cyclicMutBorrowExists hv ht hm hα hp hc =>
      subst hv ht; exact .cyclicMutBorrowExists rfl hm hα hp hc
  | deadMutBorrow hv ht hα hp hc => subst hv ht; exact .deadMutBorrow rfl hα hp hc
  | deadMutBorrowExists hv ht hm hα hp hc =>
      subst hv ht; exact .deadMutBorrowExists rfl hm hα hp hc
  | shrBorrow hv ht hα hs => subst hv ht; exact .shrBorrow rfl hα hs
  | deadShrBorrow hv ht hα hs => subst hv ht; exact .deadShrBorrow rfl hα hs
  | mutLoan hv hα hmem hs =>
      exact .absorb fun hstep => .mutLoan hv hα hmem (BC.ExtSubtype.trans_ext hs hstep)
  | mutLoanExists hv hm hα hmem hs =>
      exact .absorb fun hstep => .mutLoanExists hv hm hα hmem (BC.ExtSubtype.trans_ext hs hstep)
  | virtualMutLoan hv hα hmem hs =>
      exact .absorb fun hstep => .virtualMutLoan hv hα hmem (BC.ExtSubtype.trans_ext hs hstep)
  | virtualMutLoanExists hv hm hα hmem hs =>
      exact .absorb fun hstep =>
        .virtualMutLoanExists hv hm hα hmem (BC.ExtSubtype.trans_ext hs hstep)
  | cyclicMutLoan hv hmem hs =>
      exact .absorb fun hstep => .cyclicMutLoan hv hmem (Pin.snoc hD hτw hs hstep)
  | fakeMutLoan hv ht hα hi => subst hv ht; exact .fakeMutLoan rfl hα hi
  | fakeMutLoanExists hv ht hm hα hi => subst hv ht; exact .fakeMutLoanExists rfl hm hα hi
  | virtualMutLoanSkip hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega) hwf.1
        (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .virtualMutLoanSkip rfl h)
  | fakeMutLoanSkip hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf
        (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .fakeMutLoanSkip rfl h)
  | shrLoan hv ht hi => subst hv ht; exact .shrLoan rfl hi
  | resBorrow hv ha hb hmem hf hs =>
      exact .absorb fun hstep => .resBorrow hv ha hb hmem hf (BC.ExtSubtype.trans_ext hs hstep)
  | resBorrowExists hv hm ha hb hmem hf hs =>
      exact .absorb fun hstep =>
        .resBorrowExists hv hm ha hb hmem hf (BC.ExtSubtype.trans_ext hs hstep)
  | cyclicResBorrow hv ht hb hmem hf hc => subst hv ht; exact .cyclicResBorrow rfl hb hmem hf hc
  | cyclicResBorrowExists hv ht hm hb hmem hf hc =>
      subst hv ht; exact .cyclicResBorrowExists rfl hm hb hmem hf hc
  | activatedResBorrow hv ht hi => subst hv ht; exact .activatedResBorrow rfl rfl hi
  | activatedResBorrowSkip hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega) hwf.2.1
        (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .activatedResBorrowSkip rfl h)
  | resBorrowRight ht hi => subst ht; exact .resBorrowRight rfl rfl hi
  | resLoan hv ha hb hp hc hmem hs =>
      exact .absorb fun hstep => .resLoan hv ha hb hp hc hmem (BC.ExtSubtype.trans_ext hs hstep)
  | resLoanExists hv hm hμ ha hb hp hc hmem hs =>
      exact .absorb fun hstep =>
        .resLoanExists hv hm hμ ha hb hp hc hmem (BC.ExtSubtype.trans_ext hs hstep)
  | cyclicResLoan hv hb hmem hs =>
      exact .absorb fun hstep => .cyclicResLoan hv hb hmem (BC.ExtSubtype.trans_ext hs hstep)
  | cyclicResLoanExists hv hm hb hmem hs =>
      exact .absorb fun hstep =>
        .cyclicResLoanExists hv hm hb hmem (BC.ExtSubtype.trans_ext hs hstep)
  | activatedResLoan hv ht hd hp hc hi => subst hv ht; exact .activatedResLoan rfl rfl hd hp hc hi
  | activatedResLoanSkip hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
        (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .activatedResLoanSkip rfl h)
  | ghost hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.ghost.sizeOf_spec]; omega) hwf
        (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .ghost rfl h)
  | resLoanDeadRight ht hd hpc hcf hi => subst ht; exact .resLoanDeadRight rfl rfl hd hpc hcf hi
  | box hv ht hi => subst hv ht; exact .box hi
  | tuple hv ht hlen hi => subst hv ht; exact .tuple hlen hi
  | fnPtr hv ht hs => subst hv ht; exact .fnPtr hs
  | botBot hv ht hc => subst hv ht; exact .botBot hc
  | botEnter hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega)
        hwf.2.2.1 (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .botEnter rfl h)
  | bot ht hc => subst ht; exact .bot hc
  | shrLoanLeft hv hi =>
      subst hv
      exact .skip hi (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2
        (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .shrLoanLeft rfl h)
  | mutLoanRight ht hi => subst ht; exact .mutLoanRight rfl hi
  | shrLoanRight ht hi => subst ht; exact .shrLoanRight rfl hi
  | mutLoanRightExists ht hm hi hs => subst ht; exact .mutLoanRightExists rfl hm hi hs
  | resBorrowRightExists ht hm hi hs => subst ht; exact .resBorrowRightExists rfl rfl hm hi hs
  | lower hm hle hi =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: `VTI` has no class for the Lower rule; absorbing a step in `shared-exists(ρ')` needs `SharedSubtypeVT.trans` itself for the inner view in `shared-exists(ρ)`.
      sorry
  | adt hv ht hd hlenα hlenτ hcompat hn hη hηρ hf hlen hi =>
      subst hv ht; exact .adt rfl hd hlenα hlenτ hcompat hn hη hηρ hf hlen hi
  | adtView hv ht hm hd hlenα hlenτ hcompat hn hf hlen hi =>
      subst hv ht; exact .adtView rfl hm hd hlenα hlenτ hcompat hn hf hlen hi
  | cons hv ht hlenτ hcompat hlen hi => subst hv ht; exact .cons hlenτ hcompat hlen hi
  | symbolicElim hv ht hi => subst hv ht; exact .symbolicElim hi
  | symbolicSubtype hv ht hi => subst hv ht; exact .symbolicSubtype hi
  | ifThenElseTrue hv ht hi hs => subst hv ht; exact .ifThenElseTrue hi hs
  | ifThenElseFalse hv ht hs hi => subst hv ht; exact .ifThenElseFalse hs hi

/-- A shared view in `shared-strict` is a shared view in any shared mode (the
    `-Exists`/`-View` rules are not used in `shared-strict`, and the BC premises lift by
    `ExtSubtype.strict_to_shared`). -/
theorem SharedSubtypeVT.liftStrict {Δ : TyVarCtx} {Γ : LftCtx} {mv : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (Γ₀ : LftCtx) (hmv : mv.IsShared)
    (hshc : ∀ c ∈ Value.sharedHiddenConstraints Γ₀ mv v,
      BC.LftLe Γ (some c.shorter) (some c.longer))
    (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) : SharedSubtypeVT D Δ Γ mv v τ := by
  revert hshc
  have hst : mv.strict = .sharedStrict := hmv.strict_eq
  have up : ∀ {Γ₁ : BC.ExtLftCtx} {a b : BC.Value},
      BC.ExtSubtype D Δ.toBC Γ₁ ∅ .sharedStrict a b → BC.ExtSubtype D Δ.toBC Γ₁ ∅ mv a b :=
    fun hs => BC.ExtSubtype.strict_to_shared hmv hs
  generalize hms : BC.ExtSubtypeMode.sharedStrict = ms at h
  induction h generalizing mv with
  | lit hv ht hs =>
      intro hshc
      subst hms; exact .lit hv ht (up hs)
  | var hv ht hc =>
      intro hshc
      exact .var hv ht hc
  | mutBorrow hv ht hα hp hc =>
      intro hshc
      subst hms
      exact .mutBorrow hv ht hα (hst ▸ hp) (hst ▸ hc)
  | mutBorrowExists hv ht hm =>
      intro hshc
      subst hms; cases hm
  | cyclicMutBorrow hv ht hα hp hc =>
      intro hshc
      subst hms
      exact .cyclicMutBorrow hv ht hα (hst ▸ hp) (hst ▸ hc)
  | cyclicMutBorrowExists hv ht hm =>
      intro hshc
      subst hms; cases hm
  | deadMutBorrow hv ht hα hp hc =>
      intro hshc
      subst hms
      exact .deadMutBorrow hv ht hα (hst ▸ hp) (hst ▸ hc)
  | deadMutBorrowExists hv ht hm =>
      intro hshc
      subst hms; cases hm
  | shrBorrow hv ht hα hs =>
      intro hshc
      subst hms; exact .shrBorrow hv ht hα (up hs)
  | deadShrBorrow hv ht hα hs =>
      intro hshc
      subst hms; exact .deadShrBorrow hv ht hα (up hs)
  | mutLoan hv hα hmem hs =>
      intro hshc
      subst hms; exact .mutLoan hv hα hmem (up hs)
  | mutLoanExists hv hm =>
      intro hshc
      subst hms; cases hm
  | virtualMutLoan hv hα hmem hs =>
      intro hshc
      subst hms; exact .virtualMutLoan hv hα hmem (up hs)
  | virtualMutLoanExists hv hm =>
      intro hshc
      subst hms; cases hm
  | cyclicMutLoan hv hmem hs =>
      intro hshc
      subst hms; exact .cyclicMutLoan hv hmem (Pin.strict_to_shared hmv hs)
  | fakeMutLoan hv ht hα hi =>
      intro hshc
      subst hms
      exact .fakeMutLoan hv ht hα (hst ▸ hi)
  | fakeMutLoanExists hv ht hm =>
      intro hshc
      subst hms; cases hm
  | virtualMutLoanSkip hv hi ih =>
      intro hshc
      exact .virtualMutLoanSkip hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | fakeMutLoanSkip hv hi ih =>
      intro hshc
      exact .fakeMutLoanSkip hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | shrLoan hv ht hi ih =>
      intro hshc
      exact .shrLoan hv ht (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | resBorrow hv ha hb hmem hf hs =>
      intro hshc
      subst hms
      exact .resBorrow hv ha hb hmem (hst ▸ hf) (up hs)
  | resBorrowExists hv hm =>
      intro hshc
      subst hms; cases hm
  | cyclicResBorrow hv ht hb hmem hf hc =>
      intro hshc
      subst hms
      exact .cyclicResBorrow hv ht hb hmem (hst ▸ hf) (hst ▸ hc)
  | cyclicResBorrowExists hv ht hm =>
      intro hshc
      subst hms; cases hm
  | activatedResBorrow hv ht hi ih =>
      intro hshc
      exact .activatedResBorrow hv ht (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | activatedResBorrowSkip hv hi ih =>
      intro hshc
      exact .activatedResBorrowSkip hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | resBorrowRight ht hi ih =>
      intro hshc
      exact .resBorrowRight ht (ih hmv hst up hms hshc)
  | resLoan hv ha hb hp hc hmem hs =>
      intro hshc
      subst hms
      exact .resLoan hv ha hb hp (hst ▸ hc) hmem (up hs)
  | resLoanExists hv hm =>
      intro hshc
      subst hms; cases hm
  | cyclicResLoan hv hb hmem hs =>
      intro hshc
      subst hms; exact .cyclicResLoan hv hb hmem (up hs)
  | cyclicResLoanExists hv hm =>
      intro hshc
      subst hms; cases hm
  | activatedResLoan hv ht hd hp hc hi ih =>
      intro hshc
      subst hms
      exact .activatedResLoan hv ht hd hp (hst ▸ hc) (ih hmv hst up rfl
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | activatedResLoanSkip hv hi ih =>
      intro hshc
      exact .activatedResLoanSkip hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | ghost hv hi ih =>
      intro hshc
      exact .ghost hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro hshc
      exact .resLoanDeadRight ht hd hpc hcf (ih hmv hst up hms hshc)
  | box hv ht hi ih =>
      intro hshc
      exact .box hv ht (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | tuple hv ht hlen hi ih =>
      intro hshc
      exact .tuple hv ht hlen (fun i hi' => ih i hi' hmv hst up hms (fun c hc => hshc c (by
        subst hv; exact Value.sharedHiddenConstraints_tuple_subset i hi' hc)))
  | fnPtr hv ht hs =>
      intro hshc
      subst hms; exact .fnPtr hv ht (up hs)
  | botBot hv ht hc =>
      intro hshc
      exact .botBot hv ht hc
  | botEnter hv hi ih =>
      intro hshc
      exact .botEnter hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | bot ht hc =>
      intro hshc
      exact .bot ht hc
  | shrLoanLeft hv hi ih =>
      intro hshc
      exact .shrLoanLeft hv (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | mutLoanRight ht hi =>
      intro hshc
      exact .mutLoanRight ht hi
  | shrLoanRight ht hi ih =>
      intro hshc
      exact .shrLoanRight ht (ih hmv hst up hms hshc)
  | mutLoanRightExists ht hm =>
      intro hshc
      subst hms; cases hm
  | resBorrowRightExists ht hm =>
      intro hshc
      subst hms; cases hm
  | lower hm =>
      intro hshc
      subst hms; cases hm
  | adt hv ht hd hlenα hlenτ hcompat hn hη hηρ hf hlen hi ih =>
      intro hshc
      subst hms
      refine .adt hv ht hd hlenα hlenτ hcompat hn hη ?_ hf hlen
        (fun k hk hk' => ih k hk hk' hmv hst up rfl (fun c hc => hshc c (by
          subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk hc)))
      intro ρ hmρ l hl
      subst hmρ hv
      cases ρ with
      | none => exact BC.LftLe.deadLe BC.LftDead.empty
      | some ρ => exact hshc _ (Value.sharedHiddenConstraints_adt_mem l hl)
  | adtView hv ht hm =>
      intro hshc
      subst hms; cases hm
  | cons hv ht hlenτ hcompat hlen hi ih =>
      intro hshc
      exact .cons hv ht hlenτ hcompat hlen (fun k hk => ih k hk hmv hst up hms (fun c hc => hshc c (by
        subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk hc)))
  | symbolicElim hv ht hi ih =>
      intro hshc
      exact .symbolicElim hv ht (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | symbolicSubtype hv ht hi ih =>
      intro hshc
      exact .symbolicSubtype hv ht (ih hmv hst up hms
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))
  | ifThenElseTrue hv ht hi hs ih =>
      intro hshc
      subst hms
      exact .ifThenElseTrue hv ht (ih hmv hst up rfl
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc)) (hs.strict_to_shared hmv)
  | ifThenElseFalse hv ht hs hi ih =>
      intro hshc
      subst hms
      exact .ifThenElseFalse hv ht (hs.strict_to_shared hmv) (ih hmv hst up rfl
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))

private theorem closedMB {β : Option Lifetime} {p c : BC.Value} :
    (BC.Value.mutBorrow β p c).Closed ↔ p.Closed ∧ c.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closedRL {α β : Option Lifetime} {p c f : BC.Value} :
    (BC.Value.resLoan α p c β f).Closed ↔ p.Closed ∧ c.Closed ∧ f.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

/-- A pinned view (a chain) followed by a step in `ext(Γ)` (a step binding nothing). -/
theorem pinned_trans (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {a b c : BC.Value} (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h₁ : Pin D Δ (.ext Γ) ∅ m a b)
    (h₂ : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m b c) :
    Pin D Δ (.ext Γ) ∅ m a c :=
  Pin.snoc hD hwb h₁ h₂

private theorem killLe {Γ : LftCtx} {α β : Option Lifetime} (h : LftLe Γ α β) :
    BC.Ctx.Le (Γ.kill α) (Γ.kill β) := by
  rw [LftCtx.kill_toLftCtx, LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_le h

private theorem killSelf (Γ : LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le Γ (Γ.kill α) := by
  rw [LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_self _ α

private theorem killDead {Γ : LftCtx} {α : Option Lifetime} (h : LftDead Γ α) :
    BC.Ctx.Le (Γ.kill α) Γ := by
  rw [LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_dead h

/-- Mutable-borrow step in `ext(Γ)` from its components. -/
private theorem mbStep {Δ : BC.TyVarCtx} {Γ : LftCtx} {mv : BC.ExtSubtypeMode}
    {α β : Option Lifetime} {p p' c c' : BC.Value} (hmv : mv.IsShared) (hge : LftGe Γ α β)
    (hp : BC.ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict p' p)
    (hc : BC.ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict c c') :
    BC.ExtSubtype D Δ (.ext Γ) ∅ mv (.mutBorrow α p c) (.mutBorrow β p' c') := by
  refine .mutBorrow rfl rfl hge
    ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_ ?_
  · rw [BC.ExtLftCtx.seal_ext, hmv.strict_eq]
    exact hp
  · rw [hmv.strict_eq]
    exact BC.ExtSubtype.shared_change_alpha (Or.inl rfl) hc _

/-- Mutable-loan step in `ext(Γ)` from its components. -/
private theorem mlStep {Δ : BC.TyVarCtx} {Γ : LftCtx} {mv : BC.ExtSubtypeMode}
    {α β : Option Lifetime} {f f' : BC.Value} (hmv : mv.IsShared) (hle : LftLe Γ α β)
    (hf : BC.ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict f f') :
    BC.ExtSubtype D Δ (.ext Γ) ∅ mv (.mutLoan α f) (.mutLoan β f') := by
  refine .mutLoan rfl rfl hle
    ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_
  rw [BC.ExtLftCtx.seal_ext, hmv.strict_eq]
  exact hf

/-- An ExtSubtype-Adt argument premise in `ext(Γ₀)`, read in a weaker view context. -/
private theorem extV_view {Δ : BC.TyVarCtx} {Γ₀ Γ₁ : BC.LftCtx} {mx : BC.ExtSubtypeMode}
    (hmx : mx.IsShared) {T_d : BC.TypeDecl} {j : Nat} {p : BC.Variance} {τ τ' : BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ)
    (hΓ : BC.Ctx.Le Γ₀ Γ₁)
    (h : BC.ExtSubtypeV D Δ (BC.ExtLftCtx.ext Γ₀).seal (T_d.extAdtMode j mx.strict) p τ τ') :
    BC.ExtSubtypeV D Δ (.ext Γ₁) (T_d.extAdtMode j .sharedStrict) p τ τ' := by
  rw [BC.ExtLftCtx.seal_ext, hmx.strict_eq] at h
  generalize T_d.extAdtMode j .sharedStrict = mm at h ⊢
  cases h with
  | covariant h => exact .covariant (h.mono_ext hD hΓ hw)
  | contravariant h => exact .contravariant (h.mono_ext hD hΓ hw')
  | invariant h₀ h₁ => exact .invariant (h₀.mono_ext hD hΓ hw) (h₁.mono_ext hD hΓ hw')

/-- A variance-indexed extended comparison relates compatible well-formed types. -/
private theorem extV_compat {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {mm : BC.ExtSubtypeMode}
    {p : BC.Variance} {τ τ' : BC.Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (hw' : τ'.WellFormed D Δ) (h : BC.ExtSubtypeV D Δ Γ mm p τ τ') : BC.Compat D τ τ' := by
  cases h with
  | covariant h => exact h.wf_compat hD hw
  | contravariant h => exact (h.wf_compat hD hw').symm
  | invariant h _ => exact h.wf_compat hD hw

/-- A well-formed ADT value whose constructor has no existential lifetime hides none. -/
private theorem Value.WellFormed.adt_hidden_nil {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {T_d : BC.TypeDecl}
    (hwf : (Value.adt T n cons αs? τs vs ηs).WellFormed D Δ Γ Α allowDead)
    (hd : D.HasTypeDecl T T_d) (h0 : (T_d.ctorExists n).length = 0) : ηs = [] := by
  simp only [Value.WellFormed] at hwf
  obtain ⟨⟨T_d', hd', -, -, -, -, hcons, hfields⟩, -, -⟩ := hwf
  obtain rfl := hd.unique hd'
  cases cons with
  | true =>
      rcases hcons rfl with h | h
      · exact h
      · exact List.eq_nil_of_length_eq_zero (h.trans h0)
  | false =>
      exact List.eq_nil_of_length_eq_zero
        (((hfields _ rfl).2.2 rfl).2.1.trans h0)

/-- Shared subtyping from well-formed LLBCα values composes with BC extended
    subtyping in `ext(Γ)`, in every shared mode. -/
theorem SharedSubtypeVT.trans {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hm : m.IsShared)
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (h : SharedSubtypeVT D Δ Γ m v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ τ') :
    SharedSubtypeVT D Δ Γ m v τ' := by
  /- Strong induction on the value (the components of a value are handled by the
     statement for smaller values), then induction on the BC derivation, generalized
     over a weaker view context (for the killed contexts of the mutable-loan rules)
     and over the view mode (a `shared-strict` BC premise composes with a view in any
     shared mode). -/
  have key : ∀ n, ∀ {v : Value} {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool},
      sizeOf v < n → v.WellFormed D Δ Γwf Αwf allowDead →
      ∀ {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {mx : BC.ExtSubtypeMode} {τ τ' : BC.Value},
      BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α mx τ τ' →
      ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode}, BC.Ctx.Le Γ₀ Γ → ModeOk mx mv →
      ShcOk Γ mv v → SharedSubtypeVT D Δ Γ mv v τ → SharedSubtypeVT D Δ Γ mv v τ' := by
    intro n
    induction n with
    | zero =>
        intro v Γwf Αwf allowDead hn
        omega
    | succ n ihn =>
        intro v Γwf Αwf allowDead hn hwf Γ₀ Α mx τ τ' h'
        have ihv : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool},
            sizeOf v₀ < sizeOf v → v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
            ∀ {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {mx : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α mx τ τ' →
            ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode}, BC.Ctx.Le Γ₀ Γ → ModeOk mx mv →
            ShcOk Γ mv v₀ → SharedSubtypeVT D Δ Γ mv v₀ τ → SharedSubtypeVT D Δ Γ mv v₀ τ' :=
          fun hlt hw => ihn (by omega) hw
        clear ihn
        have hτwf : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
            {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ : BC.Value},
            v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ → SharedSubtypeVT D Δ Γ mv v₀ τ →
            BC.Value.WellFormed D Δ.toBC τ :=
          fun hw hv => (hv.wellFormed hD hw).toWF (hv.closed hD hw)
        generalize hΓx : (BC.ExtLftCtx.ext Γ₀) = Γx at h'
        generalize hΔx : Δ.toBC = Δx at h'
        have ihs : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
            {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            mv.IsShared → sizeOf v₀ < sizeOf v → v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
            ShcOk Γ mv v₀ → BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ mv τ τ' →
            SharedSubtypeVT D Δ Γ mv v₀ τ → SharedSubtypeVT D Δ Γ mv v₀ τ' :=
          fun hmv hlt hw hsh hs hi => ihv hlt hw hs (BC.Ctx.Le.refl _) ⟨hmv, Or.inl rfl⟩ hsh hi
        have ihs' : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
            {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            mv.IsShared → SharedSubtypeVT D Δ Γ mv v₀ τ → sizeOf v₀ < sizeOf v →
            v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ → ShcOk Γ mv v₀ →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ mv τ τ' → SharedSubtypeVT D Δ Γ mv v₀ τ' :=
          fun hmv hi hlt hw hsh hs => ihs hmv hlt hw hsh hs hi
        have keyBorrow : ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {α β : Option Lifetime}
            {p p' c c' : BC.Value}, mv.IsShared → LftGe Γ α β →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p' p →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict c c' →
            ShcOk Γ mv v → SharedSubtypeVT D Δ Γ mv v (.mutBorrow α p c) →
            SharedSubtypeVT D Δ Γ mv v (.mutBorrow β p' c') := by
          intro Γ mv α β p p' c c' hmv hge hp hc hshc hv
          have hstep := mbStep hmv hge hp hc
          have hst := hmv.strict_eq
          have hpc : BC.Compat D p' p :=
            hp.toCompatRec_target hD
              (BC.Value.WellFormedL.mutBorrow_iff.mp (hv.wellFormed hD hwf)).2.1
              (closedMB.mp (hv.closed hD hwf)).1
          cases hv.toVTI hD hwf with
          | absorb habs => exact habs hstep
          | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
          | mutBorrow hβ hα hp₀ hc₀ =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              rw [hst] at hp₀ hc₀
              refine .mutBorrow rfl rfl (BC.LftLe.trans hge hα) ?_ ?_
              · rw [hst]
                exact BC.ExtSubtype.trans_ext hp hp₀
              · rw [hst]
                exact ihs (Or.inl rfl) (by simp only [Value.mutBorrow.sizeOf_spec]; omega)
                  hwf.2.2.2.1 ShcOk.strict hc hc₀
          | mutBorrowExists hβ hm hγ hβ' hp₀ hc₀ hs₀ =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              exact .mutBorrowExists rfl rfl hm hγ (BC.LftLe.trans hge hβ') hp₀ hc₀
                (BC.ExtSubtype.trans_ext hs₀ hstep)
          | cyclicMutBorrow hβ hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              rw [hst] at hp₀ hpin
              refine .cyclicMutBorrow rfl rfl (BC.LftLe.trans hge hα) ?_ ?_
              · rw [hst]
                exact BC.ExtSubtype.trans_ext hp hp₀
              · rw [hst]
                exact pinned_trans hD (BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)).2.2.1 hpin hc
          | cyclicMutBorrowExists hβ hm hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              exact .cyclicMutBorrowExists rfl rfl hm (BC.LftLe.trans hge hα)
                (hp₀.trans hpc.symm) (pinned_trans hD (hτwf hwf hv) hpin hstep)
          | deadMutBorrow hβ hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              rw [hst] at hp₀ hpin
              refine .deadMutBorrow rfl rfl (BC.LftLe.trans hge hα) ?_ ?_
              · rw [hst]
                exact BC.ExtSubtype.trans_ext hp hp₀
              · rw [hst]
                exact pinned_trans hD (BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)).2.2.1 hpin hc
          | deadMutBorrowExists hβ hm hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              exact .deadMutBorrowExists rfl rfl hm (BC.LftLe.trans hge hα)
                (hp₀.trans hpc.symm) (pinned_trans hD (hτwf hwf hv) hpin hstep)
          | cyclicResBorrow hβ hb hmem hf hc₀ =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              rw [hst] at hf hc₀
              refine .cyclicResBorrow rfl rfl (BC.LftLe.trans hge hb) hmem ?_ ?_
              · rw [hst]
                exact BC.ExtSubtype.trans_ext hp hf
              · rw [hst]
                exact BC.ExtSubtype.trans_ext hc₀ hc
          | cyclicResBorrowExists hβ hm hb hmem hf hs =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              exact .cyclicResBorrowExists rfl rfl hm (BC.LftLe.trans hge hb) hmem
                (hf.trans hpc.symm) (Pin.snoc hD (hτwf hwf hv) hs hstep)
        have keyLoan : ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {α β : Option Lifetime}
            {f f' : BC.Value}, mv.IsShared → LftLe Γ α β →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict f f' →
            (SharedSubtypeVT D Δ (Γ.kill α) .sharedStrict v f →
              SharedSubtypeVT D Δ (Γ.kill β) .sharedStrict v f') →
            ShcOk Γ mv v → SharedSubtypeVT D Δ Γ mv v (.mutLoan α f) →
            SharedSubtypeVT D Δ Γ mv v (.mutLoan β f') := by
          intro Γ mv α β f f' hmv hle hf hkill hshc hv
          have hstep := mlStep hmv hle hf
          rcases hmv with hstr | ⟨ρ, hρ⟩
          · subst hstr
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs (Or.inl rfl) hlt hw (hsk hshc) hstep hi)
            | fakeMutLoan hβ hα hi =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα hle)
                  (ihs (Γwf₀ := Γwf) (Αwf₀ := Αwf) (allowDead₀ := allowDead) (Or.inl rfl)
                    (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf ShcOk.strict hf hi)
            | fakeMutLoanExists hβ hm => cases hm
            | mutLoanRight hα hi =>
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                exact .mutLoanRight rfl (hkill hi)
            | mutLoanRightExists hα hm => cases hm
          · exact .mutLoanRightExists rfl hρ hv (hρ ▸ hstep)
        induction h' using BC.ExtSubtype.recExt generalizing Γ₀ with
        | refl h₀ h₁ _ =>
            intro Γ mv _ _ _ hv
            subst h₀ h₁
            exact hv
        | literalValue h₀ h₁ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ (BC.ExtSubtype.literalValue (D := D) (Δ := Δ.toBC) h₀ h₁)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | lit hs => exact .lit rfl rfl (BC.ExtSubtype.trans_ext hs hstep)
            | symbolicElim hi =>
                exact .symbolicElim rfl rfl
                  (ihs (Γwf₀ := Γwf) (Αwf₀ := Αwf) (allowDead₀ := allowDead) hok.1
                    (by simp [Value.lit.sizeOf_spec]; omega) hwf (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hstep hi)
        | transRule _ _ ih₁ ih₂ =>
            intro Γ mv hΓ hok hshc hv
            subst hΓx
            exact ih₂ (BC.ExtLftCtx.seal_ext Γ₀).symm hΓ hok
              hshc (ih₁ (BC.ExtLftCtx.seal_ext Γ₀).symm hΓ hok hshc hv)
        | mutBorrow h₀ h₁ hge _ hp hc _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hp
            have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)
            exact keyBorrow hok.1 (hΓ.lftLe hge)
              (hok.toStrict.view hD (hp.wf_bwd hD hw0.2.1) hΓ hp)
              (hok.toStrict.view hD hw0.2.2.1 hΓ hc) hshc hv
        | shrBorrow h₀ h₁ hge hnf hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrBorrow h₀ h₁ hge hnf hs)
            subst h₀ h₁
            have hge' := hΓ.lftLe hge
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrBorrow hβ hα hs₀ =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .shrBorrow rfl rfl (BC.LftLe.trans hge' hα) (BC.ExtSubtype.trans_ext hs₀ hstep)
            | deadShrBorrow hβ hα hs₀ =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .deadShrBorrow rfl rfl (BC.LftLe.trans hge' hα)
                  (BC.ExtSubtype.trans_ext hs₀ hstep)
        | mutLoan h₀ h₁ hle _ hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx h₀ h₁
            have hle' := hΓ.lftLe hle
            rw [BC.ExtLftCtx.seal_ext] at hs
            have hw0 := BC.Value.WellFormed.mutLoan_iff.mp (hτwf hwf hv)
            exact keyLoan hok.1 hle' (hok.toStrict.view hD hw0.1 hΓ hs)
              (fun hk => ih (BC.ExtLftCtx.seal_ext Γ₀).symm
                (hΓ.trans (killSelf Γ _)) hok.toStrict
                ShcOk.strict (hk.mono_strict hD (killLe hle') (hτwf hwf hk))) hshc hv
        | resBorrow h₀ h₁ ha hb hnf hp hf _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.resBorrow h₀ h₁ ha hb hnf hp hf)
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hp hf
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resBorrow_iff.mp (hτwf hwf hv)
            have hp' := hok.toStrict.view hD hw0.2.1 hΓ hp
            have hf' := hok.toStrict.view hD (hf.wf_bwd hD hw0.2.2.1) hΓ hf
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResBorrow hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResBorrow rfl rfl
                  (ihs hok.1 (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega) hwf.2.1
                    (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (mbStep hok.1 hb' hf' hp') hi)
            | resBorrowRight hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resBorrowRight rfl (keyBorrow hok.1 hb' hf' hp' hshc hi)
            | resBorrowRightExists hαv hβv hm hi hs₁ =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resBorrowRightExists rfl hm hi (BC.ExtSubtype.trans_ext hs₁ hstep)
        | resBorrowActivate h₀ h₁ hne hdead hnf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.resBorrowActivate (D := D) (Δ := Δ.toBC) h₀ h₁ hne hdead hnf)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResBorrow hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResBorrowSkip rfl hi
            | resBorrowRight hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact hi
            | resBorrowRightExists hαv hβv hm hi hs₁ =>
                /- TODO(exadt-w3): ExtSubtype-ReservedBorrow-Activate after
                   SharedSubtype-ReservedBorrow-Right-Exists (`v ⊑ τ₁`, `τ₁ ≤_m &res α τ_p β τ_f`):
                   the target `&mut β τ_f τ_p` is not absorbed by a rule on the same `v`; needs
                   `trans` on the premise `v ⊑ τ₁` with the composite BC derivation, i.e. the
                   induction on the shared-typing derivation (as MutableLoan-Right-Exists ×
                   MutableLoan-Dead-Left, `reports/exadt-par-w3.md`, sessions 2–3). -/
                sorry
        | resBorrowRight h₀ h₁ _ =>
            intro Γ mv _ _ _ hv
            subst h₀ h₁
            exact .resBorrowRight rfl hv
        | resLoan h₀ h₁ ha hb hnf hp hc hf _ _ ihf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.resLoan h₀ h₁ ha hb hnf hp hc hf)
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hp hf
            have ha' := hΓ.lftLe ha
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)
            have hp' := hok.toStrict.view hD (hp.wf_bwd hD hw0.2.2.1) hΓ hp
            have hc' := hok.toStrict.view hD hw0.2.2.2.1 hΓ hc
            have hf' := hok.toStrict.view hD hw0.2.2.2.2.1 hΓ hf
            have hws := BC.Value.WellFormedL.resLoan_iff.mp (hv.wellFormed hD hwf)
            have hcs := closedRL.mp (hv.closed hD hwf)
            have hwt := BC.Value.WellFormedL.resLoan_iff.mp
              ((hstep.wellFormedL_iff hD (hv.closed hD hwf)).mp (hv.wellFormed hD hwf))
            have hkill : SharedSubtypeVT D Δ (Γ.kill _) .sharedStrict v _ →
                SharedSubtypeVT D Δ (Γ.kill _) .sharedStrict v _ := fun hk =>
              ihf (BC.ExtLftCtx.seal_ext Γ₀).symm (hΓ.trans (killSelf Γ _)) hok.toStrict
                ShcOk.strict (hk.mono_strict hD (killLe hb') (hτwf hwf hk))
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv hd hpc hc₀ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                have hst := hok.1.strict_eq
                rw [hst] at hc₀
                refine .activatedResLoan rfl rfl (hd.leDead ha')
                  (hpc.trans (hp'.toCompatRec_target hD hws.2.2.1 hcs.1).symm) ?_
                  (ihs hok.1 (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
                    (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (mlStep hok.1 hb' hf') hi)
                rw [hst]
                exact BC.ExtSubtype.trans_ext hc₀ hc'
            | resLoanDeadRight hαv hβv hd _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resLoanDeadRight rfl (hd.leDead ha') hwt.1 (hwt.1.symm.trans hwt.2.1)
                  (keyLoan hok.1 hb' hf' hkill hshc hi)
        | resLoanActivate h₀ h₁ hne hdead hb hnf hcf hforget hf ihf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.resLoanActivate (Δ := Δ.toBC) h₀ h₁ hne hdead hb hnf hcf hforget hf)
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hf
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)
            have hf' := hok.toStrict.view hD hw0.2.2.2.2.1 hΓ hf
            have hkill : SharedSubtypeVT D Δ (Γ.kill _) .sharedStrict v _ →
                SharedSubtypeVT D Δ (Γ.kill _) .sharedStrict v _ := fun hk =>
              ihf (BC.ExtLftCtx.seal_ext Γ₀).symm (hΓ.trans (killSelf Γ _)) hok.toStrict
                ShcOk.strict (hk.mono_strict hD (killLe hb') (hτwf hwf hk))
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResLoanSkip rfl
                  (ihs hok.1 (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
                    (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc)
                    (mlStep hok.1 hb' hf') hi)
            | resLoanDeadRight hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact keyLoan hok.1 hb' hf' hkill hshc hi
        | resLoanDeadRight h₀ h₁ _ hdead _ _ _ hpc hcf =>
            intro Γ mv hΓ _ hshc hv
            subst hΓx h₀ h₁
            exact .resLoanDeadRight rfl (hΓ.lftDead hdead) hpc hcf hv
        | shrLoan h₀ h₁ _ _ hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrLoan h₀ h₁ ‹_› ‹_› hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .shrLoan rfl rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                exact .shrLoanRight rfl (ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi)
        | shrLoanSubsumed h₀ h₁ hne hmem hle hnf hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrLoanSubsumed h₀ h₁ hne hmem hle hnf hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                exact .shrLoanLeft rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                exact ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi
        | box h₀ h₁ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.box h₀ h₁ hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.box_iff.mp (hτwf hwf hv)) hΓ hs
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | box hi =>
                exact .box rfl rfl
                  (ihs hok.1 (by simp only [Value.box.sizeOf_spec]; omega) hwf (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
        | bot h₀ h₁ _ hcompat _ =>
            intro Γ mv _ _ _ hv
            subst h₀ h₁
            exact .bot rfl ((hv.toCompat hD hwf).compat hcompat.symm)
        | mutLoanDeadLeft h₀ h₁ hne hdead hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.mutLoanDeadLeft h₀ h₁ hne hdead hs)
            subst h₀ h₁
            have hdead' := hΓ.lftDead hdead
            have hs' := hok.toStrict.view hD (BC.Value.WellFormed.mutLoan_iff.mp (hτwf hwf hv)).1 hΓ hs
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | fakeMutLoan hβ _ hi =>
                rw [hok.1.strict_eq] at hi
                exact .fakeMutLoanSkip rfl
                  ((ihs' (Or.inl rfl) hi
                    (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf ShcOk.strict hs').liftStrict _ hok.1
                    (ShcOk.shc (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc)))
            | fakeMutLoanExists hβ _ _ hi =>
                exact .fakeMutLoanSkip rfl
                  ((ihs' (Or.inl rfl) hi
                    (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf ShcOk.strict hs').liftStrict _ hok.1
                    (ShcOk.shc (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc)))
            | mutLoanRight hα hi =>
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                have hk := ih rfl (hΓ.trans (killSelf Γ _)) hok.toStrict ShcOk.strict hi
                exact (hk.mono_strict hD
                  (killDead hdead') (hτwf hwf hk)).liftStrict _ hok.1 hshc.shc
            | mutLoanRightExists hα hm hi hs₁ =>
                /- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists (`v ⊑ τ₁`,
                   `τ₁ ≤_m &mut_loan α τ`) followed by ExtSubtype-MutableLoan-Dead-Left
                   (`α` dead, `τ ≤ τ'`): needs `trans` on the premise `v ⊑ τ₁` (same `v`)
                   with the composite BC derivation `τ₁ ≤ &mut_loan α τ ≤ τ'`, which is not a
                   sub-derivation of the current step. No lexicographic order works: this
                   case needs the shared derivation above the BC derivation, while
                   ExtSubtype-Trans needs the BC derivation above it (its first half yields a
                   new view, possibly wrapped by MutableLoan-Right-Exists itself). See
                   `reports/exadt-par-w3.md`, session 3. -/
                sorry
        | shrLoanDeadLeft h₀ h₁ hne hdead hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrLoanDeadLeft h₀ h₁ hne hdead hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                exact .shrLoanLeft rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                exact ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi
        | mutLoanRight h₀ h₁ hne hnf hs hforget ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.mutLoanRight h₀ h₁ hne hnf hs hforget)
            subst h₀ h₁
            rcases hok.1 with hstr | ⟨ρ, hρ⟩
            · subst hstr
              exact .mutLoanRight rfl (ih (ext_seal_kill Γ₀ _).symm
                (by rw [LftCtx.kill_toLftCtx]; exact BC.Ctx.Le.kill hΓ _) hok.toStrict
                ShcOk.strict (hv.mono_strict hD (killSelf Γ _) (hτwf hwf hv)))
            · exact .mutLoanRightExists rfl hρ hv (hρ ▸ hstep)
        | mutLoanSame h₀ h₁ hnf hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.mutLoanSame h₀ h₁ hnf hs)
            subst h₀ h₁
            rcases hok.1 with hstr | ⟨ρ, hρ⟩
            · subst hstr
              exact .mutLoanRight rfl (ih (BC.ExtLftCtx.seal_ext Γ₀).symm
                (hΓ.trans (killSelf Γ _)) hok.toStrict
                ShcOk.strict (hv.mono_strict hD (killSelf Γ _) (hτwf hwf hv)))
            · exact .mutLoanRightExists rfl hρ hv (hρ ▸ hstep)
        | sharedMutLoanRight h₀ h₁ hm hnf hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.sharedMutLoanRight h₀ h₁ hm hnf hs)
            subst h₀ h₁
            rcases hok.1 with hstr | ⟨ρ, hρ⟩
            · subst hstr
              exact .mutLoanRight rfl (ih (ext_seal_kill Γ₀ _).symm
                (by rw [LftCtx.kill_toLftCtx]; exact BC.Ctx.Le.kill hΓ _)
                ⟨Or.inl rfl, Or.inl rfl⟩
                ShcOk.strict (hv.mono_strict hD (killSelf Γ _) (hτwf hwf hv)))
            · exact .mutLoanRightExists rfl hρ hv (hρ ▸ hstep)
        | shrLoanRight h₀ h₁ _ _ ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx h₀ h₁
            exact .shrLoanRight rfl (ih (ext_restrict Γ₀ _).symm hΓ hok hshc hv)
        | tuple h₀ h₁ hlen hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.tuple h₀ h₁ hlen hsplit hlenΓ hs)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | tuple hlenv hi =>
                refine .tuple rfl rfl (hlenv.trans hlen) (fun i hiv => ?_)
                have hiτ : i < _ := hlenv ▸ hiv
                have hsi := hs i hiτ
                rw [ext_split hsplit i (by omega)] at hsi
                exact ihs' hok.1 (hi i hiv) (Value.getElem_size_lt _ i hiv)
                  (Values.WellFormed.get hwf i hiv)
                  (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hiv) hshc) (hok.view hD (hτwf (Values.WellFormed.get hwf i hiv) (hi i hiv)) hΓ hsi)
        | adt h₀ h₁ hd hlenα hlenτ hlft hnfα hnfτ hargs =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.adt h₀ h₁ hd hlenα hlenτ hlft hnfα hnfτ hargs)
            subst h₀ h₁
            have hwA := hτwf hwf hv
            have hwB := hstep.wf_fwd hD hwA
            rw [BC.Value.WellFormed.adt_iff] at hwA hwB
            obtain ⟨⟨T_d', hd'', -, hlenTA⟩, hwAargs, -⟩ := hwA
            obtain rfl := hd.unique hd''
            have hwBargs := hwB.2.1
            have hcomp : ∀ j (hj : j < _), BC.Compat D _ _ := fun j hj =>
              extV_compat hD (hwAargs _ (List.getElem_mem hj))
                (hwBargs _ (List.getElem_mem (by omega))) (hargs j hj)
            have hargsV := fun j hj => extV_view hok.mx_shared hD
              (hwAargs _ (List.getElem_mem hj)) (hwBargs _ (List.getElem_mem (by omega))) hΓ
              (hargs j hj)
            have hfs := fun {n : Nat} (γs : List (Option Lifetime)) =>
              BC.TypeDecl.fieldTypes_extSubtype (n := n) hD hd γs hlenα
                (fun i hi => (hlft i hi).mono hΓ) hlenTA hlenτ hargsV hwAargs hwBargs hok.1
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | adt hαv hd' hlenα' hlenτ₀ hcompat₀ hn hη hηρ hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv hf₀
                obtain rfl := hd.unique hd'
                refine .adt rfl rfl hd (hlenα.symm.trans hlenα') (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcomp j (by omega))) hn hη hηρ rfl
                  (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen)
                  (fun k hk hk' => ?_)
                exact ihs' hok.1 (hi k hk (by simpa only [BC.TypeDecl.fieldTypes,
                    List.length_map] using hk'))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hfs _ k (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'))
            | adtView hαv hm₀ hd' hlenα' hlenτ₀ hcompat₀ hn hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv hf₀
                obtain rfl := hd.unique hd'
                refine .adtView rfl rfl hm₀ hd (hlenα.symm.trans hlenα') (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcomp j (by omega))) hn rfl
                  (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen)
                  (fun k hk hk' => ?_)
                exact ihs' hok.1 (hi k hk (by simpa only [BC.TypeDecl.fieldTypes,
                    List.length_map] using hk'))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hfs _ k (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'))
        | cons h₀ h₁ hlenτ hcompat hlenυ hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.cons h₀ h₁ hlenτ hcompat hlenυ hsplit hlenΓ hs)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | cons hlenτ₀ hcompat₀ hlen hi =>
                refine .cons rfl rfl (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcompat j (by omega)))
                  (hlen.trans hlenυ) (fun k hk => ?_)
                have hkυ : k < _ := hlen ▸ hk
                have hsk := hs k hkυ
                rw [ext_split hsplit k (by omega)] at hsk
                exact ihs' hok.1 (hi k hk)
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hok.view hD (hτwf (Values.WellFormed.get hwf.2.1 k hk) (hi k hk)) hΓ hsk)
        | consAdt h₀ h₁ hd hlenα hlenτ hcompat hnc hγlen hγsub hnodup hnfα hnfτ hf hlenυ
            hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.consAdt h₀ h₁ hd hlenα hlenτ hcompat hnc hγlen hγsub hnodup hnfα
                hnfτ hf hlenυ hsplit hlenΓ hs)
            subst h₀ h₁
            -- `ext(Γ₀)` binds nothing: the constructor has no existential lifetime.
            have hγ : _ = [] := List.eq_nil_of_subset_nil (fun x hx => by
              simpa [BC.ExtLftCtx.ext] using hγsub (List.mem_toFinset.mpr hx))
            subst hγ
            have hsplit' := (show (BC.ExtLftCtx.ext Γ₀).withExists
                ((BC.ExtLftCtx.ext Γ₀).exists \ ([] : List Lifetime).toFinset) =
                  BC.ExtLftCtx.ext Γ₀ from ext_withExists Γ₀ _) ▸ hsplit
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | cons hlenτ₀ hcompat₀ hlen hi =>
                -- SharedSubtype-Adt at the (empty) hidden list of the value.
                have hη := Value.WellFormed.adt_hidden_nil hwf hd hγlen.symm
                subst hη
                have hlenf := congrArg List.length hf
                simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf
                refine .adt rfl rfl hd hlenα (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcompat j (by omega))) hnc hγlen
                  (fun _ _ l hl => absurd hl (Nat.not_lt_zero l)) hf
                  (by omega) (fun k hk _ => ?_)
                have hkυ : k < _ := hlen ▸ hk
                have hsk := hs k hkυ (by omega)
                rw [ext_split hsplit' k (by omega)] at hsk
                exact ihs' hok.1 (hi k hk)
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hok.view hD (hτwf (Values.WellFormed.get hwf.2.1 k hk) (hi k hk)) hΓ hsk)
        | adtStruct h₀ h₁ hd hlenα hone hlenτ hcompat hγlen hγsub hnodup hnfα hnfτ hf hlenυ
            hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.adtStruct h₀ h₁ hd hlenα hone hlenτ hcompat hγlen hγsub hnodup
                hnfα hnfτ hf hlenυ hsplit hlenΓ hs)
            subst h₀ h₁
            -- `ext(Γ₀)` binds nothing: the constructor has no existential lifetime.
            have hγ : _ = [] := List.eq_nil_of_subset_nil (fun x hx => by
              simpa [BC.ExtLftCtx.ext] using hγsub (List.mem_toFinset.mpr hx))
            subst hγ
            have hsplit' := (show (BC.ExtLftCtx.ext Γ₀).withExists
                ((BC.ExtLftCtx.ext Γ₀).exists \ ([] : List Lifetime).toFinset) =
                  BC.ExtLftCtx.ext Γ₀ from ext_withExists Γ₀ _) ▸ hsplit
            have hlenf := congrArg List.length hf
            simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf
            /- SharedSubtype-Cons, each field composed with its BC step: the view's field
               types are those of the step, the instantiation of the (absent) existential
               lifetimes being empty. -/
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | adt hαv hd' _ hlenτ₀ hcompat₀ hn hη hηρ hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv
                obtain rfl := hd.unique hd'
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hn)
                have hη0 : _ = [] := List.eq_nil_of_length_eq_zero (hη.trans hγlen.symm)
                subst hη0
                obtain rfl := hf₀.symm.trans hf
                refine .cons rfl rfl (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcompat j (by omega))) (by omega)
                  (fun k hk => ?_)
                have hsk := hs k (by omega) (by omega)
                rw [ext_split hsplit' k (by omega)] at hsk
                have hwk := Values.WellFormed.get hwf.2.1 k hk
                exact ihs' hok.1 (hi k hk (by omega))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  hwk (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hok.view hD (hτwf hwk (hi k hk (by omega))) hΓ hsk)
            | adtView hαv hm hd' _ hlenτ₀ hcompat₀ hn hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv
                obtain rfl := hd.unique hd'
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hn)
                simp only [BC.TypeDecl.existsArgs, ← hγlen, List.length_nil,
                  List.replicate_zero] at hf₀
                simp only [List.map_nil] at hf
                obtain rfl := hf₀.symm.trans hf
                refine .cons rfl rfl (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcompat j (by omega))) (by omega)
                  (fun k hk => ?_)
                have hsk := hs k (by omega) (by omega)
                rw [ext_split hsplit' k (by omega)] at hsk
                have hwk := Values.WellFormed.get hwf.2.1 k hk
                exact ihs' hok.1 (hi k hk (by omega))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  hwk (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hok.view hD (hτwf hwk (hi k hk (by omega))) hΓ hsk)
        | fnPtr hnf hnf' hγ hΓ' hsrc htgt hlen hfresh hcl hΓ'' hδ hΓ''' hιlen hιlive hcl'
            hsat hargs hres _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.fnPtr hnf hnf' hγ hΓ' hsrc htgt hlen hfresh hcl hΓ'' hδ hΓ''' hιlen
                hιlive hcl' hsat hargs hres)
            obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hsrc
            obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes htgt
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | fnPtr hs₀ => exact .fnPtr rfl rfl (BC.ExtSubtype.trans_ext hs₀ hstep)
        | symbolicElim h₀ h₁ hne =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.symbolicElim (D := D) (Δ := Δ.toBC) h₀ h₁ hne)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | symbolicSubtype hi => exact .symbolicElim rfl rfl hi
        | symbolicSubtype h₀ h₁ hne hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.symbolicSubtype h₀ h₁ hne hs)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | symbolicSubtype hi =>
                exact .symbolicSubtype rfl rfl
                  (ihs' (Γwf₀ := Γwf) (Αwf₀ := Αwf) (allowDead₀ := allowDead) hok.1 hi
                    (by simp [Value.lit.sizeOf_spec]; omega) hwf (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (hok.view hD (.lit rfl) hΓ hs))
        | ifThenElse h₀ h₁ hs₀ hs₁ _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.ifThenElse h₀ h₁ hs₀ hs₁)
            subst h₀ h₁
            have hw0 := BC.Value.WellFormed.ifThenElse_iff.mp (hτwf hwf hv)
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | ifThenElseTrue hi hs =>
                exact .ifThenElseTrue rfl rfl
                  (ihs' hok.1 hi (by simp only [Value.ifThenElse.sizeOf_spec]; omega) hwf.1
                    (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (hok.view hD hw0.2.1 hΓ hs₀))
                  (pinned_trans hD hw0.2.2 hs (hok.view hD hw0.2.2 hΓ hs₁))
            | ifThenElseFalse hs hi =>
                exact .ifThenElseFalse rfl rfl (pinned_trans hD hw0.2.1 hs (hok.view hD hw0.2.1 hΓ hs₀))
                  (ihs' hok.1 hi (by simp only [Value.ifThenElse.sizeOf_spec]; omega) hwf.1
                    (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (hok.view hD hw0.2.2 hΓ hs₁))
        | sharedShrLoanLeft h₀ h₁ hm hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.sharedShrLoanLeft h₀ h₁ hm hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                exact .shrLoanLeft rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                exact ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi
        | sharedBot h₀ h₁ _ hcompat =>
            intro Γ mv _ _ _ hv
            subst h₀ h₁
            exact .bot rfl ((hv.toCompat hD hwf).compat hcompat)
        | sharedResLoan h₀ h₁ hm ha hb hnf hpc hc hf _ ihf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.sharedResLoan h₀ h₁ hm ha hb hnf hpc hc hf)
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hf
            have hss : ModeOk .sharedStrict .sharedStrict := ⟨Or.inl rfl, Or.inl rfl⟩
            have ha' := hΓ.lftLe ha
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)
            have hc' := hss.view hD hw0.2.2.2.1 hΓ hc
            have hf' := hss.view hD hw0.2.2.2.2.1 hΓ hf
            have hwt := BC.Value.WellFormedL.resLoan_iff.mp
              ((hstep.wellFormedL_iff hD (hv.closed hD hwf)).mp (hv.wellFormed hD hwf))
            have hkill : SharedSubtypeVT D Δ (Γ.kill _) .sharedStrict v _ →
                SharedSubtypeVT D Δ (Γ.kill _) .sharedStrict v _ := fun hk =>
              ihf (BC.ExtLftCtx.seal_ext Γ₀).symm (hΓ.trans (killSelf Γ _)) hss
                ShcOk.strict (hk.mono_strict hD (killLe hb') (hτwf hwf hk))
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv hd hpc₀ hc₀ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                have hst := hok.1.strict_eq
                rw [hst] at hc₀
                refine .activatedResLoan rfl rfl (hd.leDead ha') (hpc₀.trans hpc) ?_
                  (ihs hok.1 (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
                    (ShcOk.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (mlStep hok.1 hb' hf') hi)
                rw [hst]
                exact BC.ExtSubtype.trans_ext hc₀ hc'
            | resLoanDeadRight hαv hβv hd _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resLoanDeadRight rfl (hd.leDead ha') hwt.1 (hwt.1.symm.trans hwt.2.1)
                  (keyLoan hok.1 hb' hf' hkill hshc hi)
        | sharedResLoanActivate h₀ h₁ hm hdead hnf hpc hcf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedResLoanActivate (D := D) (Δ := Δ.toBC) h₀ h₁ hm hdead hnf hpc hcf)
            subst h₀ h₁
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResLoanSkip rfl hi
            | resLoanDeadRight hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact hi
        | mutBorrowExists h₀ h₁ hm hge hnf hpc hc _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.mutBorrowExists h₀ h₁ hm hge hnf hpc hc)
            subst h₀ h₁
            have hge' := hΓ.lftLe hge
            subst hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | mutBorrowExists hβ hm₀ hγ hβ' hp₀ hc₀ hs₀ =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .mutBorrowExists rfl rfl hm₀ hγ (BC.LftLe.trans hge' hβ') hp₀ hc₀
                  (BC.ExtSubtype.trans_ext hs₀ hstep)
            | cyclicMutBorrowExists hβ hm₀ hα hp₀ hpin =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .cyclicMutBorrowExists rfl rfl hm₀ (BC.LftLe.trans hge' hα) (hp₀.trans hpc)
                  (pinned_trans hD (hτwf hwf hv) hpin hstep)
            | deadMutBorrowExists hβ hm₀ hα hp₀ hpin =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .deadMutBorrowExists rfl rfl hm₀ (BC.LftLe.trans hge' hα) (hp₀.trans hpc)
                  (pinned_trans hD (hτwf hwf hv) hpin hstep)
            | cyclicResBorrowExists hβ hm₀ hb hmem hf hs =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .cyclicResBorrowExists rfl rfl hm₀ (BC.LftLe.trans hge' hb) hmem (hf.trans hpc)
                  (Pin.snoc hD (hτwf hwf hv) hs hstep)
            | mutBorrow hβ hα hp₀ hc₀ =>
                /- SharedSubtype-MutableBorrow-Exists with `γ^?` the lifetime of the view: its
                   BC premise is the step itself, the content view is lifted from
                   `shared-strict` to `cross(Γ, m, γ^?)`. -/
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)
                rw [hok.1.strict_eq] at hc₀
                exact .mutBorrowExists rfl rfl hmv hα (BC.LftLe.trans hge' hα)
                  (hp₀.wf_compat hD hw0.2.1).symm
                  (hc₀.liftStrict _ (hok.1.cross_isShared _ _)
                    (ShcOk.shc (Value.SatBelowMode.crossMutBorrow hmv hα hshc))) hstep
            | cyclicMutBorrow hβ hα hp₀ hpin =>
                /- TODO(exadt-w3): ExtSubtype-MutableBorrow-Exists after
                   SharedSubtype-CyclicMutableBorrow: the pinned whole-borrow view of
                   SharedSubtype-CyclicMutableBorrow-Exists is built by lifting each step
                   `τ_i ≤ τ_(i+1)` (binding `X_i`) of the pinned current view to
                   `&α^? mut (τ_(p,0) | τ_i) ≤ &α^? mut (τ_(p,0) | τ_(i+1))` by
                   ExtSubtype-MutableBorrow-Exists, which needs `α^? ∉ X_i` (not forbidden);
                   pins do not record it (same gap as `Chain.mutBorrowExists_lift`). -/
                sorry
            | deadMutBorrow hβ hα hp₀ hpin =>
                -- TODO(exadt-w3): as for SharedSubtype-CyclicMutableBorrow: lifting the pinned
                -- current view to the whole borrow needs `α^? ∉ X_i` for each step.
                sorry
            | cyclicResBorrow hβ hb hmem hf hc₀ =>
                /- SharedSubtype-CyclicReservedBorrow-Exists: its whole-borrow premise is the
                   ExtSubtype-MutableBorrow step built from the two `shared-strict` premises,
                   followed by the step itself. -/
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)
                rw [hok.1.strict_eq] at hf hc₀
                exact .cyclicResBorrowExists rfl rfl hmv (BC.LftLe.trans hge' hb) hmem
                  ((hf.wf_compat hD hw0.2.1).symm.trans hpc)
                  (Pin.of_ext (BC.ExtSubtype.trans_ext (mbStep hok.1 hb hf hc₀) hstep))
        | sharedMutLoanExists h₀ h₁ hm hle hnf hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.sharedMutLoanExists h₀ h₁ hm hle hnf hs)
            subst h₀ h₁
            subst hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            exact .mutLoanRightExists rfl hmv hv hstep
        | sharedResLoanExists h₀ h₁ hm ha hb hnf hpc hc hf _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedResLoanExists h₀ h₁ hm ha hb hnf hpc hc hf)
            subst h₀ h₁
            subst hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            rw [BC.ExtLftCtx.seal_ext] at hf
            have hss : ModeOk .sharedStrict .sharedStrict := ⟨Or.inl rfl, Or.inl rfl⟩
            have ha' := hΓ.lftLe ha
            have hb' := hΓ.lftLe hb
            have hf' := hss.view hD (BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)).2.2.2.2.1 hΓ hf
            have hwt := BC.Value.WellFormedL.resLoan_iff.mp
              ((hstep.wellFormedL_iff hD (hv.closed hD hwf)).mp (hv.wellFormed hD hwf))
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv hd _ _ hi =>
                /- The current types are compared in `cross(Γ, m, α'^?)`, which
                   SharedSubtype-ActivatedReservedLoan (premise in `strict(m)`) cannot
                   record; the new loan lifetime is dead, so SharedSubtype-ReservedLoan-Dead-Right
                   applies, with the future view of the activated loan carried by the
                   SharedSubtype-ActivatedReservedLoan-Skip of its mutable-loan view. -/
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resLoanDeadRight rfl (hd.leDead ha') hwt.1 (hwt.1.symm.trans hwt.2.1)
                  (.activatedResLoanSkip rfl (.mutLoanRightExists rfl hmv hi (by
                    rw [hmv]
                    exact .sharedMutLoanExists rfl rfl rfl hb'
                      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
                        BC.ExtLftCtx.notForbidden_ext _ _⟩
                      (by rw [BC.ExtLftCtx.seal_ext]; exact hf'))))
            | resLoanDeadRight hαv hβv hd _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resLoanDeadRight rfl (hd.leDead ha') hwt.1 (hwt.1.symm.trans hwt.2.1)
                  (.mutLoanRightExists rfl hmv hi (by
                    rw [hmv]
                    exact .sharedMutLoanExists rfl rfl rfl hb'
                      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
                        BC.ExtLftCtx.notForbidden_ext _ _⟩
                      (by rw [BC.ExtLftCtx.seal_ext]; exact hf')))
        | sharedResBorrowExists h₀ h₁ hm hle hge hnf hcp hcf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedResBorrowExists (D := D) (Δ := Δ.toBC) h₀ h₁ hm hle hge hnf
                hcp hcf)
            subst hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            -- SharedSubtype-ReservedBorrow-Right-Exists absorbs the step.
            subst h₁
            exact .resBorrowRightExists rfl hmv hv hstep
        | @sharedAdtStructView _ _ _ _ _ ρ T T_d αs τs τf' h₀ h₁ hm hd hone hlenα hlenτv hnfα
            hnfτ hnfρ hf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedAdtStructView (D := D) (Δ := Δ.toBC) h₀ h₁ hm hd hone hlenα
                hlenτv hnfα hnfτ hnfρ hf)
            subst h₀ h₁ hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | @adt _ T_d' _ _ _ _ αs' _ τf vs ηs _ hαv hd' _ hlenτ₀ hcompat₀ hn hη hηρ hf₀ hlen hi =>
                /- SharedSubtype-Adt then ExtSubtype-Shared-Adt-Struct-View: the fields viewed at
                   the hidden lifetimes `η⃗` (with `η⃗ ≥ ρ^?`) are lowered to `ρ^?`, since the
                   existential lifetimes are shared-covariant, and each field view is composed
                   with its lowering step (SharedSubtype-Cons). -/
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv
                obtain rfl := hd.unique hd'
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hn)
                subst hmv
                have hτswf : ∀ w ∈ τs, w.WellFormed D Δ.toBC :=
                  (BC.Value.WellFormed.adt_iff.mp (hτwf hwf hv)).2.1
                have hηρ' : ∀ l (hl : l < (ηs.map some).length),
                    LftGe Γ.toLftCtx (ηs.map some)[l] ρ := by
                  intro l hl
                  simp only [List.getElem_map]
                  exact hηρ ρ rfl l (by simpa using hl)
                have hlenf : (T_d.fieldTypes 0 αs τs (ηs.map some)).length =
                    (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length := by
                  simp only [BC.TypeDecl.fieldTypes, List.length_map]
                have hlenτf : τf.length = τf'.length := by
                  rw [← hf₀, ← hf]
                  exact hlenf
                refine .cons rfl rfl hlenτ₀ hcompat₀ (hlen.trans hlenτf) fun k hk => ?_
                have hkf : k < (T_d.fieldTypes 0 αs τs (ηs.map some)).length := by
                  rw [hf₀]
                  omega
                have hlow := BC.TypeDecl.fieldTypes_lowerExists hD hd hηρ'
                  (by simpa using hη) hlenτv.symm hτswf (BC.LftLe.refl rfl) k hkf
                simp only [hf₀, hf] at hlow
                have hwk := Values.WellFormed.get hwf.2.1 k hk
                exact ihs' hok.1 (hi k hk (by omega))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  hwk (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) hlow
            | adtView hαv hm' hd' _ hlenτ₀ hcompat₀ hn hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv
                cases hmv.symm.trans hm'
                obtain rfl := hd.unique hd'
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hn)
                obtain rfl := hf₀.symm.trans hf
                exact .cons rfl rfl hlenτ₀ hcompat₀ hlen (fun k hk => hi k hk (by omega))
        | sharedConsAdtView h₀ h₁ hm hd hnc hlenα hlenτ hcompat hnfα hnfτ hnfρ hf hlenυ hsplit
            hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedConsAdtView h₀ h₁ hm hd hnc hlenα hlenτ hcompat hnfα hnfτ hnfρ
                hf hlenυ hsplit hlenΓ hs)
            subst h₀ h₁ hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            cases hv.toVTI hD hwf with
            | absorb habs => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | cons hlenτ₀ hcompat₀ hlen hi =>
                -- SharedSubtype-Adt-View, each field composed with its BC step.
                have hlenf := congrArg List.length hf
                simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf
                refine .adtView rfl rfl hmv hd hlenα (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcompat j (by omega))) hnc hf
                  (by omega) (fun k hk _ => ?_)
                have hkυ : k < _ := hlen ▸ hk
                have hsk := hs k hkυ (by omega)
                rw [ext_split hsplit k (by omega)] at hsk
                exact ihs' hok.1 (hi k hk)
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOk.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hok.view hD (hτwf (Values.WellFormed.get hwf.2.1 k hk) (hi k hk)) hΓ hsk)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf h' (BC.Ctx.Le.refl _) ⟨hm, Or.inl rfl⟩ hsat h


/-- `SharedSubtypeVT.trans` along a step of a typing chain: the view `v ≤ τ` composed
    with an extended subtyping step `τ ≤ τ'` that may bind hidden lifetimes of `v`. -/
theorem SharedSubtypeVT.trans_hasType_step {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hm : m.IsShared)
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (h : SharedSubtypeVT D Δ Γ m v τ)
    (h' : ∃ X, (v.hiddenOf : LftMultiset).Bounds X ∧
      BC.ExtSubtype D Δ.toBC ⟨Γ.toLftCtx, X, ∅⟩ Α .regular τ τ') :
    SharedSubtypeVT D Δ Γ m v τ' := by
  obtain ⟨X, hX, h'⟩ := h'
  by_cases hX0 : X = ∅
  · subst hX0
    exact SharedSubtypeVT.trans hm hD hwf hsat h (BC.ExtSubtype.regular_to_shared hm h')
  · -- TODO(exadt-w3): the BC step binds hidden lifetimes `∅ ≠ X ⊆ hidden(v)` in
    -- `⟨Γ, X, ∅⟩`, regular mode; they are the hidden lifetimes `η⃗` of (unfolded) ADT values
    -- of `v`, which the view instantiates directly (SharedSubtype-Adt at `η⃗`), or retained
    -- lifetimes of a DMB / ARL of `v`, whose views are pinned chains with the unrestricted
    -- budget `Lifetime`. Needs the induction of `SharedSubtypeVT.trans` over BC derivations
    -- in `⟨Γ, X, ∅⟩` (sealed premises consume `X`), with ExtSubtype-Cons-Adt /
    -- -Adt-Struct binding `γ⃗ ⊆ X` handled by SharedSubtype-Adt; the field-type monotonicity
    -- it needs is `BC.TypeDecl.fieldTypes_extSubtype`.
    sorry

/-- `SharedSubtypeVT.trans` along a typing of the BC image: the view `v ≤ toBC(v)`
    composed with the chain of `has_type`. -/
theorem SharedSubtypeVT.trans_hasType {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value} {τ' : BC.Value}
    (hm : m.IsShared)
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (h : SharedSubtypeVT D Δ Γ m v v.toBC)
    (h' : HasType D Δ Γ.toLftCtx Α v τ') :
    SharedSubtypeVT D Δ Γ m v τ' :=
  h'.induction (fun a => SharedSubtypeVT D Δ Γ m v a) h
    (fun X hX _ _ hab ha => SharedSubtypeVT.trans_hasType_step hm hD hwf hsat ha ⟨X, hX, hab⟩)

/-- A well-formed value admits its deterministic BC conversion as a shared view.

    Moved here (from `Typing/ToBC.lean`, now deleted) so that its folded-ADT case can
    use `SharedSubtypeVT.trans`: a field value is shared-below its own `toBC`
    (`ih`), whose ordinary BC subtype to the declared field type (`Value.WellFormed`'s
    `HasType` clause, an extended step, by `SharedSubtypeVT.trans_hasType`) then
    composes to the `SharedSubtype-Adt` field premise `vs[k] ≤ˢ (fieldTypes m ᾱ τ̄)[k]`. -/
theorem Value.WellFormed.shared_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value}
    (hm : m.IsShared) (hD : D.WellFormed)
    (hshc : Value.SatBelowMode Γ ∅ m v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ m v v.toBC := by
  have key : ∀ n, ∀ {m : BC.ExtSubtypeMode}, m.IsShared → ∀ {Α : BC.LftSet} {v : Value},
      v.WellFormed D Δ Γ Α allowDead →
      Value.SatBelowMode Γ ∅ m v →
      sizeOf v < n → SharedSubtypeVT D Δ Γ m v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro m hm Α v hwf hshc hsize
        omega
    | succ n ih =>
        intro m hm Α v hwf hshc hsize
        have hnil : ∀ (w : Value), Value.SatBelowMode Γ ∅ m.strict w :=
          fun _ => Value.SatBelowMode.modeStrict
        have hsub : ∀ {w : Value},
            (∀ m' : BC.ExtSubtypeMode, m' ≠ .sharedStrict →
              Value.sharedHiddenConstraints Γ m' v = Value.sharedHiddenConstraints Γ m' w) →
            Value.SatBelowMode Γ ∅ m w :=
          fun h => Value.SatBelowMode.child (fun _ => h _ (fun h => by cases h)) hshc
        have hne : m ≠ .fnptr := hm.ne_fnptr
        have hstrict : m.strict.IsShared := by
          rw [hm.strict_eq]
          exact Or.inl rfl
        cases v with
        | fnPtr f τs τ_fn =>
            simpa only [Value.toBC] using hwf.fnPtr_selfView hm
        | lit q lv =>
            have hscalar : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m
                (.lit (.val lv.lit)) (.lit lv.toBC) := by
              obtain ⟨transparent, lit⟩ := lv
              cases transparent with
              | false => exact .literalValue rfl rfl
              | true => exact BC.ExtSubtype.refl_ext _
            cases q with
            | none => exact .lit rfl (by simp only [Value.toBC]) hscalar
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false =>
                    exact .symbolicElim rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
                | true =>
                    exact .symbolicSubtype rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
        | ifThenElse s b v τ_i_0 τ =>
            have hinner := ih hm hwf.1
              (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints]))
              (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
            have hview : Pin D Δ (.ext Γ) ∅ m τ_i_0 τ :=
              hwf.2.2.2.1.strict_to_shared hm
            cases b with
            | false =>
                exact .ifThenElseFalse rfl (by simp [Value.toBC]) hview hinner
            | true =>
                exact .ifThenElseTrue rfl (by simp [Value.toBC]) hinner hview
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            exact .var rfl (by simp only [Value.toBC]) ⟨τ, hlookup⟩
        | tuple vs =>
            exact .tuple (τs := vs.map Value.toBC)
              rfl (by simp only [Value.toBC])
              (by simp) (fun i hi => by
                simpa only [List.getElem_map] using
                  ih hm (Values.WellFormed.get hwf i hi)
                    (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hi) hshc)
                    (by
                      have hcomponent := Value.getElem_size_lt vs i hi
                      omega))
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- `toBC`'s visible-ML case keeps the BC mutable-loan wrapper, so the shared
               view is reflexive; `toBC`'s hidden-ML case drops it, and
               ExtSubtype-MutableLoan-Dead-Left bridges the gap using the
               deadness that well-formedness forces on a hidden loan. -/
            cases vis with
            | false =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC]) hne
                    (hwf.2.1 rfl) (BC.ExtSubtype.refl_ext _))
            | true =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            exact .mutBorrow rfl (by simp only [Value.toBC])
              hwf.1 (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.1)
              (ih hstrict hwf.2.2.2.1 (hnil _) (by simp_all; omega))
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            have hpin := hwf.2.2.2.2.2.1
            rw [← hm.strict_eq] at hpin
            exact .deadMutBorrow rfl (by simp only [Value.toBC]) (BC.LftLe.refl rfl)
              (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.2.1) hpin
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            have hpin := hwf.2.2.2.2.2.2.2.1
            rw [← hm.strict_eq] at hpin
            exact .cyclicMutBorrow rfl (by simp only [Value.toBC]) (BC.LftLe.refl rfl)
              (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.2.2.2.1) hpin
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            cases vis with
            | false =>
                exact .cyclicMutLoan rfl
                  (latestFuture_mem τ_f τs)
                  (.of_ext (.mutLoanDeadLeft rfl (by simp only [Value.toBC]) hne
                    (hwf.1 rfl) (BC.ExtSubtype.refl_ext _)))
            | true =>
                exact .cyclicMutLoan (β := α) rfl
                  (latestFuture_mem τ_f τs)
                  (.of_ext (.refl rfl (by simp only [Value.toBC])
                    (BC.ExtLftCtx.noForbidden_ext _ _)))
        | virtualMutLoan α₀ α v τ_f τs =>
            exact .virtualMutLoan rfl hwf.2.1
              (latestFuture_mem τ_f τs)
              (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
        | fakeMutLoan α v =>
            exact .fakeMutLoan rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (ih hstrict hwf (hnil _) (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega))
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            have hsource := hwf
            obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
            have hview := ih hstrict hc (hnil _) (by
              simp only [Value.resLoan.sizeOf_spec] at hsize
              omega)
            have hwlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
              · rw [he]
                exact (hwf).toL
              · exact (hts _ hm).toL
            cases res with
            | true =>
                exact .resLoan rfl hα hβ (.refl rfl) hview
                  (latestFuture_mem τ_f τs)
                  (.refl rfl (by simp only [Value.toBC]) (BC.ExtLftCtx.noForbidden_ext _ _))
            | false =>
                cases vis with
                | false =>
                    simpa only [Value.toBC] using
                      SharedSubtypeVT.resLoan_hidden_future hD hm hsource (hvis rfl)
                        (latestFuture_mem τ_f τs) (BC.ExtSubtype.refl_ext _)
                | true =>
                    have hwlatestC : (latestFuture τ_f τs).Closed := by
                      rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
                      · rw [he]
                        exact BC.Value.WellFormed.closed _ hwf
                      · exact BC.Value.WellFormed.closed _ (hts _ hm)
                    have hcf := BC.Compat.ofShapeRec hc.toBC hwlatest (hc.weak hD).toBC_closed
                      hwlatestC
                      (hcp.toShape.trans (hpf.toShape.trans hs.latestFuture_shape.symm))
                    exact .resLoan rfl hα hβ (.refl rfl) hview
                      (latestFuture_mem τ_f τs)
                      (.sharedResLoanActivate rfl (by simp only [Value.toBC]) hm
                        (hh rfl).1 (BC.ExtLftCtx.notForbidden_ext _ _) hcp.symm hcf)
        | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            cases res_b with
            | false =>
                simpa only [Value.toBC] using SharedSubtypeVT.resBorrow_mutable_view hm hwf
            | true =>
                exact .resBorrow rfl hwf.1 hwf.2.1 (latestFuture_mem τ_p τs)
                  (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.2.2.2.1)
                  (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            cases vis with
            | true =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
            | false =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC]) hne
                    (hwf.2.1 rfl) (BC.ExtSubtype.refl_ext _))
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            exact .cyclicResBorrow rfl (by simp only [Value.toBC]) hwf.1
              (latestFuture_mem τ_p τs)
              (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.1)
              (BC.ExtSubtype.refl_ext _)
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            have hi := ih hm hwf.2.2.1
              (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
              simp only [Value.activatedResLoan.sizeOf_spec] at hsize
              omega)
            exact .activatedResLoan rfl (by simp only [Value.toBC]) hwf.1
              (.refl rfl) (BC.ExtSubtype.refl_ext _)
              (SharedSubtypeVT.trans_hasType hm hD hwf.2.2.1 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) hi hwf.2.2.2)
        | ghost v_l =>
            have hi := ih hm (v := v_l) hwf
              (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
              simp only [Value.ghost.sizeOf_spec] at hsize
              omega)
            simp only [Value.toBC]
            exact .ghost rfl hi
        | activatedResBorrow α τ_p β τ_f v_b =>
            have hi := ih hm hwf.2.1
              (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
              simp only [Value.activatedResBorrow.sizeOf_spec] at hsize
              omega)
            exact .activatedResBorrow (α' := α) rfl (by simp only [Value.toBC])
              (SharedSubtypeVT.trans_hasType hm hD hwf.2.1 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) hi hwf.2.2)
        | shrLoan vis ℓ α v =>
            /- `toBC`'s visible-SL case keeps the BC shared-loan wrapper, so the
               shared view is `SharedSubtype-SharedLoan`; `toBC`'s hidden-SL case
               drops it, and `SharedSubtype-SharedLoan-Left`, which carries no
               side condition, bridges the gap. -/
            cases vis with
            | true =>
                exact .shrLoan (β := α) rfl (by simp only [Value.toBC])
                  (ih hm hwf.2 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | false =>
                exact .shrLoanLeft rfl
                  (by
                    simp only [Value.toBC]
                    exact ih hm hwf.2 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
        | shrBorrow ℓ α₀ τ₀ α τ =>
            exact .shrBorrow (τ' := τ) rfl (by simp only [Value.toBC]) hwf.2.1
              (BC.ExtSubtype.regular_to_shared hm hwf.1)
        | deadShrBorrow α τ₀ τ =>
            exact .deadShrBorrow (τ' := τ) rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl) (BC.ExtSubtype.regular_to_shared hm hwf.1)
        | box v =>
            exact .box rfl (by simp only [Value.toBC]) (ih hm hwf (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | bot v τ =>
            cases v with
            | none => exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
            | some v =>
                exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
        | adt T n cons αs τs vs ηs =>
            obtain ⟨⟨T_d, hd, hshape, hlenα, _, hnlt, -, hfield_clause⟩, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ m vs[k] vs[k].toBC := by
              intro k hk
              refine ih hm (Values.WellFormed.get hvs k hk)
                (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cons with
            | true =>
                refine .cons (μs := vs.map Value.toBC)
                  rfl (by simp only [Value.toBC]) rfl (fun _ _ => BC.Compat.refl rfl)
                  (by simp) (fun k hk => ?_)
                simpa only [List.getElem_map] using hfields k hk
            | false =>
                have hsome : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                obtain ⟨lfts, rfl⟩ := hsome
                simp only [Option.getD_some] at hfield_clause
                obtain ⟨hlen, _, hhas⟩ := hfield_clause _ rfl
                obtain ⟨_, hη, hty⟩ := hhas trivial
                refine .adt rfl (by simp only [Value.toBC, coeLft_eq_map]) hd
                  (by simpa using hlenα lfts rfl) rfl (fun _ _ => BC.Compat.refl rfl)
                  hnlt hη ?_ rfl hlen (fun k hk hk' => ?_)
                · /- In `shared-exists(ρ)` the S-ADT premise `Γ ⊢ η_l ≥ ρ` is the recorded
                     constraint `ρ ≤ η_l` of `shared_hidden_constraints` (`hshc`). -/
                  intro ρ hmρ l hl
                  subst hmρ
                  cases ρ with
                  | none => exact BC.LftLe.deadLe BC.LftDead.empty
                  | some ρ => exact Value.SatBelowMode.shc hshc _ (Value.sharedHiddenConstraints_adt_mem l hl)
                /- `SharedSubtype-Adt`'s field premise follows by `SharedSubtypeVT.trans`:
                   `ih` gives `vs[k] ≤ˢ vs[k].toBC`, and `Value.WellFormed`'s `HasType`
                   (`¬cons`) clause gives `vs[k].toBC ≤ (fieldTypes n ᾱ τ̄ η⃗)[k]`
                   (`has_type`), an extended step in the shared mode `m`. -/
                have hwfk := Values.WellFormed.get hvs k hk
                exact SharedSubtypeVT.trans_hasType hm hD hwfk (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) (hfields k hk) (hty k hk hk')
  exact key (sizeOf v + 1) hm hwf hshc (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end
