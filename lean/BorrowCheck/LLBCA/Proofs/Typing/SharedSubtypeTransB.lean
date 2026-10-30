/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransB — the `trans` machinery of
  `SharedSubtypeTrans.lean` ported to the bounded shared view `SharedSubtypeVTB U`
  (Lean-only proof device, see `SharedSubtypeBounded.lean`).

  The structure and the case names follow `SharedSubtypeVT.trans` so that the two proofs can be
  diffed. Differences: the hypothesis on the hidden constraints is `ShcOkB` (the recorded
  constraints at the mode, and at every mode bounded by `U` while the view is in a
  `shared-exists` mode); the inversion `VTIB` has an extra class for a root SharedSubtype-Lower
  node (collapsed, so that its inner view is classified by `VTIB0`); every case analysis of the
  view goes through `viaBase`/`liftLower`, which handle a root Lower node when the BC step lifts
  to the inner mode, and leave the mixed-mode case (BC step in the outer `shared-exists` mode)
  as a documented TODO. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded
public import BorrowCheck.BC.Proofs.ExtLowerHead
public import BorrowCheck.LLBCA.Proofs.Typing.PinRebind

@[expose] public section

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
    induction of `SharedSubtypeVTB.trans`: the BC derivation may be in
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

/-- A premise in `strict(m)` is a premise in `strict(m')` for any other shared mode. -/
private theorem strictSwap {mx mv : BC.ExtSubtypeMode} (hmx : mx.IsShared) (hmv : mv.IsShared)
    {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ Γ Α mx.strict τ τ') : BC.ExtSubtype D Δ Γ Α mv.strict τ τ' := by
  rw [hmv.strict_eq]
  rw [hmx.strict_eq] at h
  exact h

/-- A BC step in `ext(Γ₀)` built in a shared mode `mv`, transported to the view context. -/
private theorem viewAt {mv : BC.ExtSubtypeMode} (hmv : mv.IsShared)
    {Δ : BC.TyVarCtx} {Γ₀ Γ₁ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (hΓ : BC.Ctx.Le Γ₀ Γ₁) (hs : BC.ExtSubtype D Δ (.ext Γ₀) Α mv τ τ') :
    BC.ExtSubtype D Δ (.ext Γ₁) ∅ mv τ τ' :=
  (BC.ExtSubtype.shared_change_alpha hmv hs ∅).mono_ext hD hΓ hw

/-- A BC step of the induction, transported to the context and mode of the view. -/
private theorem ModeOk.view {mx mv : BC.ExtSubtypeMode} (h : ModeOk mx mv)
    {Δ : BC.TyVarCtx} {Γ₀ Γ₁ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (hΓ : BC.Ctx.Le Γ₀ Γ₁) (hs : BC.ExtSubtype D Δ (.ext Γ₀) Α mx τ τ') :
    BC.ExtSubtype D Δ (.ext Γ₁) ∅ mv τ τ' :=
  h.lift ((BC.ExtSubtype.shared_change_alpha h.mx_shared hs ∅).mono_ext hD hΓ hw)

/-- `ShcOk` for a bounded view (proof-side auxiliary for `SharedSubtypeVTB.trans`): the hidden
    constraints recorded for `v` below the mode `m` hold in `Γ` (`Value.SatBelowMode`) and, while
    the view is in a `shared-exists` mode, those recorded below every mode bounded by `U`
    (`Value.SatBelowModes`, used at a SharedSubtype-Lower node), and the lifetimes stored in
    `v` are live (`Value.AllValidLifetimes`, used to lower the BC premise of a loan rule at a
    SharedSubtype-Lower node) or `∅ ∈ U` (the SharedSubtype-Lower nodes are then in dead modes,
    where the BC premise of a loan rule lowers without liveness). The last two conjuncts are not
    required in `shared-strict`, where no SharedSubtype-Lower node occurs. -/
private def ShcOkB (Γ : LftCtx) (U : List (Option Lifetime)) (m : BC.ExtSubtypeMode)
    (v : Value) : Prop :=
  Value.SatBelowMode Γ ∅ m v ∧ (∀ ρ, m = .sharedExists ρ → Value.SatBelowModes Γ ∅ U v) ∧
    ∀ ρ, m = .sharedExists ρ → Value.AllValidLifetimes Γ v ∨ none ∈ U

/-- Discharges `Value.AllValidLifetimes Γ v → Value.AllValidLifetimes Γ w` for a value `v`
    wrapping `w`. -/
local macro "avl_child" : tactic =>
  `(tactic| (intro h; simp only [Value.AllValidLifetimes] at h; first | exact h | exact h.1 | exact h.2 | exact h.2.1 | exact h.2.2 | exact h.2.2.1 | exact h.2.2.2 | exact h.2.2.2.1 | exact h.2.2.2.2 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1))

private theorem avlTupleGet {Γ : LftCtx} {vs : List Value} (i : Nat) (hi : i < vs.length)
    (h : Value.AllValidLifetimes Γ (.tuple vs)) : Value.AllValidLifetimes Γ vs[i] := by
  simp only [Value.AllValidLifetimes] at h
  exact Values.AllValidLifetimes.get h i hi

private theorem avlAdtGet {Γ : LftCtx} {T : String} {n : Nat} {b : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} (k : Nat) (hk : k < vs.length)
    (h : Value.AllValidLifetimes Γ (.adt T n b αs? τs vs ηs)) :
    Value.AllValidLifetimes Γ vs[k] := by
  cases αs? with
  | none =>
      simp only [Value.AllValidLifetimes] at h
      exact Values.AllValidLifetimes.get h.1 k hk
  | some αs =>
      simp only [Value.AllValidLifetimes] at h
      exact Values.AllValidLifetimes.get h.2.2.1 k hk

private theorem ShcOkB.strict {Γ : LftCtx} {U : List (Option Lifetime)} {v : Value} :
    ShcOkB Γ U .sharedStrict v :=
  ⟨Value.SatBelowMode.sharedStrict, fun _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem ShcOkB.sub {Γ : LftCtx} {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode}
    {v w : Value}
    (hsub : ∀ m', Value.sharedHiddenConstraints Γ m' w ⊆ Value.sharedHiddenConstraints Γ m' v)
    (h : ShcOkB Γ U m v)
    (hal : Value.AllValidLifetimes Γ v → Value.AllValidLifetimes Γ w := by avl_child) :
    ShcOkB Γ U m w :=
  ⟨Value.SatBelowMode.sub (fun _ => hsub _) h.1, fun ρ hm => (h.2.1 ρ hm).sub (fun _ => hsub _),
    fun ρ hm => (h.2.2 ρ hm).imp_left hal⟩

private theorem ShcOkB.child {Γ : LftCtx} {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode}
    {v w : Value}
    (heq : ∀ m', m' ≠ .sharedStrict →
      Value.sharedHiddenConstraints Γ m' v = Value.sharedHiddenConstraints Γ m' w)
    (h : ShcOkB Γ U m v)
    (hal : Value.AllValidLifetimes Γ v → Value.AllValidLifetimes Γ w := by avl_child) :
    ShcOkB Γ U m w :=
  ⟨Value.SatBelowMode.child (fun _ => heq _ (fun h => by cases h)) h.1,
    fun ρ hm => (h.2.1 ρ hm).sub (fun _ => (heq _ (fun h => by cases h)).symm.subset),
    fun ρ hm => (h.2.2 ρ hm).imp_left hal⟩

/-- The recorded constraints of `v` in its own mode. -/
private theorem ShcOkB.shc {Γ : LftCtx} {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode}
    {v : Value} (h : ShcOkB Γ U m v) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ m v, BC.LftLe Γ (some c.shorter) (some c.longer) :=
  Value.SatBelowMode.shc h.1

/-- The hypothesis at the inner mode of a SharedSubtype-Lower node bounded by `U`. -/
private theorem ShcOkB.lower {Γ : LftCtx} {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode}
    {v : Value} {ρ ρ' : Option Lifetime} (h : ShcOkB Γ U m v) (hm : m = .sharedExists ρ')
    (hU : ∀ u ∈ U, LftLe Γ ρ u) : ShcOkB Γ U (.sharedExists ρ) v :=
  ⟨(h.2.1 ρ' hm).at hU (fun _ _ => Finset.notMem_empty _), fun _ _ => h.2.1 ρ' hm,
    fun _ _ => h.2.2 ρ' hm⟩

/-- Bounded shared typing with the value and the type as indices (the bounded copy of `VTI`,
    proof-side auxiliary for `SharedSubtypeVTB.trans`): case analysis then only produces the
    rules whose conclusion matches the shape of the BC step. The rules whose conclusion type
    is unconstrained are grouped as `absorb` (their BC premise absorbs every step) and the
    value-wrapper rules as `skip`. SharedSubtype-Lower is not a class (see `VTIB`). -/
private inductive VTIB0 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (U : List (Option Lifetime))
    (m : BC.ExtSubtypeMode) :
    Value → BC.Value → Prop where
  | absorb {v : Value} {τ : BC.Value} :
      (∀ {τ' : BC.Value}, BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ τ' →
        SharedSubtypeVTB D Δ U Γ m v τ') →
      (∀ {ρ ρ' : Option Lifetime} {τ' : BC.Value}, Value.AllValidLifetimes Γ v ∨ none ∈ U →
        D.WellFormed → BC.Value.WellFormed D Δ.toBC τ →
        m = .sharedExists ρ → LftLe Γ ρ' ρ → (∀ u ∈ U, LftLe Γ ρ u) →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ') τ τ' →
        SharedSubtypeVTB D Δ U Γ (.sharedExists ρ') v τ') →
      VTIB0 D Δ Γ U m v τ
  | skip {v v₀ : Value} {τ : BC.Value} {Γw : LftCtx} {Αw : BC.LftSet} {ad : Bool} :
      SharedSubtypeVTB D Δ U Γ m v₀ τ →
      sizeOf v₀ < sizeOf v → v₀.WellFormed D Δ Γw Αw ad →
      (∀ {m' : BC.ExtSubtypeMode}, ShcOkB Γ U m' v → ShcOkB Γ U m' v₀) →
      (∀ {m' : BC.ExtSubtypeMode} {τ' : BC.Value}, SharedSubtypeVTB D Δ U Γ m' v₀ τ' →
        SharedSubtypeVTB D Δ U Γ m' v τ') →
      VTIB0 D Δ Γ U m v τ
  | lit {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty} :
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.lit (.val lit)) (.lit τ_lit) →
      VTIB0 D Δ Γ U m (.lit none ⟨transparent, lit⟩) (.lit τ_lit)
  | var {name : String} {v_inner : Value} :
      Δ.Contains name → VTIB0 D Δ Γ U m (.var name v_inner) (.var name)
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      SharedSubtypeVTB D Δ U Γ m.strict v_c τ'_c →
      VTIB0 D Δ Γ U m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (.mutBorrow βv τ'_p τ'_c)
  | mutBorrowExists {ρ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α γ β : Option Lifetime}
      {τ_p_0 τ_p τ''_p τ''_c τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ (some α₀) γ →
      LftGe Γ (some α₀) β →
      BC.Compat D τ_p_0 τ''_p →
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ (BC.ExtSubtypeMode.cross Γ m γ) v_c τ''_c →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c) →
      VTIB0 D Δ Γ U m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (.mutBorrow βv τ'_p τ'_c)
  | cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      VTIB0 D Δ Γ U m (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) (.mutBorrow βv τ'_p τ'_c)
  | cyclicMutBorrowExists {ρ : Option Lifetime} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      PinB U D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      VTIB0 D Δ Γ U m (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) (.mutBorrow βv τ'_p τ'_c)
  | deadMutBorrow {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {ηs : List Lifetime} {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      VTIB0 D Δ Γ U m (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) (.mutBorrow βv τ'_p τ'_c)
  | deadMutBorrowExists {ρ : Option Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {ηs : List Lifetime}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      PinB U D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      VTIB0 D Δ Γ U m (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) (.mutBorrow βv τ'_p τ'_c)
  | shrBorrow {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α β : Option Lifetime}
      {τ_b τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ') →
      VTIB0 D Δ Γ U m (.shrBorrow ℓ α₀ τ₀ α τ_b) (.shrBorrow βv τ')
  | deadShrBorrow {α β : Option Lifetime} {τ₀ τ_b τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ') →
      VTIB0 D Δ Γ U m (.deadShrBorrow α τ₀ τ_b) (.shrBorrow βv τ')
  | fakeMutLoan {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      LftLe Γ α β →
      SharedSubtypeVTB D Δ U Γ m.strict v_inner τ' →
      VTIB0 D Δ Γ U m (.fakeMutLoan α v_inner) (.mutLoan βv τ')
  | fakeMutLoanExists {ρ α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      SharedSubtypeVTB D Δ U Γ .sharedStrict v_inner τ' →
      VTIB0 D Δ Γ U m (.fakeMutLoan α v_inner) (.mutLoan βv τ')
  | shrLoan {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β : Option BC.LftVar) →
      SharedSubtypeVTB D Δ U Γ m v_inner τ' →
      VTIB0 D Δ Γ U m (.shrLoan vis ℓ α v_inner) (.shrLoan βv τ')
  | cyclicResBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β' : Option BC.LftVar) →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ'_c →
      VTIB0 D Δ Γ U m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) (.mutBorrow βv τ'_f τ'_c)
  | cyclicResBorrowExists {ρ : Option Lifetime} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β β' : Option Lifetime} {τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value}
      {βv : Option BC.LftVar} :
      βv = (β' : Option BC.LftVar) →
      m = .sharedExists ρ →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      PinB U D Δ (.ext Γ) ∅ m
        (.mutBorrow (some β₀) τ_f_0 τ_view) (.mutBorrow β' τ'_f τ'_c) →
      VTIB0 D Δ Γ U m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) (.mutBorrow βv τ'_f τ'_c)
  | activatedResBorrow {α α' β β' : Option Lifetime} {τ_p τ_f τ'_p τ'_f : BC.Value}
      {v_b : Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α' : Option BC.LftVar) →
      βv = (β' : Option BC.LftVar) →
      SharedSubtypeVTB D Δ U Γ m v_b (.mutBorrow β' τ'_f τ'_p) →
      VTIB0 D Δ Γ U m (.activatedResBorrow α τ_p β τ_f v_b) (.resBorrow αv τ'_p βv τ'_f)
  | resBorrowRight {v : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      βv = (β : Option BC.LftVar) →
      SharedSubtypeVTB D Δ U Γ m v (.mutBorrow β τ_f τ_p) →
      VTIB0 D Δ Γ U m v (.resBorrow αv τ_p βv τ_f)
  | activatedResLoan {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
      {v_l : Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} {ηs : List Lifetime} :
      αv = (α' : Option BC.LftVar) →
      βv = (β' : Option BC.LftVar) →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_c τ'_c →
      SharedSubtypeVTB D Δ U Γ m v_l (.mutLoan β' τ'_f) →
      VTIB0 D Δ Γ U m (.activatedResLoan α τ_p τ_c β τ_f v_l ηs) (.resLoan αv τ'_p τ'_c βv τ'_f)
  | resLoanDeadRight {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      βv = (β : Option BC.LftVar) →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVTB D Δ U Γ m v (.mutLoan β τ_f) →
      VTIB0 D Δ Γ U m v (.resLoan αv τ_p τ_c βv τ_f)
  | box {v_inner : Value} {τ' : BC.Value} :
      SharedSubtypeVTB D Δ U Γ m v_inner τ' →
      VTIB0 D Δ Γ U m (.box v_inner) (.box τ')
  | tuple {vs : List Value} {τs : List BC.Value} :
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), SharedSubtypeVTB D Δ U Γ m vs[i] τs[i]) →
      VTIB0 D Δ Γ U m (.tuple vs) (.tuple τs)
  | fnPtr {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {n : Nat}
      {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value} :
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_fn_0 (.fnPtr n C' τs' τ'_out) →
      VTIB0 D Δ Γ U m (.fnPtr f τs τ_fn τ_fn_0) (.fnPtr n C' τs' τ'_out)
  | botBot {v_inner : Option Value} {τ₀ τ_b : BC.Value} :
      BC.Compat D τ₀ τ_b →
      VTIB0 D Δ Γ U m (.bot v_inner τ₀) (.bot τ_b)
  | bot {v : Value} {τ_b : BC.Value} :
      CompatType D v τ_b →
      VTIB0 D Δ Γ U m v (.bot τ_b)
  | mutLoanRight {v : Value} {α : Option Lifetime} {τ' : BC.Value}
      {αv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      SharedSubtypeVTB D Δ U (Γ.kill α) .sharedStrict v τ' →
      VTIB0 D Δ Γ U m v (.mutLoan αv τ')
  | shrLoanRight {v : Value} {α : Option Lifetime} {τ' : BC.Value}
      {αv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      SharedSubtypeVTB D Δ U Γ m v τ' →
      VTIB0 D Δ Γ U m v (.shrLoan αv τ')
  | mutLoanRightExists {v : Value} {ρ α : Option Lifetime} {τ₁ τ' : BC.Value}
      {αv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      m = .sharedExists ρ →
      SharedSubtypeVTB D Δ U Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.mutLoan α τ') →
      VTIB0 D Δ Γ U m v (.mutLoan αv τ')
  | resBorrowRightExists {v : Value} {ρ α β : Option Lifetime} {τ₁ τ_p τ_f : BC.Value}
      {αv : Option BC.LftVar} {βv : Option BC.LftVar} :
      αv = (α : Option BC.LftVar) →
      βv = (β : Option BC.LftVar) →
      m = .sharedExists ρ →
      SharedSubtypeVTB D Δ U Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.resBorrow α τ_p β τ_f) →
      VTIB0 D Δ Γ U m v (.resBorrow αv τ_p βv τ_f)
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
        SharedSubtypeVTB D Δ U Γ m vs[k] τf[k]) →
      VTIB0 D Δ Γ U m (.adt T n cons αs? τs vs ηs) (.adt T αvs τs')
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
        SharedSubtypeVTB D Δ U Γ m vs[k] τf[k]) →
      VTIB0 D Δ Γ U m (.adt T n cons αs? τs vs ηs) (.adt T αvs τs')
  | cons {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value} :
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVTB D Δ U Γ m vs[k] μs[k]) →
      VTIB0 D Δ Γ U m (.adt T n cons αs? τs vs ηs) (.cons T n τs' μs)
  | symbolicElim {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty} :
      SharedSubtypeVTB D Δ U Γ m (.lit none v_lit) (.lit τ_lit) →
      VTIB0 D Δ Γ U m (.lit (some (s, vis)) v_lit) (.lit τ_lit)
  | symbolicSubtype {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty} :
      SharedSubtypeVTB D Δ U Γ m (.lit none v_lit) (.lit τ_lit) →
      VTIB0 D Δ Γ U m (.lit (some (s, vis)) v_lit) (.symbolic s τ_lit)
  | ifThenElseTrue {v : Value} {τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId} :
      SharedSubtypeVTB D Δ U Γ m v τ'₀ →
      PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ'₁ →
      VTIB0 D Δ Γ U m (.ifThenElse s true v τ_i_0 τ) (.ifThenElse s τ'₀ τ'₁)
  | ifThenElseFalse {v : Value} {τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId} :
      PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ'₀ →
      SharedSubtypeVTB D Δ U Γ m v τ'₁ →
      VTIB0 D Δ Γ U m (.ifThenElse s false v τ_i_0 τ) (.ifThenElse s τ'₀ τ'₁)


/-- `VTIB0`, or a root SharedSubtype-Lower node (from `shared-exists(ρ)`, bounded by `U`) whose
    inner view is classified by `VTIB0`: nested Lower nodes are collapsed. -/
private inductive VTIB (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (U : List (Option Lifetime))
    (m : BC.ExtSubtypeMode) (v : Value) (τ : BC.Value) : Prop where
  | base : VTIB0 D Δ Γ U m v τ → VTIB D Δ Γ U m v τ
  | lower {ρ ρ' : Option Lifetime} :
      m = .sharedExists ρ' → LftLe Γ ρ' ρ → (∀ u ∈ U, LftLe Γ ρ u) →
      SharedSubtypeVTB D Δ U Γ (.sharedExists ρ) v τ →
      VTIB0 D Δ Γ U (.sharedExists ρ) v τ →
      VTIB D Δ Γ U m v τ

/-- In `shared-strict` there is no root SharedSubtype-Lower node. -/
private theorem VTIB.strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : VTIB D Δ Γ U m v τ) (hm : m = .sharedStrict) : VTIB0 D Δ Γ U m v τ := by
  cases h with
  | base h => exact h
  | lower hm' => cases hm'.symm.trans hm

/-- A BC step in `shared-exists(ρ)` from a mutable loan or a reserved borrow whose lifetime is
    above `ρ` holds in every shorter mode `shared-exists(ρ')`: the steps from such a type keep a
    loan or reserved-borrow head above `ρ` (or `ρ` is dead), and no MutableBorrow-Exists,
    Shared-ReservedLoan-Exists or ADT view step applies to them. -/
private theorem lowerHead {Δ : TyVarCtx} {Γ : LftCtx} {ρ ρ' : Option Lifetime}
    {τ₀ τ : BC.Value} (hD : D.WellFormed) (hw : BC.Value.WellFormed D Δ.toBC τ₀)
    (hτ₀ : (∃ (β : Option Lifetime) (X : BC.Value), τ₀ = .mutLoan β X ∧
        (LftLe Γ ρ β ∨ ¬ LftDead Γ β)) ∨
      (∃ (α : Option Lifetime) (p : BC.Value) (β : Option Lifetime) (f : BC.Value),
        τ₀ = .resBorrow α p β f ∧ (LftLe Γ ρ α ∨ ¬ LftDead Γ α)))
    (hle : LftLe Γ ρ' ρ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ) τ₀ τ) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ') τ₀ τ :=
  BC.ExtSubtype.lower_loanHead hD hτ₀ hw hle hs

/-- `lowerHead` for a mutable loan whose lifetime is not dead. -/
private theorem lowerMutLoanLive {Δ : TyVarCtx} {Γ : LftCtx} {ρ ρ' β : Option Lifetime}
    {X τ : BC.Value} (hD : D.WellFormed) (hτ : BC.Value.WellFormed D Δ.toBC τ)
    (hle : LftLe Γ ρ' ρ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ) (.mutLoan β X) τ) :
    LftDead Γ β ∨ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ') (.mutLoan β X) τ := by
  by_cases hd : LftDead Γ β
  · exact Or.inl hd
  · exact Or.inr (lowerHead hD (hs.wf_bwd hD hτ) (Or.inl ⟨_, _, rfl, Or.inr hd⟩) hle hs)

/-- `lowerHead` for a reserved borrow whose current lifetime is not dead. -/
private theorem lowerResBorrowLive {Δ : TyVarCtx} {Γ : LftCtx} {ρ ρ' α β : Option Lifetime}
    {p f τ : BC.Value} (hD : D.WellFormed) (hτ : BC.Value.WellFormed D Δ.toBC τ)
    (hle : LftLe Γ ρ' ρ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ) (.resBorrow α p β f) τ) :
    LftDead Γ α ∨
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ') (.resBorrow α p β f) τ := by
  by_cases hd : LftDead Γ α
  · exact Or.inl hd
  · exact Or.inr (lowerHead hD (hs.wf_bwd hD hτ) (Or.inr ⟨_, _, _, _, rfl, Or.inr hd⟩) hle hs)

/-- A mode bounded by a list of bounds containing `∅` is dead. -/
private theorem deadOfNone {Γ : LftCtx} {U : List (Option Lifetime)} {ρ : Option Lifetime}
    (hU : ∀ u ∈ U, LftLe Γ ρ u) (hnone : none ∈ U) : LftDead Γ ρ :=
  BC.LftDead.empty.leDead (hU none hnone)

/-- `lowerHead` for a mutable loan in a dead mode. -/
private theorem lowerDeadMode {Δ : TyVarCtx} {Γ : LftCtx} {ρ ρ' β : Option Lifetime}
    {X τ : BC.Value} (hD : D.WellFormed) (hτ : BC.Value.WellFormed D Δ.toBC τ)
    (hle : LftLe Γ ρ' ρ) (hρ : LftDead Γ ρ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ) (.mutLoan β X) τ) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ') (.mutLoan β X) τ :=
  lowerHead hD (hs.wf_bwd hD hτ) (Or.inl ⟨_, _, rfl, Or.inl (.deadLe hρ)⟩) hle hs

/-- `lowerHead` for a reserved borrow in a dead mode. -/
private theorem lowerDeadModeRB {Δ : TyVarCtx} {Γ : LftCtx} {ρ ρ' α β : Option Lifetime}
    {p f τ : BC.Value} (hD : D.WellFormed) (hτ : BC.Value.WellFormed D Δ.toBC τ)
    (hle : LftLe Γ ρ' ρ) (hρ : LftDead Γ ρ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ) (.resBorrow α p β f) τ) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ') (.resBorrow α p β f) τ :=
  lowerHead hD (hs.wf_bwd hD hτ) (Or.inr ⟨_, _, _, _, rfl, Or.inl (.deadLe hρ)⟩) hle hs

/-- Classification of a bounded shared-typing derivation (see `VTIB`). -/
private theorem SharedSubtypeVTB.toVTIB {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {allowDead : Bool}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVTB D Δ U Γ m v τ) : VTIB D Δ Γ U m v τ := by
  have hτw : BC.Value.WellFormed D Δ.toBC τ :=
    (h.toVT.wellFormed hD hwf).toWF (h.toVT.closed hD hwf)
  induction h with
  | lit hv ht hs => subst hv ht; exact .base <| .lit hs
  | var hv ht hc => subst hv ht; exact .base <| .var hc
  | mutBorrow hv ht hα hp hc => subst hv ht; exact .base <| .mutBorrow rfl hα hp hc
  | mutBorrowExists hv ht hm hγ hβ hp hc hs => subst hv ht; exact .base <| .mutBorrowExists rfl hm hγ hβ hp hc hs
  | cyclicMutBorrow hv ht hα hp hc => subst hv ht; exact .base <| .cyclicMutBorrow rfl hα hp hc
  | cyclicMutBorrowExists hv ht hm hα hp hc =>
      subst hv ht; exact .base <| .cyclicMutBorrowExists rfl hm hα hp hc
  | deadMutBorrow hv ht hα hp hc => subst hv ht; exact .base <| .deadMutBorrow rfl hα hp hc
  | deadMutBorrowExists hv ht hm hα hp hc =>
      subst hv ht; exact .base <| .deadMutBorrowExists rfl hm hα hp hc
  | shrBorrow hv ht hα hs => subst hv ht; exact .base <| .shrBorrow rfl hα hs
  | deadShrBorrow hv ht hα hs => subst hv ht; exact .base <| .deadShrBorrow rfl hα hs
  | mutLoan hv hα hmem hs =>
      exact .base <| .absorb (fun hstep => .mutLoan hv hα hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle hU hstep => by
          subst hm'
          rcases lowerMutLoanLive hD hτ hle hs with hd | hs'
          · rcases hal with hal | hnone
            · -- The initial lifetime `α₀ ≤ β` of the loan is live.
              subst hv
              simp only [Value.AllValidLifetimes] at hal
              exact absurd hal.1 (hd.leDead hα).not_live
            · exact .mutLoan hv hα hmem
                (BC.ExtSubtype.trans_ext (lowerDeadMode hD hτ hle (deadOfNone hU hnone) hs) hstep)
          · exact .mutLoan hv hα hmem (BC.ExtSubtype.trans_ext hs' hstep))
  | mutLoanExists hv hm hα hmem hs =>
      subst hm
      exact .base <| .absorb (fun hstep => .mutLoanExists hv rfl hα hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle _ hstep => by
          cases hm'
          exact .mutLoanExists hv rfl (BC.LftLe.trans hle hα) hmem
            (BC.ExtSubtype.trans_ext (lowerHead hD (hs.wf_bwd hD hτ) (Or.inl ⟨_, _, rfl, Or.inl hα⟩) hle hs) hstep))
  | virtualMutLoan hv hα hmem hs =>
      exact .base <| .absorb (fun hstep => .virtualMutLoan hv hα hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle hU hstep => by
          subst hm'
          rcases lowerMutLoanLive hD hτ hle hs with hd | hs'
          · rcases hal with hal | hnone
            · -- The initial lifetime `α₀ ≤ β` of the loan is live.
              subst hv
              simp only [Value.AllValidLifetimes] at hal
              exact absurd hal.1 (hd.leDead hα).not_live
            · exact .virtualMutLoan hv hα hmem
                (BC.ExtSubtype.trans_ext (lowerDeadMode hD hτ hle (deadOfNone hU hnone) hs) hstep)
          · exact .virtualMutLoan hv hα hmem (BC.ExtSubtype.trans_ext hs' hstep))
  | virtualMutLoanExists hv hm hα hmem hs =>
      subst hm
      exact .base <| .absorb
        (fun hstep => .virtualMutLoanExists hv rfl hα hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle _ hstep => by
          cases hm'
          exact .virtualMutLoanExists hv rfl (BC.LftLe.trans hle hα) hmem
            (BC.ExtSubtype.trans_ext (lowerHead hD (hs.wf_bwd hD hτ) (Or.inl ⟨_, _, rfl, Or.inl hα⟩) hle hs) hstep))
  | cyclicMutLoan hv hmem hs =>
      exact .base <| .absorb (fun hstep => .cyclicMutLoan hv hmem (Pin.snoc hD hτw hs hstep))
        (fun _ hD' hτ hm' hle _ hstep => by
          subst hm'
          exact .cyclicMutLoan hv hmem (Pin.snoc hD' hτ (Pin.lowerExists hle hs) hstep))
  | fakeMutLoan hv ht hα hi => subst hv ht; exact .base <| .fakeMutLoan rfl hα hi
  | fakeMutLoanExists hv ht hm hα hi => subst hv ht; exact .base <| .fakeMutLoanExists rfl hm hα hi
  | virtualMutLoanSkip hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega) hwf.1
        (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .virtualMutLoanSkip rfl h)
  | fakeMutLoanSkip hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf
        (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .fakeMutLoanSkip rfl h)
  | shrLoan hv ht hi => subst hv ht; exact .base <| .shrLoan rfl hi
  | resBorrow hv ha hb hmem hf hs =>
      exact .base <| .absorb (fun hstep => .resBorrow hv ha hb hmem hf (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle hU hstep => by
          subst hm'
          rcases lowerResBorrowLive hD hτ hle hs with hd | hs'
          · rcases hal with hal | hnone
            · -- The initial lifetime `α₀ ≤ α'` of the reserved borrow is live.
              subst hv
              simp only [Value.AllValidLifetimes] at hal
              exact absurd hal.1 (hd.leDead ha).not_live
            · exact .resBorrow hv ha hb hmem hf
                (BC.ExtSubtype.trans_ext (lowerDeadModeRB hD hτ hle (deadOfNone hU hnone) hs) hstep)
          · exact .resBorrow hv ha hb hmem hf (BC.ExtSubtype.trans_ext hs' hstep))
  | resBorrowExists hv hm ha hb hmem hf hs =>
      subst hm
      exact .base <| .absorb
        (fun hstep => .resBorrowExists hv rfl ha hb hmem hf (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle _ hstep => by
          cases hm'
          exact .resBorrowExists hv rfl (BC.LftLe.trans hle ha) hb hmem hf
            (BC.ExtSubtype.trans_ext (lowerHead hD (hs.wf_bwd hD hτ) (Or.inr ⟨_, _, _, _, rfl, Or.inl ha⟩) hle hs) hstep))
  | cyclicResBorrow hv ht hb hmem hf hc => subst hv ht; exact .base <| .cyclicResBorrow rfl hb hmem hf hc
  | cyclicResBorrowExists hv ht hm hb hmem hf hc =>
      subst hv ht; exact .base <| .cyclicResBorrowExists rfl hm hb hmem hf hc
  | activatedResBorrow hv ht hi => subst hv ht; exact .base <| .activatedResBorrow rfl rfl hi
  | activatedResBorrowSkip hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega) hwf.2.1
        (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .activatedResBorrowSkip rfl h)
  | resBorrowRight ht hi => subst ht; exact .base <| .resBorrowRight rfl rfl hi
  | resLoan hv ha hb hp hc hmem hs =>
      exact .base <| .absorb (fun hstep => .resLoan hv ha hb hp hc hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun _ _ _ _ _ _ _ => by
          /- TODO(exadt-w1): absorb lowering for SharedSubtype-ReservedLoan: its BC premise in
             `shared-exists(ρ)` must hold in `shared-exists(ρ')` (`ρ' ≤ ρ ≤ U`); a
             Shared-ReservedLoan-Exists step crosses the content at `cross(ρ, α'')`, which does not
             lower in the (ii) configuration. Planned route: rebuild the view by
             SharedSubtype-ReservedLoan-Exists at `ρ'` with `μ = ρ`, the content steps of the
             reserved-loan prefix of the premise absorbed into the content view (each step at
             `cross(ρ, α_i)`, followed by a Lower node to the next crossing, bounded by `α₀`), and
             the remaining suffix lowered by `ExtSubtype.lower_loanHead`. This needs the statement
             for the content (a smaller value, at the bound `some α₀ :: U`) inside this closure,
             i.e. `trans` generalized over the bound and passed to `VTIB0.absorb`, a BC inversion
             of the premise into that prefix and suffix, and `ρ' ≤ β'` at the end of the prefix,
             which the premise does not give. -/
          sorry)
  | resLoanExists hv hm hμ hok ha hb hp hc hmem hs =>
      exact .base <| .absorb
        (fun hstep => .resLoanExists hv hm hμ hok ha hb hp hc hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun _ _ _ _ _ _ _ => by
          /- TODO(exadt-w1): absorb lowering for SharedSubtype-ReservedLoan-Exists: the premise
             `ρ ≤ β'` lowers, but a Shared-ReservedLoan-Exists step of the BC premise crosses the
             content at `cross(ρ, α'')`, which does not lower in the (ii) configuration; the
             content steps should rather be absorbed into the content view at `μ` (same route as
             for SharedSubtype-ReservedLoan above, with `μ` kept). -/
          sorry)
  | cyclicResLoan hv hb hmem hs =>
      exact .base <| .absorb (fun hstep => .cyclicResLoan hv hb hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle hU hstep => by
          subst hm'
          rcases lowerMutLoanLive hD hτ hle hs with hd | hs'
          · rcases hal with hal | hnone
            · -- The initial lifetime `β₀ ≤ β'` of the loan is live.
              subst hv
              simp only [Value.AllValidLifetimes] at hal
              exact absurd hal.1 (hd.leDead hb).not_live
            · exact .cyclicResLoan hv hb hmem
                (BC.ExtSubtype.trans_ext (lowerDeadMode hD hτ hle (deadOfNone hU hnone) hs) hstep)
          · exact .cyclicResLoan hv hb hmem (BC.ExtSubtype.trans_ext hs' hstep))
  | cyclicResLoanExists hv hm hb hmem hs =>
      subst hm
      exact .base <| .absorb
        (fun hstep => .cyclicResLoanExists hv rfl hb hmem (BC.ExtSubtype.trans_ext hs hstep))
        (fun hal hD hτ hm' hle _ hstep => by
          cases hm'
          exact .cyclicResLoanExists hv rfl (BC.LftLe.trans hle hb) hmem
            (BC.ExtSubtype.trans_ext (lowerHead hD (hs.wf_bwd hD hτ) (Or.inl ⟨_, _, rfl, Or.inl hb⟩) hle hs) hstep))
  | activatedResLoan hv ht hd hp hc hi => subst hv ht; exact .base <| .activatedResLoan rfl rfl hd hp hc hi
  | activatedResLoanSkip hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
        (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .activatedResLoanSkip rfl h)
  | ghost hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.ghost.sizeOf_spec]; omega) hwf
        (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .ghost rfl h)
  | resLoanDeadRight ht hd hpc hcf hi => subst ht; exact .base <| .resLoanDeadRight rfl rfl hd hpc hcf hi
  | box hv ht hi => subst hv ht; exact .base <| .box hi
  | tuple hv ht hlen hi => subst hv ht; exact .base <| .tuple hlen hi
  | fnPtr hv ht hs => subst hv ht; exact .base <| .fnPtr hs
  | botBot hv ht hc => subst hv ht; exact .base <| .botBot hc
  | botEnter hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega)
        hwf.2.2.1 (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .botEnter rfl h)
  | bot ht hc => subst ht; exact .base <| .bot hc
  | shrLoanLeft hv hi =>
      subst hv
      exact .base <| .skip hi (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2
        (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]))
        (fun h => .shrLoanLeft rfl h)
  | mutLoanRight ht hi => subst ht; exact .base <| .mutLoanRight rfl hi
  | shrLoanRight ht hi => subst ht; exact .base <| .shrLoanRight rfl hi
  | mutLoanRightExists ht hm hi hs => subst ht; exact .base <| .mutLoanRightExists rfl hm hi hs
  | resBorrowRightExists ht hm hi hs => subst ht; exact .base <| .resBorrowRightExists rfl rfl hm hi hs
  | lower hm hle hU hi ih =>
      cases ih hwf hτw with
      | base h0 => exact .lower hm hle hU hi h0
      | lower hm' hle' hU' hi' h0' =>
          -- Collapse the nested SharedSubtype-Lower nodes.
          cases hm'
          exact .lower hm (hle.trans hle') hU' hi' h0'
  | adt hv ht hd hlenα hlenτ hcompat hn hη hηρ hf hlen hi =>
      subst hv ht; exact .base <| .adt rfl hd hlenα hlenτ hcompat hn hη hηρ hf hlen hi
  | adtView hv ht hm hd hlenα hlenτ hcompat hn hf hlen hi =>
      subst hv ht; exact .base <| .adtView rfl hm hd hlenα hlenτ hcompat hn hf hlen hi
  | cons hv ht hlenτ hcompat hlen hi => subst hv ht; exact .base <| .cons hlenτ hcompat hlen hi
  | symbolicElim hv ht hi => subst hv ht; exact .base <| .symbolicElim hi
  | symbolicSubtype hv ht hi => subst hv ht; exact .base <| .symbolicSubtype hi
  | ifThenElseTrue hv ht hi hs => subst hv ht; exact .base <| .ifThenElseTrue hi hs
  | ifThenElseFalse hv ht hs hi => subst hv ht; exact .base <| .ifThenElseFalse hs hi

/-- The shapes of the BC types at which `VTIB0.push` applies: no class of a view at these types
    relies on its mode beyond its components (proof-side auxiliary). -/
private def PushShape : BC.Value → Prop
  | .box _ | .tuple _ | .shrLoan _ _ | .cons _ _ _ _ | .symbolic _ _ | .ifThenElse _ _ _
  | .resLoan _ _ _ _ _ | .bot _ | .var _ => True
  | _ => False

/-- Pushing a root SharedSubtype-Lower node (from `shared-exists(ρ)`, bounded by `U`) down into
    the class of its inner view, for the types of `PushShape`: the same-mode components are
    lowered, the pinned premises take their steps in the longer modes. -/
private theorem VTIB0.push {Δ : TyVarCtx} {Γ : LftCtx} {U : List (Option Lifetime)}
    {ρ ρ' : Option Lifetime} {mv : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwτ : BC.Value.WellFormed D Δ.toBC τ)
    (hτ : PushShape τ) (hm : mv = .sharedExists ρ') (hle : LftLe Γ ρ' ρ)
    (hU : ∀ u ∈ U, LftLe Γ ρ u) (hal : Value.AllValidLifetimes Γ v ∨ none ∈ U)
    (h : VTIB0 D Δ Γ U (.sharedExists ρ) v τ) :
    VTIB0 D Δ Γ U mv v τ := by
  subst hm
  have lw : ∀ {w : Value} {σ : BC.Value}, SharedSubtypeVTB D Δ U Γ (.sharedExists ρ) w σ →
      SharedSubtypeVTB D Δ U Γ (.sharedExists ρ') w σ :=
    fun hi => .lower rfl hle hU hi
  cases h with
  | absorb habs hlow =>
      exact .absorb (fun hs => hlow hal hD hwτ rfl hle hU hs)
        (fun hal' hD hwτ hm' hle' _ hs => by
          cases hm'
          exact hlow hal' hD hwτ rfl (BC.LftLe.trans hle' hle) hU hs)
  | skip hi hlt hw hsk hwrap => exact .skip (lw hi) hlt hw hsk hwrap
  | lit => nomatch hτ
  | var hc => exact .var hc
  | mutBorrow => nomatch hτ
  | mutBorrowExists => nomatch hτ
  | cyclicMutBorrow => nomatch hτ
  | cyclicMutBorrowExists => nomatch hτ
  | deadMutBorrow => nomatch hτ
  | deadMutBorrowExists => nomatch hτ
  | shrBorrow => nomatch hτ
  | deadShrBorrow => nomatch hτ
  | fakeMutLoan => nomatch hτ
  | fakeMutLoanExists => nomatch hτ
  | shrLoan hβ hi => exact .shrLoan hβ (lw hi)
  | cyclicResBorrow => nomatch hτ
  | cyclicResBorrowExists => nomatch hτ
  | activatedResBorrow => nomatch hτ
  | resBorrowRight => nomatch hτ
  | activatedResLoan hαv hβv hd hpc hc hi => exact .activatedResLoan hαv hβv hd hpc hc (lw hi)
  | resLoanDeadRight hαv hβv hd hpc hcf hi => exact .resLoanDeadRight hαv hβv hd hpc hcf (lw hi)
  | box hi => exact .box (lw hi)
  | tuple hlen hi => exact .tuple hlen (fun i hi' => lw (hi i hi'))
  | fnPtr => nomatch hτ
  | botBot hc => exact .botBot hc
  | bot hc => exact .bot hc
  | mutLoanRight => nomatch hτ
  | shrLoanRight hα hi => exact .shrLoanRight hα (lw hi)
  | mutLoanRightExists => nomatch hτ
  | resBorrowRightExists => nomatch hτ
  | adt => nomatch hτ
  | adtView => nomatch hτ
  | cons hlenτ hcompat hlen hi => exact .cons hlenτ hcompat hlen (fun k hk => lw (hi k hk))
  | symbolicElim => nomatch hτ
  | symbolicSubtype hi => exact .symbolicSubtype (lw hi)
  | ifThenElseTrue hi hs => exact .ifThenElseTrue (lw hi) (PinB.lower hle hU hs)
  | ifThenElseFalse hs hi => exact .ifThenElseFalse (PinB.lower hle hU hs) (lw hi)

/-- A strict view is bounded by any bounds. -/
private theorem SharedSubtypeVTB.strictU {U U₂ : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ) (hm : m = .sharedStrict) :
    SharedSubtypeVTB D Δ U₂ Γ m v τ :=
  h.toVT.toVTB_strict hm U₂

/-- `SharedSubtypeVT.mono_strict` for a bounded view. -/
private theorem SharedSubtypeVTB.mono_strictB {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hw : BC.Value.WellFormed D Δ.toBC τ)
    (h : SharedSubtypeVTB D Δ U Γ .sharedStrict v τ) :
    SharedSubtypeVTB D Δ U Γ' .sharedStrict v τ :=
  (h.toVT.mono_strict hD hΓΓ' hw).toVTB_strict rfl U

/-- A bounded shared view in `shared-strict` is a shared view in any shared mode, bounded by any
    bounds (the
    `-Exists`/`-View` rules are not used in `shared-strict`, and the BC premises lift by
    `ExtSubtype.strict_to_shared`). -/
theorem SharedSubtypeVTB.liftStrict {U U₂ : List (Option Lifetime)} {Δ : TyVarCtx} {Γ : LftCtx}
    {mv : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (Γ₀ : LftCtx) (hmv : mv.IsShared)
    (hshc : ∀ c ∈ Value.sharedHiddenConstraints Γ₀ mv v,
      BC.LftLe Γ (some c.shorter) (some c.longer))
    (h : SharedSubtypeVTB D Δ U Γ .sharedStrict v τ) : SharedSubtypeVTB D Δ U₂ Γ mv v τ := by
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
      exact .mutBorrow hv ht hα (hst ▸ hp) (hst ▸ hc.strictU rfl)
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
      exact .fakeMutLoan hv ht hα (hst ▸ hi.strictU rfl)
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
      exact .resLoan hv ha hb hp (hst ▸ hc.strictU rfl) hmem (up hs)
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
      exact .mutLoanRight ht (hi.strictU rfl)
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
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc)) ((hs.toPin.toPinB_of_ne (fun _ h => by cases h) U₂).strict_to_shared hmv)
  | ifThenElseFalse hv ht hs hi ih =>
      intro hshc
      subst hms
      exact .ifThenElseFalse hv ht ((hs.toPin.toPinB_of_ne (fun _ h => by cases h) U₂).strict_to_shared hmv) (ih hmv hst up rfl
        (Value.sharedHiddenConstraints_hyp_child (by subst hv; intro _; simp [Value.sharedHiddenConstraints]) hshc))

private theorem closedMB {β : Option Lifetime} {p c : BC.Value} :
    (BC.Value.mutBorrow β p c).Closed ↔ p.Closed ∧ c.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closedRL {α β : Option Lifetime} {p c f : BC.Value} :
    (BC.Value.resLoan α p c β f).Closed ↔ p.Closed ∧ c.Closed ∧ f.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]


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

/-- The crossing mode of a mutable borrow of lifetime `β^?` reached from `shared-exists(ρ'^?)` in
    `Γ₀` relaxes to the one reached from the longer `shared-exists(ρ^?)` in a stronger `Γ`, unless
    `ρ'^?` is strictly below `β^?` (proof-side auxiliary for a root SharedSubtype-Lower node). -/
private theorem crossRaise {Γ₀ Γ : BC.LftCtx} {ρ ρ' β : Option Lifetime} (hΓ : BC.Ctx.Le Γ₀ Γ)
    (hle : LftLe Γ ρ' ρ) (hc : ¬ LftLe Γ ρ' β ∨ LftLe Γ β ρ') :
    BC.ExtSubtypeMode.Relax Γ (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ') β)
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) β) := by
  by_cases h1 : LftLe Γ₀ ρ' β
  · have hL : BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ') β = .sharedExists ρ' := by
      simp [BC.ExtSubtypeMode.cross, h1]
    rw [hL]
    have h1' := hΓ.lftLe h1
    have hβρ' : LftLe Γ β ρ' := hc.resolve_left (not_not.mpr h1')
    by_cases h2 : LftLe Γ ρ β
    · have hR : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) β = .sharedExists ρ := by
        simp [BC.ExtSubtypeMode.cross, h2]
      rw [hR]
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, hle, h2.trans hβρ'⟩)
    · have hR : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) β = .sharedExists β := by
        simp [BC.ExtSubtypeMode.cross, h2, hβρ'.trans hle]
      rw [hR]
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, h1', hβρ'⟩)
  · by_cases h3 : LftLe Γ₀ β ρ'
    · have hL : BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ') β = .sharedExists β := by
        simp [BC.ExtSubtypeMode.cross, h1, h3]
      rw [hL]
      have h3' := hΓ.lftLe h3
      by_cases h2 : LftLe Γ ρ β
      · have hR : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) β = .sharedExists ρ := by
          simp [BC.ExtSubtypeMode.cross, h2]
        rw [hR]
        exact Or.inr (Or.inr ⟨_, _, rfl, rfl, h3'.trans hle, h2⟩)
      · have hR : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) β = .sharedExists β := by
          simp [BC.ExtSubtypeMode.cross, h2, h3'.trans hle]
        rw [hR]
        exact Or.inl rfl
    · have hL : BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ') β = .sharedStrict := by
        simp [BC.ExtSubtypeMode.cross, h1, h3]
      rw [hL]
      exact Or.inr (Or.inl ⟨rfl, (BC.ExtSubtypeMode.isShared_sharedExists ρ).cross_isShared _ _⟩)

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

/-- Bounded shared subtyping from well-formed LLBCα values composes with BC extended
    subtyping in `ext(Γ)`, in every shared mode (the bounded copy of `SharedSubtypeVT.trans`). -/
theorem SharedSubtypeVTB.trans_or {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Αwf Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hm : m.IsShared)
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (hsatU : Value.SatBelowModes Γ ∅ U v)
    (hal : ∀ ρ, m = .sharedExists ρ → Value.AllValidLifetimes Γ v ∨ none ∈ U)
    (h : SharedSubtypeVTB D Δ U Γ m v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ τ') :
    SharedSubtypeVTB D Δ U Γ m v τ' := by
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
      ShcOkB Γ U mv v → SharedSubtypeVTB D Δ U Γ mv v τ → SharedSubtypeVTB D Δ U Γ mv v τ' := by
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
            ShcOkB Γ U mv v₀ → SharedSubtypeVTB D Δ U Γ mv v₀ τ → SharedSubtypeVTB D Δ U Γ mv v₀ τ' :=
          fun hlt hw => ihn (by omega) hw
        clear ihn
        have hτwf : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
            {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ : BC.Value},
            v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ → SharedSubtypeVTB D Δ U Γ mv v₀ τ →
            BC.Value.WellFormed D Δ.toBC τ :=
          fun hw hv => (hv.toVT.wellFormed hD hw).toWF (hv.toVT.closed hD hw)
        generalize hΓx : (BC.ExtLftCtx.ext Γ₀) = Γx at h'
        generalize hΔx : Δ.toBC = Δx at h'
        have ihs : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
            {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            mv.IsShared → sizeOf v₀ < sizeOf v → v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
            ShcOkB Γ U mv v₀ → BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ mv τ τ' →
            SharedSubtypeVTB D Δ U Γ mv v₀ τ → SharedSubtypeVTB D Δ U Γ mv v₀ τ' :=
          fun hmv hlt hw hsh hs hi => ihv hlt hw hs (BC.Ctx.Le.refl _) ⟨hmv, Or.inl rfl⟩ hsh hi
        have ihs' : ∀ {v₀ : Value} {Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
            {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            mv.IsShared → SharedSubtypeVTB D Δ U Γ mv v₀ τ → sizeOf v₀ < sizeOf v →
            v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ → ShcOkB Γ U mv v₀ →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ mv τ τ' → SharedSubtypeVTB D Δ U Γ mv v₀ τ' :=
          fun hmv hi hlt hw hsh hs => ihs hmv hlt hw hsh hs hi
        /- A root SharedSubtype-Lower node of the view (from `shared-exists(ρ)`): when the BC step
           lifts to `shared-exists(ρ)` (it is in `shared-strict`, or the statement holds in every
           shared mode), the case for a view classified by `VTIB0` applies to the inner view. -/
        have liftLower : ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            mv.IsShared → ShcOkB Γ U mv v → SharedSubtypeVTB D Δ U Γ mv v τ →
            (∀ {mv : BC.ExtSubtypeMode}, mv.IsShared → ShcOkB Γ U mv v →
              SharedSubtypeVTB D Δ U Γ mv v τ → VTIB0 D Δ Γ U mv v τ →
              SharedSubtypeVTB D Δ U Γ mv v τ') →
            SharedSubtypeVTB D Δ U Γ mv v τ' := by
          intro Γ mv τ τ' hmv hshc hv hb
          cases hv.toVTIB hD hwf with
          | base hvi => exact hb hmv hshc hv hvi
          | lower hm hle hU hi hvi =>
              exact .lower hm hle hU (hb (Or.inr ⟨_, rfl⟩) (hshc.lower hm hU) hi hvi)
        /- The mixed case `hmix` (a root SharedSubtype-Lower node from `shared-exists(ρ)` and a
           BC step in `shared-exists(ρ')`) receives the base handler: when the class of the inner
           view pushes to `shared-exists(ρ')` (children lowered), the base handler applies to
           the lowered view. -/
        have viaBase : ∀ {Γ : LftCtx} {mx mv : BC.ExtSubtypeMode} {τ τ' : BC.Value},
            ModeOk mx mv → ShcOkB Γ U mv v → SharedSubtypeVTB D Δ U Γ mv v τ →
            (∀ {ρ ρ' : Option Lifetime}, mv = .sharedExists ρ' → mx = mv → LftLe Γ ρ' ρ →
              (∀ u ∈ U, LftLe Γ ρ u) → SharedSubtypeVTB D Δ U Γ (.sharedExists ρ) v τ →
              VTIB0 D Δ Γ U (.sharedExists ρ) v τ →
              (∀ {mv : BC.ExtSubtypeMode}, ModeOk mx mv → ShcOkB Γ U mv v →
                SharedSubtypeVTB D Δ U Γ mv v τ → VTIB0 D Δ Γ U mv v τ →
                SharedSubtypeVTB D Δ U Γ mv v τ') →
              SharedSubtypeVTB D Δ U Γ mv v τ') →
            (∀ {mv : BC.ExtSubtypeMode}, ModeOk mx mv → ShcOkB Γ U mv v →
              SharedSubtypeVTB D Δ U Γ mv v τ → VTIB0 D Δ Γ U mv v τ →
              SharedSubtypeVTB D Δ U Γ mv v τ') →
            SharedSubtypeVTB D Δ U Γ mv v τ' := by
          intro Γ mx mv τ τ' hok hshc hv hmix hb
          cases hv.toVTIB hD hwf with
          | base hvi => exact hb hok hshc hv hvi
          | lower hm hle hU hi hvi =>
              rcases hok.2 with heq | hstr
              · exact hmix hm heq hle hU hi hvi hb
              · -- The BC step is in `shared-strict`: it lifts to `shared-exists(ρ)`.
                exact .lower hm hle hU
                  (hb ⟨Or.inr ⟨_, rfl⟩, Or.inr hstr⟩ (hshc.lower hm hU) hi hvi)
        have keyBorrow : ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {α β : Option Lifetime}
            {p p' c c' : BC.Value}, mv.IsShared → LftGe Γ α β →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p' p →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict c c' →
            ShcOkB Γ U mv v → SharedSubtypeVTB D Δ U Γ mv v (.mutBorrow α p c) →
            SharedSubtypeVTB D Δ U Γ mv v (.mutBorrow β p' c') := by
          intro Γ mv α β p p' c c' hmv hge hp hc hshc hv
          refine liftLower hmv hshc hv (fun {mv} hmv hshc hv hvi => ?_)
          have hstep := mbStep hmv hge hp hc
          have hst := hmv.strict_eq
          have hpc : BC.Compat D p' p :=
            hp.toCompatRec_target hD
              (BC.Value.WellFormedL.mutBorrow_iff.mp (hv.toVT.wellFormed hD hwf)).2.1
              (closedMB.mp (hv.toVT.closed hD hwf)).1
          cases hvi with
          | absorb habs _ => exact habs hstep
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
                  hwf.2.2.2.1 ShcOkB.strict hc hc₀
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
                exact Pin.snoc hD (BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)).2.2.1 hpin hc
          | cyclicMutBorrowExists hβ hm hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              exact .cyclicMutBorrowExists rfl rfl hm (BC.LftLe.trans hge hα)
                (hp₀.trans hpc.symm) (PinB.snoc hD (hτwf hwf hv) hpin hstep)
          | deadMutBorrow hβ hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              rw [hst] at hp₀ hpin
              refine .deadMutBorrow rfl rfl (BC.LftLe.trans hge hα) ?_ ?_
              · rw [hst]
                exact BC.ExtSubtype.trans_ext hp hp₀
              · rw [hst]
                exact Pin.snoc hD (BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)).2.2.1 hpin hc
          | deadMutBorrowExists hβ hm hα hp₀ hpin =>
              rw [BC.LftVar.monadLift_inj] at hβ
              subst hβ
              exact .deadMutBorrowExists rfl rfl hm (BC.LftLe.trans hge hα)
                (hp₀.trans hpc.symm) (PinB.snoc hD (hτwf hwf hv) hpin hstep)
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
                (hf.trans hpc.symm) (PinB.snoc hD (hτwf hwf hv) hs hstep)
        have keyLoan : ∀ {Γ : LftCtx} {mv : BC.ExtSubtypeMode} {α β : Option Lifetime}
            {f f' : BC.Value}, mv.IsShared → LftLe Γ α β →
            BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict f f' →
            (SharedSubtypeVTB D Δ U (Γ.kill α) .sharedStrict v f →
              SharedSubtypeVTB D Δ U (Γ.kill β) .sharedStrict v f') →
            ShcOkB Γ U mv v → SharedSubtypeVTB D Δ U Γ mv v (.mutLoan α f) →
            SharedSubtypeVTB D Δ U Γ mv v (.mutLoan β f') := by
          intro Γ mv α β f f' hmv hle hf hkill hshc hv
          have hstep := mlStep hmv hle hf
          rcases hmv with hstr | ⟨ρ, hρ⟩
          · subst hstr
            cases (hv.toVTIB hD hwf).strict rfl with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs (Or.inl rfl) hlt hw (hsk hshc) hstep hi)
            | fakeMutLoan hβ hα hi =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα hle)
                  (ihs (Γwf₀ := Γwf) (Αwf₀ := Αwf) (allowDead₀ := allowDead) (Or.inl rfl)
                    (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf ShcOkB.strict hf hi)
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
            -- ExtSubtype-Literal-Value holds in every mode.
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.literalValue (D := D) (Δ := Δ.toBC) h₀ h₁)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | lit hs => exact .lit rfl rfl (BC.ExtSubtype.trans_ext hs hstep)
            | symbolicElim hi =>
                exact .symbolicElim rfl rfl
                  (ihs (Γwf₀ := Γwf) (Αwf₀ := Αwf) (allowDead₀ := allowDead) hmv
                    (by simp [Value.lit.sizeOf_spec]; omega) hwf (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hstep hi)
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
            -- ExtSubtype-SharedBorrow holds in every shared mode (its content is in `shared-exists(β)`).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrBorrow h₀ h₁ hge hnf
              (by rw [hmv.share_eq]; rw [hok.mx_shared.share_eq] at hs; exact hs))
            subst h₀ h₁
            have hge' := hΓ.lftLe hge
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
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
                ShcOkB.strict (hk.mono_strictB hD (killLe hle') (hτwf hwf hk))) hshc hv
        | resBorrow h₀ h₁ ha hb hnf hp hf _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-ReservedBorrow holds in every shared mode (its premises are strict).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt hmv hD (hτwf hwf hv) hΓ (BC.ExtSubtype.resBorrow h₀ h₁ ha hb hnf
              (strictSwap hok.mx_shared hmv hp) (strictSwap hok.mx_shared hmv hf))
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hp hf
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resBorrow_iff.mp (hτwf hwf hv)
            have hp' := hok.toStrict.view hD hw0.2.1 hΓ hp
            have hf' := hok.toStrict.view hD (hf.wf_bwd hD hw0.2.2.1) hΓ hf
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | activatedResBorrow hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResBorrow rfl rfl
                  (ihs hmv (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega) hwf.2.1
                    (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (mbStep hmv hb' hf' hp') hi)
            | resBorrowRight hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resBorrowRight rfl (keyBorrow hmv hb' hf' hp' hshc hi)
            | resBorrowRightExists hαv hβv hm hi hs₁ =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resBorrowRightExists rfl hm hi (BC.ExtSubtype.trans_ext hs₁ hstep)
        | resBorrowActivate h₀ h₁ hne hdead hnf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-ReservedBorrow-Activate holds in every shared mode.
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.resBorrowActivate (D := D) (Δ := Δ.toBC) h₀ h₁ hmv.ne_fnptr hdead hnf)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | activatedResBorrow hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResBorrowSkip rfl hi
            | resBorrowRight hαv hβv hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact hi
            | resBorrowRightExists hαv hβv hm hi hs₁ =>
                /- TODO(exadt-w1): ExtSubtype-ReservedBorrow-Activate after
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
            -- ExtSubtype-ReservedLoan holds in every shared mode (its premises are strict).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt hmv hD (hτwf hwf hv) hΓ (BC.ExtSubtype.resLoan h₀ h₁ ha hb hnf
              (strictSwap hok.mx_shared hmv hp) (strictSwap hok.mx_shared hmv hc)
              (strictSwap hok.mx_shared hmv hf))
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hp hf
            have ha' := hΓ.lftLe ha
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)
            have hp' := hok.toStrict.view hD (hp.wf_bwd hD hw0.2.2.1) hΓ hp
            have hc' := hok.toStrict.view hD hw0.2.2.2.1 hΓ hc
            have hf' := hok.toStrict.view hD hw0.2.2.2.2.1 hΓ hf
            have hws := BC.Value.WellFormedL.resLoan_iff.mp (hv.toVT.wellFormed hD hwf)
            have hcs := closedRL.mp (hv.toVT.closed hD hwf)
            have hwt := BC.Value.WellFormedL.resLoan_iff.mp
              ((hstep.wellFormedL_iff hD (hv.toVT.closed hD hwf)).mp (hv.toVT.wellFormed hD hwf))
            have hkill : SharedSubtypeVTB D Δ U (Γ.kill _) .sharedStrict v _ →
                SharedSubtypeVTB D Δ U (Γ.kill _) .sharedStrict v _ := fun hk =>
              ihf (BC.ExtLftCtx.seal_ext Γ₀).symm (hΓ.trans (killSelf Γ _)) hok.toStrict
                ShcOkB.strict (hk.mono_strictB hD (killLe hb') (hτwf hwf hk))
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv hd hpc hc₀ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                have hst := hmv.strict_eq
                rw [hst] at hc₀
                refine .activatedResLoan rfl rfl (hd.leDead ha')
                  (hpc.trans (hp'.toCompatRec_target hD hws.2.2.1 hcs.1).symm) ?_
                  (ihs hmv (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
                    (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (mlStep hmv hb' hf') hi)
                rw [hst]
                exact BC.ExtSubtype.trans_ext hc₀ hc'
            | resLoanDeadRight hαv hβv hd _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resLoanDeadRight rfl (hd.leDead ha') hwt.1 (hwt.1.symm.trans hwt.2.1)
                  (keyLoan hmv hb' hf' hkill hshc hi)
        | resLoanActivate h₀ h₁ hne hdead hb hnf hcf hforget hf ihf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-ReservedLoan-Activate holds in every shared mode (its premises are strict).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.resLoanActivate (Δ := Δ.toBC) h₀ h₁ hmv.ne_fnptr hdead hb hnf hcf hforget
                (strictSwap hok.mx_shared hmv hf))
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hf
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)
            have hf' := hok.toStrict.view hD hw0.2.2.2.2.1 hΓ hf
            have hkill : SharedSubtypeVTB D Δ U (Γ.kill _) .sharedStrict v _ →
                SharedSubtypeVTB D Δ U (Γ.kill _) .sharedStrict v _ := fun hk =>
              ihf (BC.ExtLftCtx.seal_ext Γ₀).symm (hΓ.trans (killSelf Γ _)) hok.toStrict
                ShcOkB.strict (hk.mono_strictB hD (killLe hb') (hτwf hwf hk))
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResLoanSkip rfl
                  (ihs hmv (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
                    (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc)
                    (mlStep hmv hb' hf') hi)
            | resLoanDeadRight hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact keyLoan hmv hb' hf' hkill hshc hi
        | resLoanDeadRight h₀ h₁ _ hdead _ _ _ hpc hcf =>
            intro Γ mv hΓ _ hshc hv
            subst hΓx h₀ h₁
            exact .resLoanDeadRight rfl (hΓ.lftDead hdead) hpc hcf hv
        | shrLoan h₀ h₁ _ _ hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrLoan h₀ h₁ ‹_› ‹_› hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .shrLoan rfl rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                exact .shrLoanRight rfl (ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi)
        | shrLoanSubsumed h₀ h₁ hne hmem hle hnf hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrLoanSubsumed h₀ h₁ hne hmem hle hnf hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                exact .shrLoanLeft rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                exact ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi
        | box h₀ h₁ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.box h₀ h₁ hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.box_iff.mp (hτwf hwf hv)) hΓ hs
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | box hi =>
                exact .box rfl rfl
                  (ihs hok.1 (by simp only [Value.box.sizeOf_spec]; omega) hwf (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
        | bot h₀ h₁ _ hcompat _ =>
            intro Γ mv _ _ _ hv
            subst h₀ h₁
            exact .bot rfl ((hv.toVT.toCompat hD hwf).compat hcompat.symm)
        | mutLoanDeadLeft h₀ h₁ hne hdead hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-MutableLoan-Dead-Left holds in every shared mode (its premise is strict).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt hmv hD (hτwf hwf hv) hΓ (BC.ExtSubtype.mutLoanDeadLeft h₀ h₁
              hmv.ne_fnptr hdead (strictSwap hok.mx_shared hmv hs))
            subst h₀ h₁
            have hdead' := hΓ.lftDead hdead
            have hs' := hok.toStrict.view hD (BC.Value.WellFormed.mutLoan_iff.mp (hτwf hwf hv)).1 hΓ hs
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | fakeMutLoan hβ _ hi =>
                rw [hmv.strict_eq] at hi
                exact .fakeMutLoanSkip rfl
                  ((ihs' (Or.inl rfl) hi
                    (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf ShcOkB.strict hs').liftStrict _ hmv
                    (ShcOkB.shc (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc)))
            | fakeMutLoanExists hβ _ _ hi =>
                exact .fakeMutLoanSkip rfl
                  ((ihs' (Or.inl rfl) hi
                    (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hwf ShcOkB.strict hs').liftStrict _ hmv
                    (ShcOkB.shc (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc)))
            | mutLoanRight hα hi =>
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                have hk := ih rfl (hΓ.trans (killSelf Γ _)) hok.toStrict ShcOkB.strict hi
                exact (hk.mono_strictB hD
                  (killDead hdead') (hτwf hwf hk)).liftStrict _ hmv hshc.shc
            | mutLoanRightExists hα hm hi hs₁ =>
                /- TODO(exadt-w1): SharedSubtype-MutableLoan-Right-Exists (`v ⊑ τ₁`,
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
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.shrLoanDeadLeft h₀ h₁ hne hdead hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                exact .shrLoanLeft rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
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
                ShcOkB.strict (hv.mono_strictB hD (killSelf Γ _) (hτwf hwf hv)))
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
                ShcOkB.strict (hv.mono_strictB hD (killSelf Γ _) (hτwf hwf hv)))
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
                ShcOkB.strict (hv.mono_strictB hD (killSelf Γ _) (hτwf hwf hv)))
            · exact .mutLoanRightExists rfl hρ hv (hρ ▸ hstep)
        | shrLoanRight h₀ h₁ _ _ ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx h₀ h₁
            exact .shrLoanRight rfl (ih (ext_restrict Γ₀ _).symm hΓ hok hshc hv)
        | tuple h₀ h₁ hlen hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.tuple h₀ h₁ hlen hsplit hlenΓ hs)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | tuple hlenv hi =>
                refine .tuple rfl rfl (hlenv.trans hlen) (fun i hiv => ?_)
                have hiτ : i < _ := hlenv ▸ hiv
                have hsi := hs i hiτ
                rw [ext_split hsplit i (by omega)] at hsi
                exact ihs' hok.1 (hi i hiv) (Value.getElem_size_lt _ i hiv)
                  (Values.WellFormed.get hwf i hiv)
                  (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hiv) hshc (avlTupleGet i hiv)) (hok.view hD (hτwf (Values.WellFormed.get hwf i hiv) (hi i hiv)) hΓ hsi)
        | adt h₀ h₁ hd hlenα hlenτ hlft hnfα hnfτ hargs =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-Adt holds in every shared mode (its premises are in `strict(m)`).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.adt h₀ h₁ hd hlenα hlenτ hlft hnfα hnfτ (fun j hj => by
                have h := hargs j hj
                rw [hok.mx_shared.strict_eq] at h
                rw [hmv.strict_eq]
                exact h))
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
                (fun i hi => (hlft i hi).mono hΓ) hlenTA hlenτ hargsV hwAargs hwBargs hmv
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | adt hαv hd' hlenα' hlenτ₀ hcompat₀ hn hη hηρ hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv hf₀
                obtain rfl := hd.unique hd'
                refine .adt rfl rfl hd (hlenα.symm.trans hlenα') (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcomp j (by omega))) hn hη hηρ rfl
                  (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen)
                  (fun k hk hk' => ?_)
                exact ihs' hmv (hi k hk (by simpa only [BC.TypeDecl.fieldTypes,
                    List.length_map] using hk'))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hfs _ k (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'))
            | adtView hαv hm₀ hd' hlenα' hlenτ₀ hcompat₀ hn hf₀ hlen hi =>
                rw [BC.LftVar.map_ofOpt_inj] at hαv
                subst hαv hf₀
                obtain rfl := hd.unique hd'
                refine .adtView rfl rfl hm₀ hd (hlenα.symm.trans hlenα') (hlenτ₀.trans hlenτ)
                  (fun j hj => (hcompat₀ j hj).trans (hcomp j (by omega))) hn rfl
                  (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen)
                  (fun k hk hk' => ?_)
                exact ihs' hmv (hi k hk (by simpa only [BC.TypeDecl.fieldTypes,
                    List.length_map] using hk'))
                  (by
                    have := Values.getElem_sizeOf_lt _ k hk
                    simp only [Value.adt.sizeOf_spec]
                    omega)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hfs _ k (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'))
        | cons h₀ h₁ hlenτ hcompat hlenυ hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.cons h₀ h₁ hlenτ hcompat hlenυ hsplit hlenΓ hs)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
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
                  (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hok.view hD (hτwf (Values.WellFormed.get hwf.2.1 k hk) (hi k hk)) hΓ hsk)
        | consAdt h₀ h₁ hd hlenα hlenτ hcompat hnc hγlen hγsub hnodup hnfα hnfτ hf hlenυ
            hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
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
            cases hvi with
            | absorb habs _ => exact habs hstep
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
                  (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hok.view hD (hτwf (Values.WellFormed.get hwf.2.1 k hk) (hi k hk)) hΓ hsk)
        | adtStruct h₀ h₁ hd hlenα hone hlenτ hcompat hγlen hγsub hnodup hnfα hnfτ hf hlenυ
            hsplit hlenΓ hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            /- A root Lower pushes down: the structure has no existential lifetime (`ext(Γ₀)`
               binds nothing), so an Adt-View class does not depend on its mode. -/
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => by
                refine hb hok hshc hv ?_
                have hwτ := hτwf hwf hv
                subst hm h₀ h₁
                have hγ : _ = [] := List.eq_nil_of_subset_nil (fun x hx => by
                  simpa [BC.ExtLftCtx.ext] using hγsub (List.mem_toFinset.mpr hx))
                subst hγ
                cases hvi with
                | absorb habs hlow =>
                    exact .absorb (fun hs => hlow (hshc.2.2 _ rfl) hD hwτ rfl hle hU hs)
                      (fun hal' hD hwτ hm' hle' _ hs => by
                        cases hm'
                        exact hlow hal' hD hwτ rfl (BC.LftLe.trans hle' hle) hU hs)
                | skip hi hlt hw hsk hwrap => exact .skip (.lower rfl hle hU hi) hlt hw hsk hwrap
                | adt hαv hd' hlenα' hlenτ₀ hcompat₀ hn₀ hη hηρ hf₀ hlen hi =>
                    exact .adt hαv hd' hlenα' hlenτ₀ hcompat₀ hn₀ hη
                      (fun _ hρ₁ l hl => by
                        cases hρ₁
                        exact BC.LftLe.trans hle (hηρ _ rfl l hl))
                      hf₀ hlen (fun k hk hk' => .lower rfl hle hU (hi k hk hk'))
                | adtView hαv hm₀ hd' hlenα' hlenτ₀ hcompat₀ hn₀ hf₀ hlen hi =>
                    cases hm₀
                    obtain rfl := hd.unique hd'
                    obtain rfl := Nat.lt_one_iff.mp (hone ▸ hn₀)
                    simp only [BC.TypeDecl.existsArgs, ← hγlen, List.length_nil,
                      List.replicate_zero] at hf₀
                    refine .adtView hαv rfl hd hlenα' hlenτ₀ hcompat₀ hn₀ ?_ hlen
                      (fun k hk hk' => .lower rfl hle hU (hi k hk hk'))
                    simp only [BC.TypeDecl.existsArgs, ← hγlen, List.length_nil,
                      List.replicate_zero]
                    exact hf₀)
              (fun {mv} hok hshc hv hvi => ?_)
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
            cases hvi with
            | absorb habs _ => exact habs hstep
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
                  hwk (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hok.view hD (hτwf hwk (hi k hk (by omega))) hΓ hsk)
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
                  hwk (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hok.view hD (hτwf hwk (hi k hk (by omega))) hΓ hsk)
        | fnPtr hnf hnf' hγ hΓ' hsrc htgt hlen hfresh hcl hΓ'' hδ hΓ''' hιlen hιlive hcl'
            hsat hargs hres _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-FnPtr holds in every mode (its premises are in `fnptr`).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.fnPtr hnf hnf' hγ hΓ' hsrc htgt hlen hfresh hcl hΓ'' hδ hΓ''' hιlen
                hιlive hcl' hsat hargs hres)
            obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hsrc
            obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes htgt
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | fnPtr hs₀ => exact .fnPtr rfl rfl (BC.ExtSubtype.trans_ext hs₀ hstep)
        | symbolicElim h₀ h₁ hne =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-Symbolic-Elim holds in every shared mode.
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.symbolicElim (D := D) (Δ := Δ.toBC) h₀ h₁ hmv.ne_fnptr)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | symbolicSubtype hi => exact .symbolicElim rfl rfl hi
        | symbolicSubtype h₀ h₁ hne hs _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.symbolicSubtype h₀ h₁ hne hs)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | symbolicSubtype hi =>
                exact .symbolicSubtype rfl rfl
                  (ihs' (Γwf₀ := Γwf) (Αwf₀ := Αwf) (allowDead₀ := allowDead) hok.1 hi
                    (by simp [Value.lit.sizeOf_spec]; omega) hwf (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (hok.view hD (.lit rfl) hΓ hs))
        | ifThenElse h₀ h₁ hs₀ hs₁ _ _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.ifThenElse h₀ h₁ hs₀ hs₁)
            subst h₀ h₁
            have hw0 := BC.Value.WellFormed.ifThenElse_iff.mp (hτwf hwf hv)
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | ifThenElseTrue hi hs =>
                exact .ifThenElseTrue rfl rfl
                  (ihs' hok.1 hi (by simp only [Value.ifThenElse.sizeOf_spec]; omega) hwf.1
                    (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (hok.view hD hw0.2.1 hΓ hs₀))
                  (PinB.snoc hD hw0.2.2 hs (hok.view hD hw0.2.2 hΓ hs₁))
            | ifThenElseFalse hs hi =>
                exact .ifThenElseFalse rfl rfl (PinB.snoc hD hw0.2.1 hs (hok.view hD hw0.2.1 hΓ hs₀))
                  (ihs' hok.1 hi (by simp only [Value.ifThenElse.sizeOf_spec]; omega) hwf.1
                    (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (hok.view hD hw0.2.2 hΓ hs₁))
        | sharedShrLoanLeft h₀ h₁ hm hs ih =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb => hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.sharedShrLoanLeft h₀ h₁ hm hs)
            subst h₀ h₁
            have hs' := hok.view hD (BC.Value.WellFormed.shrLoan_iff.mp (hτwf hwf hv)).1 hΓ
              (by rwa [ext_restrict] at hs)
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hok.1 hlt hw (hsk hshc) hstep hi)
            | shrLoan hβ hi =>
                exact .shrLoanLeft rfl
                  (ihs hok.1 (by simp only [Value.shrLoan.sizeOf_spec]; omega) hwf.2 (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) hs' hi)
            | shrLoanRight hα hi =>
                exact ih (ext_restrict Γ₀ _).symm hΓ hok hshc hi
        | sharedBot h₀ h₁ _ hcompat =>
            intro Γ mv _ _ _ hv
            subst h₀ h₁
            exact .bot rfl ((hv.toVT.toCompat hD hwf).compat hcompat)
        | sharedResLoan h₀ h₁ hm ha hb hnf hpc hc hf _ ihf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-Shared-ReservedLoan holds in every shared mode (its premises are strict).
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt hmv hD (hτwf hwf hv) hΓ (BC.ExtSubtype.sharedResLoan h₀ h₁ hmv ha hb hnf hpc hc hf)
            subst h₀ h₁
            rw [BC.ExtLftCtx.seal_ext] at hf
            have hss : ModeOk .sharedStrict .sharedStrict := ⟨Or.inl rfl, Or.inl rfl⟩
            have ha' := hΓ.lftLe ha
            have hb' := hΓ.lftLe hb
            have hw0 := BC.Value.WellFormed.resLoan_iff.mp (hτwf hwf hv)
            have hc' := hss.view hD hw0.2.2.2.1 hΓ hc
            have hf' := hss.view hD hw0.2.2.2.2.1 hΓ hf
            have hwt := BC.Value.WellFormedL.resLoan_iff.mp
              ((hstep.wellFormedL_iff hD (hv.toVT.closed hD hwf)).mp (hv.toVT.wellFormed hD hwf))
            have hkill : SharedSubtypeVTB D Δ U (Γ.kill _) .sharedStrict v _ →
                SharedSubtypeVTB D Δ U (Γ.kill _) .sharedStrict v _ := fun hk =>
              ihf (BC.ExtLftCtx.seal_ext Γ₀).symm (hΓ.trans (killSelf Γ _)) hss
                ShcOkB.strict (hk.mono_strictB hD (killLe hb') (hτwf hwf hk))
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv hd hpc₀ hc₀ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                have hst := hmv.strict_eq
                rw [hst] at hc₀
                refine .activatedResLoan rfl rfl (hd.leDead ha') (hpc₀.trans hpc) ?_
                  (ihs hmv (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hwf.2.2.1
                    (ShcOkB.child (fun _ _ => by simp [Value.sharedHiddenConstraints]) hshc) (mlStep hmv hb' hf') hi)
                rw [hst]
                exact BC.ExtSubtype.trans_ext hc₀ hc'
            | resLoanDeadRight hαv hβv hd _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .resLoanDeadRight rfl (hd.leDead ha') hwt.1 (hwt.1.symm.trans hwt.2.1)
                  (keyLoan hmv hb' hf' hkill hshc hi)
        | sharedResLoanActivate h₀ h₁ hm hdead hnf hpc hcf =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            -- ExtSubtype-Shared-ReservedLoan-Activate holds in every shared mode.
            refine liftLower hok.1 hshc hv (fun {mv} hmv hshc hv hvi => ?_)
            have hstep := viewAt (Α := ∅) hmv hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedResLoanActivate (D := D) (Δ := Δ.toBC) h₀ h₁ hmv hdead hnf hpc hcf)
            subst h₀ h₁
            cases hvi with
            | absorb habs _ => exact habs hstep
            | skip hi hlt hw hsk hwrap => exact hwrap (ihs hmv hlt hw (hsk hshc) hstep hi)
            | activatedResLoan hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact .activatedResLoanSkip rfl hi
            | resLoanDeadRight hαv hβv _ _ _ hi =>
                rw [BC.LftVar.monadLift_inj] at hαv hβv
                subst hαv hβv
                exact hi
        | @mutBorrowExists _ _ _ _ _ _ αn βn _ _ _ _ h₀ h₁ hm hge hnf hpc hc _ =>
            intro Γ mv hΓ hok hshc hv
            subst hΔx hΓx
            refine viaBase hok hshc hv
              (fun {ρi ρo} hmo hmx hle hU _ hvi hb => by
                /- A root Lower pushes down into every class but MutableBorrow-Exists: the
                   other classes have strict premises or pinned steps. -/
                have hwτ := hτwf hwf hv
                subst hmo h₀ h₁
                rw [hm] at hmx
                injection hmx with hρ
                have hρ' := hρ.symm
                subst hρ'
                cases hvi with
                | absorb habs hlow =>
                    exact hb hok hshc hv (.absorb (fun hs => hlow (hshc.2.2 _ rfl) hD hwτ rfl hle hU hs)
                      (fun hal' hD hwτ hm' hle' _ hs => by
                        cases hm'
                        exact hlow hal' hD hwτ rfl (BC.LftLe.trans hle' hle) hU hs))
                | skip hi hlt hw hsk hwrap =>
                    exact hb hok hshc hv (.skip (.lower rfl hle hU hi) hlt hw hsk hwrap)
                | mutBorrow hβ hα hp₀ hc₀ => exact hb hok hshc hv (.mutBorrow hβ hα hp₀ hc₀)
                | mutBorrowExists hβ hm₀ hγ hβ' hp₀ hc₀ hs₀ =>
                    /- The step is raised to `ρi` and composed below the Lower node, unless
                       `ρo` is strictly below the new lifetime `β'`. -/
                    rw [BC.LftVar.monadLift_inj] at hβ
                    subst hβ
                    cases hm₀
                    have hge' := hΓ.lftLe hge
                    by_cases hraise : ¬ LftLe Γ ρo βn ∨ LftLe Γ βn ρo
                    · have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp hwτ
                      rw [hm] at hc
                      have hc' := ((BC.ExtSubtype.shared_change_alpha
                        ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hc
                        (BC.LftSet.filterLe Γ αn ∅)).mono_ext hD hΓ hw0.2.2.1).relax_mode hD
                        ⟨rfl, rfl⟩ (crossRaise hΓ hle hraise) hw0.2.2.1
                      exact .lower rfl hle hU (.mutBorrowExists rfl rfl rfl hγ
                        (BC.LftLe.trans hge' hβ') hp₀ hc₀ (BC.ExtSubtype.trans_ext hs₀
                          (.mutBorrowExists rfl rfl rfl hge'
                            ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
                            hpc hc')))
                    · /- TODO(exadt-w1): MutableBorrow-Exists under a root Lower (view at `ρi`,
                         crossing `γ`), step in `shared-exists(ρo)` with `ρo` strictly below the
                         new lifetime `β'`: the content step is in `shared-exists(ρo)` and does
                         not raise to `cross(ρi, β')`, and the BC premise `&γ mut (τ''_p | τ''_c)
                         ≤ τ` does not lower from `ρi` to `ρo` when it crosses a lifetime in the
                         (ii) configuration. Needs the content steps of the BC premise absorbed
                         into the content view (lowered to `shared-exists(ρo)`). -/
                      sorry
                | cyclicMutBorrow hβ hα hp₀ hpin =>
                    exact hb hok hshc hv (.cyclicMutBorrow hβ hα hp₀ hpin)
                | cyclicMutBorrowExists hβ hm₀ hα hp₀ hpin =>
                    cases hm₀
                    exact hb hok hshc hv (.cyclicMutBorrowExists hβ rfl hα hp₀ (PinB.lower hle hU hpin))
                | deadMutBorrow hβ hα hp₀ hpin =>
                    exact hb hok hshc hv (.deadMutBorrow hβ hα hp₀ hpin)
                | deadMutBorrowExists hβ hm₀ hα hp₀ hpin =>
                    cases hm₀
                    exact hb hok hshc hv (.deadMutBorrowExists hβ rfl hα hp₀ (PinB.lower hle hU hpin))
                | cyclicResBorrow hβ hb₀ hmem hf hc₀ =>
                    exact hb hok hshc hv (.cyclicResBorrow hβ hb₀ hmem hf hc₀)
                | cyclicResBorrowExists hβ hm₀ hb₀ hmem hf hs =>
                    cases hm₀
                    exact hb hok hshc hv
                      (.cyclicResBorrowExists hβ rfl hb₀ hmem hf (PinB.lower hle hU hs)))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ (BC.ExtSubtype.mutBorrowExists h₀ h₁ hm hge hnf hpc hc)
            subst h₀ h₁
            have hge' := hΓ.lftLe hge
            subst hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            cases hvi with
            | absorb habs _ => exact habs hstep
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
                  (PinB.snoc hD (hτwf hwf hv) hpin hstep)
            | deadMutBorrowExists hβ hm₀ hα hp₀ hpin =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .deadMutBorrowExists rfl rfl hm₀ (BC.LftLe.trans hge' hα) (hp₀.trans hpc)
                  (PinB.snoc hD (hτwf hwf hv) hpin hstep)
            | cyclicResBorrowExists hβ hm₀ hb hmem hf hs =>
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                exact .cyclicResBorrowExists rfl rfl hm₀ (BC.LftLe.trans hge' hb) hmem (hf.trans hpc)
                  (PinB.snoc hD (hτwf hwf hv) hs hstep)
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
                    (Value.SatBelowMode.shc (Value.SatBelowMode.crossMutBorrow hmv hα hshc.1))) hstep
            | @cyclicMutBorrow _ _ α _ τ_p_0 _ _ _ _ τ_c _ _ hβ hα hp₀ hpin =>
                /- SharedSubtype-CyclicMutableBorrow-Exists: the pinned current view (in
                   `shared-strict`) is lifted under `&α^? mut (τ_(p,0) | ·)` by
                   ExtSubtype-MutableBorrow-Exists, its steps binding `α^?` being rebound
                   (`Pin.mutBorrowExists_lift_strict`), then followed by the step to the type of
                   the view and the step itself. -/
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)
                rw [hok.1.strict_eq] at hp₀ hpin
                have hcp := hp₀.wf_compat hD hw0.2.1
                have hlift := Pin.mutBorrowExists_lift_strict hD (α := α) (τ_p := τ_p_0)
                  (M := PinB.StepMode U (.ext Γ.toLftCtx) mv) (by rw [hmv]; exact Or.inl rfl)
                  (hpin.wf_bwd hD hw0.2.2.1) hpin
                exact .cyclicMutBorrowExists rfl rfl hmv (BC.LftLe.trans hge' hα)
                  (hcp.symm.trans hpc) (PinB.snoc hD (BC.Value.WellFormed.mutBorrow_iff.mpr
                    ⟨hcp.symm.trans hw0.1, hp₀.wf_fwd hD hw0.2.1, hw0.2.2.1,
                      by rw [BC.LftVar.monadLift_eq_ofOpt]; exact BC.LftVar.LC_ofOpt [] α⟩) hlift
                    (BC.ExtSubtype.trans_ext (BC.ExtSubtype.mutBorrowExists rfl rfl hmv hα
                      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
                      hcp.symm (BC.ExtSubtype.refl_ext _)) hstep))
            | @deadMutBorrow α _ τ_p_0 _ _ _ _ _ _ _ hβ hα hp₀ hpin =>
                -- as for SharedSubtype-CyclicMutableBorrow
                rw [BC.LftVar.monadLift_inj] at hβ
                subst hβ
                have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hwf hv)
                rw [hok.1.strict_eq] at hp₀ hpin
                have hcp := hp₀.wf_compat hD hw0.2.1
                have hlift := Pin.mutBorrowExists_lift_strict hD (α := α) (τ_p := τ_p_0)
                  (M := PinB.StepMode U (.ext Γ.toLftCtx) mv) (by rw [hmv]; exact Or.inl rfl)
                  (hpin.wf_bwd hD hw0.2.2.1) hpin
                exact .deadMutBorrowExists rfl rfl hmv (BC.LftLe.trans hge' hα)
                  (hcp.symm.trans hpc) (PinB.snoc hD (BC.Value.WellFormed.mutBorrow_iff.mpr
                    ⟨hcp.symm.trans hw0.1, hp₀.wf_fwd hD hw0.2.1, hw0.2.2.1,
                      by rw [BC.LftVar.monadLift_eq_ofOpt]; exact BC.LftVar.LC_ofOpt [] α⟩) hlift
                    (BC.ExtSubtype.trans_ext (BC.ExtSubtype.mutBorrowExists rfl rfl hmv hα
                      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
                      hcp.symm (BC.ExtSubtype.refl_ext _)) hstep))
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
                  (PinB.of_ext (BC.ExtSubtype.trans_ext (mbStep hok.1 hb hf hc₀) hstep))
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
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb =>
                hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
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
              ((hstep.wellFormedL_iff hD (hv.toVT.closed hD hwf)).mp (hv.toVT.wellFormed hD hwf))
            cases hvi with
            | absorb habs _ => exact habs hstep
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
            refine viaBase hok hshc hv
              (fun {ρi _} hmo hmx hle hU _ hvi hb => by
                have hwτ := hτwf hwf hv
                subst hmo h₀ h₁
                rw [hm] at hmx
                cases hmx
                cases hvi with
                | absorb habs hlow =>
                    exact hb hok hshc hv (.absorb (fun hs => hlow (hshc.2.2 _ rfl) hD hwτ rfl hle hU hs)
                      (fun hal' hD hwτ hm' hle' _ hs => by
                        cases hm'
                        exact hlow hal' hD hwτ rfl (BC.LftLe.trans hle' hle) hU hs))
                | skip hi hlt hw hsk hwrap =>
                    exact hb hok hshc hv (.skip (.lower rfl hle hU hi) hlt hw hsk hwrap)
                | adt hαv hd' hlenα' hlenτ₀ hcompat₀ hn₀ hη hηρ hf₀ hlen hi =>
                    exact hb hok hshc hv (.adt hαv hd' hlenα' hlenτ₀ hcompat₀ hn₀ hη
                      (fun _ hρ₁ l hl => by
                        cases hρ₁
                        exact BC.LftLe.trans hle (hηρ _ rfl l hl))
                      hf₀ hlen (fun k hk hk' => .lower rfl hle hU (hi k hk hk')))
                | @adtView _ _ T_d' n _ _ _ αs' _ τf vs ηs _ hαv hm₀ hd' _ hlenτ₀ hcompat₀ hn₀
                    hf₀ hlen hi =>
                    /- SharedSubtype-Adt-View at `ρi` under the root Lower, then
                       ExtSubtype-Shared-Adt-Struct-View at `ρ`: each field view is lowered to
                       `ρ` and composed with the lowering of its existential arguments from
                       `ρi` to `ρ` (shared covariance, `fieldTypes_lowerExists`). -/
                    rw [BC.LftVar.map_ofOpt_inj] at hαv
                    subst hαv
                    cases hm₀
                    obtain rfl := hd.unique hd'
                    obtain rfl := Nat.lt_one_iff.mp (hone ▸ hn₀)
                    subst hf₀ hf
                    have hτswf : ∀ w ∈ τs, w.WellFormed D Δ.toBC :=
                      (BC.Value.WellFormed.adt_iff.mp hwτ).2.1
                    have hηρ' : ∀ l (hl : l < (T_d.existsArgs 0 ρi).length),
                        LftGe Γ.toLftCtx (T_d.existsArgs 0 ρi)[l] ρ := by
                      intro l hl
                      simp only [BC.TypeDecl.existsArgs, List.getElem_replicate]
                      exact hle
                    have hlenτf : (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρi)).length =
                        (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length := by
                      simp only [BC.TypeDecl.fieldTypes, List.length_map]
                    refine .cons rfl rfl hlenτ₀ hcompat₀ (hlen.trans hlenτf) fun k hk => ?_
                    have hlow := BC.TypeDecl.fieldTypes_lowerExists (n := 0) (αs := αs) hD hd
                      hηρ' (by simp [BC.TypeDecl.existsArgs]) hlenτv.symm hτswf (BC.LftLe.refl rfl) k
                      (by omega)
                    have hwk := Values.WellFormed.get hwf.2.1 k hk
                    exact ihs' (Or.inr ⟨_, rfl⟩) (.lower rfl hle hU (hi k hk (by omega)))
                      (by
                        have := Values.getElem_sizeOf_lt _ k hk
                        simp only [Value.adt.sizeOf_spec]
                        omega)
                      hwk (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk))
                      hlow)
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view (Α := ∅) hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedAdtStructView (D := D) (Δ := Δ.toBC) h₀ h₁ hm hd hone hlenα
                hlenτv hnfα hnfτ hnfρ hf)
            subst h₀ h₁ hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            cases hvi with
            | absorb habs _ => exact habs hstep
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
                  hwk (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) hlow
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
            refine viaBase hok hshc hv
              (fun hm _ hle hU _ hvi hb =>
                hb hok hshc hv (VTIB0.push hD (hτwf hwf hv) (by subst_vars; trivial) hm hle hU (hshc.2.2 _ hm) hvi))
              (fun {mv} hok hshc hv hvi => ?_)
            have hstep := hok.view hD (hτwf hwf hv) hΓ
              (BC.ExtSubtype.sharedConsAdtView h₀ h₁ hm hd hnc hlenα hlenτ hcompat hnfα hnfτ hnfρ
                hf hlenυ hsplit hlenΓ hs)
            subst h₀ h₁ hm
            have hmv := (hok.2.resolve_right (fun h => by cases h)).symm
            cases hvi with
            | absorb habs _ => exact habs hstep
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
                  (ShcOkB.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc (avlAdtGet k hk)) (hok.view hD (hτwf (Values.WellFormed.get hwf.2.1 k hk) (hi k hk)) hΓ hsk)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf h' (BC.Ctx.Le.refl _) ⟨hm, Or.inl rfl⟩
    ⟨hsat, fun _ _ => hsatU, hal⟩ h

/-- **Composition of a bounded view with a BC step** (`SharedSubtypeVTB.trans_or`) for a value
    whose lifetimes are live while the view is in a `shared-exists` mode. -/
theorem SharedSubtypeVTB.trans {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Αwf Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hm : m.IsShared)
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (hsatU : Value.SatBelowModes Γ ∅ U v)
    (hal : ∀ ρ, m = .sharedExists ρ → Value.AllValidLifetimes Γ v)
    (h : SharedSubtypeVTB D Δ U Γ m v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ τ') :
    SharedSubtypeVTB D Δ U Γ m v τ' :=
  SharedSubtypeVTB.trans_or hm hD hwf hsat hsatU (fun ρ hρ => Or.inl (hal ρ hρ)) h h'

/-- The hidden constraints recorded below a dead mode hold: their shorter lifetimes are below
    the mode, hence dead. -/
theorem Value.SatBelowMode.of_dead {Γ : LftCtx} {H : Finset Lifetime} {ρ : Option Lifetime}
    {v : Value} (hρ : LftDead Γ ρ) : Value.SatBelowMode Γ H (.sharedExists ρ) v := by
  intro r hr lam _ hlam c hc
  cases hr
  obtain ⟨ρ', hm, hle, -⟩ := Value.sharedHiddenConstraints_witness v _ c hc
  cases hm
  exact .deadLe ((hρ.leDead hlam).leDead hle)

/-- The hidden constraints recorded below the modes bounded by a list containing `∅` hold. -/
theorem Value.SatBelowModes.of_none {Γ : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} (hnone : none ∈ U) :
    Value.SatBelowModes Γ H U v :=
  fun _ hρ _ => Value.SatBelowMode.of_dead (BC.LftDead.empty.leDead (hρ none hnone))
