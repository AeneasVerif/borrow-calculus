/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.SharedViewSubst — the bounded shared views of the
  simulation invariant along a lifetime substitution (Lean-only).

  `SharedSubtypeVTB.substTight`: a bounded shared view `v ⊑ τ` in `Γ₀` is renamed along a
  substitution `σ` compatible with `Γ₀` (`LftSubstCompat σ Γ₀`: `σ` only identifies equivalent
  lifetimes) into every context equivalent to the tight image `σ(Γ₀)`. The extended subtyping
  premises and the bounded pinned relations are transported by the hypotheses
  `ExtSubstTransport` and `PinBSubstTransport`, which the callers discharge for their kind of
  substitution (an injective renaming, or the collapse of Reorg-CollapseLifetimes). A compatible
  substitution preserves and reflects the orderings, so the modes reached by crossing a mutable
  borrow or a reserved loan (`cross`) and the killed contexts commute with it. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExtSubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.HasTypeSubst
public import BorrowCheck.LLBCA.Proofs.Typing.PinCollapse
public import BorrowCheck.LLBCA.Proofs.Typing.PinRebind

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

variable {D : BC.DeclCtx}

/-- Lean-only: extended subtyping in `ext(Γ₀)` at the empty enclosing set is transported along
    `σ` into the tight image of every context compatible with `σ`. Proof-only. -/
def ExtSubstTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (σ : Lifetime → Lifetime) : Prop :=
  ∀ {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀) {m : BC.ExtSubtypeMode} {τ τ' : BC.Value},
    BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m τ τ' →
    BC.ExtSubtype D Δ.toBC (.ext (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc))) ∅
      (m.substLifetimes σ) (τ.substLifetimes σ) (τ'.substLifetimes σ)

/-- Lean-only: a bounded pinned relation over `ext(Γ₀)` in a shared mode, towards a well-formed
    type, is transported along `σ` into the tight image of every context compatible with `σ`.
    Proof-only. -/
def PinBSubstTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (σ : Lifetime → Lifetime) : Prop :=
  ∀ {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀) {U : List (Option Lifetime)}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}, m.IsShared → BC.Value.WellFormed D Δ.toBC b →
    PinB U D Δ (.ext Γ₀) ∅ m a b →
    PinB (U.map (Option.map σ)) D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc))) ∅
      (m.substLifetimes σ) (a.substLifetimes σ) (b.substLifetimes σ)

namespace SubstTight

variable {σ : Lifetime → Lifetime}

/-- An ordering of `Γ₀` holds, renamed, in a context equivalent to `σ(Γ₀)`. -/
theorem lftLe {Γ₀ Γ₁ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    {a b : Option Lifetime} (h : LftLe Γ₀ a b) : LftLe Γ₁ (a.map σ) (b.map σ) :=
  hle.lftLe (BC.LftLe.substLifetimesTight σ (hc := hc) h)

/-- A dead lifetime of `Γ₀` is, renamed, dead in a context equivalent to `σ(Γ₀)`. -/
theorem lftDead {Γ₀ Γ₁ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    {a : Option Lifetime} (h : LftDead Γ₀ a) : LftDead Γ₁ (a.map σ) :=
  hle.lftDead (BC.LftDead.substLifetimesTight σ (hc := hc) h)

/-- A renamed ordering in a context equivalent to `σ(Γ₀)` holds in `Γ₀`. -/
theorem lftLe_inv {Γ₀ Γ₁ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    {a b : Option Lifetime} (h : LftLe Γ₁ (a.map σ) (b.map σ)) : LftLe Γ₀ a b :=
  BC.LftLe.substLifetimesTight_inv_opt (hc := hc) (hge.lftLe h)

/-- `cross` commutes with `σ`, into a context equivalent to `σ(Γ₀)`. -/
theorem cross_eq {Γ₀ Γ₁ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    (m : BC.ExtSubtypeMode) (β : Option Lifetime) :
    (BC.ExtSubtypeMode.cross Γ₀ m β).substLifetimes σ =
      BC.ExtSubtypeMode.cross Γ₁ (m.substLifetimes σ) (β.map σ) := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ =>
      simp only [BC.ExtSubtypeMode.cross, BC.ExtSubtypeMode.substLifetimes]
      by_cases h₁ : LftLe Γ₀ ρ β
      · rw [if_pos h₁, if_pos (lftLe hc hle h₁)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (lftLe_inv hc hge h))]
        by_cases h₂ : LftLe Γ₀ β ρ
        · rw [if_pos h₂, if_pos (lftLe hc hle h₂)]
        · rw [if_neg h₂, if_neg (fun h => h₂ (lftLe_inv hc hge h))]

/-- Extended subtyping in `ext(Γ₀)`, renamed into a context equivalent to `σ(Γ₀)`. -/
theorem ext {Δ : TyVarCtx} (hX : ExtSubstTransport D Δ σ) {Γ₀ Γ₁ : BC.LftCtx}
    (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m τ τ') :
    BC.ExtSubtype D Δ.toBC (.ext Γ₁) ∅ (m.substLifetimes σ) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  BC.ExtSubtype.equiv_ext hle hge (hX hc h)

end SubstTight

/-- A bounded pinned relation over `ext(Γ₀)` holds over `ext(Γ₁)` for mutually weakening
    contexts: they entail the same orderings, so the mode conditions of the steps agree, and the
    steps transport by `BC.ExtSubtype.equiv_all`. -/
theorem PinB.ext_equiv {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ₀ Γ₁ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (hle : BC.Ctx.Le Γ₀ Γ₁) (hge : BC.Ctx.Le Γ₁ Γ₀)
    (h : PinB U D Δ (.ext Γ₀) ∅ m a b) : PinB U D Δ (.ext Γ₁) ∅ m a b := by
  have hE : (BC.ExtLftCtx.ext Γ₀).Equiv (.ext Γ₁) := ⟨hle, hge, rfl, subset_rfl⟩
  obtain ⟨fs, κs, hA, hc⟩ := h
  refine ⟨fs, κs, hA.equiv hE, ?_⟩
  have hfs := hA.toCtx
  clear hA
  induction hc with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hX⟩ := hs
    refine ih.tail ⟨X, m', ?_, ?_⟩
    · rcases hm with hm | ⟨ρ, μ, h1, h2, h3, h4⟩
      · exact Or.inl hm
      · exact Or.inr ⟨ρ, μ, h1, h2, hle.lftLe h3, fun u hu => hle.lftLe (h4 u hu)⟩
    · refine BC.ExtSubtype.equiv_all.1 hX _ ?_
      refine BC.ExtLftCtx.Equiv.withExists ?_ _
      refine BC.ExtLftCtx.Equiv.extendC (BC.ExtLftCtx.Equiv.extend hE ?_ []) _
      intro f hf hl
      exact hfs.2.2.1 f hf (by
        simp only [BC.ExtLftCtx.lifetimes, BC.LftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl hl)))

namespace SubstTight

variable {σ : Lifetime → Lifetime}

/-- Renaming an optional lifetime of a BC type. -/
theorem optLft_rename (β : Option Lifetime) :
    Option.map (BC.LftVar.rename σ) (β : Option BC.LftVar) =
      ((β.map σ : Option Lifetime) : Option BC.LftVar) := by
  rcases β with _ | b
  · rfl
  · rfl

/-- The strict mode of a shared mode is shared. -/
theorem strict_isShared {m : BC.ExtSubtypeMode} (hsh : m.IsShared) : m.strict.IsShared := by
  rw [hsh.strict_eq]
  exact Or.inl rfl

/-- A pinned relation is a bounded pinned relation with no bound. -/
theorem toPinB_nil {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (h : Pin D Δ Γ Α m a b) : PinB [] D Δ Γ Α m a b :=
  Pin.AliasRel.mapMode (Pin.iff.1 h) fun _ m' _ _ hm hX => ⟨m', by
    rcases hm with hm | ⟨ρ, μ, h1, h2, h3⟩
    case inl => exact Or.inl hm
    case inr => exact Or.inr ⟨ρ, μ, h1, h2, h3, fun u hu => absurd hu List.not_mem_nil⟩, hX⟩

/-- A bounded pinned relation over `ext(Γ₀)`, renamed into a context equivalent to `σ(Γ₀)`. -/
theorem pinB {Δ : TyVarCtx} (hP : PinBSubstTransport D Δ σ) {Γ₀ Γ₁ : BC.LftCtx}
    (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {a b : BC.Value} (hsh : m.IsShared)
    (hwb : BC.Value.WellFormed D Δ.toBC b) (h : PinB U D Δ (.ext Γ₀) ∅ m a b) :
    PinB (U.map (Option.map σ)) D Δ (.ext Γ₁) ∅ (m.substLifetimes σ) (a.substLifetimes σ)
      (b.substLifetimes σ) :=
  PinB.ext_equiv hle hge (hP hc hsh hwb h)

/-- A pinned relation over `ext(Γ₀)`, renamed into a context equivalent to `σ(Γ₀)`. -/
theorem pin {Δ : TyVarCtx} (hP : PinBSubstTransport D Δ σ) {Γ₀ Γ₁ : BC.LftCtx}
    (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (hsh : m.IsShared)
    (hwb : BC.Value.WellFormed D Δ.toBC b) (h : Pin D Δ (.ext Γ₀) ∅ m a b) :
    Pin D Δ (.ext Γ₁) ∅ (m.substLifetimes σ) (a.substLifetimes σ) (b.substLifetimes σ) :=
  (pinB hP hc hle hge hsh hwb (toPinB_nil h)).toPin

/-- Compatibility of a value with a type, renamed. -/
theorem compatType {v : Value} {τ : BC.Value} (h : CompatType D v τ) :
    CompatType D (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := SubstHT.ToBC.substLifetimes σ (v := v) rfl
  simpa only [CompatType, he] using BC.Compat.substLifetimes σ h

/-- The bounds of a bounded view, renamed. -/
theorem bounds {Γ₀ Γ₁ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    {U : List (Option Lifetime)} {ρ : Option Lifetime} (h : ∀ u ∈ U, LftLe Γ₀ ρ u) :
    ∀ u ∈ U.map (Option.map σ), LftLe Γ₁ (ρ.map σ) u := by
  intro u hu
  obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
  exact lftLe hc hle (h u₀ hu₀)

/-- The killed contexts commute with `σ`, up to equivalence. -/
theorem kill_le {Γ₀ : LftCtx} {Γ₁ : LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    (α : Option Lifetime) (hck : LftSubstCompat σ (Γ₀.kill α)) :
    BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ₀.kill α) (hc := hck))
      (Γ₁.kill (α.map σ)) := by
  have he : BC.LftCtx.substLifetimesTight σ (Γ₀.kill α) (hc := hck) =
      (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)).kill (α.map σ) := by
    have h₁ := BC.LftCtx.substLifetimesTight_kill σ Γ₀.toLftCtx (hc := hc) α
    rw [← h₁]
    congr 1
    exact LftCtx.kill_toLftCtx Γ₀ α
  rw [he, LftCtx.kill_toLftCtx]
  exact hle.kill _

/-- The killed contexts commute with `σ`, up to equivalence (converse). -/
theorem kill_ge {Γ₀ : LftCtx} {Γ₁ : LftCtx} (hc : LftSubstCompat σ Γ₀)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    (α : Option Lifetime) (hck : LftSubstCompat σ (Γ₀.kill α)) :
    BC.Ctx.Le (Γ₁.kill (α.map σ))
      (BC.LftCtx.substLifetimesTight σ (Γ₀.kill α) (hc := hck)) := by
  have he : BC.LftCtx.substLifetimesTight σ (Γ₀.kill α) (hc := hck) =
      (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)).kill (α.map σ) := by
    have h₁ := BC.LftCtx.substLifetimesTight_kill σ Γ₀.toLftCtx (hc := hc) α
    rw [← h₁]
    congr 1
    exact LftCtx.kill_toLftCtx Γ₀ α
  rw [he, LftCtx.kill_toLftCtx]
  exact hge.kill _

/-- The compatibility of `σ` with a killed context. -/
theorem compat_kill {Γ₀ : LftCtx} (hc : LftSubstCompat σ Γ₀) (α : Option Lifetime) :
    LftSubstCompat σ (Γ₀.kill α) := by
  rw [LftCtx.kill_toLftCtx]
  exact LftSubstCompat.kill (hc := hc) α

end SubstTight

open SubstTight in
/-- **A bounded shared view renamed along a compatible substitution**: `v ⊑ τ` in `Γ₀`, in a
    shared mode `m`, gives `σ(v) ⊑ σ(τ)` in `σ(m)`, bounded by `σ(U)`, in every context
    equivalent to `σ(Γ₀)`, given the transports of the extended subtyping premises (`hX`) and of
    the bounded pinned relations (`hP`). -/
theorem SharedSubtypeVTB.substTight {Δ : TyVarCtx} (hD : D.WellFormed) {σ : Lifetime → Lifetime}
    (hX : ExtSubstTransport D Δ σ) (hP : PinBSubstTransport D Δ σ)
    {U : List (Option Lifetime)} {Γ₀ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVTB D Δ U Γ₀ m v τ) (hc : LftSubstCompat σ Γ₀)
    {Γ₁ : LftCtx}
    (hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) Γ₁)
    (hge : BC.Ctx.Le Γ₁ (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)))
    (hsh : m.IsShared) (hw : BC.Value.WellFormed D Δ.toBC τ) :
    SharedSubtypeVTB D Δ (U.map (Option.map σ)) Γ₁ (m.substLifetimes σ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h generalizing Γ₁ with
  | lit hv hτ hs =>
      subst hv hτ
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes] at hs'
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .lit rfl rfl hs'
  | var hv hτ hcontains =>
      subst hv hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .var rfl rfl hcontains
  | mutBorrow hv hτ hα hp _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.mutBorrow_iff] at hw
      have hp' := ext hX hc hle hge hp
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hp'
      have hcv' := ih hc hle hge (strict_isShared hsh) hw.2.2.1
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hcv'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .mutBorrow rfl rfl (lftLe hc hle hα) hp' hcv'
  | mutBorrowExists hv hτ hm hγ hβ hcmp _ hs ih =>
      subst hv hτ hm
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.mutBorrow_iff.mp hwsrc).2.2.1
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      have hcontent' := ih hc hle hge
        ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hwc
      rw [cross_eq hc hle hge] at hcontent'
      simp only [List.map_cons, Option.map_some] at hcontent'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .mutBorrowExists rfl rfl rfl (lftLe hc hle hγ) (lftLe hc hle hβ)
        (BC.Compat.substLifetimes σ hcmp) hcontent' hs'
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      subst hv hτ
      rw [BC.Value.WellFormed.mutBorrow_iff] at hw
      have hp' := ext hX hc hle hge hpromise
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hp'
      have hcur' := pin hP hc hle hge (strict_isShared hsh) hw.2.2.1 hcurrent
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hcur'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .cyclicMutBorrow rfl rfl (lftLe hc hle hα) hp' hcur'
  | cyclicMutBorrowExists hv hτ hm hα hcmp hcurrent =>
      subst hv hτ hm
      have hcur' := pinB hP hc hle hge hsh hw hcurrent
      simp only [BC.Value.substLifetimes, optLft_rename] at hcur'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .cyclicMutBorrowExists rfl rfl rfl (lftLe hc hle hα)
        (BC.Compat.substLifetimes σ hcmp) hcur'
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      subst hv hτ
      rw [BC.Value.WellFormed.mutBorrow_iff] at hw
      have hp' := ext hX hc hle hge hpromise
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hp'
      have hcur' := pin hP hc hle hge (strict_isShared hsh) hw.2.2.1 hcurrent
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hcur'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .deadMutBorrow rfl rfl (lftLe hc hle hα) hp' hcur'
  | deadMutBorrowExists hv hτ hm hα hcmp hcurrent =>
      subst hv hτ hm
      have hcur' := pinB hP hc hle hge hsh hw hcurrent
      simp only [BC.Value.substLifetimes, optLft_rename] at hcur'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .deadMutBorrowExists rfl rfl rfl (lftLe hc hle hα)
        (BC.Compat.substLifetimes σ hcmp) hcur'
  | shrBorrow hv hτ hα hshared =>
      subst hv hτ
      have hs' := ext hX hc hle hge hshared
      simp only [BC.Value.substLifetimes, optLft_rename, Option.map_some] at hs'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .shrBorrow rfl rfl (lftLe hc hle hα) hs'
  | deadShrBorrow hv hτ hα hshared =>
      subst hv hτ
      have hs' := ext hX hc hle hge hshared
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .deadShrBorrow rfl rfl (lftLe hc hle hα) hs'
  | mutLoan hv hα hmem hshared =>
      subst hv
      have hs' := ext hX hc hle hge hshared
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .mutLoan rfl (lftLe hc hle hα) (List.mem_map_of_mem hmem) hs'
  | mutLoanExists hv hm hα hmem hshared =>
      subst hv hm
      have hs' := ext hX hc hle hge hshared
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .mutLoanExists rfl rfl (lftLe hc hle hα) (List.mem_map_of_mem hmem) hs'
  | virtualMutLoan hv hα hmem hshared =>
      subst hv
      have hs' := ext hX hc hle hge hshared
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl (lftLe hc hle hα) (List.mem_map_of_mem hmem) hs'
  | virtualMutLoanExists hv hm hα hmem hshared =>
      subst hv hm
      have hs' := ext hX hc hle hge hshared
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .virtualMutLoanExists rfl rfl (lftLe hc hle hα) (List.mem_map_of_mem hmem) hs'
  | cyclicMutLoan hv hmem hshared =>
      subst hv
      have hs' := pin hP hc hle hge hsh hw hshared
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl (List.mem_map_of_mem hmem) hs'
  | fakeMutLoan hv hτ hα _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.mutLoan_iff] at hw
      have hi' := ih hc hle hge (strict_isShared hsh) hw.1
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hi'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .fakeMutLoan rfl rfl (lftLe hc hle hα) hi'
  | fakeMutLoanExists hv hτ hm hα _ ih =>
      subst hv hτ hm
      rw [BC.Value.WellFormed.mutLoan_iff] at hw
      have hi' := ih hc hle hge (Or.inl rfl) hw.1
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .fakeMutLoanExists rfl rfl rfl (lftLe hc hle hα) hi'
  | virtualMutLoanSkip hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .virtualMutLoanSkip rfl (ih hc hle hge hsh hw)
  | fakeMutLoanSkip hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .fakeMutLoanSkip rfl (ih hc hle hge hsh hw)
  | shrLoan hv hτ _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.shrLoan_iff] at hw
      have hi' := ih hc hle hge hsh hw.1
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .shrLoan rfl rfl hi'
  | resBorrow hv ha hb hmem hf hs =>
      subst hv
      have hf' := ext hX hc hle hge hf
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hf'
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .resBorrow rfl (lftLe hc hle ha) (lftLe hc hle hb) (List.mem_map_of_mem hmem) hf' hs'
  | resBorrowExists hv hm ha hb hmem hf hs =>
      subst hv hm
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .resBorrowExists rfl rfl (lftLe hc hle ha) (lftLe hc hle hb)
        (List.mem_map_of_mem hmem) (BC.Compat.substLifetimes σ hf) hs'
  | cyclicResBorrow hv ht hb hmem hf hcur =>
      subst hv ht
      have hf' := ext hX hc hle hge hf
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hf'
      have hcur' := ext hX hc hle hge hcur
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hcur'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .cyclicResBorrow rfl rfl (lftLe hc hle hb) (List.mem_map_of_mem hmem) hf' hcur'
  | cyclicResBorrowExists hv ht hm hb hmem hf hcur =>
      subst hv ht hm
      have hcur' := pinB hP hc hle hge hsh hw hcur
      simp only [BC.Value.substLifetimes, optLft_rename, Option.map_some] at hcur'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .cyclicResBorrowExists rfl rfl rfl (lftLe hc hle hb) (List.mem_map_of_mem hmem)
        (BC.Compat.substLifetimes σ hf) hcur'
  | activatedResBorrow hv ht _ ih =>
      subst hv ht
      rw [BC.Value.WellFormed.resBorrow_iff] at hw
      have hi' := ih hc hle hge hsh (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩)
      simp only [BC.Value.substLifetimes, optLft_rename] at hi'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .activatedResBorrow rfl rfl hi'
  | activatedResBorrowSkip hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .activatedResBorrowSkip rfl (ih hc hle hge hsh hw)
  | resBorrowRight hτ _ ih =>
      subst hτ
      rw [BC.Value.WellFormed.resBorrow_iff] at hw
      have hi' := ih hc hle hge hsh (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩)
      simp only [BC.Value.substLifetimes, optLft_rename] at hi'
      simp only [BC.Value.substLifetimes, optLft_rename]
      exact .resBorrowRight rfl hi'
  | resLoan hv ha hb hp _ hmem hs ih =>
      subst hv
      have hrl := BC.Value.WellFormed.resLoan_iff.mp (hs.wf_bwd hD hw)
      have hi' := ih hc hle hge (strict_isShared hsh) hrl.2.2.2.1
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hi'
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .resLoan rfl (lftLe hc hle ha) (lftLe hc hle hb) (BC.Compat.substLifetimes σ hp) hi'
        (List.mem_map_of_mem hmem) hs'
  | resLoanExists hv hm hμ hμU ha hb hp _ hmem hs ih =>
      subst hv hm
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.resLoan_iff.mp hwsrc).2.2.2.1
      have hcontent' := ih hc hle hge
        ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hwc
      rw [cross_eq hc hle hge] at hcontent'
      simp only [List.map_cons, Option.map_some] at hcontent'
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .resLoanExists rfl rfl (lftLe hc hle hμ) (bounds hc hle hμU) (lftLe hc hle ha)
        (lftLe hc hle hb) (BC.Compat.substLifetimes σ hp) hcontent' (List.mem_map_of_mem hmem) hs'
  | cyclicResLoan hv hb hmem hs =>
      subst hv
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .cyclicResLoan rfl (lftLe hc hle hb) (List.mem_map_of_mem hmem) hs'
  | cyclicResLoanExists hv hm hb hmem hs =>
      subst hv hm
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [Value.substLifetimes]
      exact .cyclicResLoanExists rfl rfl (lftLe hc hle hb) (List.mem_map_of_mem hmem) hs'
  | activatedResLoan hv ht hd hp hcs _ ih =>
      subst hv ht
      rw [BC.Value.WellFormed.resLoan_iff] at hw
      have hcs' := ext hX hc hle hge hcs
      rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hcs'
      have hi' := ih hc hle hge hsh
        (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
      simp only [BC.Value.substLifetimes, optLft_rename] at hi'
      simp only [Value.substLifetimes, BC.Value.substLifetimes, optLft_rename]
      exact .activatedResLoan rfl rfl (lftDead hc hle hd) (BC.Compat.substLifetimes σ hp) hcs'
        hi'
  | activatedResLoanSkip hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .activatedResLoanSkip rfl (ih hc hle hge hsh hw)
  | ghost hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .ghost rfl (ih hc hle hge hsh hw)
  | resLoanDeadRight hτ hdead hpc hcf _ ih =>
      subst hτ
      rw [BC.Value.WellFormed.resLoan_iff] at hw
      have hi' := ih hc hle hge hsh
        (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
      simp only [BC.Value.substLifetimes, optLft_rename] at hi'
      simp only [BC.Value.substLifetimes, optLft_rename]
      exact .resLoanDeadRight rfl (lftDead hc hle hdead) (BC.Compat.substLifetimes σ hpc)
        (BC.Compat.substLifetimes σ hcf) hi'
  | box hv hτ _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.box_iff] at hw
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .box rfl rfl (ih hc hle hge hsh hw)
  | tuple hv hτ hlen _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.tuple_iff] at hw
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      refine .tuple rfl rfl (by simp only [List.length_map, hlen]) (fun i hi => ?_)
      have hi₀ := hi
      rw [List.length_map] at hi₀
      simp only [List.getElem_map]
      exact ih i hi₀ hc hle hge hsh (hw _ (List.getElem_mem _))
  | fnPtr hv hτ hs =>
      subst hv hτ
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes] at hs'
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .fnPtr rfl rfl hs'
  | @botBot _ _ _ _ _ v_inner _ _ hv hτ hcompat =>
      subst hv hτ
      cases v_inner with
      | none =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hcompat)
      | some w =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hcompat)
  | botEnter hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .botEnter rfl (ih hc hle hge hsh hw)
  | bot hτ hcompat =>
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .bot rfl (compatType hcompat)
  | shrLoanLeft hv _ ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .shrLoanLeft rfl (ih hc hle hge hsh hw)
  | @mutLoanRight _ Γ₀ _ _ _ α _ hτ _ ih =>
      subst hτ
      rw [BC.Value.WellFormed.mutLoan_iff] at hw
      have hck := compat_kill hc α
      have hi' := ih hck (kill_le hc hle α hck) (kill_ge hc hge α hck) (Or.inl rfl) hw.1
      simp only [BC.Value.substLifetimes, optLft_rename]
      exact .mutLoanRight rfl hi'
  | shrLoanRight hτ _ ih =>
      subst hτ
      rw [BC.Value.WellFormed.shrLoan_iff] at hw
      simp only [BC.Value.substLifetimes, optLft_rename]
      exact .shrLoanRight rfl (ih hc hle hge hsh hw.1)
  | mutLoanRightExists hτ hm _ hs ih =>
      subst hτ hm
      have hi' := ih hc hle hge hsh (hs.wf_bwd hD hw)
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [BC.Value.substLifetimes, optLft_rename]
      exact .mutLoanRightExists rfl rfl hi' hs'
  | resBorrowRightExists hτ hm _ hs ih =>
      subst hτ hm
      have hi' := ih hc hle hge hsh (hs.wf_bwd hD hw)
      have hs' := ext hX hc hle hge hs
      simp only [BC.Value.substLifetimes, optLft_rename] at hs'
      simp only [BC.Value.substLifetimes, optLft_rename]
      exact .resBorrowRightExists rfl rfl hi' hs'
  | lower hm hle' hU _ ih =>
      subst hm
      exact .lower rfl (lftLe hc hle hle') (bounds hc hle hU)
        (ih hc hle hge (BC.ExtSubtypeMode.isShared_sharedExists _) hw)
  | @adt _ _ m₀ _ _ _ _ _ _ _ _ _ _ _ _ ηs hv hτ hd hlenα hlenτ hcompat hn hηs hηρ hfield hlen _
      ih =>
      subst hv hτ
      have hwf := hw
      simp only [Value.substLifetimes, BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
      have hfield' := BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfield
      have hη : (ηs.map some).map (Option.map σ) = (ηs.map σ).map some := by
        simp only [List.map_map, Function.comp_def, Option.map_some]
      rw [hη] at hfield'
      refine .adt rfl rfl hd (by simp only [List.length_map, hlenα])
        (by simp only [List.length_map, hlenτ]) (fun j hj => ?_) hn
        (by simp only [List.length_map, hηs]) (fun ρ' hm' l hl => ?_) hfield'
        (by simp only [List.length_map, hlen]) (fun k hk hk' => ?_)
      · simp only [List.getElem_map]
        have hj₀ := hj
        rw [List.length_map] at hj₀
        exact BC.Compat.substLifetimes σ (hcompat j hj₀)
      · have hl₀ := hl
        rw [List.length_map] at hl₀
        cases m₀ with
        | regular => simp only [BC.ExtSubtypeMode.substLifetimes, reduceCtorEq] at hm'
        | fnptr => simp only [BC.ExtSubtypeMode.substLifetimes, reduceCtorEq] at hm'
        | sharedStrict => simp only [BC.ExtSubtypeMode.substLifetimes, reduceCtorEq] at hm'
        | sharedExists ρ =>
            simp only [BC.ExtSubtypeMode.substLifetimes, BC.ExtSubtypeMode.sharedExists.injEq]
              at hm'
            subst hm'
            simp only [List.getElem_map]
            exact lftLe hc hle (hηρ ρ rfl l hl₀)
      · have hk₀ := hk
        rw [List.length_map] at hk₀
        have hk₀' := hk'
        rw [List.length_map] at hk₀'
        simp only [List.getElem_map]
        refine ih k hk₀ hk₀' hc hle hge hsh ?_
        subst hfield
        exact BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hk₀'
  | adtView hv hτ hm hd hlenα hlenτ hcompat hn hfield hlen _ ih =>
      subst hv hτ hm
      have hwf := hw
      simp only [Value.substLifetimes, BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
      have hfield' := BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfield
      rw [BC.TypeDecl.existsArgs_substCompat] at hfield'
      refine .adtView rfl rfl rfl hd (by simp only [List.length_map, hlenα])
        (by simp only [List.length_map, hlenτ]) (fun j hj => ?_) hn hfield'
        (by simp only [List.length_map, hlen]) (fun k hk hk' => ?_)
      · simp only [List.getElem_map]
        have hj₀ := hj
        rw [List.length_map] at hj₀
        exact BC.Compat.substLifetimes σ (hcompat j hj₀)
      · have hk₀ := hk
        rw [List.length_map] at hk₀
        have hk₀' := hk'
        rw [List.length_map] at hk₀'
        simp only [List.getElem_map]
        refine ih k hk₀ hk₀' hc hle hge hsh ?_
        subst hfield
        exact BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hk₀'
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.cons_iff] at hw
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      refine .cons rfl rfl (by simp only [List.length_map, hlenτ]) (fun j hj => ?_)
        (by simp only [List.length_map, hlen]) (fun k hk => ?_)
      · simp only [List.getElem_map]
        have hj₀ := hj
        rw [List.length_map] at hj₀
        exact BC.Compat.substLifetimes σ (hcompat j hj₀)
      · have hk₀ := hk
        rw [List.length_map] at hk₀
        simp only [List.getElem_map]
        exact ih k hk₀ hc hle hge hsh (hw.2.2 _ (List.getElem_mem _))
  | symbolicElim hv hτ _ ih =>
      subst hv hτ
      have hi' := ih hc hle hge hsh (.lit rfl)
      simp only [Value.substLifetimes, BC.Value.substLifetimes] at hi'
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .symbolicElim rfl rfl hi'
  | symbolicSubtype hv hτ _ ih =>
      subst hv hτ
      have hi' := ih hc hle hge hsh (.lit rfl)
      simp only [Value.substLifetimes, BC.Value.substLifetimes] at hi'
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .symbolicSubtype rfl rfl hi'
  | ifThenElseTrue hv hτ _ hpin ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.ifThenElse_iff] at hw
      have hpin' := pinB hP hc hle hge hsh hw.2.2 hpin
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .ifThenElseTrue rfl rfl (ih hc hle hge hsh hw.2.1) hpin'
  | ifThenElseFalse hv hτ hpin _ ih =>
      subst hv hτ
      rw [BC.Value.WellFormed.ifThenElse_iff] at hw
      have hpin' := pinB hP hc hle hge hsh hw.2.1 hpin
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .ifThenElseFalse rfl rfl hpin' (ih hc hle hge hsh hw.2.2)

/-! ### The transports of the premises, for the two kinds of substitutions -/

namespace SubstTight

/-- An injective map agrees with a permutation on any finite set. -/
theorem exists_perm_agree {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (S : Finset Lifetime) : ∃ π : Equiv.Perm Lifetime, ∀ x ∈ S, π x = σ x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S ha ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨π.trans (Equiv.swap (π a) (σ a)), fun x hx => ?_⟩
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hx with rfl | hx
    case inl => exact Equiv.swap_apply_left _ _
    case inr =>
      have hxa : x ≠ a := fun he => ha (he ▸ hx)
      rw [hπ x hx]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hπ x hx]
        exact fun he => hxa (π.injective he)
      · exact fun he => hxa (hσ he)

/-- Renaming a lifetime context only depends on the renaming of its lifetimes. -/
theorem lftCtx_substLifetimes_congr {σ σ' : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (h : ∀ x ∈ Γ.lifetimes, σ x = σ' x) :
    BC.LftCtx.substLifetimes σ Γ = BC.LftCtx.substLifetimes σ' Γ := by
  apply BorrowCheck.BC.LftCtx.ext
  · exact Finset.image_congr (fun x hx => h x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_coe.mp hx))))
  · exact Finset.image_congr (fun x hx => h x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_coe.mp hx))))
  · refine Finset.image_congr (fun c hc => ?_)
    have hc' := Finset.mem_coe.mp hc
    have hs : c.shorter ∈ Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inl ⟨c, hc', rfl⟩)
    have hl : c.longer ∈ Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inr ⟨c, hc', rfl⟩)
    simp only [BC.LftConstraint.substLifetimes, h _ hs, h _ hl]

/-- The lifetimes of a list of optional lifetimes. -/
def optLfts (U : List (Option Lifetime)) : Finset Lifetime := (U.filterMap id).toFinset

theorem mem_optLfts {U : List (Option Lifetime)} {x : Lifetime} (h : some x ∈ U) :
    x ∈ optLfts U :=
  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some x, h, rfl⟩)

/-- An optional lifetime renamed along two maps agreeing on its lifetime. -/
theorem optMap_congr {σ π : Lifetime → Lifetime} {S : Finset Lifetime}
    (hπ : ∀ x ∈ S, π x = σ x) {a : Option Lifetime} (ha : ∀ x, a = some x → x ∈ S) :
    a.map π = a.map σ := by
  rcases a with _ | x
  · rfl
  · simp only [Option.map_some, hπ x (ha x rfl)]

end SubstTight

open SubstTight in
/-- **A bounded pinned relation renamed along an injective substitution**: each step is
    renamed along a permutation agreeing with `σ` on the context, the endpoints, the mode and
    the bounds (`Pin.ext_step_rename`); the bound set `X` of a step becomes its image, which a
    pinned step may bind freely, and the mode condition of a step is renamed. -/
theorem PinB.substTight_inj {Δ : TyVarCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) : PinBSubstTransport D Δ σ := by
  intro Γ₀ hc U m a b _ hwb h
  clear hwb
  obtain ⟨fs, κs, hA, hsteps⟩ := h
  obtain ⟨π, hπ⟩ := exists_perm_agree hinj (Γ₀.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes ∪
    m.lifetimes ∪ optLfts U)
  have hΓπ : BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc) = Γ₀.substLifetimes π := by
    rw [BC.LftCtx.substLifetimesTight_eq hc Γ₀.frozenLive,
      lftCtx_substLifetimes_congr (fun x hx => hπ x (by simp [hx]))]
  have hmode : (m.substLifetimes π) = m.substLifetimes σ := by
    cases m with
    | regular => rfl
    | fnptr => rfl
    | sharedStrict => rfl
    | sharedExists r =>
        simp only [BC.ExtSubtypeMode.substLifetimes, BC.ExtSubtypeMode.sharedExists.injEq]
        exact optMap_congr hπ (fun x hx => by
          subst hx
          simp [BC.ExtSubtypeMode.lifetimes])
  have hU : U.map (Option.map π) = U.map (Option.map σ) :=
    List.map_congr_left (fun u hu => optMap_congr hπ (fun x hx => by
      subst hx
      simp [mem_optLfts hu]))
  have hsteps' : Relation.ReflTransGen
      (Pin.StepM D Δ (.ext (Γ₀.substLifetimes π))
        (Pin.aliasCtx (.ext (Γ₀.substLifetimes π)) (fs.map π) (κs.map π)) ∅
        (PinB.StepMode (U.map (Option.map π)) (.ext (Γ₀.substLifetimes π))
          (m.substLifetimes π)))
      (a.substLifetimes π) (b.substLifetimes π) := by
    clear hπ hA hΓπ hmode hU
    induction hsteps with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨X, m', hm', hX⟩ := hstep
      rw [Pin.ext_ctx] at hX
      have hr := Pin.ext_step_rename π (by simp [BC.LftSet.lifetimes]) hX
      rw [Pin.aliasLft_substLifetimes_gen] at hr
      refine ih.tail ⟨X.image π, m'.substLifetimes π, ?_, by rw [Pin.ext_ctx]; exact hr⟩
      rcases hm' with rfl | ⟨ρ, μ, rfl, rfl, hρμ, hμU⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨ρ.map π, μ.map π, rfl, rfl, BC.LftLe.substLifetimes π hρμ, ?_⟩
        intro u hu
        obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
        exact BC.LftLe.substLifetimes π (hμU u₀ hu₀)
  have hfs : ∀ f ∈ fs, f ∉ Γ₀.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rwa [BC.ExtLftCtx.lifetimes_ext] at this
  have hpin : PinB (U.map (Option.map π)) D Δ (.ext (Γ₀.substLifetimes π)) ∅
      (m.substLifetimes π) (a.substLifetimes π) (b.substLifetimes π) := by
    refine ⟨fs.map π, κs.map π, ⟨by simp only [List.length_map]; exact hA.1,
      hA.2.1.map π.injective, fun f hf hm => ?_, fun κ hκ => ?_⟩, hsteps'⟩
    · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
      refine hfs f₀ hf₀ ?_
      rw [BC.ExtLftCtx.lifetimes_ext, BC.LftCtx.lifetimes_substLifetimes,
        BC.Value.allLifetimes_substLifetimes, BC.Value.allLifetimes_substLifetimes] at hm
      simp only [Finset.mem_union, Finset.mem_image, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right] at hm ⊢
      exact hm
    · obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hκ
      change π κ₀ ∈ (Γ₀.substLifetimes π).live
      rw [BC.LftCtx.substLifetimes_live']
      exact Finset.mem_image_of_mem _ (hA.2.2.2 κ₀ hκ₀)
  rw [hΓπ, ← hmode, ← hU,
    BC.Value.substLifetimes_congr a (fun x hx => (hπ x (by simp [hx])).symm),
    BC.Value.substLifetimes_congr b (fun x hx => (hπ x (by simp [hx])).symm)]
  exact hpin

open SubstTight in
/-- **Extended subtyping renamed along an injective substitution or a collapse**: an injective
    map agrees with a permutation on the lifetimes of the context, the types and the mode
    (`BC.ExtSubtype.substLifetimes`); a substitution moving one lifetime is cofinite
    (`BC.ExtSubtype.substCompat_ext`). -/
theorem ExtSubstTransport.of_fin {Δ : TyVarCtx} {σ : Lifetime → Lifetime}
    (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α') : ExtSubstTransport D Δ σ := by
  intro Γ₀ hc m τ τ' h
  rcases hσ with hinj | ⟨α, hfixed⟩
  case inr =>
    have h' := BC.ExtSubtype.substCompat_ext (hc := hc) (LftSubstCompat.cofin_of_fixed hfixed) h
    simpa only [Finset.image_empty] using h'
  case inl =>
    obtain ⟨π, hπ⟩ := exists_perm_agree hinj (Γ₀.lifetimes ∪ τ.allLifetimes ∪ τ'.allLifetimes ∪
      m.lifetimes)
    have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ.toBC) π).1 h
    have hctx : (BC.ExtLftCtx.ext Γ₀).substLifetimes π =
        .ext (BC.LftCtx.substLifetimesTight σ Γ₀ (hc := hc)) := by
      rw [BC.LftCtx.substLifetimesTight_eq hc Γ₀.frozenLive]
      simp only [BC.ExtLftCtx.substLifetimes, BC.ExtLftCtx.ext, Finset.image_empty]
      rw [lftCtx_substLifetimes_congr (fun x hx => hπ x (by simp [hx]))]
    have hmode : m.substLifetimes π = m.substLifetimes σ := by
      cases m with
      | regular => rfl
      | fnptr => rfl
      | sharedStrict => rfl
      | sharedExists r =>
          simp only [BC.ExtSubtypeMode.substLifetimes, BC.ExtSubtypeMode.sharedExists.injEq]
          exact optMap_congr hπ (fun x hx => by
            subst hx
            simp [BC.ExtSubtypeMode.lifetimes])
    rw [hctx, hmode, Finset.image_empty,
      BC.Value.substLifetimes_congr τ (fun x hx => hπ x (by simp [hx])),
      BC.Value.substLifetimes_congr τ' (fun x hx => hπ x (by simp [hx]))] at hr
    exact hr

/-- **Well-formedness is reflected by an injective substitution or a collapse**: an injective
    map has a left inverse, and a collapse is idempotent. -/
theorem BC.Value.WellFormed.of_substLifetimes_fin (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {σ : Lifetime → Lifetime} (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α')
    {τ : BC.Value} (h : BC.Value.WellFormed D Δ (τ.substLifetimes σ)) :
    BC.Value.WellFormed D Δ τ := by
  rcases hσ with hinj | ⟨α, hfixed⟩
  case inl =>
    have h' := BorrowCheck.BC.Value.WellFormed.substLifetimes (Function.invFun σ) h
    rwa [BorrowCheck.BC.Value.substLifetimes_comp, Function.invFun_comp hinj,
      BorrowCheck.BC.Value.substLifetimes_id] at h'
  case inr =>
    refine BorrowCheck.BC.Value.WellFormed.of_substLifetimes_eq hD σ h ?_
    rw [BorrowCheck.BC.Value.substLifetimes_comp]
    refine BorrowCheck.BC.Value.substLifetimes_congr τ (fun x _ => ?_)
    by_cases hx : x = α
    case pos =>
      subst hx
      by_cases hβ : σ x = x
      case pos => simp only [Function.comp_apply, hβ]
      case neg => simp only [Function.comp_apply, hfixed (σ x) hβ]
    case neg => simp only [Function.comp_apply, hfixed x hx]

/-- The alias context of a collapse of `α` onto `σ(α) ≠ α` (`Γ₀ ⊢ α = σ(α)`, every other
    lifetime fixed), as in `Pin.collapse_sharedStrict`: aliases `fs` of `κs` for a pinned
    relation over `ext(Γ₀)` chosen away from `α` and `σ(α)` give aliases of the collapsed
    endpoints over `ext(σ(Γ₀))` (with `α` an alias of `σ(α)` when `α` is live), whose alias
    context weakens the original one and makes `α` and `σ(α)` equivalent. -/
private theorem collapse_aliases {Γ₀ : BC.LftCtx} {σ : Lifetime → Lifetime} {α : Lifetime}
    (hfixed : ∀ α' ≠ α, σ α' = α') (hne : σ α ≠ α) (heq : BC.LftEq Γ₀ (some α) (some (σ α)))
    {fs κs : List Lifetime} {τ τ' : BC.Value} (hA : Pin.Aliases (.ext Γ₀) fs κs τ τ')
    (hS : ∀ f ∈ fs, f ∉ ({α, σ α} : Finset Lifetime)) :
    ∃ fs' κs', Pin.Aliases (.ext (Γ₀.substLifetimes σ)) fs' κs' (τ.substLifetimes σ)
        (τ'.substLifetimes σ) ∧
      BC.Ctx.Le (Pin.aliasLft Γ₀ fs κs) (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs') ∧
      BC.LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs') (some α) (some (σ α)) := by
  have hSα : ∀ f ∈ fs, f ≠ α := fun f hf he => hS f hf (by simp [he])
  have hSβ : ∀ f ∈ fs, f ≠ σ α := fun f hf he => hS f hf (by simp [he])
  have hfresh : ∀ f ∈ fs, f ∉ Γ₀.lifetimes ∧ f ∉ τ.allLifetimes ∧ f ∉ τ'.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live := hA.2.2.2
  have hκσ : ∀ κ ∈ κs.map σ, κ ∈ (Γ₀.substLifetimes σ).live := by
    intro κ hm
    obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hm
    exact Finset.mem_image_of_mem σ (hκ κ₀ hκ₀)
  have hmemimg : ∀ x, x ∈ (BC.ExtLftCtx.ext (Γ₀.substLifetimes σ)).lifetimes ∪
      (τ.substLifetimes σ).allLifetimes ∪ (τ'.substLifetimes σ).allLifetimes →
      x = σ α ∨ ((x ∈ Γ₀.lifetimes ∨ x ∈ τ.allLifetimes ∨ x ∈ τ'.allLifetimes) ∧ x ≠ α) := by
    intro x hm
    rw [BC.ExtLftCtx.lifetimes_ext, BC.Value.allLifetimes_substLifetimes,
      BC.Value.allLifetimes_substLifetimes] at hm
    replace hm : x ∈ (Γ₀.lifetimes ∪ τ.allLifetimes ∪ τ'.allLifetimes).image σ := by
      rw [Finset.image_union, Finset.image_union]
      simp only [Finset.mem_union] at hm ⊢
      rcases hm with (hm | hm) | hm
      case inl.inl => exact Or.inl (Or.inl (Pin.lifetimes_substLifetimes_subset σ Γ₀ hm))
      case inl.inr => exact Or.inl (Or.inr hm)
      case inr => exact Or.inr hm
    rcases Pin.collapse_mem_image hfixed hm with he | ⟨hm, hxα⟩
    case inl => exact Or.inl he
    case inr =>
      simp only [Finset.mem_union] at hm
      refine Or.inr ⟨?_, hxα⟩
      rcases hm with (hm | hm) | hm
      case inl.inl => exact Or.inl hm
      case inl.inr => exact Or.inr (Or.inl hm)
      case inr => exact Or.inr (Or.inr hm)
  have hfsfresh : ∀ f ∈ fs, f ∉ (BC.ExtLftCtx.ext (Γ₀.substLifetimes σ)).lifetimes ∪
      (τ.substLifetimes σ).allLifetimes ∪ (τ'.substLifetimes σ).allLifetimes := by
    intro f hf hm
    rcases hmemimg f hm with he | ⟨hm, -⟩
    case inl => exact hSβ f hf he
    case inr =>
      obtain ⟨h₁, h₂, h₃⟩ := hfresh f hf
      rcases hm with hm | hm | hm
      case inl => exact h₁ hm
      case inr.inl => exact h₂ hm
      case inr.inr => exact h₃ hm
  have hlive₀ := Pin.aliasLft_live (Γ₀ := Γ₀) (fs := fs) hκ
  have hzip : ∀ p ∈ fs.zip κs, (p.1, σ p.2) ∈ fs.zip (κs.map σ) := by
    intro p hp
    rw [List.zip_map_right]
    exact List.mem_map_of_mem hp
  by_cases hαl : α ∈ Γ₀.live
  case pos =>
    -- `α` becomes an alias of `σ(α)`
    have hβl : σ α ∈ Γ₀.live := heq.1.live hαl
    have hκ' : ∀ κ ∈ σ α :: κs.map σ, κ ∈ (Γ₀.substLifetimes σ).live := by
      intro κ hm
      rcases List.mem_cons.mp hm with rfl | hm
      case inl => exact Finset.mem_image_of_mem σ hαl
      case inr => exact hκσ κ hm
    have hlive' := Pin.aliasLft_live (Γ₀ := Γ₀.substLifetimes σ) (fs := α :: fs) hκ'
    have hαβ : BC.LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ))
        (some α) (some (σ α)) := by
      have hp : (α, σ α) ∈ (α :: fs).zip (σ α :: κs.map σ) := by
        rw [List.zip_cons_cons]
        exact List.mem_cons_self
      exact ⟨.assum ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inr ⟨_, hp, Or.inl rfl⟩)),
        .assum ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inr ⟨_, hp, Or.inr rfl⟩))⟩
    have hσeq : ∀ x, BC.LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ))
        (some x) (some (σ x)) := by
      intro x
      by_cases hx : x = α
      case pos =>
        subst hx
        exact hαβ
      case neg =>
        rw [hfixed x hx]
        exact ⟨.refl rfl, .refl rfl⟩
    refine ⟨α :: fs, σ α :: κs.map σ, ⟨?_, ?_, ?_, hκ'⟩, ⟨?_, ?_⟩, hαβ⟩
    case refine_1 => simp [hA.1]
    case refine_2 => exact List.nodup_cons.mpr ⟨fun hm => hSα α hm rfl, hA.2.1⟩
    case refine_3 =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      case inl =>
        intro hm
        rcases hmemimg f hm with he | ⟨-, hne'⟩
        case inl => exact hne he.symm
        case inr => exact hne' rfl
      case inr => exact hfsfresh f hf
    case refine_4 =>
      intro c hc
      rcases (Pin.mem_aliasLft_constraints hκ).mp hc with hc | ⟨p, hp, hcp⟩
      case inl =>
        have h₁ : LftLe (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ))
            (some (σ c.shorter)) (some (σ c.longer)) :=
          .assum (α := σ c.shorter) (β := σ c.longer)
            ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inl (Finset.mem_image_of_mem _ hc)))
        exact ((hσeq _).1.trans h₁).trans (hσeq _).2
      case inr =>
        have hp' : (p.1, σ p.2) ∈ (α :: fs).zip (σ α :: κs.map σ) := by
          rw [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ (hzip p hp)
        rcases hcp with rfl | rfl
        case inl =>
          exact (LftLe.assum ((Pin.mem_aliasLft_constraints hκ').mpr
            (Or.inr ⟨_, hp', Or.inl rfl⟩))).trans (hσeq p.2).2
        case inr =>
          exact (hσeq p.2).1.trans (LftLe.assum ((Pin.mem_aliasLft_constraints hκ').mpr
            (Or.inr ⟨_, hp', Or.inr rfl⟩)))
    case refine_5 =>
      intro x hx
      refine .mem fun hl => hx ?_
      change x ∈ (Pin.aliasLft Γ₀ fs κs).live
      change x ∈ (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ)).live at hl
      rw [hlive', Finset.mem_union, List.mem_toFinset, List.mem_cons] at hl
      rw [hlive₀, Finset.mem_union, List.mem_toFinset]
      rcases hl with hl | hl | hl
      case inl =>
        rcases Pin.collapse_mem_image hfixed hl with rfl | ⟨hl, -⟩
        case inl => exact Or.inl hβl
        case inr => exact Or.inl hl
      case inr.inl =>
        subst hl
        exact Or.inl hαl
      case inr.inr => exact Or.inr hl
  case neg =>
    -- `α` and `σ(α)` are dead, and so equal
    have hβl : σ α ∉ Γ₀.live := fun h => hαl (heq.2.live h)
    have hfixL : ∀ x ∈ Γ₀.live, σ x = x := fun x hx => hfixed x (fun he => hαl (he ▸ hx))
    have hlimg : ∀ x ∈ (Γ₀.substLifetimes σ).live, x ∈ Γ₀.live := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hfixL y hy]
      exact hy
    have hlive' := Pin.aliasLft_live (Γ₀ := Γ₀.substLifetimes σ) (fs := fs) hκσ
    have hdead : ∀ x, x ∉ Γ₀.live → x ∉ fs →
        LftDead (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ)) (some x) := by
      intro x hx hxf
      refine .mem fun hl => ?_
      change x ∈ (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ)).live at hl
      rw [hlive', Finset.mem_union, List.mem_toFinset] at hl
      rcases hl with hl | hl
      case inl => exact hx (hlimg x hl)
      case inr => exact hxf hl
    have hαβ : BC.LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ))
        (some α) (some (σ α)) :=
      ⟨.deadLe (hdead α hαl fun hm => hSα α hm rfl),
        .deadLe (hdead (σ α) hβl fun hm => hSβ (σ α) hm rfl)⟩
    refine ⟨fs, κs.map σ, ⟨?_, hA.2.1, hfsfresh, hκσ⟩, ⟨?_, ?_⟩, hαβ⟩
    case refine_1 => simp [hA.1]
    case refine_2 =>
      intro c hc
      rcases (Pin.mem_aliasLft_constraints hκ).mp hc with hc | ⟨p, hp, hcp⟩
      case inl =>
        have hs := hfixL _ (Γ₀.liveValid c hc).1
        have hl := hfixL _ (Γ₀.liveValid c hc).2
        have h₁ : LftLe (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ))
            (some (σ c.shorter)) (some (σ c.longer)) :=
          .assum (α := σ c.shorter) (β := σ c.longer)
            ((Pin.mem_aliasLft_constraints hκσ).mpr (Or.inl (Finset.mem_image_of_mem _ hc)))
        rwa [hs, hl] at h₁
      case inr =>
        have hp' : (p.1, p.2) ∈ fs.zip (κs.map σ) := by
          have := hzip p hp
          rwa [hfixL _ (hκ _ (List.of_mem_zip hp).2)] at this
        exact .assum ((Pin.mem_aliasLft_constraints hκσ).mpr (Or.inr ⟨_, hp', hcp⟩))
    case refine_3 =>
      intro x hx
      refine hdead x (fun hl => hx ?_) fun hm => hx ?_
      case refine_1 =>
        change x ∈ (Pin.aliasLft Γ₀ fs κs).live
        rw [hlive₀]
        exact Finset.mem_union_left _ hl
      case refine_2 =>
        change x ∈ (Pin.aliasLft Γ₀ fs κs).live
        rw [hlive₀]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr hm)

/-- The source of an alias chain to a well-formed type is well formed. -/
private theorem aliasRel_wf_bwd (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {M : BC.ExtSubtypeMode → Prop} {a b : BC.Value}
    (h : Pin.AliasRel D Δ Γ Α M a b) (hw : b.WellFormed D Δ.toBC) : a.WellFormed D Δ.toBC := by
  obtain ⟨fs, κs, -, hc⟩ := h
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head hs _ ih =>
    obtain ⟨X, m', -, hX⟩ := hs
    exact hX.wf_bwd hD ih

/-- A mode whose lifetime is `α` is `shared-exists(α)`. -/
private theorem eq_sharedExists_of_mem {m : BC.ExtSubtypeMode} {α : Lifetime}
    (h : α ∈ m.lifetimes) : m = .sharedExists (some α) := by
  cases m with
  | regular => simp [BC.ExtSubtypeMode.lifetimes] at h
  | fnptr => simp [BC.ExtSubtypeMode.lifetimes] at h
  | sharedStrict => simp [BC.ExtSubtypeMode.lifetimes] at h
  | sharedExists r =>
    rcases r with _ | z
    case none => simp [BC.ExtSubtypeMode.lifetimes] at h
    case some =>
      simp only [BC.ExtSubtypeMode.lifetimes, Option.toList_some, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at h
      rw [h]

/-- The normalized steps of a pinned relation over the alias context `Θ`, carried to an alias
    context `T` weakening it in which `α ≡ β`. A step in `shared-exists(α)` is renamed along the
    swap of `α` and `β` (`Pin.ext_step_rename`), so that its mode becomes `shared-exists(β)`,
    between steps binding nothing which relate its endpoints to their renamings
    (`Pin.equiv_step`, in a mode `m_t` of the target condition); the other steps are carried as
    they are (`Pin.step_mono`). -/
private theorem collapse_qsteps (hD : D.WellFormed) {Δ : TyVarCtx} {Θ T : BC.LftCtx}
    (hle : BC.Ctx.Le Θ T) {α β : Lifetime} (hαβ : BC.LftEq T (some α) (some β))
    {M Mt : BC.ExtSubtypeMode → Prop} (hsh : ∀ m', M m' → m'.IsShared)
    (hMt : ∀ m', M m' → α ∉ m'.lifetimes → Mt m')
    (hMtα : ∀ m', M m' → α ∈ m'.lifetimes → Mt (.sharedExists (some β)))
    {mt : BC.ExtSubtypeMode} (hmt : Mt mt) {a b : BC.Value}
    (h : Relation.ReflTransGen
      (Pin.QStep D Δ Θ M (fun X m' => ∀ x ∈ m'.lifetimes, x ∉ X)) a b) :
    Relation.ReflTransGen (fun x y => ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode), Mt m' ∧
      BC.ExtSubtype D Δ.toBC ⟨T, X, ∅⟩ ∅ m' x y) a b := by
  have hπ := Pin.lftEq_swap hαβ
  induction h with
  | refl => exact .refl
  | @tail x y _ hs ih =>
    obtain ⟨X, m', hm, hq, hwx, hX⟩ := hs
    have hwy := hX.wf_fwd hD hwx
    by_cases hα : α ∈ m'.lifetimes
    case neg =>
      exact ih.tail ⟨X, m', hMt m' hm hα, Pin.step_mono hD hle (Or.inl (hsh m' hm))
        (Pin.modeOk_of hq) hwx hwy hX⟩
    case pos =>
      have hMβ := hMtα m' hm hα
      have hαX : α ∉ X := hq α hα
      obtain rfl := eq_sharedExists_of_mem hα
      have h₂ := Pin.ext_step_rename (Equiv.swap α β) (by simp [BC.LftSet.lifetimes]) hX
      have hmode : (BC.ExtSubtypeMode.sharedExists (some α)).substLifetimes (Equiv.swap α β) =
          .sharedExists (some β) := by
        simp only [BC.ExtSubtypeMode.substLifetimes, Option.map_some, Equiv.swap_apply_left]
      rw [hmode] at h₂
      have hle' := Pin.ctxLe_substLifetimes (Equiv.swap α β) hle hπ
      have hok : BC.ExtSubtypeMode.ModeOk ⟨T, X.image (Equiv.swap α β), ∅⟩
          (.sharedExists (some β)) := by
        refine Pin.modeOk_of fun z hz hzX => ?_
        have hzβ : z = β := by
          simpa only [BC.ExtSubtypeMode.lifetimes, Option.toList_some, List.toFinset_cons,
            List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] using hz
        subst hzβ
        obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hzX
        have hwα : w = α := by
          have := congrArg (Equiv.swap α z) hwz
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact hαX (hwα ▸ hw)
      have hmid := (BC.ExtSubtype.mono_gen_rp.1 h₂ hD
        (BC.Value.WellFormed.substLifetimesR (Equiv.swap α β) hwx)
        (BC.Value.WellFormed.substLifetimesR (Equiv.swap α β) hwy)
        ⟨T, X.image (Equiv.swap α β), ∅⟩ ∅ (.sharedExists (some β))
        ⟨hle', subset_rfl, subset_rfl, subset_rfl, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
        (Or.inl (Or.inr ⟨_, rfl⟩)) (fun _ hβ => Or.inl hβ) (BC.ExtSubtypeMode.Relax.refl _)
        hok).1
      have he₁ := (Pin.equiv_step hD (Equiv.swap α β) hπ mt hwx).1
      have he₂ := (Pin.equiv_step hD (Equiv.swap α β) hπ mt hwy).2
      exact ((ih.tail ⟨∅, mt, hmt, he₁⟩).tail ⟨_, _, hMβ, hmid⟩).tail ⟨∅, mt, hmt, he₂⟩

open SubstTight in
/-- **A bounded pinned relation renamed along a collapse** of `α` onto `σ(α)` (every other
    lifetime fixed), towards a well-formed type: in `shared-strict` by
    `Pin.collapse_sharedStrict`; a trivial collapse is injective. In `shared-exists(ρ)`, the
    chain is normalized so that no step binds its mode lifetime (`Pin.AliasRel.normalize`) and
    carried to the alias context of the collapse, where `α ≡ σ(α)` (`collapse_aliases`); a step
    in `shared-exists(α)` (whose condition fails in `σ(Γ₀)`, where `α` is dead) is renamed into
    one in `shared-exists(σ(α))` (`collapse_qsteps`), and the endpoints are related to their
    collapsed images as in `Pin.collapse_core`. -/
theorem PinB.substTight_collapse {Δ : TyVarCtx} (hD : D.WellFormed) {σ : Lifetime → Lifetime}
    {α : Lifetime} (hfixed : ∀ α' ≠ α, σ α' = α') : PinBSubstTransport D Δ σ := by
  intro Γ₀ hc U m a b hsh hwb h
  by_cases hne : σ α = α
  case pos =>
    have hid : ∀ x, σ x = x := by
      intro x
      by_cases hx : x = α
      case pos =>
        subst hx
        exact hne
      case neg => exact hfixed x hx
    refine PinB.substTight_inj (fun x y hxy => ?_) hc hsh hwb h
    rwa [hid x, hid y] at hxy
  case neg =>
    have hσσ : σ (σ α) = σ α := hfixed (σ α) hne
    have heq : BC.LftEq Γ₀ (some α) (some (σ α)) :=
      ⟨hc.lftLe α (σ α) hσσ.symm, hc.lftLe (σ α) α hσσ⟩
    rcases hsh with rfl | ⟨ρ, rfl⟩
    case inl =>
      have hpin := Pin.collapse_sharedStrict hD hfixed hne heq hwb h.toPin
      rw [← BC.LftCtx.substLifetimesTight_eq hc Γ₀.frozenLive] at hpin
      exact hpin.toPinB_of_ne (fun _ h => by cases h) _
    case inr =>
      have hwa := aliasRel_wf_bwd hD h hwb
      have hshM : ∀ m', PinB.StepMode U (.ext Γ₀) (.sharedExists ρ) m' → m'.IsShared := by
        intro m' hm'
        rcases hm' with rfl | ⟨_, μ, -, rfl, -⟩
        case inl => exact Or.inr ⟨_, rfl⟩
        case inr => exact Or.inr ⟨μ, rfl⟩
      obtain ⟨fs, κs, hA, hS, hcq⟩ := Pin.AliasRel.normalize hD
        (PinB.StepMode.stable U Γ₀ (.sharedExists ρ)) hshM
        (Q := fun X m' => ∀ x ∈ m'.lifetimes, x ∉ X) (fun _ _ h => h)
        (fun _ _ x _ => Finset.notMem_empty x) (fun X m' _ hq => Pin.modeSel X m' hq) hwa h
        {α, σ α}
      obtain ⟨fs', κs', hA', hle, hαβ⟩ := collapse_aliases hfixed hne heq hA hS
      have hl : ∀ x y : Option Lifetime, LftLe Γ₀ x y →
          LftLe (Γ₀.substLifetimes σ) (x.map σ) (y.map σ) := by
        intro x y hxy
        have h' := BC.LftLe.substLifetimesTight σ (hc := hc) hxy
        rwa [BC.LftCtx.substLifetimesTight_eq hc Γ₀.frozenLive] at h'
      have hfixO : ∀ r : Option Lifetime, α ∉ (BC.ExtSubtypeMode.sharedExists r).lifetimes →
          r.map σ = r := by
        intro r hr
        rcases r with _ | z
        case none => rfl
        case some =>
          have hz : z ≠ α := by
            intro hz
            subst hz
            simp [BC.ExtSubtypeMode.lifetimes] at hr
          simp only [Option.map_some, hfixed z hz]
      have hsteps := collapse_qsteps hD hle hαβ hshM
        (Mt := PinB.StepMode (U.map (Option.map σ)) (.ext (Γ₀.substLifetimes σ))
          (.sharedExists (ρ.map σ)))
        (fun m' hm hα => by
          rcases hm with rfl | ⟨ρ', μ, hρ', rfl, hρμ, hμU⟩
          case inl => exact Or.inl (by rw [hfixO ρ hα])
          case inr =>
            obtain rfl : ρ' = ρ := (BC.ExtSubtypeMode.sharedExists.inj hρ').symm
            have hμ := hfixO μ hα
            refine Or.inr ⟨ρ'.map σ, μ, rfl, rfl, hμ ▸ hl _ _ hρμ, fun u hu => ?_⟩
            obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
            exact hμ ▸ hl _ _ (hμU u₀ hu₀))
        (fun m' hm hα => by
          obtain rfl := eq_sharedExists_of_mem hα
          rcases hm with hm | ⟨ρ', μ, hρ', hμ, hρμ, hμU⟩
          case inl =>
            obtain rfl : ρ = some α := (BC.ExtSubtypeMode.sharedExists.inj hm).symm
            exact Or.inl rfl
          case inr =>
            obtain rfl : ρ' = ρ := (BC.ExtSubtypeMode.sharedExists.inj hρ').symm
            obtain rfl : μ = some α := (BC.ExtSubtypeMode.sharedExists.inj hμ).symm
            refine Or.inr ⟨ρ'.map σ, some (σ α), rfl, rfl, hl _ _ hρμ, fun u hu => ?_⟩
            obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
            exact hl _ _ (hμU u₀ hu₀))
        (Or.inl rfl) hcq
      have hσT : ∀ x : Option Lifetime,
          BC.LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs') (x.map σ) x := by
        intro x
        rcases x with _ | y
        case none => exact ⟨.refl rfl, .refl rfl⟩
        case some =>
          by_cases hy : y = α
          case pos =>
            subst hy
            exact ⟨hαβ.2, hαβ.1⟩
          case neg =>
            simp only [Option.map_some, hfixed y hy]
            exact ⟨.refl rfl, .refl rfl⟩
      have hEq : ∀ (τ : BC.Value) (g₁ g₂ : Option Lifetime → Option Lifetime),
          (g₁ = Option.map σ ∧ g₂ = fun x => x) ∨ (g₁ = (fun x => x) ∧ g₂ = Option.map σ) →
          (BC.ExtLftCtx.ext (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs')).EquivOn
            τ.lifetimes g₁ g₂ := by
        intro τ g₁ g₂ hg x _
        refine ⟨?_, BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        case inl => exact hσT x
        case inr => exact ⟨(hσT x).2, (hσT x).1⟩
      have hto : BC.ExtSubtype D Δ.toBC (.ext (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs')) ∅
          (.sharedExists (ρ.map σ)) (a.substLifetimes σ) a := by
        have h' := BC.ExtSubtype.of_mapOpt_equiv hD a hwa
          (.ext (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs')) ∅ (.sharedExists (ρ.map σ))
          (Option.map σ) (fun x => x) rfl (hEq a _ _ (Or.inl ⟨rfl, rfl⟩))
        rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at h'
      have hfrom : BC.ExtSubtype D Δ.toBC (.ext (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs')) ∅
          (.sharedExists (ρ.map σ)) b (b.substLifetimes σ) := by
        have h' := BC.ExtSubtype.of_mapOpt_equiv hD b hwb
          (.ext (Pin.aliasLft (Γ₀.substLifetimes σ) fs' κs')) ∅ (.sharedExists (ρ.map σ))
          (fun x => x) (Option.map σ) rfl (hEq b _ _ (Or.inr ⟨rfl, rfl⟩))
        rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at h'
      have hpin : PinB (U.map (Option.map σ)) D Δ (.ext (Γ₀.substLifetimes σ)) ∅
          (.sharedExists (ρ.map σ)) (a.substLifetimes σ) (b.substLifetimes σ) := by
        refine ⟨fs', κs', hA', Relation.ReflTransGen.head
          ⟨∅, _, Or.inl rfl, by rw [Pin.ext_ctx]; exact hto⟩ ((Pin.rtg_mono ?_ hsteps).tail
            ⟨∅, _, Or.inl rfl, by rw [Pin.ext_ctx]; exact hfrom⟩)⟩
        intro x y hxy
        obtain ⟨X, m', hm, hX⟩ := hxy
        exact ⟨X, m', hm, by rw [Pin.ext_ctx]; exact hX⟩
      rw [← BC.LftCtx.substLifetimesTight_eq hc Γ₀.frozenLive] at hpin
      exact hpin

/-- The substitutions of the simulation are injective or move a single lifetime. -/
theorem PinBSubstTransport.of_fin {Δ : TyVarCtx} (hD : D.WellFormed) {σ : Lifetime → Lifetime}
    (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α') : PinBSubstTransport D Δ σ := by
  rcases hσ with hinj | ⟨α, hfixed⟩
  case inl => exact PinB.substTight_inj hinj
  case inr => exact PinB.substTight_collapse hD hfixed

/-! ### Pulling the extensions of `σ(Γ)` back along `σ` -/

namespace SubstTight

variable {σ : Lifetime → Lifetime}

/-- The preimage of a finite set along an injective map or a map moving one lifetime is
    finite. -/
theorem preimage_exists (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α')
    (L : Finset Lifetime) : ∃ P : Finset Lifetime, ∀ x, x ∈ P ↔ σ x ∈ L := by
  classical
  rcases hσ with hinj | ⟨α, hfixed⟩
  case inl => exact ⟨L.preimage σ hinj.injOn, fun x => Finset.mem_preimage⟩
  case inr =>
    refine ⟨(insert α L).filter (fun x => σ x ∈ L), fun x => ?_⟩
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
    by_cases hxα : x = α
    case pos => exact hxα ▸ Finset.mem_insert_self _ _
    case neg =>
      rw [hfixed x hxα] at hx
      exact Finset.mem_insert_of_mem hx

open Classical in
/-- The context pulled back from `Γt` along `σ`, on the preimage `P` of its live lifetimes:
    `a ≤ b` whenever `Γt ⊢ σ(a) ≤ σ(b)`; it has no hidden lifetime. -/
noncomputable def pullCtx (σ : Lifetime → Lifetime) (P : Finset Lifetime) (Γt : BC.LftCtx) :
    LftCtx where
  live := P
  frozen := ∅
  constraints := ((P ×ˢ P).filter
    (fun p => LftLe Γt (some (σ p.1)) (some (σ p.2)))).image
      (fun p => (⟨p.1, p.2⟩ : BC.LftConstraint))
  frozenLive := Finset.empty_subset _
  liveValid := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  hidden := ∅
  hiddenLive := Finset.empty_subset _
  hiddenFrozen := Finset.empty_inter _
  hiddenConstraints := fun _ _ h => absurd h (Finset.notMem_empty _)

/-- The pulled-back context entails exactly the orderings whose images `Γt` entails. -/
theorem pullCtx_le_iff {P : Finset Lifetime} {Γt : BC.LftCtx}
    (hP : ∀ x, x ∈ P ↔ σ x ∈ Γt.live) (a b : Option Lifetime) :
    LftLe (pullCtx σ P Γt) a b ↔ LftLe Γt (a.map σ) (b.map σ) := by
  classical
  constructor
  · intro h
    induction h with
    | refl heq => exact .refl (congrArg _ heq)
    | assum hmem =>
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hmem
        simp only [BC.LftConstraint.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (Finset.mem_filter.mp hp).2
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        cases hd with
        | mem hnot => exact .deadLe (.mem (fun hl => hnot ((hP _).mpr hl)))
        | empty => exact .deadLe .empty
  · intro h
    rcases a with _ | x
    · exact .deadLe .empty
    · by_cases hx : x ∈ P
      case neg => exact .deadLe (.mem hx)
      case pos =>
        rcases b with _ | y
        · exact absurd h (fun h' => BC.LftLe.not_le_none ((hP x).mp hx) h')
        · have hy : y ∈ P := (hP y).mpr (BC.LftLe.live h ((hP x).mp hx))
          exact .assum (Finset.mem_image.mpr ⟨(x, y),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩, rfl⟩)

end SubstTight

open SubstTight in
/-- **The bounded views up to saturation renamed along an injective substitution or a
    collapse.** An extension `Γt` of `σ(Γ)` (by orderings of a lifetime which is not hidden below
    a hidden one) is pulled back along `σ` (`SubstTight.pullCtx`) to an extension of `Γ` with
    the same orderings up to `σ`, where the source view holds; it is renamed into `Γt`
    (`SharedSubtypeVTB.substTight`). The saturation hypotheses are pulled back by `hpull`. -/
theorem SharedSubtypeVTB.UpToSat.substTight {Δ : TyVarCtx} (hD : D.WellFormed)
    {σ : Lifetime → Lifetime} (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α')
    {U : List (Option Lifetime)} {Γ Γ' : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (hc : LftSubstCompat σ Γ)
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ (hc := hc))
    (hH : Γ'.hidden = Γ.hidden.image σ) (hiso : LftIsoOn σ Γ.hidden) (hsh : m.IsShared)
    (hpull : ∀ (Γs Γt : LftCtx) (ρ : Lifetime),
      (∀ a b, LftLe Γs a b ↔ LftLe Γt (a.map σ) (b.map σ)) →
      Value.PlainSatBelow Γt (σ ρ) (v.substLifetimes σ) → Value.PlainSatBelow Γs ρ v)
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) :
    SharedSubtypeVTB.UpToSat (U.map (Option.map σ)) D Δ Γ' (m.substLifetimes σ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  intro hw Γt hle hnew hsat hsatU
  obtain ⟨P, hPm⟩ := preimage_exists hσ Γt.live
  have hiff := pullCtx_le_iff (σ := σ) (Γt := Γt.toLftCtx) hPm
  have hle' : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)) Γt := hΓ' ▸ hle
  have hrange : ∀ z, BC.LftLive Γt z → ∃ a, σ a = z := by
    intro z hz
    by_contra hno
    refine (hle'.2 z (fun hl => hno ?_)).not_live hz
    obtain ⟨⟨a, -, ha⟩, -⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hl
    exact ⟨a, ha⟩
  have hnotH : ∀ x, x ∉ Γ.hidden → σ x ∉ Γ'.hidden := by
    intro x hx hm
    rw [hH] at hm
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
    exact hx (hiso x y hy hyx.symm ▸ hy)
  have hcs : LftSubstCompat σ (pullCtx σ P Γt) :=
    ⟨fun γ δ he hδ => (hPm γ).mpr (he ▸ (hPm δ).mp hδ),
      fun γ δ he => (hiff (some γ) (some δ)).mpr (by
        simp only [Option.map_some, he]
        exact .refl rfl)⟩
  have hsle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (pullCtx σ P Γt) (hc := hcs)) Γt := by
    refine ⟨fun c hc' => ?_, fun x hx => .mem (fun hl => hx ?_)⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc'
      exact (hiff (some c₀.shorter) (some c₀.longer)).mp (.assum hc₀)
    · obtain ⟨a, rfl⟩ := hrange x hl
      exact BC.LftLive.substLifetimesTight hcs ((hPm a).mpr hl)
  have hsge : BC.Ctx.Le Γt (BC.LftCtx.substLifetimesTight σ (pullCtx σ P Γt) (hc := hcs)) := by
    refine ⟨fun c hc' => ?_, fun x hx => .mem (fun hl => hx ?_)⟩
    · obtain ⟨hs, hl⟩ := Γt.liveValid c hc'
      obtain ⟨a, ha⟩ := hrange _ hs
      obtain ⟨b, hb⟩ := hrange _ hl
      have hab : LftLe (pullCtx σ P Γt) (some a) (some b) :=
        (hiff (some a) (some b)).mpr (by
          simp only [Option.map_some, ha, hb]
          exact .assum hc')
      have := BC.LftLe.substLifetimesTight σ (hc := hcs) hab
      simpa only [Option.map_some, ha, hb] using this
    · obtain ⟨⟨a, ha, rfl⟩, -⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hl
      exact (hPm a).mp ha
  have hle₀ : BC.Ctx.Le Γ (pullCtx σ P Γt) := by
    refine ⟨fun c hc' => (hiff _ _).mpr (hle'.lftLe
      (BC.LftLe.substLifetimesTight σ (hc := hc) (.assum hc'))), fun x hx => .mem (fun hxP => ?_)⟩
    refine hx (BC.LftLive.substLifetimesTight_inv (hc := hc) ?_)
    by_contra hnl
    exact (hle'.2 _ hnl).not_live ((hPm x).mp hxP)
  have hnew₀ : Γ.NewHiddenFacts (pullCtx σ P Γt) := by
    intro a b hab
    rcases hnew (a.map σ) (b.map σ) ((hiff a b).mp hab) with h₂ | ⟨⟨x', hx', hxH⟩, ⟨y', hy', hyH⟩⟩
    case inl =>
      rw [hΓ'] at h₂
      exact Or.inl (BC.LftLe.substLifetimesTight_inv_opt (hc := hc) h₂)
    case inr =>
      rcases a with _ | x
      · cases hx'
      rcases b with _ | y
      · cases hy'
      simp only [Option.map_some, Option.some.injEq] at hx' hy'
      subst hx' hy'
      refine Or.inr ⟨⟨x, rfl, fun hx => hxH ?_⟩, ⟨y, rfl, ?_⟩⟩
      · rw [hH]
        exact Finset.mem_image_of_mem _ hx
      · rw [hH] at hyH
        obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyH
        exact hiso y z hz hzy.symm ▸ hz
  have hsat₀ : Value.SatBelow (pullCtx σ P Γt) Γ.hidden m v := by
    intro α₀ ρ hm hρ hρα
    subst hm
    exact hpull _ _ ρ hiff (hsat (σ α₀) (σ ρ) rfl (hnotH ρ hρ) ((hiff _ _).mp hρα))
  have hsatU₀ : Value.SatBelowBound (pullCtx σ P Γt) Γ.hidden U v := by
    intro ρ hρ hρU
    refine hpull _ _ ρ hiff (hsatU (σ ρ) (hnotH ρ hρ) (fun u hu => ?_))
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    exact (hiff _ _).mp (hρU u₀ hu₀)
  have hwτ := BC.Value.WellFormed.of_substLifetimes_fin hD hσ hw
  exact SharedSubtypeVTB.substTight hD (ExtSubstTransport.of_fin hσ) (PinBSubstTransport.of_fin hD hσ)
    (h hwτ _ hle₀ hnew₀ hsat₀ hsatU₀) hcs hsle hsge hsh hwτ

end BorrowCheck.LLBCA

end
