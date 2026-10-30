/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedStructInversion — the components of a bounded shared view
  of a tuple or box value at a tuple or box spine, through SharedSubtype-Exists-Subsume and
  SharedSubtype-Lower.

  The BC steps absorbed by SharedSubtype-Exists-Subsume towards a tuple (box) spine relate the
  cores componentwise (`BC.ExtSubtype.tupleSpine_back`, `BC.ExtSubtype.boxSpine_back`); the views
  of the components found below a dead mutable loan are in `shared-strict` and are lifted to the
  mode by the saturation of the hidden constraints in that mode (`SharedSubtypeVTB.liftStrict`),
  which below a bounded SharedSubtype-Lower node is the saturation below the bounds. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransB
public import BorrowCheck.LLBCA.Proofs.Typing.SatBelowMode
public import BorrowCheck.LLBCA.Proofs.Typing.ShcRev
public import BorrowCheck.BC.Proofs.ExtStructSpine

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The components of a bounded view of a tuple at a tuple spine**, in a shared mode whose
    `shared-exists` lifetime is live, under the saturation of the hidden constraints in the mode
    and below the bounds: the fields are seen, in the mode, at the components of the core. -/
theorem SharedSubtypeVTB.tuple_spine_fields {D : BC.DeclCtx} {Δ : TyVarCtx}
    {U : List (Option Lifetime)} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVTB D Δ U Γ m v τ → ∀ {values : List Value}, v = .tuple values →
      m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ) →
      Value.SatBelowMode Γ ∅ m v → Value.SatBelowModes Γ ∅ U v →
      τ.TupleSpine Γ → ∀ {types : List BC.Value}, τ.shrCore = .tuple types →
      ∃ _ : values.length = types.length, ∀ i (hi : i < values.length) (hi' : i < types.length),
        SharedSubtypeVTB D Δ U Γ m values[i] types[i] := by
  intro Γ m v τ h
  induction h with
  | tuple hv ht hlen hs =>
      intro values hv' _ _ _ _ _ types htypes
      rw [hv'] at hv
      cases hv
      subst ht
      cases htypes
      exact ⟨hlen, fun i hi _ => hs i hi⟩
  | existsSubsume hm' _ hs ih =>
      intro values hv hm hρ hsat hsatU hsp types htypes
      obtain ⟨hsp₁, σs, σs', h₁, h₂, hl, hc⟩ :=
        hs.tupleSpine_back ⟨rfl, rfl⟩ hρ hm hsp
      rw [htypes] at h₂
      cases h₂
      obtain ⟨hlen, hcomp⟩ := ih hv hm hρ hsat hsatU hsp₁ h₁
      exact ⟨hlen.trans hl, fun i hi hi' =>
        .existsSubsume hm' (hcomp i hi (by omega)) (hc i (by omega) hi')⟩
  | lower hm' hle hU _ ih =>
      intro values hv _ hρ _ hsatU hsp types htypes
      obtain ⟨hlen, hcomp⟩ := ih hv (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle))
        (hsatU _ hU (fun r _ => Finset.notMem_empty r)) hsatU hsp htypes
      exact ⟨hlen, fun i hi hi' => .lower hm' hle hU (hcomp i hi hi')⟩
  | @mutLoanRight _ Γ' _ _ _ _ _ ht _ ih =>
      intro values hv hm _ hsat hsatU hsp types htypes
      subst ht hv
      simp only [BC.Value.TupleSpine, BC.LftVar.toFree?_monadLift] at hsp
      simp only [BC.Value.shrCore] at htypes
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      obtain ⟨hlen, hcomp⟩ := ih rfl BC.ExtSubtypeMode.isShared_sharedStrict
        (fun _ h => by cases h) Value.SatBelowMode.sharedStrict hsatU hsp.2 htypes
      refine ⟨hlen, fun i hi hi' => SharedSubtypeVTB.liftStrict Γ' hm ?_ (hcomp i hi hi')⟩
      exact (hsat.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hi)).shc
  | shrLoanRight ht _ ih =>
      intro values hv hm hρ hsat hsatU hsp types htypes
      subst ht
      exact ih hv hm hρ hsat hsatU hsp htypes
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro values hv hm hρ hsat hsatU hsp types htypes
      subst ht
      exact ih hv hm hρ hsat hsatU hsp htypes
  | bot ht _ | resBorrowRight ht _ _ =>
      intro values _ _ _ _ _ hsp
      subst ht
      simp [BC.Value.TupleSpine] at hsp
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | box hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro values hv'
      subst hv'
      cases hv

/-- **The content of a bounded view of a box at a box spine**, as
    `SharedSubtypeVTB.tuple_spine_fields`. -/
theorem SharedSubtypeVTB.box_spine_content {D : BC.DeclCtx} {Δ : TyVarCtx}
    {U : List (Option Lifetime)} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVTB D Δ U Γ m v τ → ∀ {child : Value}, v = .box child →
      m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ) →
      Value.SatBelowMode Γ ∅ m v → Value.SatBelowModes Γ ∅ U v →
      τ.BoxSpine Γ → ∀ {σ : BC.Value}, τ.shrCore = .box σ →
        SharedSubtypeVTB D Δ U Γ m child σ := by
  intro Γ m v τ h
  induction h with
  | box hv ht hs =>
      intro child hv' _ _ _ _ _ σ hσ
      rw [hv'] at hv
      cases hv
      subst ht
      cases hσ
      exact hs
  | existsSubsume hm' _ hs ih =>
      intro child hv hm hρ hsat hsatU hsp σ hσ
      obtain ⟨hsp₁, σ₁, σ', h₁, h₂, hc⟩ := hs.boxSpine_back ⟨rfl, rfl⟩ hρ hm hsp
      rw [hσ] at h₂
      cases h₂
      exact .existsSubsume hm' (ih hv hm hρ hsat hsatU hsp₁ h₁) hc
  | lower hm' hle hU _ ih =>
      intro child hv _ hρ _ hsatU hsp σ hσ
      exact .lower hm' hle hU (ih hv (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle))
        (hsatU _ hU (fun r _ => Finset.notMem_empty r)) hsatU hsp hσ)
  | @mutLoanRight _ Γ' _ _ _ _ _ ht _ ih =>
      intro child hv hm _ hsat hsatU hsp σ hσ
      subst ht hv
      simp only [BC.Value.BoxSpine, BC.LftVar.toFree?_monadLift] at hsp
      simp only [BC.Value.shrCore] at hσ
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      refine SharedSubtypeVTB.liftStrict Γ' hm ?_ (ih rfl BC.ExtSubtypeMode.isShared_sharedStrict
        (fun _ h => by cases h) Value.SatBelowMode.sharedStrict hsatU hsp.2 hσ)
      exact (hsat.sub (w := child) (fun _ => by rw [Value.sharedHiddenConstraints_box])).shc
  | shrLoanRight ht _ ih =>
      intro child hv hm hρ hsat hsatU hsp σ hσ
      subst ht
      exact ih hv hm hρ hsat hsatU hsp hσ
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro child hv hm hρ hsat hsatU hsp σ hσ
      subst ht
      exact ih hv hm hρ hsat hsatU hsp hσ
  | bot ht _ | resBorrowRight ht _ _ =>
      intro child _ _ _ _ _ hsp
      subst ht
      simp [BC.Value.BoxSpine] at hsp
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro child hv'
      subst hv'
      cases hv

/-- **The fields of a bounded view of a tuple at a tuple type**, in a shared mode whose
    `shared-exists` lifetime is live, under the saturation of the hidden constraints in the mode
    and below the bounds. -/
theorem SharedSubtypeVTB.tuple_fields {D : BC.DeclCtx} {Δ : TyVarCtx}
    {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {values : List Value} {types : List BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m (.tuple values) (.tuple types)) (hm : m.IsShared)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ)
    (hsat : Value.SatBelowMode Γ ∅ m (.tuple values))
    (hsatU : Value.SatBelowModes Γ ∅ U (.tuple values)) :
    ∃ _ : values.length = types.length, ∀ i (hi : i < values.length) (hi' : i < types.length),
      SharedSubtypeVTB D Δ U Γ m values[i] types[i] :=
  h.tuple_spine_fields rfl hm hρ hsat hsatU trivial rfl

/-- **The content of a bounded view of a box at a box type**, as
    `SharedSubtypeVTB.tuple_fields`. -/
theorem SharedSubtypeVTB.box_components {D : BC.DeclCtx} {Δ : TyVarCtx}
    {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVTB D Δ U Γ m (.box v) (.box τ)) (hm : m.IsShared)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ)
    (hsat : Value.SatBelowMode Γ ∅ m (.box v))
    (hsatU : Value.SatBelowModes Γ ∅ U (.box v)) :
    SharedSubtypeVTB D Δ U Γ m v τ :=
  h.box_spine_content rfl hm hρ hsat hsatU trivial rfl

end BorrowCheck.LLBCA

end
