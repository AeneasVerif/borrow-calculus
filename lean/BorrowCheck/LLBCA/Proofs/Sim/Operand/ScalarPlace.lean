/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.ScalarPlace — a shared view of a place at a scalar type
  below dead loans is realized by a physical literal, through SharedSubtype-Exists-Subsume and
  SharedSubtype-Lower (the BC steps absorbed keep the scalar core and relaxed copyability
  backwards, and the scalar observation forwards). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Typing.SharedScalarInversion
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessExt

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem copyableD_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {μ τ : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m μ τ) (hm : ExtModeLive Γ m)
    (hc : τ.CopyableD Γ Δ.toBC) : μ.CopyableD Γ Δ.toBC :=
  h.copyableD_live hm.2 (fun _ hd => BC.LftCtx.kill_eq_of_dead hd) hc

private theorem copyableD_mutLoan_dead {Γ : LftCtx} {Δ₀ : BC.TyVarCtx} {β : Option Lifetime}
    {τ : BC.Value} (h : (BC.Value.mutLoan β τ).CopyableD Γ Δ₀) : BC.LftDead Γ β := by
  obtain ⟨⟨b, hb, hd⟩, -⟩ := h
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hb
  subst hb
  exact hd

private theorem copyableD_resLoan_dead {Γ : LftCtx} {Δ₀ : BC.TyVarCtx}
    {α β : Option Lifetime} {p c f : BC.Value}
    (h : (BC.Value.resLoan α p c β f).CopyableD Γ Δ₀) : BC.LftDead Γ β := by
  obtain ⟨⟨b, hb, hd⟩, -⟩ := h
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hb
  subst hb
  exact hd

/-- A shared view, in a live shared mode, of a place at a scalar type below dead loans
    (`CopyableD` and `ScalarCore`) is realized by a physical literal admitted by the type,
    carrying the symbol of a symbolic core. -/
theorem normalize_scalar_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre ρ : Path} {root v : Value} {P : Projs} {k : Capa} {π : Path}
    {m : BC.ExtSubtypeMode} {τ : BC.Value} {S : Option SymbolId}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic) (hm : ExtModeLive Γ m)
    (hcap : k = .immut ∨ ∃ γ, k = .deref γ)
    (hroot : EnvRead Ω ρ root)
    (hpl : PlaceEval Γ Ω pre root P k v π)
    (hrel : SharedSubtypeVT D Δ Γ m v τ)
    (hal : v.AllValidLifetimes Γ)
    (hcp : τ.CopyableD Γ Δ.toBC) (hsc : τ.ScalarCore S) :
    ∃ q lv π_v, PlaceEval Γ Ω pre root P k (.lit q lv) π_v ∧ τ.ScalarAdmits lv.lit ∧
      ∀ s, S = some s → ∃ vis, q = some (s, vis) := by
  induction hrel generalizing pre ρ root P k π with
  | lit hv ht hs =>
      subst hv ht
      refine ⟨none, _, π, hpl, hs.scalarAdmits _ (Or.inl rfl), fun s hS => ?_⟩
      simp only [BC.Value.ScalarCore] at hsc
      simp [hsc] at hS
  | symbolicElim hv ht hs =>
      subst hv ht
      refine ⟨_, _, π, hpl, hs.litNone_scalarAdmits, fun s hS => ?_⟩
      simp only [BC.Value.ScalarCore] at hsc
      simp [hsc] at hS
  | symbolicSubtype hv ht hs =>
      subst hv ht
      refine ⟨_, _, π, hpl, hs.litNone_scalarAdmits, fun s hS => ?_⟩
      simp only [BC.Value.ScalarCore] at hsc
      rcases hsc with h | h
      · simp [h] at hS
      · rw [h] at hS
        cases hS
        exact ⟨_, rfl⟩
  | botEnter hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal hcp hsc
  | shrLoanLeft hv hi ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2 hcp hsc
  | shrLoan hv ht hi ih =>
      subst hv ht
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2 hcp.2 hsc
  | virtualMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1 hcp hsc
  | fakeMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 hcp hsc
  | fakeMutLoan hv ht _ hi ih =>
      subst hv ht
      exact ih hwf hm.strict hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 hcp.2 hsc
  | fakeMutLoanExists hv ht _ _ hi ih =>
      subst hv ht
      exact ih hwf (ExtModeLive.sharedStrict _) hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 hcp.2 hsc
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1 hcp hsc
  | activatedResLoan hv ht _ _ _ hi ih =>
      subst hv ht
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1 hcp hsc
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1 hcp hsc
  | ghost hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterGhost rfl (.base rfl rfl))) hal hcp hsc
  | lower hmρ hle hi ih =>
      exact ih hwf ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
          cases h
          exact hm.2 _ hmρ (BC.LftDead.leDead hd hle)⟩ hcap hroot hpl hal hcp hsc
  | existsSubsume _ hi hs ih =>
      obtain ⟨q, lv, π_v, hp, hadm, htag⟩ := ih hwf hm hcap hroot hpl hal
        (copyableD_ext hs hm hcp) (hs.scalarCore_back hsc)
      exact ⟨q, lv, π_v, hp, hs.scalarAdmits _ hadm, htag⟩
  | mutLoanRight ht hi ih =>
      subst ht
      have hd := copyableD_mutLoan_dead hcp
      have e := LftCtx.kill_eq_of_dead hd
      rw [e] at ih
      exact ih hwf (ExtModeLive.sharedStrict _) hcap hroot hpl hal hcp.2 hsc
  | shrLoanRight ht hi ih =>
      subst ht
      exact ih hwf hm hcap hroot hpl hal hcp.2 hsc
  | resLoanDeadRight ht _ _ _ hi ih =>
      subst ht
      exact ih hwf hm hcap hroot hpl hal
        ⟨hcp.1, hcp.2⟩ hsc
  | resLoan hv ha hb hp hc hmem hs =>
      subst hv
      exact ((copyableD_resLoan_dead (copyableD_ext hs hm hcp)).leDead hb).not_live
        hal.2.2.1 |>.elim
  | resLoanExists hv hmρ _ ha hb hp hc hmem hs =>
      exact (hm.2 _ hmρ ((copyableD_resLoan_dead (copyableD_ext hs hm hcp)).leDead hb)).elim
  | cyclicResLoan hv hb hmem hs =>
      subst hv
      exact ((copyableD_mutLoan_dead (copyableD_ext hs hm hcp)).leDead hb).not_live
        hal.1 |>.elim
  | cyclicResLoanExists hv hmρ hb hmem hs =>
      exact (hm.2 _ hmρ ((copyableD_mutLoan_dead (copyableD_ext hs hm hcp)).leDead hb)).elim
  | mutLoan hv hle hmem hs | virtualMutLoan hv hle hmem hs =>
      subst hv
      exact (not_dead_of_live_le hal.1 hle
        (copyableD_mutLoan_dead (copyableD_ext hs hm hcp))).elim
  | mutLoanExists hv hmρ hle hmem hs | virtualMutLoanExists hv hmρ hle hmem hs =>
      exact (hm.2 _ hmρ ((copyableD_mutLoan_dead (copyableD_ext hs hm hcp)).leDead hle)).elim
  | resBorrow hv ha hb hmem hf hs =>
      exact (copyableD_ext hs hm hcp).elim
  | resBorrowExists hv hmρ ha hb hmem hc hs =>
      exact (copyableD_ext hs hm hcp).elim
  | cyclicMutLoan hv hmem hs =>
      subst hv
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      exact (sharedView_not_copyableD hwf hclosed hacyc hr hmem hm.2 hs hcp).elim
  | resBorrowRight ht _ _ | bot ht _ =>
      subst ht
      exact hcp.elim
  | var _ ht | tuple _ ht | mutBorrow _ ht | mutBorrowExists _ ht | cyclicMutBorrow _ ht
  | cyclicMutBorrowExists _ ht | deadMutBorrow _ ht | deadMutBorrowExists _ ht | shrBorrow _ ht
  | deadShrBorrow _ ht | box _ ht | botBot _ ht | adt _ ht | adtView _ ht | cons _ ht
  | activatedResBorrow _ ht | cyclicResBorrow _ ht | cyclicResBorrowExists _ ht
  | ifThenElseTrue _ ht | ifThenElseFalse _ ht | fnPtr _ ht =>
      subst ht
      simp [BC.Value.ScalarCore] at hsc

end BorrowCheck.LLBCA

end
