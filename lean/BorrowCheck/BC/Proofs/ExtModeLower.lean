module

public import BorrowCheck.BC.Proofs.ExtModeChange

@[expose] public section

/-!
# Extended subtyping: lowering a shared mode to a dead lifetime

A derivation in a shared mode (`shared-strict` or `shared-exists(μ^?)`) is a derivation in
`shared-exists(r^?)` for any dead `r^?` the context does not forbid: crossing a mutable borrow
or a reserved loan in `shared-exists(r^?)` stays in `shared-exists(r^?)` (a dead lifetime is
below every lifetime), and the `-Exists` rules ask the mode lifetime to be below a lifetime of
the target, which a dead lifetime is. The `-View` rules are the exception: their target
instantiates the existential lifetimes of a constructor with the mode lifetime.
-/

namespace BorrowCheck.BC

/-- A shared mode crossed with any lifetime is shared. -/
theorem ExtSubtypeMode.isShared_cross_sharedExists (Γ : LftCtx) (ρ β : Option Lifetime) :
    (ExtSubtypeMode.cross Γ (.sharedExists ρ) β).IsShared := by
  simp only [ExtSubtypeMode.cross]
  split_ifs
  · exact Or.inr ⟨ρ, rfl⟩
  · exact Or.inr ⟨β, rfl⟩
  · exact Or.inl rfl

/-- Crossing any lifetime in the mode of a dead lifetime keeps the mode. -/
theorem ExtSubtypeMode.cross_sharedExists_dead {Γ : LftCtx} {r : Option Lifetime}
    (hd : LftDead Γ r) (β : Option Lifetime) :
    ExtSubtypeMode.cross Γ (.sharedExists r) β = .sharedExists r := by
  simp only [ExtSubtypeMode.cross, if_pos (LftLe.deadLe hd : LftLe Γ r β)]

private theorem isShared_ne_fnptr {m : ExtSubtypeMode} (hm : m.IsShared) : m ≠ .fnptr := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact fun h => by cases h
  · exact fun h => by cases h

/-- **Lowering a shared mode to a dead lifetime**: a derivation in a shared mode is one in
    `shared-exists(r^?)` for a dead `r^?` that the context does not forbid. The `-View` rules
    are not covered. -/
theorem ExtSubtype.lower_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hm : m.IsShared)
    {r : Option Lifetime} (hd : LftDead Γ.ctx r) (hnfr : Γ.NotForbidden r) :
    ExtSubtype D Δ Γ Α (.sharedExists r) τ τ' := by
  suffices H : m.IsShared → ∀ {r : Option Lifetime}, LftDead Γ.ctx r → Γ.NotForbidden r →
      ExtSubtype D Δ Γ Α (.sharedExists r) τ τ' from H hm hd hnfr
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m τ τ' _ => m.IsShared → ∀ {r : Option Lifetime},
      LftDead Γ.ctx r → Γ.NotForbidden r → ExtSubtype D Δ Γ Α (.sharedExists r) τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ _ _
    exact .refl he₀ he₁ hnf
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro Γ _ _ _ _ _ _ _ ih₀ ih₁ hm _ hd hnfr
    have hnfs : Γ.seal.NotForbidden _ := hnfr.mono (ExtLftCtx.forbidden_seal Γ).le
    exact .transRule (ih₀ hm hd hnfs) (ih₁ hm hd hnfs)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf hp hc _ _ hm _ _ _
    exact .mutBorrow he₀ he₁ hge hnf (by rw [hm.strict_eq] at hp; exact hp)
      (by rw [hm.strict_eq] at hc; exact hc)
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf hp _ hm _ _ _
    have hs : ∀ m : ExtSubtypeMode, m.IsShared → m.share β = .sharedExists β := by
      intro m hm
      simp [ExtSubtypeMode.share, isShared_ne_fnptr hm]
    exact .shrBorrow he₀ he₁ hge hnf (by
      rw [hs _ (Or.inr ⟨_, rfl⟩)]
      rw [hs _ hm] at hp
      exact hp)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf hp _ hm _ _ _
    exact .mutLoan he₀ he₁ hle hnf (by rw [hm.strict_eq] at hp; exact hp)
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf hp hf _ _ hm _ _ _
    exact .resBorrow he₀ he₁ hle hge hnf (by rw [hm.strict_eq] at hp; exact hp)
      (by rw [hm.strict_eq] at hf; exact hf)
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf _ _ _ _
    exact .resBorrowActivate he₀ he₁ (fun h => by cases h) hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ _ _
    exact .resBorrowRight he₀ he₁ hnf
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf hp hc hf _ _ _ hm _ _ _
    exact .resLoan he₀ he₁ hge hle hnf (by rw [hm.strict_eq] at hp; exact hp)
      (by rw [hm.strict_eq] at hc; exact hc) (by rw [hm.strict_eq] at hf; exact hf)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hle hnf hcf hforget hf _ hm _ _ _
    exact .resLoanActivate he₀ he₁ (fun h => by cases h) hdead hle hnf hcf hforget
      (by rw [hm.strict_eq] at hf; exact hf)
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hnfp hnfc hpc hcf _ _ _ _
    exact .resLoanDeadRight he₀ he₁ (fun h => by cases h) hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro Γ _ _ _ _ _ α _ _ he₀ he₁ hle hnf _ ih hm _ hd hnfr
    exact .shrLoan he₀ he₁ hle hnf
      (ih hm hd (hnfr.mono (ExtLftCtx.forbidden_restrict Γ _).le))
  case shrLoanSubsumed =>
    intro Γ _ _ _ _ _ α _ _ he₀ he₁ _ hβ hle hnf _ ih hm _ hd hnfr
    exact .shrLoanSubsumed he₀ he₁ (fun h => by cases h) hβ hle hnf
      (ih hm hd (hnfr.mono (ExtLftCtx.forbidden_restrict Γ _).le))
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hm _ hd hnfr
    exact .box he₀ he₁ (ih hm hd hnfr)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hforget hc _ _ _ _ _
    exact .bot he₀ he₁ hforget hc (fun h => by cases h)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hp _ hm _ _ _
    exact .mutLoanDeadLeft he₀ he₁ (fun h => by cases h) hdead
      (by rw [hm.strict_eq] at hp; exact hp)
  case shrLoanDeadLeft =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ hdead _ ih hm _ hd hnfr
    exact .shrLoanDeadLeft he₀ he₁ (fun h => by cases h) hdead
      (ih hm hd (hnfr.mono (ExtLftCtx.forbidden_restrict Γ _).le))
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hnf hp hforget _ hm _ _ _
    exact .mutLoanRight he₀ he₁ (fun h => by cases h) hnf
      (by rw [hm.strict_eq] at hp; exact hp) hforget
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf hp _ hm _ _ _
    exact .mutLoanSame he₀ he₁ hnf (by rw [hm.strict_eq] at hp; exact hp)
  case shrLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ hnf _ ih hm _ hd hnfr
    exact .shrLoanRight he₀ he₁ hnf
      (ih hm hd (hnfr.mono (ExtLftCtx.forbidden_restrict Γ _).le))
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen hsplit hlenΓ _ ih hm _ hd hnfr
    exact .tuple he₀ he₁ hlen hsplit hlenΓ (fun i hi =>
      ih i hi hm ((hsplit.ctx_eq i (by omega)).symm ▸ hd)
        (hnfr.mono (hsplit.forbidden_subset i (by omega))))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps _ hm _ _ _
    exact .adt he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ (by rw [hm.strict_eq] at hps; exact hps)
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hm _ hd hnfr
    exact .cons he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ (fun k hk =>
      ih k hk hm ((hsplit.ctx_eq k (by omega)).symm ▸ hd)
        (hnfr.mono (hsplit.forbidden_subset k (by omega))))
  case consAdt =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ _ γs _ he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm _ hdr hnfr
    exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα hnfτ hf hlenυ hsplit
      hlenΓ (fun k hk hk' =>
        ih k hk hk' hm ((hsplit.ctx_eq k (by omega)).symm ▸ hdr)
          ((hnfr.mono (ExtLftCtx.forbidden_withExists_diff_subset Γ _)).mono
            (hsplit.forbidden_subset k (by omega))))
  case adtStruct =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ γs _ he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm _ hdr hnfr
    exact .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ hf hlenυ
      hsplit hlenΓ (fun k hk hk' =>
        ih k hk hk' hm ((hsplit.ctx_eq k (by omega)).symm ▸ hdr)
          ((hnfr.mono (ExtLftCtx.forbidden_withExists_diff_subset Γ _)).mono
            (hsplit.forbidden_subset k (by omega))))
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ''
      hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _ _ _ _
    exact .fnPtr hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat
      hargs hret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
    exact .symbolicElim he₀ he₁ (fun h => by cases h)
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm _ hd hnfr
    exact .symbolicSubtype he₀ he₁ (fun h => by cases h) (ih hm hd hnfr)
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm _ hd hnfr
    exact .ifThenElse he₀ he₁ (ih₀ hm hd hnfr) (ih₁ hm hd hnfr)
  case sharedShrLoanLeft =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ ih hm _ hd hnfr
    exact .sharedShrLoanLeft he₀ he₁ (Or.inr ⟨_, rfl⟩)
      (ih hm hd (hnfr.mono (ExtLftCtx.forbidden_restrict Γ _).le))
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _ _ _ _
    exact .sharedBot he₀ he₁ (Or.inr ⟨_, rfl⟩) hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hnf hp _ _ _ _ _
    exact .sharedMutLoanRight he₀ he₁ (Or.inr ⟨_, rfl⟩) hnf hp
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hge hle hnf hp hc hf _ _ _ _ _ _
    exact .sharedResLoan he₀ he₁ (Or.inr ⟨_, rfl⟩) hge hle hnf hp hc hf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hpc hcf _ _ _ _
    exact .sharedResLoanActivate he₀ he₁ (Or.inr ⟨_, rfl⟩) hdead hnf hpc hcf
  case mutBorrowExists =>
    intro Γ _ _ _ _ ρ _ β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc _ _ hd hnfr
    subst hmρ
    exact .mutBorrowExists he₀ he₁ rfl hge hnf hcp (by
      rw [ExtSubtypeMode.cross_sharedExists_dead hd]
      exact ihc (ExtSubtypeMode.isShared_cross_sharedExists _ _ _) hd hnfr)
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hnf hp _ _ _ hd hnfr
    exact .sharedMutLoanExists he₀ he₁ rfl (.deadLe hd) ⟨hnf.1, hnfr, hnf.2.2⟩ hp
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ _ α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge _ hnf hcp _ hf ihc _ _ _ hd hnfr
    subst hmρ
    exact .sharedResLoanExists he₀ he₁ rfl hge (.deadLe hd)
      ⟨hnf.1, hnf.2.1, hnfr, hnf.2.2.2⟩ hcp (by
        rw [ExtSubtypeMode.cross_sharedExists_dead hd]
        exact ihc (ExtSubtypeMode.isShared_cross_sharedExists _ _ _) hd hnfr) hf
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hge hnf hcp hcf _ _ hd hnfr
    exact .sharedResBorrowExists he₀ he₁ rfl (.deadLe hd) hge
      ⟨hnf.1, hnfr, hnf.2.2⟩ hcp hcf
  case sharedAdtStructView =>
    intros
    -- TODO(exadt-w4): ExtSubtype-Shared-Adt-Struct-View instantiates the existential
    -- lifetimes of the structure with the mode lifetime `μ^?`; in `shared-exists(r^?)` it
    -- would instantiate them with `r^?`, a different target. Needs the view replaced by
    -- ExtSubtype-Adt-Struct binding a fresh alias of `μ^?` (a pinned chain, w1 Session 46),
    -- which this single-derivation statement cannot express.
    sorry
  case sharedConsAdtView =>
    intros
    -- TODO(exadt-w4): ExtSubtype-Shared-Cons-Adt-View, as Shared-Adt-Struct-View above: the
    -- target instantiates the existential lifetimes with the mode lifetime `μ^?`.
    sorry
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

end BorrowCheck.BC
