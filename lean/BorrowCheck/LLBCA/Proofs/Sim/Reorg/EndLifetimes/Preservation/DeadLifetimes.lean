module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtModeChange

@[expose] public section

/-! Dead lifetimes replaced by `∅`: forgettability with a dead innermost
forgotten-borrow lifetime `μ^?`, and pinned shared views in `shared-exists(α)` for a
dead `α`.

When the lifetime `μ^?` of the innermost mutable borrow being forgotten is dead, the
constraints `μ^? ≤ η` that `Forgettable-Adt` / `ExtForgettable-Cons-Exists` add for the
hidden lifetimes `η⃗` hold anyway, so the derivation can be replayed at `μ^? = ∅`. -/

namespace BorrowCheck.BC

/-- Extending a context by `μ^? ≤ γ⃗` for a dead `μ^?` is extending it by `∅ ≤ γ⃗`: no
    constraint is added and nothing is killed. -/
theorem LftCtx.extend_leEach_dead {Γ : LftCtx} {μ : Option Lifetime} (hμ : LftDead Γ μ)
    (γs : List Lifetime) :
    Γ.extend [] (LftOptConstraint.leEach μ γs) =
      Γ.extend [] (LftOptConstraint.leEach none γs) := by
  rcases hμ with ⟨hm⟩ | _
  · simp only [LftCtx.extend, List.toFinset_nil, Finset.union_empty]
    congr 1
    · congr 2
      ext c
      simp [LftOptConstraint.leEach]
      intro x _ hc hs
      subst hc
      exact absurd hs hm
    · rw [Finset.filter_eq_empty_iff.mpr, Finset.filter_eq_empty_iff.mpr]
      · rintro x - ⟨c, hc, hsh, -⟩
        obtain ⟨γ', -, rfl⟩ := List.mem_map.mp hc
        cases hsh
      · rintro x hx ⟨c, hc, hsh, -⟩
        obtain ⟨γ', -, rfl⟩ := List.mem_map.mp hc
        cases hsh
        exact hm hx
  · rfl

/-- An extended forgettability derivation at a dead `μ^?` is one at `μ^? = ∅`. -/
theorem ExtForgettable.mu_dead_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hμ : LftDead Γ.ctx μ) (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ none Α inside τ := by
  -- `μ^?` is only consulted by ExtForgettable-Cons-Exists, whose context `Γ ∪ {μ^? ≤ γ⃗}`
  -- is `Γ ∪ {∅ ≤ γ⃗}` (`LftCtx.extend_leEach_dead`); ExtForgettable-MutableBorrow resets it.
  suffices H : LftDead Γ.ctx μ → ExtForgettable D Δ Γ none Α inside τ from H hμ
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ Α inside τ _ => LftDead Γ.ctx μ → ExtForgettable D Δ Γ none Α inside τ)
    (t := h)
  case var =>
    intro _ _ _ _ _ _ hv htv _
    exact .var hv htv
  case box =>
    intro _ _ _ _ _ _ hv _ ih hμ
    exact .box hv (ih hμ)
  case lit =>
    intro _ _ _ _ _ _ hv _
    exact .lit hv
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _
    exact .shrBorrow hv hnf
  case bot =>
    intro _ _ _ _ _ _ hv _
    exact .bot hv
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _
    exact .fnPtr hv hnf
  case tuple =>
    intro _ _ _ _ _ _ _ hv hsplit hlenΓ _ ih hμ
    exact .tuple hv hsplit hlenΓ
      (fun i hi => ih i hi (by rw [hsplit.ctx_eq i (by omega)]; exact hμ))
  case mutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hμ
    exact .mutLoan hv hnf (ih hμ) hor
  case shrLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hμ
    exact .shrLoan hv hnf (ih hμ) hor
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hsub hf _ _
    exact .mutBorrow hv hnf hsub hf
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hμ
    exact .resBorrow hv (ih hμ)
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hμ
    exact .resLoan hv (ih₁ hμ) (ih₂ hμ)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft hforg _ _
    exact .adt hv hd hlenα hlenτ hnfα hnfτ hlft hforg
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hμ
    exact .cons hv hd hlenτ hn hlenυ hsplit hlenΓ
      (fun k hk => ih k hk (by rw [hsplit.ctx_eq k (by omega)]; exact hμ))
  case consExists =>
    intro Γ _ μ _ _ _ _ _ _ _ _ γs _ hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hμ
    subst hΓ
    have heq : (Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs) =
        (Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach none γs) := by
      simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
        LftCtx.extend_leEach_dead hμ]
    refine .consExists hv hd hlenτ hn hlenυ hlenγ hsub hnodup rfl (heq ▸ hsplit) hlenΓ
      (fun k hk => ih k hk ?_)
    rw [hsplit.ctx_eq k (by omega)]
    exact (Ctx.Le.self_extend_nil _ _).lftDead hμ
  case struct =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hμ
    exact .struct hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ
      (fun k hk hk' => ih k hk hk' (by rw [hsplit.ctx_eq k hk]; exact hμ))
  case symbolic =>
    intro _ _ _ _ _ _ _ hv _
    exact .symbolic hv
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hμ
    exact .ifThenElse hv (ih₀ hμ) (ih₁ hμ)

/-- An extended forgettability derivation at `μ^? = ∅` is one at any dead `μ^?` (the
    converse of `ExtForgettable.mu_dead_none`). -/
theorem ExtForgettable.none_mu_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hμ : LftDead Γ.ctx μ) (h : ExtForgettable D Δ Γ none Α inside τ) :
    ExtForgettable D Δ Γ μ Α inside τ := by
  suffices H : (none : Option Lifetime) = none → LftDead Γ.ctx μ →
      ExtForgettable D Δ Γ μ Α inside τ from H rfl hμ
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ₀ Α inside τ _ =>
      μ₀ = none → LftDead Γ.ctx μ → ExtForgettable D Δ Γ μ Α inside τ)
    (t := h)
  case var =>
    intro _ _ _ _ _ _ hv htv _ _
    exact .var hv htv
  case box =>
    intro _ _ _ _ _ _ hv _ ih h0 hμ
    exact .box hv (ih h0 hμ)
  case lit =>
    intro _ _ _ _ _ _ hv _ _
    exact .lit hv
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _
    exact .shrBorrow hv hnf
  case bot =>
    intro _ _ _ _ _ _ hv _ _
    exact .bot hv
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _
    exact .fnPtr hv hnf
  case tuple =>
    intro _ _ _ _ _ _ _ hv hsplit hlenΓ _ ih h0 hμ
    exact .tuple hv hsplit hlenΓ
      (fun i hi => ih i hi h0 (by rw [hsplit.ctx_eq i (by omega)]; exact hμ))
  case mutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih h0 hμ
    exact .mutLoan hv hnf (ih h0 hμ) hor
  case shrLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih h0 hμ
    exact .shrLoan hv hnf (ih h0 hμ) hor
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hsub hf _ _ _
    exact .mutBorrow hv hnf hsub hf
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih h0 hμ
    exact .resBorrow hv (ih h0 hμ)
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ h0 hμ
    exact .resLoan hv (ih₁ h0 hμ) (ih₂ h0 hμ)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft hforg _ _ _
    exact .adt hv hd hlenα hlenτ hnfα hnfτ hlft hforg
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih h0 hμ
    exact .cons hv hd hlenτ hn hlenυ hsplit hlenΓ
      (fun k hk => ih k hk h0 (by rw [hsplit.ctx_eq k (by omega)]; exact hμ))
  case consExists =>
    intro Γ _ μ₀ _ _ _ _ _ _ _ _ γs _ hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _
      ih h0 hμ
    subst h0 hΓ
    have heq : (Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs) =
        (Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach none γs) := by
      simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
        LftCtx.extend_leEach_dead hμ]
    refine .consExists hv hd hlenτ hn hlenυ hlenγ hsub hnodup rfl (heq ▸ hsplit) hlenΓ
      (fun k hk => ih k hk rfl ?_)
    rw [hsplit.ctx_eq k (by omega)]
    exact (Ctx.Le.self_extend_nil _ _).lftDead hμ
  case struct =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih h0
      hμ
    exact .struct hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ
      (fun k hk hk' => ih k hk hk' h0 (by rw [hsplit.ctx_eq k hk]; exact hμ))
  case symbolic =>
    intro _ _ _ _ _ _ _ hv _ _
    exact .symbolic hv
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ h0 hμ
    exact .ifThenElse hv (ih₀ h0 hμ) (ih₁ h0 hμ)

/-- `ExtForgettable.of_extSubtype` at an arbitrary innermost forgotten borrow `μ^?`. -/
theorem ExtForgettable.of_extSubtype_mu {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) Α' .regular a b)
    (hb : ExtForgettable D Δ (.ext Γ) μ Α inside b) :
    ExtForgettable D Δ (.ext Γ) μ Α inside a :=
  (ExtForgettable.of_extSubtype hD hwa h (hb.mu_plain ⟨rfl, rfl⟩ none)).mu_plain ⟨rfl, rfl⟩ μ

/-- Extended forgettability at `μ^?` is extended forgettability at `endLft(Γ, μ^?)`. -/
theorem ExtForgettable.mu_endLft {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ (LftCtx.endLft Γ.ctx μ) Α inside τ := by
  by_cases hd : LftDead Γ.ctx μ
  · rw [LftCtx.endLft, if_pos hd]
    exact h.mu_dead_none hd
  · rw [LftCtx.endLft, if_neg hd]
    exact h

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The pinned view of a shared borrow whose lifetime is dead survives replacing that
    lifetime by `∅` in the mode of the view: a dead `α` and `∅` are equivalent in `Γ`
    (`ExtSubtype.sharedExists_equiv`, for a well-formed source). -/
theorem ExtSubtype.sharedExists_dead_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ₀ τ : BC.Value} (hD : D.WellFormed) (hdead : BC.LftDead Γ α)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists α) τ₀ τ)
    (hw : τ₀.WellFormed D Δ.toBC) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists none) τ₀ τ :=
  BC.ExtSubtype.sharedExists_equiv hD ⟨.deadLe hdead, .deadLe .empty⟩ h hw

/-- An LLBCα forgettability derivation at a dead `μ^?` is one at `μ^? = ∅`. -/
theorem Forgettable.mu_dead_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool} {v : Value}
    (hμ : BC.LftDead Γ.ctx μ) (h : Forgettable D Δ Γ μ Α Y inside v) :
    Forgettable D Δ Γ none Α Y inside v := by
  -- `μ^?` is only consulted by Forgettable-Adt, whose context `Γ ∪ {μ^? ≤ η⃗}` is
  -- `Γ ∪ {∅ ≤ η⃗}` (`BC.LftCtx.extend_leEach_dead`), and by the BC premises
  -- (`BC.ExtForgettable.mu_dead_none`); the mutable-borrow rules reset it.
  suffices H : BC.LftDead Γ.ctx μ → Forgettable D Δ Γ none Α Y inside v from H hμ
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ μ Α Y inside v _ => BC.LftDead Γ.ctx μ → Forgettable D Δ Γ none Α Y inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr =>
    intros
    rename_i hv _
    exact .fnPtr hv
  case ifThenElse =>
    intros
    rename_i hs _ hτ ih hμ
    exact .ifThenElse hs (ih hμ) (BC.ExtForgettable.mu_dead_none hμ hτ)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case ghost => intros; trivial
  case lit =>
    intros
    rename_i hv _
    exact .lit hv
  case var =>
    intros
    rename_i hv htv _
    exact .var hv htv
  case tuple =>
    intros
    rename_i hv hlenY hsumY hfund _ ih hμ
    exact .tuple hv hlenY hsumY hfund (fun i hi hi' => ih i hi hi' hμ)
  case mutBorrow =>
    intros
    rename_i hv hsub hc _ _
    exact .mutBorrow hv hsub hc
  case deadMutBorrow =>
    intros
    rename_i hv hnf _
    exact .deadMutBorrow hv hnf
  case mutLoan =>
    intros
    rename_i hv hf hμ
    exact .mutLoan hv (BC.ExtForgettable.mu_dead_none hμ hf)
  case cyclicMutLoan =>
    intros
    rename_i hv hf hμ
    exact .cyclicMutLoan hv (BC.ExtForgettable.mu_dead_none hμ hf)
  case cyclicMutBorrow =>
    intros
    rename_i hv hch hfv _ _
    exact .cyclicMutBorrow hv hch hfv
  case virtualMutLoan =>
    intros
    rename_i hv hf _ ih hμ
    exact .virtualMutLoan hv (BC.ExtForgettable.mu_dead_none hμ hf) (ih hμ)
  case fakeMutLoan =>
    intros
    rename_i hv hor _ ih hμ
    exact .fakeMutLoan hv hor (ih hμ)
  case shrLoan =>
    intros
    rename_i hv hor _ ih hμ
    exact .shrLoan hv hor (ih hμ)
  case shrBorrow =>
    intros
    rename_i hv _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv _
    exact .deadShrBorrow hv
  case box =>
    intros
    rename_i hv _ ih hμ
    exact .box hv (ih hμ)
  case adt =>
    intros
    rename_i Γ μ _ _ _ _ _ _ _ _ _ _ _ ηs _ _ hv hd hcons hlenτ hn hlenvs hfold hΓ' hlenY
      hconsY hnconsY _ ih hμ
    subst hΓ'
    have heq : Γ.extendC (BC.LftOptConstraint.leEach μ ηs) =
        Γ.extendC (BC.LftOptConstraint.leEach none ηs) := by
      simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.LftCtx.extend_leEach_dead hμ]
    refine .adt hv hd hcons hlenτ hn hlenvs (fun hc => ?_) rfl hlenY hconsY hnconsY
      (fun k hk hk' => ?_)
    · obtain ⟨αs, h₁, h₂, hf⟩ := hfold hc
      exact ⟨αs, h₁, h₂, BC.ExtForgettable.mu_dead_none hμ hf⟩
    · rw [← heq]
      exact ih k hk hk' ((BC.Ctx.Le.self_extend_nil _ _).lftDead hμ)
  case bot =>
    intros
    rename_i hv _
    exact .bot hv
  case resLoan =>
    intros
    rename_i hv hsub hc hf _ hμ
    exact .resLoan hv hsub hc (BC.ExtForgettable.mu_dead_none hμ hf)
  case resBorrow =>
    intros
    rename_i hv hf hμ
    exact .resBorrow hv (BC.ExtForgettable.mu_dead_none hμ hf)
  case activatedResLoan =>
    intros
    rename_i hv hnf hf _ ih hμ
    exact .activatedResLoan hv hnf (BC.ExtForgettable.mu_dead_none hμ hf) (ih hμ)
  case ghost =>
    intros
    rename_i hv _ ih hμ
    exact .ghost hv (ih hμ)
  case activatedResBorrow =>
    intros
    rename_i hv hf _ ih hμ
    exact .activatedResBorrow hv (BC.ExtForgettable.mu_dead_none hμ hf) (ih hμ)
  case cyclicResLoan =>
    intros
    rename_i hv hf hμ
    exact .cyclicResLoan hv (BC.ExtForgettable.mu_dead_none hμ hf)
  case cyclicResBorrow =>
    intros
    rename_i hv hf hμ
    exact .cyclicResBorrow hv (BC.ExtForgettable.mu_dead_none hμ hf)

/-- An LLBCα forgettability derivation at `μ^? = ∅` is one at any dead `μ^?` (the converse of
    `Forgettable.mu_dead_none`). -/
theorem Forgettable.none_mu_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool} {v : Value}
    (hμ : BC.LftDead Γ.ctx μ) (h : Forgettable D Δ Γ none Α Y inside v) :
    Forgettable D Δ Γ μ Α Y inside v := by
  suffices H : (none : Option Lifetime) = none → BC.LftDead Γ.ctx μ →
      Forgettable D Δ Γ μ Α Y inside v from H rfl hμ
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ μ₀ Α Y inside v _ =>
      μ₀ = none → BC.LftDead Γ.ctx μ → Forgettable D Δ Γ μ Α Y inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr =>
    intros
    rename_i hv _ _
    exact .fnPtr hv
  case ifThenElse =>
    intros
    rename_i hs _ hτ ih h0 hμ
    subst h0
    exact .ifThenElse hs (ih rfl hμ) (BC.ExtForgettable.none_mu_dead hμ hτ)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case ghost => intros; trivial
  case lit =>
    intros
    rename_i hv _ _
    exact .lit hv
  case var =>
    intros
    rename_i hv htv _ _
    exact .var hv htv
  case tuple =>
    intros
    rename_i hv hlenY hsumY hfund _ ih h0 hμ
    exact .tuple hv hlenY hsumY hfund (fun i hi hi' => ih i hi hi' h0 hμ)
  case mutBorrow =>
    intros
    rename_i hv hsub hc _ _ _
    exact .mutBorrow hv hsub hc
  case deadMutBorrow =>
    intros
    rename_i hv hnf _ _
    exact .deadMutBorrow hv hnf
  case mutLoan =>
    intros
    rename_i hv hf h0 hμ
    subst h0
    exact .mutLoan hv (BC.ExtForgettable.none_mu_dead hμ hf)
  case cyclicMutLoan =>
    intros
    rename_i hv hf h0 hμ
    subst h0
    exact .cyclicMutLoan hv (BC.ExtForgettable.none_mu_dead hμ hf)
  case cyclicMutBorrow =>
    intros
    rename_i hv hch hfv _ _ _
    exact .cyclicMutBorrow hv hch hfv
  case virtualMutLoan =>
    intros
    rename_i hv hf _ ih h0 hμ
    subst h0
    exact .virtualMutLoan hv (BC.ExtForgettable.none_mu_dead hμ hf) (ih rfl hμ)
  case fakeMutLoan =>
    intros
    rename_i hv hor _ ih h0 hμ
    exact .fakeMutLoan hv hor (ih h0 hμ)
  case shrLoan =>
    intros
    rename_i hv hor _ ih h0 hμ
    exact .shrLoan hv hor (ih h0 hμ)
  case shrBorrow =>
    intros
    rename_i hv _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv _ _
    exact .deadShrBorrow hv
  case box =>
    intros
    rename_i hv _ ih h0 hμ
    exact .box hv (ih h0 hμ)
  case adt =>
    intros
    rename_i Γ μ₀ _ _ _ _ _ _ _ _ _ _ _ ηs _ _ hv hd hcons hlenτ hn hlenvs hfold hΓ' hlenY
      hconsY hnconsY _ ih h0 hμ
    subst hΓ' h0
    have heq : Γ.extendC (BC.LftOptConstraint.leEach μ ηs) =
        Γ.extendC (BC.LftOptConstraint.leEach none ηs) := by
      simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.LftCtx.extend_leEach_dead hμ]
    refine .adt hv hd hcons hlenτ hn hlenvs (fun hc => ?_) rfl hlenY hconsY hnconsY
      (fun k hk hk' => ?_)
    · obtain ⟨αs, h₁, h₂, hf⟩ := hfold hc
      exact ⟨αs, h₁, h₂, BC.ExtForgettable.none_mu_dead hμ hf⟩
    · rw [heq]
      exact ih k hk hk' rfl ((BC.Ctx.Le.self_extend_nil _ _).lftDead hμ)
  case bot =>
    intros
    rename_i hv _ _
    exact .bot hv
  case resLoan =>
    intros
    rename_i hv hsub hc hf _ h0 hμ
    subst h0
    exact .resLoan hv hsub hc (BC.ExtForgettable.none_mu_dead hμ hf)
  case resBorrow =>
    intros
    rename_i hv hf h0 hμ
    subst h0
    exact .resBorrow hv (BC.ExtForgettable.none_mu_dead hμ hf)
  case activatedResLoan =>
    intros
    rename_i hv hnf hf _ ih h0 hμ
    subst h0
    exact .activatedResLoan hv hnf (BC.ExtForgettable.none_mu_dead hμ hf) (ih rfl hμ)
  case ghost =>
    intros
    rename_i hv _ ih h0 hμ
    exact .ghost hv (ih h0 hμ)
  case activatedResBorrow =>
    intros
    rename_i hv hf _ ih h0 hμ
    subst h0
    exact .activatedResBorrow hv (BC.ExtForgettable.none_mu_dead hμ hf) (ih rfl hμ)
  case cyclicResLoan =>
    intros
    rename_i hv hf h0 hμ
    subst h0
    exact .cyclicResLoan hv (BC.ExtForgettable.none_mu_dead hμ hf)
  case cyclicResBorrow =>
    intros
    rename_i hv hf h0 hμ
    subst h0
    exact .cyclicResBorrow hv (BC.ExtForgettable.none_mu_dead hμ hf)

end BorrowCheck.LLBCA

end
