/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetBase — elementary facts on the mixed
  forgettability `⊢_G^inside τ ≤ ⊥` (`doc/Proofs/llbca.typ`, `fig-llbca-mixed-forget`), as
  BC's (`BC.Forgettable.{inside_true, change_indices, mono_inside}`,
  `BC.Subtype.kill_filterLe`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp)

/-- A mixed forgettability outside an indirection holds inside one. -/
theorem ForgettableMixed.inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α false τ) : ForgettableMixed D Δ Γ G Α true τ := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun Γ G Α inside τ _ => inside = false → ForgettableMixed D Δ Γ G Α true τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ h rfl
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case fnPtr => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; rename_i hv hc _; exact .var hv hc
  case fBox => intros; rename_i hv hinner _ _; exact .box hv hinner
  case fLit => intros; rename_i hv _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _; exact .bot hv
  case fFnPtr => intros; rename_i hv _; exact .fnPtr hv
  case fTuple => intros; rename_i hv _ ih hins; exact .tuple hv (fun i hi => ih i hi hins)
  case fMutLoan => intros; rename_i hv _ _ ih hins; exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan => intros; rename_i hv _ _ ih hins; exact .shrLoan hv (ih hins) (Or.inl rfl)
  case fMutBorrow => intros; rename_i hv hsub hinner _ _ _; exact .mutBorrow hv hsub hinner
  case fResBorrow => intros; rename_i hv _ ih hins; exact .resBorrow hv (ih hins)
  case fResLoan => intros; rename_i hv _ _ ihc ihf hins; exact .resLoan hv (ihc hins) (ihf hins)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft hfields _ _
    exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih hins
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hins
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk hins)
  case fSymbolic => intros; rename_i hv _; exact .symbolic hv
  case fIfThenElse => intros; rename_i hv _ _ ih₀ ih₁ hins; exact .ifThenElse hv (ih₀ hins) (ih₁ hins)

/-- A mixed forgettability outside an indirection holds at any `inside`. -/
theorem ForgettableMixed.change_indices {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α false τ) : ForgettableMixed D Δ Γ G Α inside τ := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

/-- Mixed forgettability at a smaller `inside` flag holds at a larger one. -/
theorem ForgettableMixed.mono_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside inside' : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ) (hle : inside = true → inside' = true) :
    ForgettableMixed D Δ Γ G Α inside' τ := by
  cases inside with
  | false => exact h.change_indices
  | true => rw [hle rfl]; exact h

/-- After killing `α`, every member of a filter below `α` is dead, so a mixed derivation at
    that filter is one at `∅` (as `BC.Subtype.kill_filterLe`). -/
theorem SubtypeMixed.kill_filterLe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {α : Option BC.Lifetime} {Α : BC.LftSet}
    {τ τ' : BC.Value} (hle : ∀ {β}, LftLe Γ₀ β α → LftLe Γ.toLftCtx β α)
    (h : SubtypeMixed D Δ (Γ.kill α) G (BC.LftSet.filterLe Γ₀ α Α) τ τ') :
    SubtypeMixed D Δ (Γ.kill α) G ∅ τ τ' :=
  h.change_alpha fun _ hβ => Or.inr (LftDead.of_le_kill
    ((hle (BC.LftSet.le_of_mem_filterLe hβ)).kill_mono α))

end BorrowCheck.LLBCA

end
