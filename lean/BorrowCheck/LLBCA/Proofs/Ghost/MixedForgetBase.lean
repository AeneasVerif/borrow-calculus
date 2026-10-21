/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetBase — elementary facts on the mixed
  forgettability `⊢_G^inside τ ≤ ⊥` (`doc/Proofs/llbca.typ`, `fig-llbca-mixed-forget`), as
  BC's (`BC.Forgettable.{inside_true, change_indices, mono_inside}`,
  `BC.Subtype.kill_filterLe`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.Tactics.PolarityCirc

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp)

/-- A mixed forgettability outside an indirection holds inside one. -/
theorem ForgettableMixed.inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α false τ) : ForgettableMixed D Δ Γ G .circ Α true τ := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → inside = false → ForgettableMixed D Δ Γ G .circ Α true τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl rfl
  case refl => pn_circ_intros; trivial
  case transRule => pn_circ_intros; trivial
  case literalValue => pn_circ_intros; trivial
  case mutBorrow => pn_circ_intros; trivial
  case shrBorrow => pn_circ_intros; trivial
  case mutLoan => pn_circ_intros; trivial
  case resBorrow => pn_circ_intros; trivial
  case resBorrowActivate => pn_circ_intros; trivial
  case resBorrowRight => pn_circ_intros; trivial
  case resLoan => pn_circ_intros; trivial
  case resLoanActivate => pn_circ_intros; trivial
  case resLoanDeadRight => pn_circ_intros; trivial
  case shrLoan => pn_circ_intros; trivial
  case shrLoanSubsumed => pn_circ_intros; trivial
  case box => pn_circ_intros; trivial
  case bot => pn_circ_intros; trivial
  case mutLoanDeadLeft => pn_circ_intros; trivial
  case shrLoanDeadLeft => pn_circ_intros; trivial
  case mutLoanRight => pn_circ_intros; trivial
  case mutLoanSame => pn_circ_intros; trivial
  case shrLoanRight => pn_circ_intros; trivial
  case tuple => pn_circ_intros; trivial
  case adt => pn_circ_intros; trivial
  case cons => pn_circ_intros; trivial
  case consAdt => pn_circ_intros; trivial
  case adtStruct => pn_circ_intros; trivial
  case fnPtr => pn_circ_intros; trivial
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; trivial
  case symbolicSubtype => pn_circ_intros; trivial
  case ifThenElse => pn_circ_intros; trivial
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial
  case fVar => pn_circ_intros; rename_i hv hc _; exact .var hv hc
  case fBox => pn_circ_intros; rename_i hv hinner _ _; exact .box hv hinner
  case fLit => pn_circ_intros; rename_i hv _; exact .lit hv
  case fShrBorrow => pn_circ_intros; rename_i hv _; exact .shrBorrow hv
  case fBot => pn_circ_intros; rename_i hv _; exact .bot hv
  case fFnPtr => pn_circ_intros; rename_i hv _; exact .fnPtr hv
  case fTuple => pn_circ_intros; rename_i hv _ ih hins; exact .tuple hv (fun i hi => ih i hi hins)
  case fMutLoan => pn_circ_intros; rename_i hv _ _ ih hins; exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan => pn_circ_intros; rename_i hv _ _ ih hins; exact .shrLoan hv (ih hins) (Or.inl rfl)
  case fMutBorrow => pn_circ_intros; rename_i hv hsub hinner _ _ _; exact .mutBorrow hv hsub hinner
  case fResBorrow => pn_circ_intros; rename_i hv _ ih hins; exact .resBorrow hv (ih hins)
  case fResLoan => pn_circ_intros; rename_i hv _ _ ihc ihf hins; exact .resLoan hv (ihc hins) (ihf hins)
  case fAdt =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hlft hfields hbc _ _
    exact .adt hv hd hlenα hlenτ hlft hfields hbc
  case fCons =>
    pn_circ_intros; rename_i hv hd hlenτ hn hlenυ _ ih hins
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hins
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk hins)
  case fSymbolic => pn_circ_intros; rename_i hv _; exact .symbolic hv
  case fIfThenElse => pn_circ_intros; rename_i hv _ _ ih₀ ih₁ hins; exact .ifThenElse hv (ih₀ hins) (ih₁ hins)

/-- A mixed forgettability outside an indirection holds at any `inside`. -/
theorem ForgettableMixed.change_indices {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α false τ) : ForgettableMixed D Δ Γ G .circ Α inside τ := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

/-- Mixed forgettability at a smaller `inside` flag holds at a larger one. -/
theorem ForgettableMixed.mono_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside inside' : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ) (hle : inside = true → inside' = true) :
    ForgettableMixed D Δ Γ G .circ Α inside' τ := by
  cases inside with
  | false => exact h.change_indices
  | true => rw [hle rfl]; exact h

/-- After killing `α`, every member of a filter below `α` is dead, so a mixed derivation at
    that filter is one at `∅` (as `BC.Subtype.kill_filterLe`). -/
theorem SubtypeMixed.kill_filterLe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {α : Option BC.Lifetime} {Α : BC.LftSet}
    {τ τ' : BC.Value} (hle : ∀ {β}, LftLe Γ₀ β α → LftLe Γ.toLftCtx β α)
    (h : SubtypeMixed D Δ (Γ.kill α) G .circ (BC.LftSet.filterLe Γ₀ α Α) τ τ') :
    SubtypeMixed D Δ (Γ.kill α) G .circ ∅ τ τ' :=
  h.change_alpha fun _ hβ => Or.inr (LftDead.of_le_kill
    ((hle (BC.LftSet.le_of_mem_filterLe hβ)).kill_mono α))

end BorrowCheck.LLBCA

end
