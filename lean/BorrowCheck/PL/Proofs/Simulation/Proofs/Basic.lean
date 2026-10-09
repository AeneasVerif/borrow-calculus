module

public import BorrowCheck.PL.Proofs.Simulation.Relation

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Basic facts about the depth-indexed relation

Inversion lemmas for `Rel` at a positive depth, one per shape of the LLBC
value. -/

variable {D : BC.DeclCtx} {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

theorem Rel.layoutCompat {n : Nat} {π : Path} {v_l : Value} {v_r : LLBC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l v_r) : LayoutCompat D v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | literal _ _ _ hc => exact hc
  | tuple _ _ _ _ _ hc => exact hc
  | adt _ _ _ _ _ hc => exact hc
  | bottom _ _ _ hc => exact hc
  | shrLoan _ _ _ _ hc => exact hc
  | mutLoan _ _ _ _ _ hc => exact hc
  | mutBorrow _ _ _ _ _ _ hc => exact hc
  | shrBorrow _ _ _ _ _ hc => exact hc
  | resLoan _ _ _ _ hc => exact hc
  | resBorrow _ _ _ _ _ _ _ _ hc => exact hc
  | cyclicMutLoan _ _ _ _ _ hc => exact hc
  | cyclicMutBorrow _ _ _ hc => exact hc
  | cyclicResLoan _ _ _ _ hc => exact hc
  | cyclicResBorrow _ _ _ _ _ _ _ _ hc => exact hc
  | box _ _ _ _ _ _ hc => exact hc
  | fnPtr _ _ _ hc => exact hc

theorem Rel.lit_inv {n : Nat} {π : Path} {v_l : Value} {lv : BC.Literal.Val}
    (h : Rel D H Ω σ (n + 1) π v_l (.lit lv)) : v_l = .lit lv := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | literal _ hl hr _ =>
      cases hr
      exact hl
  | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
  | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr | cyclicMutBorrow _ hr
  | cyclicResLoan _ hr | mutBorrow _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | box _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.fnPtr_inv {n : Nat} {π : Path} {v_l : Value} {f : String} {τs : List BC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l (.fnPtr f τs)) : v_l = .fnPtr f τs := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | fnPtr _ hl hr _ =>
      cases hr
      exact hl
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
  | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr | cyclicMutBorrow _ hr
  | cyclicResLoan _ hr | mutBorrow _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | box _ _ hr =>
      cases hr

theorem Rel.tuple_inv {n : Nat} {π : Path} {v_l : Value} {vs_r : List LLBC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l (.tuple vs_r)) :
    ∃ vs_l, v_l = .tuple vs_l ∧ ∃ hlen : vs_l.length = vs_r.length,
      ∀ i (hi : i < vs_l.length),
        Rel D H Ω σ (n + 1) (π ++ [PathElem.field i]) vs_l[i] (vs_r[i]'(hlen ▸ hi)) := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | tuple hm hl hr hlen hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, hl, hlen, hrel⟩
  | literal _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
  | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr | cyclicMutBorrow _ hr
  | cyclicResLoan _ hr | mutBorrow _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | box _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.adt_inv {n : Nat} {π : Path} {v_l : Value} {T : String} {c : Nat}
    {τs : List BC.Value} {vs_r : List LLBC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l (.adt T c τs vs_r)) :
    ∃ vs_l, v_l = .adt T c τs vs_l ∧ ∃ hlen : vs_l.length = vs_r.length,
      ∀ i (hi : i < vs_l.length),
        Rel D H Ω σ (n + 1) (π ++ [PathElem.field i]) vs_l[i] (vs_r[i]'(hlen ▸ hi)) := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | adt hm hl hr hlen hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, hl, hlen, hrel⟩
  | literal _ _ hr | tuple _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
  | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr | cyclicMutBorrow _ hr
  | cyclicResLoan _ hr | mutBorrow _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | box _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.box_inv {n : Nat} {π : Path} {v_l : Value} {b : LLBC.BoxId}
    {v_r : LLBC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.box b v_r)) :
    ∃ id_block τ v_t, v_l = .ptr ⟨id_block, []⟩ τ ∧ σ.box b = some id_block ∧
      HeapRead H ⟨id_block, []⟩ v_t ∧ Rel D H Ω σ n ⟨id_block, []⟩ v_t v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | box hm hl hr hσ hread hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, _, hl, hσ, hread, hrel⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
  | mutLoan _ hr | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | mutBorrow _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.mutBorrow_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {v_r : LLBC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.mutBorrow ℓ v_r)) :
    ∃ π' τ v_t, v_l = .ptr π' τ ∧ σ.loan ℓ = some π' ∧
      HeapRead H π' v_t ∧ Rel D H Ω σ n π' v_t v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | mutBorrow hm hl hr hσ hread hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, _, hl, hσ, hread, hrel⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
  | mutLoan _ hr | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.shrBorrow_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {τ_r : BC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.shrBorrow ℓ τ_r)) :
    ∃ π' τ_l, v_l = .ptr π' τ_l ∧ σ.loan ℓ = some π' ∧
      ∀ (ρ_l : LLBC.Path) (v_r : LLBC.Value), LLBC.EnvRead Ω ρ_l (.shrLoan ℓ v_r) →
        ShrBorrowTarget D H Ω σ n π' τ_r v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | shrBorrow hm hl hr hσ htarget _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, hl, hσ, htarget⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
  | mutLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.cyclicResBorrow_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {τ_r : BC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.cyclicResBorrow ℓ τ_r)) :
    ∃ π' τ_l τ_f v_t v_r ρ_l, v_l = .ptr π' τ_l ∧ σ.loan ℓ = some π' ∧
      LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f v_r) ∧ HeapRead H π' v_t ∧
      v_t.Compatible D τ_r ∧ Rel D H Ω σ n π' v_t v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | cyclicResBorrow hm hl hr hσ hloan hread hcompat hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, _, _, _, _, hl, hσ, hloan, hread, hcompat, hrel⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
  | mutLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | shrBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.shrLoan_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {v_r : LLBC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.shrLoan ℓ v_r)) :
    σ.loan ℓ = some π ∧ Rel D H Ω σ (n + 1) π v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | shrLoan hm hr hσ hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨hσ, hrel⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrBorrow _ _ hr
  | mutLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.resLoan_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {v_r : LLBC.Value} {τ : BC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l (.resLoan ℓ v_r τ)) :
    σ.loan ℓ = some π ∧ Rel D H Ω σ (n + 1) π v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | resLoan hm hr hσ hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨hσ, hrel⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrBorrow _ _ hr
  | mutLoan _ hr | mutBorrow _ _ hr | shrLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

theorem Rel.cyclicMutLoan_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {τ_l : BC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.cyclicMutLoan ℓ τ_l)) :
    ∃ ρ_b τ_b v_r, σ.loan ℓ = some π ∧
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b v_r) ∧ Rel D H Ω σ n π v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | cyclicMutLoan hm hr hσ hborrow hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, _, hσ, hborrow, hrel⟩
  | literal _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrBorrow _ _ hr
  | mutLoan _ hr | mutBorrow _ _ hr | shrLoan _ hr | resLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr | fnPtr _ _ hr =>
      cases hr

end BorrowCheck.PL.Sim

end
