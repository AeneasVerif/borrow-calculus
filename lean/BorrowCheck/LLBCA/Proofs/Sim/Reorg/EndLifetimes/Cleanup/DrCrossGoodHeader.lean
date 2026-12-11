module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.TransFree

/-!
# The crossing fact of a DEAD-RIGHT-F step at a good header (round m19, w3)

A DEAD-RIGHT-F step (`Env.FoldDeadRightAt`, w1's fold pass, w4's WRAP-DR) rewrites a node `C` of a
folded field into a dead borrow whose view is the field type's node at `C`; the new field
re-checks against the field type (`hre`). A mutable borrow `M_c` crossed above `C`, structurally
reached in the new field, has its BC header `&β mut (P | Cc)` (the field type's node at `M_c`).
If the header is **good** in a context `G ≥ Θ` (`G ⊢ Cc ≤ P`), the new content `w'` of `M_c` is
typed at its promise `τ_p` in `G`: `w' ≤ Cc` (the re-check, inverted at `M_c`), `Cc ≤ P` (the
header), `P ≤ τ_p` (the congruence's promise premise) — at the index tracked down to `M_c`'s
content, which reaches `∅` when its lifetimes are dead in `G` (R27.12 F1 otherwise).

The failure at a bad header is kernel-checked in `reports/bc3-inv-drcross-m18.md` §1. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **the good case of the crossing fact of a DEAD-RIGHT-F step** at a crossed mutable
    borrow read at `P₁` of the new field `f'` (field type `τf`, re-check `Θ ⊢ f' ≤ τf` at index
    `Α`), in a context `G`: the path to the borrow is structural, the field type reads a mutable
    borrow `&β mut (P | Cc)` there whose header is good in `G`, the new field's typing has no
    Dead-Right crossing at or above the borrow, and the index tracked to its content is dead in
    `G`. -/
def Value.DrCrossGood_m19w3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ G : BC.LftCtx) (Α : BC.LftSet)
    (f' : Value) (τf : BC.Ty) (P₁ : PathElems) (α : Option Lifetime) : Prop :=
  f'.StructAlong P₁ ∧
    (∃ (β : Option Lifetime) (Pt Cc : BC.Ty),
      BC.Ty.StructAt τf (PathElems.toBCS P₁) (.mutBorrow β Pt Cc) ∧
      BC.Subtype D Δ.toBC G ∅ Cc Pt) ∧
    ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ Α f'.toBC τf (PathElems.toBCS P₁ ++ [.deref]) ∧
    ∀ x ∈ BC.LftSet.filterLe Θ α (BC.Ty.alphaS Θ Α f'.toBC (PathElems.toBCS P₁)),
      BC.LftDead G x

/-- A Dead-Right crossing strictly above `Q` is one strictly above `Q ++ [deref]`. -/
theorem BC.SubtypeTF.DeadRightAlong.snoc_m19w3 {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems} {e : BC.PathElem}
    (h : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q) :
    BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ (Q ++ [e]) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, h₁, h₂, h₃⟩ := h
  exact ⟨Q₁, Q₂ ++ [e], α, β, τ_p, τ_c, τ'_p, τ'_c, by simp, h₁, h₂, h₃⟩

/-- **The crossing fact at a good header** (round m19, w3; `reports/bc3-inv-drcross-m18.md` (H)):
    in the good case (`Value.DrCrossGood_m19w3`), the content `w'` of the crossed mutable borrow
    read at `P₁` of the new field is typed at its promise in `G`. -/
theorem Value.DrCrossGood_m19w3.hasType (hD : D.WellFormed) {Δ : TyVarCtx} {Θ G : BC.LftCtx}
    (hle : BC.Ctx.Le Θ G) {Α : BC.LftSet} {f' : Value} {τf : BC.Ty}
    (hwf : f'.toBC.WellFormed D Δ.toBC) (hre : BC.Subtype D Δ.toBC Θ Α f'.toBC τf)
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hg : Value.DrCrossGood_m19w3 D Δ Θ G Α f' τf P₁ α) :
    HasType D Δ G ∅ w' τ_p := by
  obtain ⟨hS, ⟨β, Pt, Cc, hst, hgood⟩, hnDR, hidx⟩ := hg
  have hu := Read.structAt_toBC hr hS
  simp only [Value.toBC] at hu
  have htf := BC.Subtype.toTransFree hD hwf hre
  have hnode : BC.SubtypeTF D Δ.toBC Θ ∅ Pt τ_p ∧
      BC.SubtypeTF D Δ.toBC Θ (BC.LftSet.filterLe Θ α
        (BC.Ty.alphaS Θ Α f'.toBC (PathElems.toBCS P₁))) w'.toBC Cc := by
    rcases BC.SubtypeTF.structPath_inv hu hwf htf with ⟨τu, hst', hsub, -⟩ |
        ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
    · obtain rfl := hst'.det hst
      cases hsub with
      | refl he =>
          simp only [BC.Ty.mutBorrow.injEq] at he
          obtain ⟨-, rfl, rfl⟩ := he
          exact ⟨.refl rfl, .refl rfl⟩
      | mutBorrow h0 h1 _ hp hc _ =>
          simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0 h1
          obtain ⟨rfl, rfl, rfl⟩ := h0
          obtain ⟨rfl, rfl, rfl⟩ := h1
          exact ⟨hp, hc⟩
      | mutBorrowDeadRight h1 hd _ _ _ =>
          simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h1
          obtain ⟨rfl, rfl, rfl⟩ := h1
          by_cases hc : BC.LftGe Θ α β ∧ BC.SubtypeTF D Δ.toBC Θ ∅ Pt τ_p ∧
              BC.SubtypeTF D Δ.toBC Θ (BC.LftSet.filterLe Θ α
                (BC.Ty.alphaS Θ Α f'.toBC (PathElems.toBCS P₁))) w'.toBC Cc ∧
              Pt.WellFormed D Δ.toBC
          · exact ⟨hc.2.1, hc.2.2.1⟩
          · exact absurd ⟨PathElems.toBCS P₁, [], α, β, τ_p, w'.toBC, Pt, Cc, rfl, hu, hst,
              hd, hc⟩ hnDR
      | _ => simp_all
    · rw [hQ] at hst
      exact absurd (hst.prefix_structHead hst₁) hn
    · exact absurd (BC.SubtypeTF.DeadRightAlong.snoc_m19w3 hdr) hnDR
  obtain ⟨hp, hc⟩ := hnode
  have h₁ := (hc.toSubtype).mono hle
  have h₂ : BC.Subtype D Δ.toBC G ∅ Cc τ_p := .trans hgood ((hp.toSubtype).mono hle)
  exact (BC.SubtypeM.trans h₁ (h₂.mono_alpha (Finset.empty_subset _))).change_alpha
    fun x hx => .inr (hidx x hx)

/-- Proof-only (round m24, w3): **the type heads a live mutable loan type can be a subtype of**:
    loans (mutable, shared, reserved), reserved borrows, `⊥`, and the borrow heads of the
    Dead-Right rules. -/
def _root_.BorrowCheck.BC.Ty.LoanLeftTarget_m24w3 : BC.Ty → Prop
  | .mutLoan .. | .resLoan .. | .resBorrow .. | .bot .. | .mutBorrow .. | .shrBorrow ..
  | .shrLoan .. => True
  | _ => False

/-- **A live mutable loan type is a subtype only of a loan, reservation, `⊥` or Dead-Right
    borrow head** (round m24, w3; the BC fact behind the arrivals of
    `Env.TrackedUncrossable.endPhase_TODO` (ii)): with the loan's lifetime not dead, every
    trans-free derivation of `mut_loan ρ σ ≤ τ` ends in Subtype-Refl, Subtype-MutableLoan (`τ`
    a loan whose lifetime is above `ρ`), a Right rule (`τ` a loan or reservation), Subtype-Bot
    (`τ = ⊥`) or a Dead-Right rule (`τ` a borrow of a dead region); Dead-Left needs `ρ` dead.
    In particular a live loan is never typed at a literal, box, tuple, ADT, type variable or
    function pointer node. -/
theorem _root_.BorrowCheck.BC.SubtypeTF.loanLeftTarget_m24w3 {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {ρ : Option Lifetime} {σ τ : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutLoan ρ σ) τ) (hl : ¬ BC.LftDead Γ ρ) :
    τ.LoanLeftTarget_m24w3 := by
  cases h with
  | refl he =>
      subst he
      trivial
  | _ => simp_all [BC.Ty.LoanLeftTarget_m24w3]

/-- `BC.SubtypeTF.loanLeftTarget_m24w3` for a subtyping (through `BC.Subtype.toTransFree`). -/
theorem _root_.BorrowCheck.BC.Subtype.loanLeftTarget_m24w3 {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {ρ : Option Lifetime} {σ τ : BC.Ty}
    (hwf : (BC.Ty.mutLoan ρ σ).WellFormed D Δ) (h : BC.Subtype D Δ Γ Α (.mutLoan ρ σ) τ)
    (hl : ¬ BC.LftDead Γ ρ) : τ.LoanLeftTarget_m24w3 :=
  (BC.Subtype.toTransFree hD hwf h).loanLeftTarget_m24w3 hl

end BorrowCheck.LLBCA

end
