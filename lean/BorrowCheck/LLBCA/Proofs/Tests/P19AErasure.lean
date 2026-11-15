/- Scratch (never imported, never committed). Proposal A of reports/p19-proposal-A.md:
   the re-annotated value `merge(c, c_g)` (unfolded, field borrow at `β`, other concrete
   lifetime) and the frozen `c` (folded at hidden `η`, field borrow at `η`) have the same
   LLBC image, so a re-annotating give-back is an LLBC identity. -/
import BorrowCheck.LLBCA.ToLLBC

open BorrowCheck

namespace P19A

variable (D : BC.DeclCtx) (Δ : LLBCA.TyVarCtx) (ℓ : LLBCA.LoanId)
  (η β : LLBCA.Lifetime) (τ₀ τ τ' : BC.Value)

/-- `c`: `S⟨SB ℓ η τ₀ η τ⟩_[η]`, folded at the hidden list `[η]`. -/
def cFrozen : LLBCA.Value :=
  .adt "S" 0 false (some []) [] [.shrBorrow ℓ η τ₀ (some η) τ] [η] none

/-- `merge(c, c_g)`: `S{SB ℓ β τ₀ β τ'}`, unfolded, annotations taken from the ghost witness. -/
def cMerged : LLBCA.Value :=
  .adt "S" 0 true none [] [.shrBorrow ℓ β τ₀ (some β) τ'] [] none

def image : LLBC.Value := .adt "S" 0 [] [.shrBorrow ℓ (τ.subst Δ.layoutSubst)]

example : LLBCA.ToLLBC D Δ (cFrozen ℓ η τ₀ τ) (image Δ ℓ τ) := by
  refine LLBCA.ToLLBC.adt (τs' := []) (ws := [.shrBorrow ℓ (τ.subst Δ.layoutSubst)])
    rfl rfl rfl (fun j hj => by simp at hj) ?_ rfl
  intro k hk
  match k, hk with
  | 0, _ => exact LLBCA.ToLLBC.shrBorrow rfl (BC.Compat.refl rfl) rfl

/-- Same LLBC image, provided the two views are layout-compatible. -/
example (h : BC.Compat D (τ'.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst)) :
    LLBCA.ToLLBC D Δ (cMerged ℓ β τ₀ τ') (image Δ ℓ τ) := by
  refine LLBCA.ToLLBC.adt (τs' := []) (ws := [.shrBorrow ℓ (τ.subst Δ.layoutSubst)])
    rfl rfl rfl (fun j hj => by simp at hj) ?_ rfl
  intro k hk
  match k, hk with
  | 0, _ => exact LLBCA.ToLLBC.shrBorrow rfl h rfl

end P19A
