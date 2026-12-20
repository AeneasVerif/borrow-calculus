module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Unfold
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The P3D fields at the plain unfold (proof layer)

`tracked_uncrossable` and `loans_landed` across the plain unfold `unfold_plain_sim_fit`, along the
route of `reports/bc3-inv-rvar.md` §3 ("Route at Unfold", R-VAR not used): the unfolded fold `K`
(anchor `none`, hiding `γ⃗`) lies in the current frame and the outer frames are unchanged.

* `tracked_uncrossable`: `Env.TrackedUncrossableD.of_outFrames`; the tracked set grows by `γ⃗`, so
  the outer mutable borrows must not use a revealed lifetime: the named residue hypothesis
  `Env.UnfoldNoOuterRevealed` (claim U1 of the report).
* `loans_landed`: the bindings other than the unfolded one keep their landing
  (`Env.LoansLanded.of_unfold`; a hiding chain only loses lifetimes of `γ⃗`, and those are hidden by
  `K` alone); the unfolded binding's own hidden loans are the named residue hypothesis
  `Env.UnfoldBindingLanded` (the own-view lemma OV with its residues U2, U3, R-RES of the report,
  and the write-locality of the landing walk). -/

/-- Residue hypothesis U1 of `reports/bc3-inv-rvar.md` §3: no mutable borrow outside the current
    frame (at any depth) has its initial lifetime or its view among the lifetimes `γ⃗` revealed by
    an unfold of a current-frame fold. TRUE-argued (the report's claim U1: a lifetime hidden by a
    current-frame fold occurs only below it); not derivable from the stored invariant. -/
def Env.UnfoldNoOuterRevealed (Ω : Env) (γs : List Lifetime) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∉ γs ∧ ∀ a, α = some a → a ∉ γs

/-- **`tracked_uncrossable` across the plain unfold**, in `Γ ∪ {γ⃗, ∅}`: the outer frames and the
    current frame's length are kept, and no outer borrow uses a revealed lifetime (residue U1). -/
theorem Env.TrackedUncrossableD.of_unfold {D : BC.DeclCtx} {Γ : LftCtx} {γs : List Lifetime}
    {Ω Ω' : Env}
    (h : Env.TrackedUncrossableD D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hoF : Ω'.outFrames = Ω.outFrames) (hU1 : Env.UnfoldNoOuterRevealed Ω' γs) :
    Env.TrackedUncrossableD D (fun _ => (Γ.extend γs []).live)
      (fun _ => (Γ.extend γs []).frozen) Ω' := by
  have h' := h.of_outFrames hcur hoF
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ht
  obtain ⟨hα₀, hα⟩ := hU1 k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr
  have hfz : (Γ.extend γs []).frozen = Γ.frozen := BC.LftCtx.extend_nil_frozen _ _
  refine h' k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases ht with ⟨hl, hf⟩ | ⟨a, rfl, hl, hf⟩
  · refine .inl ⟨((BC.LftCtx.extend_nil_live Γ γs α₀).mp hl).resolve_right hα₀, ?_⟩
    rwa [hfz] at hf
  · refine .inr ⟨a, rfl, ((BC.LftCtx.extend_nil_live Γ γs a).mp hl).resolve_right (hα a rfl), ?_⟩
    rwa [hfz] at hf

/-- **`tracked_uncrossable` across the plain unfold** in `extendUp Γ γs U`. -/
theorem Env.TrackedUncrossableD.of_unfold_extendUp {D : BC.DeclCtx} {Γ : LftCtx}
    {γs : List Lifetime} {U : Finset BC.LftConstraint} {Ω Ω' : Env}
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live)
    (h : Env.TrackedUncrossableD D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hoF : Ω'.outFrames = Ω.outFrames) (hU1 : Env.UnfoldNoOuterRevealed Ω' γs) :
    Env.TrackedUncrossableD D (fun _ => (extendUp Γ γs U).live)
      (fun _ => (extendUp Γ γs U).frozen) Ω' := by
  have hlive : (extendUp Γ γs U).live = (Γ.extend γs []).live := by
    ext a
    rw [extendUp_live hU, Finset.mem_union, List.mem_toFinset, BC.LftCtx.extend_nil_live]
  have hfrz : (extendUp Γ γs U).frozen = (Γ.extend γs []).frozen := by
    rw [extendUp_frozen hU, BC.LftCtx.extend_nil_frozen]
  rw [hlive, hfrz]
  exact h.of_unfold hcur hoF hU1

end BorrowCheck.LLBCA

end
