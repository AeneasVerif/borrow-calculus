module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore

/-!
# P3 at exposed borrows (round m28, w3; option (a) of `reports/bc3-w3-m27.md` §4)

`Env.TrackedUncrossable` (P3) asks every tracked mutable borrow of the frames below the current
one to be not wrap-crossable. It is FALSE after a reachable End (crate TA of
`reports/bc3-w3-m27.md`: a borrow whose view is a caller lifetime avoiding the caller's hard heads
arrives inside a fold, below the slot's `⊥`, and is crossable relative to the arrived fold's own
field type). Its only readers are the walk's crossings, which are unburied (`Env.CrossedUnburied`,
on folded spines), so it is asked here at **exposed** borrows only (`Value.ExposedMB`: on a folded
spine, not deep below `⊥`, not in activated content). This file gives the definition and the
generic lemmas; the per-step transports are the TU kit's with the exposure pulled back
(`reports/bc3-w3-m28.md` §2).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m28, w3): **P3 at exposed borrows** — `Env.TrackedUncrossable` with the
    borrow's exposure (`Value.ExposedMB`) as an extra premise. -/
def Env.TrackedUncrossableX (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    root.ExposedMB D π.projs →
    ¬ root.WrapCrossableAt D π.projs

/-- P3 gives P3 at exposed borrows. -/
theorem Env.TrackedUncrossable.toX_m28w3 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω :=
  fun k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr _ => h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr

/-- P3 at exposed borrows for a smaller family. -/
theorem Env.TrackedUncrossableX.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossableX D L Φ Ω) (hl : ∀ k, L' k ⊆ L k) (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.TrackedUncrossableX D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ?_ hx
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · exact .inl ⟨hl k hl₀, fun hm => hn (hΦ k hm)⟩
  · exact .inr ⟨a, ha, hl k hla, fun hm => hn (hΦ k hm)⟩

/-- P3 at exposed borrows for a family tracking nothing. -/
theorem Env.TrackedUncrossableX.of_untracked {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedUncrossableX D L Φ Ω :=
  (Env.TrackedUncrossable.of_untracked h).toX_m28w3

/-- P3 at exposed borrows depends only on the frames below the current one. -/
theorem Env.TrackedUncrossableX.of_outFrames_eq {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUncrossableX D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      have hge : Ω'.curFrame.bindings.length ≤ π.pos := ho
      have hb' := Env.outFrames_getElem?_of_ge hge
      rw [hb, hout] at hb'
      have hge₀ : Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length :=
        Nat.le_add_left _ _
      have hb₀ := Env.outFrames_getElem?_of_ge hge₀
      rw [Nat.add_sub_cancel, hb'] at hb₀
      exact h 0 ⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩
        x root ℓ α₀ α τ_p_0 τ_p w hge₀ hb₀.symm hr htr hx
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
        (by rw [Function.iterate_succ_apply]; exact ho)
        (by rw [Function.iterate_succ_apply]; exact hb) hr htr hx

end BorrowCheck.LLBCA

end
