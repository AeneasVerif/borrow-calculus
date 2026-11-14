module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapCross
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineImg

/-!
# The crossings of the activated WRAP through any loan spine (R27.13 §1 item 1, open item 1)

`ExitActWrapCross.lean` handles the crossed borrows whose content reaches the wrapped node `n`
along a **structural** path (`Value.WrapSpineBot`). Between an activated content and `n` the
loan spine may also cross shared loans (visible or hidden), fake mutable loans, reserved loans
without a current and conditionals. This file instantiates w1's target-condition crossing
(`BC.SubtypeTF.spinePathT`, `SpineTarget.lean`) with the path-image condition `BC.ImgOK`
(`SpineImage.lean`) and the WRAP leaf:

* the replacement is `u = toBC n ↦ u' = ⊥ τ_b`, no lifetime is bad (`Bad = ⊥`, a wrap makes no
  region bad), and no reserved loan with a current is crossed (`E = ⊥`);
* the leaf condition `BC.WrapLeafOK D Δ τ_b`: the crossed promise has, at `n`'s image, a `⊥ A`
  with `A ~ ⊥ τ_b` (Subtype-Bot-Bot); the other projections of `ImgOK` (target loans, reserved
  wrappers, conditionals) follow the image;
* `BC.SubtypeTF.wrapPathImg`: the BC crossing; `Value.LoanSpineCrossFact.of_wrapImg`: its LLBCα
  side (`Write.toBC_spinePathT`); `Env.ActWrapStep.crossTracked_img`: the plug-in form.

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The WRAP leaf condition on a target at the image of the wrapped node: a `⊥ A` that
    Subtype-Bot-Bot accepts for `⊥ τ_b`. -/
def WrapLeafOK (D : DeclCtx) (Δ : TyVarCtx) (τ_b : Value) (τ : Value) : Prop :=
  ∃ A, τ = .bot A ∧ Compat D A (.bot τ_b) ∧ A.WellFormed D Δ

/-- No lifetime is bad for a WRAP. -/
theorem BadUp.none (Θ₀ : LftCtx) : BadUp Θ₀ (fun _ => False) :=
  ⟨id, fun _ _ _ h _ => h⟩

/-- **The WRAP crossing, path-image form (trans-free)**: along a congruence path of the source
    (boxes, tuples, constructor fields, mutable-borrow currents, mutable and shared loans,
    conditionals), replacing the node `u` (not a `⊥`, compatible with `τ_b`) by `⊥ τ_b` keeps
    `σ ≤ τ` in every context and at every index, as soon as the target satisfies the path-image
    condition with the WRAP leaf (`ImgOK … (WrapLeafOK D Δ τ_b)`): `τ` has a `⊥ A`, `A ~ ⊥ τ_b`,
    at the image of `u`. Instance of `BC.SubtypeTF.spinePathT`. -/
theorem SubtypeTF.wrapPathImg {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {u τ_b : Value}
    (hub : ∀ A, u ≠ .bot A) (hc : Compat D τ_b u) {σ σ' : Value}
    (hp : SpineTgtPath (fun _ => False) (ImgOK D (fun _ => False) u (.bot τ_b)
      (WrapLeafOK D Δ τ_b)) (fun _ _ _ => False) u (.bot τ_b) σ σ')
    (hwf : σ.WellFormed D Δ) {Θ : LftCtx} {Α : LftSet} {τ : Value}
    (hτ : σ ≠ σ' → ImgOK D (fun _ => False) u (.bot τ_b) (WrapLeafOK D Δ τ_b) σ σ' τ)
    (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ := by
  have hne : u ≠ .bot τ_b := hub τ_b
  refine SubtypeTF.spinePathT (Θ₀ := Θ) hD (BadUp.none Θ) ImgOK.spineTgt (.symm (.bot rfl hc))
    ?_ ?_ ?_ ?_ hp hwf (CtxBelow.refl Θ) (fun _ _ h => h) hτ h
  · intro Θ' _ hT
    obtain ⟨A, hA, -⟩ := ImgOK.leaf hT hne
    exact absurd hA (hub A)
  · intro Θ' Α' inside _ _ _
    exact .bot rfl
  · intro Θ' Α' τ' _ _ _ _ hT _
    obtain ⟨A, rfl, hcA, hwA⟩ := ImgOK.leaf hT hne
    exact .bot rfl rfl (.bot rfl) hcA hwA
  · intro _ _ _ h
    exact h.elim

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The WRAP target condition of `n ↦ ⊥(some n) τ_b`. -/
abbrev WrapImgOK (D : BC.DeclCtx) (Δ : TyVarCtx) (n : Value) (τ_b : BC.Value) :
    BC.Value → BC.Value → BC.Value → Prop :=
  BC.ImgOK D (fun _ => False) n.toBC (.bot τ_b) (BC.WrapLeafOK D Δ.toBC τ_b)

/-- **The crossing fact of a WRAP through any loan spine** (open item 1): a crossed borrow of
    content `w` and promise `τ` keeps its form `Θ ⊢ w : τ` when `n`, at the loan-spine path `S`
    of `w` crossing no reserved loan with a current, is wrapped as `⊥(some n) τ_b`, provided its
    promise and the spine's crossed promises satisfy the WRAP target condition (relative to their
    contents before and after, `Value.SpineNodeS`). -/
theorem Value.LoanSpineCrossFact.of_wrapImg (hD : D.WellFormed) {Θ : LftCtx} {w n : Value}
    {S : PathElems} {τ τ_b : BC.Value} {act : Bool}
    (hnb : ∀ A, n.toBC ≠ .bot A) (hc : CompatType D n τ_b)
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.LoanSpineAlong act S)
    (hR : w.NormSpineOK (fun _ => True) (fun _ => ¬ False) S)
    (hN : w.SpineNodeS (WrapImgOK D Δ n τ_b) S (.bot (some n) τ_b))
    (hr : Read w S n)
    (hτ : ∀ w', Write w S (.bot (some n) τ_b) w' → w.toBC ≠ w'.toBC →
      WrapImgOK D Δ n τ_b w.toBC w'.toBC τ) :
    Value.LoanSpineCrossFact D Δ Θ w S (.bot (some n) τ_b) τ := by
  intro w' hw h
  have hp := Write.toBC_spinePathT (E := fun _ _ _ => False) S hS hR hN hr hw
  simp only [Value.toBC] at hp
  exact (BC.SubtypeTF.wrapPathImg hD hnb (.symm hc) hp hwfσ (hτ w' hw)
    (h.toTransFree hD hwfσ)).toSubtype

/-- **The activated WRAP crossing, path-image form** (open item 1; the twin of
    `Env.NormStepAtDepthF.crossTracked_img`): every crossing of an `Env.ActWrapStep`, through any
    loan spine of the activated content crossing no reserved loan with a current, is harmless in
    every clause context, as soon as every crossed borrow's promise satisfies the WRAP target
    condition relative to its content before and after (`hwf`: discharged by
    `Value.WellFormed.crossed_mutBorrow_wf` from `c`'s well-formedness). Generalizes `Env.ActWrapStep.crossTracked`
    (`Value.WrapSpineBot`: structural paths, `⊥` exactly at the structural image). -/
theorem Env.ActWrapStep.crossTracked_img {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActWrapStep D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Value)
      (P : PathElems) (n : Value) (τ_b : BC.Value),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ u.childAt .loan = some c ∧
      Write root Q (u.actSet c') out ∧ u.actStored = some τ_s ∧
      c.LoanSpineAlong false P ∧ Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
      CompatType D n τ_b ∧ Ω' = Ω.update i out ∧
      ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
        (Θs : Lifetime → Option Lifetime → LftCtx → Prop), D.WellFormed →
        (∀ A, n.toBC ≠ .bot A) →
        c.NormSpineOK (fun _ => True) (fun _ => ¬ False) P →
        c.SpineNodeS (WrapImgOK D Δ n τ_b) P (.bot (some n) τ_b) →
        (∀ P₁ P₂ ℓ' α₀' α' τ0' τ' w', P = P₁ ++ .deref :: P₂ →
          Read c P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC ∧ τ'.WellFormed D Δ.toBC) →
        c.LoanSpineCrossTracked D Δ Sel Θs P (.bot (some n) τ_b) := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, hP, hrc,
    hwP, -, -, hcomp, -, -, hΩ⟩ := h
  refine ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hrK, hc, hwK, hs, hP, hrc, hwP, hcomp,
    hΩ, fun Sel Θs hD hnb hR hN hwf => ?_⟩
  intro P₁ P₂ ℓ' α₀' α' τ0' τ' w' hPe hr₁ _ Θ _
  have hwσ := (hwf P₁ P₂ _ _ _ _ _ _ hPe hr₁).1
  subst hPe
  have hrw : Read c (P₁ ++ [.deref]) w' :=
    hr₁.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
  have hP' : c.LoanSpineAlong false ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
  have hR' : c.NormSpineOK (fun _ => True) (fun _ => ¬ False) ((P₁ ++ [.deref]) ++ P₂) := by
    simpa using hR
  have hN' : c.SpineNodeS (WrapImgOK D Δ n τ_b) ((P₁ ++ [.deref]) ++ P₂) (.bot (some n) τ_b) := by
    simpa using hN
  have hr' : Read c ((P₁ ++ [.deref]) ++ P₂) n := by simpa using hrc
  obtain ⟨y, hy, hyr⟩ := Read.split hr'
  cases Read.det hy hrw
  exact Value.LoanSpineCrossFact.of_wrapImg hD hnb hcomp hwσ
    (Value.LoanSpineAlong.read_suffix _ hP' hrw) (hR'.of_read hrw) (hN'.of_read hrw) hyr
    (fun w'' hw'' _ => hN P₁ P₂ _ _ _ _ _ _ rfl hr₁ w'' hw'')

end BorrowCheck.LLBCA

end
