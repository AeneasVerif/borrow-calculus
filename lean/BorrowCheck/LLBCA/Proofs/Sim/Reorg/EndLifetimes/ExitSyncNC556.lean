module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSyncLK494

/-!
# SYNC through a non-congruence head: the future FLOW (round m556A, R-NC of `reports/bc3-wI-m553.md`)

`reports/bc3-wA-m556.md`. Round m494A's SYNC datum (`Env.ActSyncDataLK_m494A`) needs the descent of
the field typing to reach the stale activated reserved loan `u = ARL(a, τ_p, τ_c, β, τ_f, c)` by the
Subtype-ReservedLoan CONGRUENCE; its leftover (NC) is every other head (m553I cp. 3:
`resLoanLeft`, `resLoanRight ∘ resLoanLeft`, the target peels `mutLoanRight` / `shrLoanRight` at
`u`'s position, …). Under such a head the future still FLOWS one layer down: there is a type `F` and
an index `Α''` with `τ_f ≤ F` at `Α''` such that any `X ≤ F` at `Α''` (compatible with `τ_f`) gives
`res_loan(a, τ_p, τ_c, β, X) ≤ t` at the descent index by the same head. Then SYNC with a future
`F''` between (`τ_f ≤ F''` at `u`'s LLBCα index, `F'' ≤ F` at `Α''`) is an `Env.ActLowerStep` (exit
cascade kind 4): header and content by `τ_f ≤ F''`, the field re-check by the descent's rebuild fed
the flow.

* **`Env.ActSyncDataNC_m556A`** — the datum (any descent target `t`, the flow closure, `F''`).
* **`Env.actLower_syncNC_m556A`** — it is an `Env.ActLowerStep`.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Proof-only (round m556A, R-NC): **SYNC's data through any head of the descent with a future
    flow** — the stale activated reserved loan `u = ARL(a, τ_p, τ_c, β, τ_f, c)` at the loan-spine
    path `P` of the field `k` of the (dead-anchored) folded value at the folded spine `Q₀`; the
    descent of the field typing reaches `u` at the target `t` and the index `Α'` (the rebuild of
    the field typing through `BC.Ty.LoanReplaceFP`); the future FLOWS: `τ_f ≤ F` at `Α''` and every
    `X ≤ F` at `Α''` compatible with `τ_f` gives `res_loan(a, τ_p, τ_c, β, X) ≤ t` at `Α'`; and the
    chosen future `F''` lies between (`τ_f ≤ F''` at the node's LLBCα index, `F'' ≤ F` at `Α''`),
    well formed, valid and erase-equal to `τ_f`. -/
def Env.ActSyncDataNC_m556A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u : Value) (F'' : BC.Ty) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length) (P : PathElems) (P' : BC.PathElems) (a : Option Lifetime)
    (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (t : BC.Ty) (Α' : BC.LftSet) (F : BC.Ty) (Α'' : BC.LftSet),
    Q = Q₀ ++ .field k :: P ∧ root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ BC.LftDead (Env.hctx Γ Ω) ζ ∧
    vs[k].SLPathFP P P' ∧ Read vs[k] P u ∧ u = .activatedResLoan a τ_p τ_c β τ_f c ∧
    D.HasTypeDecl T T_d ∧
    (∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P' (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC
        w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (∀ X, BC.Compat D τ_f X → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' X F →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.resLoan a τ_p τ_c β X) t) ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' F'' F ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) τ_f F'' ∧
    F''.WellFormed D Δ.toBC ∧ F''.ValidLifetimes (Env.hctx Γ Ω) ∧
    F''.eraseLifetimes = τ_f.eraseLifetimes

/-- **SYNC through a flow head is an ActLOWER** (round m556A, R-NC; `Env.actLower_syncLK_m494A` with
    the congruence premises replaced by the flow): header and content's re-check by `τ_f ≤ F''` at
    the node's LLBCα index, the field re-check by the descent's rebuild fed the flow at `F''`. -/
theorem Env.actLower_syncNC_m556A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u : Value} {F'' : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q⟩)
    (hsd : Env.ActSyncDataNC_m556A D Δ Γ Ω root Q u F'') :
    ∃ out, Write root Q (u.arlSetFuture_m335A F'') out ∧
      Env.ActLowerStep D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a, τ_p, τ_c, β, τ_f, c, T_d, hk', t,
    Α', F, Α'', rfl, hQ₀, hrK, hζ, hP, hrN, rfl, hT, hreb, hflow, hFF, hfI, hwF, hvF,
    herase⟩ := hsd
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hnwf := Value.WellFormed.read_at_spine hrN (hwfK.foldedField hk).1
    (Value.LoanSpineAlong.foldedSpine P hP.loanSpine)
  have hnwf₀ := hnwf
  obtain ⟨-, hNty, -, hcty⟩ := hnwf₀
  obtain ⟨hpc, hpf, hwp, hwc, hwf_f, hcla, hclb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  have hfF : BC.Compat D τ_f F'' := hfI.wf_compat hD hwf_f
  have hpF : BC.Compat D τ_p F'' := hpf.trans hfF
  have hhdr : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β F'') :=
    .resLoan rfl rfl .refl .refl .refl .refl hfI
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      c.toBC (.mutLoan β F'') :=
    .trans hcty (.mutLoan rfl rfl .refl hfI)
  obtain ⟨f', hwP⟩ := read_write_exists hrN (Value.activatedResLoan a τ_p τ_c β F'' c)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  refine ⟨out, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, F'', c, f',
    hget, hQ₀, hrK, hwK, hwfK, hP.loanSpine, hrN, hwP, hhdr,
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpF, hwp, hwc, hwF, hcla, hclb⟩, hvF, hre, ?_, hnwf, ?_,
    ⟨herase, fun h => absurd hcur (Nat.not_lt.mpr h), fun _ => hcf⟩, rfl⟩
  · exact fun h => absurd hcur (Nat.not_lt.mpr h)
  · intro T_d' hT' _
    cases hT.unique hT'
    rw [BC.LftCtx.killOpt_of_dead_m556A hζ]
    have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.activatedResLoan a τ_p τ_c β F'' c).toBC t := by
      simpa [Value.toBC] using hflow F'' hfF hFF
    exact (hreb _ _ (hP.write_toBC hrN hwP) hleaf).toSubtype

end BorrowCheck.LLBCA
