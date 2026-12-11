module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapArl
public import BorrowCheck.BC.Proofs.BotPremises

/-!
# The fold-field WRAP of any node (the ARL variant of `of_foldBot`, crate EO3)

`reports/bc3-inv-exitlive-outer.md` §3.2, §5.2 (KI-d): when the declared field type of an unanchored
folded value has a `⊥` at the image of an activated reserved loan `u` (a header type argument
instantiated by a `⊥`), the fold-field WRAP (`Env.WrapStepAtDepthF`) wraps `u` itself. Its LLBCα
`Forgettable` premise comes from the BC forgettability that Subtype-Bot asks in the field typing
(`BC.SubtypeTF.at_bot_alpha_noCross`: no mutable borrow is crossed above `c`, `hnc`, round m4;
for any rule reaching the `⊥`, `BC.SubtypeTF.bot_premises`), moved to the LLBCα index of the position
(`Value.alphaS_retarget`, `BC.Forgettable.change_alpha`) and transported back
(`Forgettable.of_toBC`). Stated for any node that is not a `⊥`. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The fold-field WRAP of any node exists when the declared field type has a `⊥` at its
    image** (`reports/bc3-inv-exitlive-outer.md` §5.2, crate EO3; generalizes
    `Env.WrapStepAtDepthF.of_foldBot` from a mutable borrow to any node, in particular an
    activated reserved loan): the unanchored folded value `K` is read along a folded spine `Q` of
    a named binding, its field `k` holds `c` at a structural path `R`, and the declared field type
    has `⊥ A` at `c`'s image. Then `⊥(some c) A` written at `c` is an `Env.WrapStepAtDepthF`.
    `c`'s LLBCα forgettability is the BC one that the field typing gives at `c`'s image (the
    premises of Subtype-Bot, whichever rule reaches the `⊥`: `BC.SubtypeTF.bot_premises`), at
    the LLBCα index (`Value.alphaS_retarget`), transported back (`Forgettable.of_toBC`). -/
theorem Env.WrapStepAtDepthF.of_foldBot_node {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {R : PathElems}
    {c : Value} {T_d : BC.TypeDecl} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hR : vs[k].StructAlong R) (hrc : Read vs[k] R c)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτR : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)
      (.bot A))
    (hτwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ out f', Write vs[k] R (.bot (some c) A) f' ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      Env.WrapStepAtDepthF D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hty⟩ := hfield T_d hT hk'
  obtain ⟨f', hwv⟩ := read_write_exists hrc (.bot (some c) A)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hRs : vs[k].FoldedSpineAlong R :=
    Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)
  have hnwf := Value.WellFormed.read_at_spine hrc hwff hRs
  -- the field typing, inverted at the `⊥` (Subtype-Bot), at the BC index of the image
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσ hty
  have hσR := Read.structAt_toBC hrc hR
  have hb := BC.SubtypeTF.at_bot_alpha_noCross hσR hwfσ htf hτR
    (Value.StructAlong.noCross_toBC hR (List.append_nil _).symm hnc)
  obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD (hnwf.weak hD).toBCWF hb
  -- the BC index of the image retargets to the LLBCα index of the position
  have hret := Value.alphaS_retarget (Γ := Env.hctx Γ Ω)
    (Α' := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) R hwff hR
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfBC' := hfBC.change_alpha hret
  -- the node's facts
  have hrk : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hrw : Read root (Q ++ [.field k] ++ R) c := hrk.append hrc
  have hEw : EnvRead Ω ⟨i, Q ++ [.field k] ++ R⟩ c := .base hl hrw
  have hal : c.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : c.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ [.field k] ++ R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, not_or]
    exact ⟨hQ.bot_not_mem, hRs.bot_not_mem⟩
  have hanc : c.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hforg := Forgettable.of_toBC hD hnwf hal rfl hfBC' hHL hanc
  have hcomp : CompatType D c A := by
    unfold CompatType
    exact .symm hcA
  refine ⟨out, f', hwv, hwK, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, R,
    c, A, A, f', hget, hQ, hrK, hwK, hwfK, hR, hrc, hwv, ?_, .symm (.bot rfl (.reflOld rfl)),
    hnwf, hforg, hcomp, hwA, rfl⟩
  intro T_d' hT' hk''
  obtain rfl := hT.unique hT'
  exact ⟨hτR, hτwf⟩

/-- **The ARL variant of `of_foldBot`** (crate EO3, `reports/bc3-inv-exitlive-outer.md` §3.2,
    §5.2): the fold-field WRAP of an activated reserved loan whose image in the declared field
    type is a `⊥` (`Env.WrapStepAtDepthF.of_foldBot_node`). Whichever rule the field typing uses
    to reach that `⊥` (Subtype-Bot, or Subtype-ReservedLoan-Left: activate, then reach the `⊥`
    from `mut_loan β τ_f`), the premises of Subtype-Bot hold at the reserved-loan type
    (`BC.SubtypeTF.bot_premises`, `BC.SubtypeTF.resLoanLeft_bot_premises`). -/
theorem Env.WrapStepAtDepthF.of_foldBot_arl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {R : PathElems}
    {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v_l : Value} {T_d : BC.TypeDecl}
    {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hR : vs[k].StructAlong R) (hrc : Read vs[k] R (.activatedResLoan a τ_p τ_c β τ_f v_l))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτR : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)
      (.bot A))
    (hτwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ out f', Write vs[k] R (.bot (some (.activatedResLoan a τ_p τ_c β τ_f v_l)) A) f' ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      Env.WrapStepAtDepthF D Δ Γ Ω (Ω.update i out) :=
  Env.WrapStepAtDepthF.of_foldBot_node hwf hhw hk hget hQ hrK hR hrc hT hk' hτR hτwf hnc

end BorrowCheck.LLBCA

end
